import Adaptive
open Finset Real Filter
noncomputable section
namespace Roster.Depth
open Scan Draw Oracle
variable {T n m w r K d : ℕ} {σ : Domain}

def vector (d : ℕ) (L : Book σ T) (B : Mat T) : Prop :=
  ∀ (u : σ.U) (z : Fin d → Fin T → ℝ),
  (∀ t, ∑ k, (z k t)^2 ≤ 1) →
  ∃ v : Fin d → Vec T, (∀ k, applyM B (v k) =
    fun j => ∑ t ∈ L.hits u, z k t * step T t.val j) ∧
    ∑ k, dot (v k) (applyM B (v k)) ≤ 1

theorem axis {L : Book σ T} {B : Mat T} (hd : 0 < d)
    (sym : Scan.Sym B) (pd : Positive B) (hv : vector d L B) : Tested L B := by
  refine ⟨sym,pd,?_⟩
  intro u z hz
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨v,e,h⟩ := hv u (fun k t => if k=i then z t else 0) (by
    intro t
    simpa [ite_pow] using (sq_le_one_iff_abs_le_one _).mpr (hz t))
  have a : dot (v i) (applyM B (v i)) ≤ 1 := by
    apply le_trans _ h
    apply single_le_sum (f:=fun k => dot (v k) (applyM B (v k))) _ (mem_univ i)
    intro k _
    by_cases eq : v k = 0
    · simp [dot,eq]
    exact (pd _ eq).le
  have eq := e i
  simp only [↓reduceIte] at eq
  rw [eq] at a
  exact ⟨v i,eq,a⟩


def history (F : Fin r → Book σ T) (B : Fin r → Mat T) : Prop :=
  ∀ p q k, Match (F p) (F q) k → ∀ i j : Fin T, i.val < k → j.val < k →
    B p i j = B q i j

def available (F : Fin r → Book σ T) (d : ℕ) (shared : Prop) : Set ℝ :=
  {c | ∃ B : Fin r → Mat T,
    (∀ p, Scan.Sym (B p) ∧ Positive (B p) ∧ vector d (F p) (B p) ∧ trace (B p) ≤ c) ∧
    (shared → history F B)}

def best (F : Fin r → Book σ T) (d : ℕ) (shared : Prop) := sInf (available F d shared)

def eligible (F : Fin r → Book σ T) (K : ℕ) := ∀ p u, ((F p).hits u).card ≤ K
def solo (F : Fin r → Book σ T) := ∀ p t u v, t ∈ (F p).hits u → t ∈ (F p).hits v → u=v

/-- A positive factor comparing with every feasible offline matrix on each path. -/
def factors (F : Fin r → Book σ T) (d : ℕ) : Set ℝ :=
  {c | 0 < c ∧ ∃ B : Fin r → Mat T, history F B ∧
    ∀ p, Scan.Sym (B p) ∧ Positive (B p) ∧ vector d (F p) (B p) ∧
      ∀ M, Scan.Sym M → Positive M → vector d (F p) M → trace (B p) ≤ c*trace M}

def score (F : Fin r → Book σ T) (d : ℕ) (path : Bool) : ℝ :=
  if path then sInf (factors F d) else best F d True / best F d False

def ratios (T K d : ℕ) (one : Prop) (path : Bool) : Set ℝ :=
  {y | ∃ (S : Domain) (r : ℕ) (F : Fin r → Book S T), 0 < r ∧ eligible F K ∧
    (one → solo F) ∧ y = score F d path}

def worst (T K d : ℕ) (one : Prop) (path : Bool) := sSup (ratios T K d one path)

theorem feasible {F : Fin r → Book σ T} {c : ℝ} (hd : 0 < d)
    (cap : eligible F K) (hc : 0 < c) (alg : Guarantees σ T K c) : c ∈ factors F d := by
  obtain ⟨A,early,safe⟩ := alg
  refine ⟨hc,fun p => A (F p),fun p q => early (F p) (F q),?_⟩
  intro p
  obtain ⟨v,b,l⟩ := safe (F p) (cap p)
  exact ⟨v.1,v.2.1,fun u => b u d,fun M s z a => l M (axis hd s z a)⟩

theorem lower_cap {F : Fin r → Book σ T} (hr : 0 < r) (hd : 0 < d) (shared : Prop) :
    (T:ℝ) ∈ lowerBounds (available F d shared) := by
  rintro _ ⟨B,h,_⟩
  obtain ⟨s,p,hv,c⟩ := h ⟨0,hr⟩
  exact (diag_lower (axis hd s p hv)).trans c

theorem dominates {F : Fin r → Book σ T} {c : ℝ} (hr : 0 < r) (hd : 0 < d)
    (ht : 0 < T) (alg : c ∈ factors F d) :
    best F d True / best F d False ≤ c := by
  obtain ⟨hc,B,past,sc⟩ := alg
  have att (z : ℝ) (bound : ∀ p, trace (B p) ≤ z) (shared : Prop) :
      z ∈ available F d shared :=
    ⟨B,fun p => ⟨(sc p).1,(sc p).2.1,(sc p).2.2.1,bound p⟩,fun _ => past⟩
  have ne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
  obtain ⟨i,_,top⟩ := exists_max_image _ (fun p => trace (B p)) ne
  have ex : (available F d False).Nonempty :=
    ⟨_,att _ (fun j => top j (mem_univ _)) False⟩
  have b := lower_cap (F:=F) hr hd False
  have pos : 0 < best F d False :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<T) (le_csInf ex b)
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm c]
  apply (div_le_iff₀ hc).mp
  apply le_csInf ex
  rintro z ⟨M,h,_⟩
  apply (div_le_iff₀ hc).mpr
  refine csInf_le ⟨(T:ℝ),lower_cap (F:=F) hr hd True⟩ ?_
  apply att
  intro j
  obtain ⟨sym,pd,hv,u⟩ := h j
  rw [mul_comm z]
  exact ((sc j).2.2.2 _ sym pd hv).trans (mul_le_mul_of_nonneg_left u hc.le)

def readers (T m w : ℕ) : Domain := ⟨Identity T m w,inferInstance⟩
def embed (F : Bundle n T m w r) (p : Fin r) : Book (readers T m w) T where
  hits := support (F.L p)
  active t := ⟨roster (F.L p) t,by simp [support]⟩

theorem same_value (F : Bundle n T m w r) (hd : 0 < d) (shared : Prop) :
    best (embed F) d shared = value F d shared := by
  unfold best value
  congr 1
  ext y
  constructor
  · rintro ⟨B,h,e⟩
    refine ⟨B,h,fun s => ⟨?_,?_⟩⟩
    · intro p
      obtain ⟨sym,pd,hv,_⟩ := h p
      exact axis hd sym pd hv
    · intro p q k eq
      apply e s p q k
      intro t ht u
      change t ∈ support (F.L p) u ↔ t ∈ support (F.L q) u
      simp [support,eq t ht]
  · rintro ⟨B,h,e⟩
    refine ⟨B,h,?_⟩
    intro s p q k eq
    apply (e s).2
    intro t ht
    have u := (eq t ht (roster (F.L p) t)).mp
      (show t ∈ support (F.L p) (roster (F.L p) t) by simp [support])
    exact (mem_filter.mp u).2.symm

theorem lower_witness (hk : 0 < K) (ht : 0 < T) (hd : 0 < d) (one : Prop) (path : Bool) :
    ∃ y ∈ ratios T K d one path, 1/278528000 * min (clipped K T) (depth T) ≤ y := by
  obtain ⟨n,m,w,r,F,hr,cap,z⟩ := all_horizons hk ht
  refine ⟨_,⟨readers T m w,r,embed F,hr,cap,?_,rfl⟩,?_⟩
  · intro _ p t u v h1 h2
    change t ∈ support (F.L p) u at h1
    change t ∈ support (F.L p) v at h2
    simp only [support,mem_filter] at h1 h2
    exact h1.2.symm.trans h2.2
  · have low : 1/278528000 * min (clipped K T) (depth T) ≤
        best (embed F) d True / best (embed F) d False := by
      rw [same_value F hd,same_value F hd]
      exact (z d hd).2
    cases path with
    | false => exact low
    | true =>
      have alg := feasible (F:=embed F) hd (K:=K) cap (by positivity) (constant_tree hk ht)
      exact low.trans (le_csInf ⟨_,alg⟩ fun _ hc => dominates hr hd ht hc)

#print axioms dominates
#print axioms same_value
#print axioms lower_witness
end Roster.Depth
