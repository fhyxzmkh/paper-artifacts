import Offline
open Finset Real
noncomputable section
namespace Roster.Oracle
open Scan Draw Noise
variable {T n m w r K d : ℕ} {σ : Type}

def fixed (d : ℕ) (L : Layout σ T m w) (B : Mat T) : Prop :=
  ∀ (u : Identity T m w) (z : Fin d → Fin T → ℝ),
  (∀ t, ∑ k, (z k t)^2 ≤ 1) →
  ∃ v : Fin d → Vec T, (∀ k, applyM B (v k) =
    fun j => ∑ t ∈ support L u, z k t * step T t.val j) ∧
    ∑ k, dot (v k) (applyM B (v k)) ≤ 1

theorem one_coord {L : Layout σ T m w} {B : Mat T} (hd : 0 < d)
    (sym : Scan.Sym B) (pd : Positive B) (hv : fixed d L B) : PrivateRows L B := by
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

theorem floor_trace {L : Layout σ T m w} {B : Mat T} (h : PrivateRows L B) :
    (T:ℝ) ≤ trace B := by
  have nn (v : Vec T) : 0 ≤ form B v := by
    by_cases eq : v = 0
    · simp [form,dot,eq]
    exact (h.2.1 v eq).le
  calc
    (T:ℝ) = ∑ _ : Fin T, (1:ℝ) := by simp
    _ ≤ trace B := by
      apply sum_le_sum
      intro i _
      let e : Vec T := fun j => if j = i then 1 else 0
      let u := roster L i
      have hi : i ∈ support L u := mem_filter.mpr ⟨mem_univ _,rfl⟩
      obtain ⟨v,eq,c⟩ := h.2.2 u e (by intro t; unfold e; split <;> norm_num)
      have unit : applyM B v i = 1 := by
        rw [eq]
        dsimp only
        rw [sum_eq_single_of_mem i hi]
        · simp [e]
        · intro t _ ne
          simp [e,ne]
      rw [← eq] at c
      have a : applyM B (v-e) = fun j => applyM B v j - B j i := by
        funext j
        simp [applyM,dot,e,mul_sub,sum_sub_distrib]
      have b : dot v (fun j => B j i) = applyM B v i := by
        exact sum_congr rfl fun j _ => by dsimp only; rw [h.1 j i,mul_comm]
      have z := nn (v-e)
      rw [form,a] at z
      have q : dot (v-e) (fun j => applyM B v j - B j i) =
          dot v (applyM B v) - dot v (fun j => B j i) - (applyM B v i - B i i) := by
        simp [dot,e,sub_mul,mul_sub,sum_sub_distrib]
        ring
      rw [q,b,unit] at z
      linarith

theorem blind (ht : 0 < T) :
    ∃ B : Mat T, Scan.Sym B ∧ Positive B ∧ ∀ L : Layout σ T m w, VectorOK L B := by
  obtain ⟨E,_,he⟩ := fresh_tree T
  let M := add (eye T) (times ((T:ℝ)^2) (by positivity) E)
  have pd : Positive M.mat := regular _
  refine ⟨M.mat,M.sym,pd,?_⟩
  intro L u
  let s := support L u
  have count : (s.card : ℝ) ≤ T := by exact_mod_cast (card_le_univ s).trans (by simp)
  have p : (0:ℝ) < T := by positivity
  have cap : ∑ _ ∈ s, (1:ℝ)/T ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_one p).mpr count
  have h := bundle s id (fun _ _ _ _ e => e) (fun _ => 1/T) (fun _ => by positivity) cap pd
  rw [image_id] at h
  apply h
  intro x
  apply le_trans (sum_le_sum (s:=s) (fun t _ =>
    div_le_div_of_nonneg_right (he t x) (by positivity : (0:ℝ) ≤ 1/T)))
  unfold M
  rw [sum_const,nsmul_eq_mul,one_div,div_inv_eq_mul,form_add,form_times]
  linarith [(eye T).pos x,mul_le_mul_of_nonneg_right count (mul_nonneg (E.pos x) p.le)]

/-- Feasible worst traces. Only the causal benchmark imposes history consistency. -/
def caps (F : Bundle n T m w r) (d : ℕ) (shared : Prop) : Set ℝ :=
  {c | ∃ B : Fin r → Mat T,
    (∀ p, Scan.Sym (B p) ∧ Positive (B p) ∧ fixed d (F.L p) (B p) ∧ trace (B p) ≤ c) ∧
    (shared → RowPolicy F B)}

def value (F : Bundle n T m w r) (d : ℕ) (shared : Prop) := sInf (caps F d shared)

theorem inhabited_caps (F : Bundle n T m w r) (d : ℕ) (ht : 0 < T) (shared : Prop) :
    (caps F d shared).Nonempty := by
  obtain ⟨B,s,p,h⟩ := blind (σ:=Stage n) (m:=m) (w:=w) ht
  refine ⟨trace B,fun _ => B,fun i => ⟨s,p,fun u => h (F.L i) u d,le_rfl⟩,?_⟩
  exact fun _ => ⟨fun i => scalar (A:=⟨B,s,fun x => by
    by_cases e : x = 0
    · simp [e,form,dot]
    exact (p _ e).le⟩) p (h (F.L i)),fun _ _ _ _ _ _ _ _ => rfl⟩

theorem base {F : Bundle n T m w r} (hr : 0 < r) (hd : 0 < d) (shared : Prop) :
    (T:ℝ) ∈ lowerBounds (caps F d shared) := by
  rintro _ ⟨B,h,_⟩
  obtain ⟨s,p,hv,c⟩ := h ⟨0,hr⟩
  exact (floor_trace (one_coord hd s p hv)).trans c

/-- The two infima range over actual matrices in the same fixed dimension.
    No optimizer or attainment hypothesis is needed. -/
theorem price (hk : 0 < K) (big : 2^(16*K) ≤ T) :
    ∃ (r : ℕ) (F : Sample T K r), Layered F ∧
      (∀ p u, (support (F.L p) u).card ≤ K) ∧
      ∀ d : ℕ, 0 < d → 0 < value F d False ∧
        (K:ℝ)/8704000 ≤ value F d True / value F d False := by
  obtain ⟨r,F,O,hf,cap,valid,sep⟩ := separation hk big
  have ht : 0 < T := lt_of_lt_of_le (by positivity) big
  refine ⟨r,F,hf,cap,?_⟩
  intro d hd
  have b := base (F:=F) hf.1 hd False
  have pos : 0 < value F d False :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<T) (le_csInf (inhabited_caps F d ht False) b)
  refine ⟨pos,(le_div_iff₀ pos).mpr ?_⟩
  apply le_csInf (inhabited_caps F d ht True)
  rintro c ⟨B,h,hb⟩
  obtain ⟨p,hp⟩ := sep B (hb trivial)
  have off : 8704000*c/(K:ℝ) ∈ caps F d False := by
    refine ⟨O,?_,fun absurd => absurd.elim⟩
    intro j
    have v := valid j
    refine ⟨v.1.1,v.1.2.1,fun u => v.2.1 u d,(le_div_iff₀ (by positivity)).mpr ?_⟩
    linarith [hp j,(h p).2.2.2]
  have e : value F d False ≤ 8704000*c/(K:ℝ) := csInf_le ⟨T,b⟩ off
  have u := (le_div_iff₀ (by positivity : (0:ℝ)<K)).mp e
  linarith

#print axioms one_coord
#print axioms floor_trace
#print axioms blind
#print axioms price
end Roster.Oracle
