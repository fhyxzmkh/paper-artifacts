import Pieces
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Oracle Oracle.Noise
variable {T : ℕ} {σ : Domain}

def Match (L J : Book σ T) (k : ℕ) :=
  ∀ t : Fin T, t.val < k → ∀ u, t ∈ L.hits u ↔ t ∈ J.hits u

structure Schedule (σ : Domain) (T : ℕ) where
  f : Book σ T → ℕ → ℝ
  pos : ∀ L t, 0 < f L t
  mono : ∀ L, Monotone (f L)
  past : ∀ L J k, Match L J k → ∀ t < k, f L t = f J t

theorem past_peak {L J : Book σ T} {k : ℕ} (h : Match L J k)
    {a b : ℕ} (e : a+b ≤ k) : peak L a b = peak J a b := by
  have eq (u : σ.U) : portion L u a b = portion J u a b := by
    ext t
    simp only [portion,mem_filter]
    by_cases p : t.val < k
    · rw [h t p u]
    · simp [show ¬t.val < a+b by omega]
  unfold peak
  simp only [eq]

def Works (C : Book σ T → ℝ) (D : Book σ T → σ.U → Vec T → ℝ) :=
  ∃ A : Book σ T → Noise T,
    (∀ L J k, Match L J k → ∀ i j : Fin T, i.val < k → j.val < k →
      (A L).mat i j = (A J).mat i j) ∧
    (∀ L, trace (A L).mat ≤ C L) ∧
    ∀ L u x, D L u x ≤ form (A L).mat x

theorem batch {n : ℕ} (C : ℕ → Book σ T → ℝ)
    (D : ℕ → Book σ T → σ.U → Vec T → ℝ)
    (h : ∀ i < n, Works (C i) (D i)) :
    Works (fun L => ∑ i ∈ range n, C i L) (fun L u x => ∑ i ∈ range n, D i L u x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => outer 0,by intros; rfl,?_,?_⟩
    · simp [trace,outer]
    · simp [dot]
  | succ n ih =>
    obtain ⟨A,p,c,d⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨B,r,g,e⟩ := h n (by omega)
    refine ⟨fun L => add (A L) (B L),?_,?_,?_⟩
    · intro L J k eq i j l u
      exact congrArg₂ (·+·) (p L J k eq i j l u) (r L J k eq i j l u)
    · intro L
      simp only [trace_add,sum_range_succ]
      exact add_le_add (c L) (g L)
    · intro L u x
      simp only [form_add,sum_range_succ]
      exact add_le_add (d L u x) (e L u x)

variable (s : Schedule σ T)

def cellCost (a b p i : ℕ) (L : Book σ T) :=
  8*tariff T p*((b:ℝ)*(peak L (a+i*b) b:ℝ)*s.f L (a+i*b+b-1))
def cellUse (a b p i : ℕ) (L : Book σ T) (u : σ.U) (x : Vec T) :=
  ∑ t ∈ portion L u (a+i*b) b, s.f L t.val *
    (tariff T p*(dot (piece T a b p t.val) x)^2)

theorem node {a b p i : ℕ} (hb : 0 < b) (hi : i < 4^p)
    (fit : a+4^p*b ≤ T) (short : T ≤ a+8*(4^p*b)) :
    Works (cellCost s a b p i) (cellUse s a b p i) := by
  let r := a+i*b
  let e := r+b-1
  let v := piece T a b p r
  let wgt := fun L : Book σ T => tariff T p * (peak L r b:ℝ) * s.f L e
  have ht : 0 < T := lt_of_lt_of_le (by positivity) fit
  have hp := tariff_pos ht p
  have hn (L) : 0 ≤ wgt L := by unfold wgt; have := s.pos L e; positivity
  obtain ⟨d,z⟩ := span hb hi fit short
  refine ⟨fun L => Noise.times (wgt L) (hn L) (outer v),?_,?_,?_⟩
  · intro L J k h t j l _
    change wgt L * (v t * v j) = wgt J * (v t * v j)
    by_cases c : e < k
    · unfold wgt
      rw [past_peak h (by unfold e at c; omega : r+b ≤ k),s.past L J k h e c]
    · have ne : v t = 0 := z t (show t.val < e by omega)
      rw [ne,zero_mul,mul_zero,mul_zero]
  · intro L
    rw [trace_times]
    apply (mul_le_mul_of_nonneg_left d (hn L)).trans
    unfold wgt e r cellCost
    exact le_of_eq (by ring)
  · intro L u x
    rw [form_times,form_outer]
    let R := tariff T p*(dot v x)^2
    have rp : 0 ≤ R := mul_nonneg hp.le (sq_nonneg _)
    calc
      _ ≤ ∑ _ ∈ portion L u r b, s.f L e * R := by
        apply sum_le_sum
        intro t h
        obtain ⟨l,u'⟩ := (mem_filter.mp h).2
        rw [(same (T:=T) a b p i t.val l u').2]
        exact mul_le_mul_of_nonneg_right (s.mono L (show t.val ≤ e by
          unfold e r; omega)) rp
      _ ≤ (peak L r b:ℝ)*(s.f L e * R) := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (s.pos L e).le rp)
        unfold peak
        exact_mod_cast Finset.le_sup (f:=fun j => (portion L j r b).card) (mem_univ u)
      _ = _ := by unfold wgt R; ring

def useLevel (a b p : ℕ) (L : Book σ T) (u : σ.U) (x : Vec T) :=
  ∑ t ∈ portion L u a (4^p*b), s.f L t.val *
    (tariff T p*(dot (piece T a b p t.val) x)^2)

theorem level_works {a b p : ℕ} (hb : 0 < b) (fit : a+4^p*b ≤ T)
    (short : T ≤ a+8*(4^p*b)) :
    Works (fun L => 8 * tariff T p * feeAt L (s.f L) a b p) (useLevel s a b p) := by
  have h := batch (n:=4^p) (cellCost s a b p) (cellUse s a b p)
    (fun _ hi => node s hb hi fit short)
  change Works _ (fun L u x => useLevel s a b p L u x)
  simpa only [cellCost,feeAt,useLevel,group_hits,cellUse,mul_sum] using h

def useBlock (a n : ℕ) (L : Book σ T) (u : σ.U) (x : Vec T) :=
  ∑ t ∈ portion L u a n, s.f L t.val * (dot (step T t.val) x)^2

theorem block_works {a q : ℕ} (fit : a+4^q ≤ T) (short : T ≤ a+8*4^q) :
    Works (fun L => slab L (s.f L) a q) (useBlock s a (4^q)) := by
  have e (p : ℕ) (h : p < q+1) : 4^p*4^(q-p) = (4:ℕ)^q := by
    rw [← pow_add,show p+(q-p)=q by omega]
  obtain ⟨A,h,c,d⟩ := batch (n:=q+1)
    (fun p L => 8 * tariff T p * feeAt L (s.f L) a (4^(q-p)) p)
    (fun p => useLevel s a (4^(q-p)) p)
    (fun p hp => level_works s (by positivity) (by rwa [e p hp]) (by rwa [e p hp]))
  refine ⟨A,h,c,?_⟩
  intro L u x
  apply le_trans _ (d L u x)
  calc
    _ ≤ ∑ t ∈ portion L u a (4^q), s.f L t.val *
        ∑ p ∈ range (q+1), tariff T p*(dot (piece T a (4^(q-p)) p t.val) x)^2 := by
      apply sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left (along fit t.val (mem_filter.mp ht).2.1 x)
        (s.pos _ _).le
    _ = _ := by
      simp only [mul_sum,useLevel]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [e p (mem_range.mp hp)]

theorem plan_works {a n : ℕ} {qs : List ℕ} (plan : Plan n qs) (fit : a+n=T) :
    Works (fun L => total (slab L (s.f L)) a qs) (useBlock s a n) := by
  induction plan generalizing a with
  | last =>
    simp only [total,add_zero]
    exact block_works s (q:=0) (by simp; omega) (by simp; omega)
  | @cons q n qs lo hi tail ih =>
    obtain ⟨A,h,c,d⟩ := block_works s (a:=a) (q:=q) (by omega) (by omega)
    obtain ⟨B,r,g,e⟩ := ih (a:=a+4^q) (by omega)
    refine ⟨fun L => add (A L) (B L),?_,?_,?_⟩
    · intro L J k eq i j l u
      exact congrArg₂ (·+·) (h L J k eq i j l u) (r L J k eq i j l u)
    · intro L
      simp only [total,trace_add]
      exact add_le_add (c L) (g L)
    · intro L u x
      rw [form_add,useBlock,split_hits]
      exact add_le_add (d L u x) (e L u x)

#print axioms node
#print axioms plan_works
end Roster.Depth
