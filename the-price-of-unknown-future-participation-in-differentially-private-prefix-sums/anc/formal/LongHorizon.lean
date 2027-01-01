import Price
open Finset Real Filter
noncomputable section
namespace Roster.Oracle
open Scan Draw
variable {T K : ℕ}

/-- One family works simultaneously in every positive dimension. -/
def Reached (T K : ℕ) (y : ℝ) : Prop :=
  ∃ (n m w r : ℕ) (F : Bundle n T m w r), 0 < r ∧
    (∀ p u, (support (F.L p) u).card ≤ K) ∧
    ∀ d : ℕ, 0 < d → 0 < value F d False ∧ y ≤ value F d True / value F d False

private theorem short_case (hk : 0 < K) (ht : 0 < T) {y : ℝ} (hy : y ≤ 1) :
    Reached T K y := by
  let L : Layout (Stage 0) T 0 1 := {
    start := fun _ => T-1
    fits := by intro a; simp; omega
    labels := fun _ => univ
    active := fun _ => univ_nonempty
    apart := fun a b ne => (ne (Fin.ext (by have u := a.isLt; have v := b.isLt; norm_num at u v; omega))).elim
  }
  let F : Bundle 0 T 0 1 1 := ⟨fun _ => L,fun _ _ _ => rfl⟩
  have hf : Layered F := by
    refine ⟨by decide,by simp; omega,?_,?_,?_⟩
    · intro p i
      simp [F,L]
    · intro p o
      simpa [Stage] using card_le_univ ((F.L p).visits o)
    · intro p o i j _ _ _
      have a := i.isLt
      have b := j.isLt
      norm_num at a b
      exact Fin.ext (by omega)
  refine ⟨0,0,1,1,F,hf.1,fun p u => (actual_cap hf p u).trans (by simp; omega),?_⟩
  intro d hd
  have b := base (F:=F) hf.1 hd False
  have pos : 0 < value F d False :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<T) (le_csInf (inhabited_caps F d ht False) b)
  refine ⟨pos,hy.trans ((one_le_div pos).mpr ?_)⟩
  apply le_csInf (inhabited_caps F d ht True)
  rintro c ⟨B,h,_⟩
  exact csInf_le ⟨T,b⟩ (show c ∈ caps F d False from ⟨B,h,fun f => f.elim⟩)

theorem all_horizons (hk : 0 < K) (ht : 0 < T) :
    Reached T K (1/278528000 * min (clipped K T) (depth T)) := by
  let j := min K (Nat.log 2 T / 16)
  by_cases e : j = 0
  · have u : depth T ≤ 16 := by
      unfold j at e
      unfold depth
      exact_mod_cast (show Nat.log 2 T + 1 ≤ 16 by omega)
    apply short_case hk ht
    linarith [min_le_right (clipped K T) (depth T)]
  have h : 16*j ≤ Nat.log 2 T := by unfold j; omega
  have fit := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_log_le_self 2 ht.ne')
  obtain ⟨r,F,hf,cap,q⟩ := price (Nat.pos_of_ne_zero e) fit
  refine ⟨_,_,_,r,F,hf.1,fun p u => (cap p u).trans (min_le_left _ _),?_⟩
  intro d hd
  refine ⟨(q d hd).1,le_trans ?_ (q d hd).2⟩
  have small : min (clipped K T) (depth T) ≤ 32*(j:ℝ) := by
    rcases le_total K (Nat.log 2 T / 16) with l|l
    · have eq : j = K := min_eq_left l
      rw [eq]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) K]))
    · apply (min_le_right _ _).trans
      unfold depth
      exact_mod_cast (show Nat.log 2 T + 1 ≤ 32*j by unfold j; omega)
  linarith

theorem sufficient (K T : ℕ → ℕ) (hk : ∀ i, 0 < K i) (ht : ∀ i, 0 < T i)
    (h : linear K (fun i => log (T i : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, Reached (T i) (K i) (c * K i) := by
  obtain ⟨a,ha,h⟩ := h
  have hl : 0 < log 2 := log_pos (by norm_num)
  let b := min 1 (a/log 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨1/278528000*b,by positivity,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨n,m,w,r,F,hr,cap,q⟩ := all_horizons (hk i) (ht i)
  refine ⟨n,m,w,r,F,hr,cap,?_⟩
  intro d hd
  refine ⟨(q d hd).1,le_trans ?_ (q d hd).2⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ds := depth_spec (ht i)
  have bd : b*K i ≤ depth (T i) := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : (0:ℝ) ≤ K i)).trans
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hl).mpr (hi.trans ds.2.2.2)
  exact le_min (le_min (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
    (bd.trans ds.2.1)) bd

/-- Only the upper estimates and the relation to the chosen benchmark remain inputs. -/
theorem tree_threshold (K T : ℕ → ℕ) (X : ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop)
    (hk : ∀ i, 0 < K i) (ht : ∀ i, 0 < T i)
    (contains : ∀ i y, Reached (T i) (K i) y → y ≤ X i)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (trees : ∀ i, ∃ S : Set ℝ, IsLUB S (X i) ∧
      ∀ y ∈ S, TreeBounds (T i) (clipped (K i) (T i)) (depth (T i)) a c y) :
    (∀ᶠ i in atTop, X i ≤ c*√(a+1) * (K i : ℝ)) ∧
    (linear K X ↔ linear K (fun i => log (T i : ℝ))) := by
  refine threshold K T X grow ht (1/278528000) (c*√(a+1)) (by norm_num) (by positivity)
    (Eventually.of_forall fun i => contains i _ (all_horizons (hk i) (ht i))) ?_
  apply Eventually.of_forall
  intro i
  obtain ⟨S,hS,tree⟩ := trees i
  apply hS.2
  intro y hy
  exact trace_envelope (by positivity) (by unfold clipped; positivity)
    (by unfold depth; simp) ha hc (tree y hy)

#print axioms all_horizons
#print axioms sufficient
#print axioms tree_threshold
end Roster.Oracle
