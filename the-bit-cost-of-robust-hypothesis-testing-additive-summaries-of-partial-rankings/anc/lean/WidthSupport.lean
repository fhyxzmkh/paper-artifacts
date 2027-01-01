import WidthCompletion
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd

variable {I E K S J : Type} [Fintype I] [Fintype E] [Fintype J] {s n : ℕ}
variable {D : Instance I E K} {o : I → S} {j : S} {idx : E ≃ Fin n}

def Local (U : Omitted D o j idx s J) (z : E → ℚ) : Prop :=
  (∀ i, o i = j → fillable D.y D.W i (ratVec z)) ∧ (∀ e ∉ U.edges, z e = 0)

def attainable (U : Omitted D o j idx s J) (x : Cube n) : Set ℝ :=
  {t | ∃ z, Local U z ∧ pairing (ratVec (signs idx x)) (ratVec z) = t}

theorem local_zero (U : Omitted D o j idx s J) (x : Cube n) : 0 ∈ attainable U x := by
  have h : ratVec (0 : E → ℚ) = 0 := by ext; simp [ratVec]
  refine ⟨0,⟨fun i _ => ?_,by simp⟩,by rw [h,map_zero]⟩
  rw [h];exact ⟨D.W.zero_mem,by simp⟩

theorem local_bdd (U : Omitted D o j idx s J) (ho : Function.Surjective o)
    (x : Cube n) : BddAbove (attainable U x) := by
  obtain ⟨i,hi⟩ := ho j
  refine ⟨∑ _e : E, (1:ℝ),?_⟩
  rintro t ⟨z,hz,rfl⟩
  rw [pair_eq]
  apply sum_le_sum
  intro e _
  have ha := ((hz.1 i hi).2 e).1
  have he : |ratVec (signs idx x) e| = 1 := by
    unfold ratVec signs;split <;> norm_num
  exact (le_abs_self _).trans (by rw [abs_mul,he,one_mul];exact ha)

def candMax (idx : E ≃ Fin n) (z : Cube n → E → ℚ) (x : Cube n) :=
  univ.sup' univ_nonempty (fun y => pairing (ratVec (signs idx x)) (ratVec (z y)))

def Envelope (U : Omitted D o j idx s J) (F : Cube n → ℝ) : Prop :=
  ∀ x, ∃ z : E → ℚ, Local U z ∧ F x = pairing (ratVec (signs idx x)) (ratVec z) ∧
    ∀ y, pairing (ratVec (signs idx y)) (ratVec z) ≤ F y

theorem finite_support {u : ℝ} (hu : u < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ {I E K S J : Type} [Fintype I] [Fintype E] [Fintype J] {n : ℕ}
      {D : Instance I E K} {o : I → S} {j : S} {idx : E ≃ Fin n}
      (U : Omitted D o j idx s J), Function.Surjective o → ∃ F, Envelope U F ∧
      u*(s*(s-1:ℝ)/2) ≤ 𝔼 x, F x := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  filter_upwards [capacity_mean hv',eventually_gt_atTop (1:ℕ)] with s h hs
  intro I E K S J _ _ _ n D o j idx U ho
  let f := fun x => sSup (attainable U x)
  have hm : v*(s*(s-1:ℝ)/2) ≤ 𝔼 x, f x :=
    h U f (fun x => le_csSup (local_bdd U ho x) (local_zero U x))
      (fun x z hz h0 => le_csSup (local_bdd U ho x) ⟨z,⟨hz,h0⟩,rfl⟩)
  let ε := (v-u)*(s*(s-1:ℝ)/2)
  have hs' : 1 < (s:ℝ) := by exact_mod_cast hs
  have he : 0 < ε := mul_pos (sub_pos.mpr hv) (by have := sub_pos.mpr hs';positivity)
  have hh (x : Cube n) : ∃ z : E → ℚ, Local U z ∧
      f x - ε ≤ pairing (ratVec (signs idx x)) (ratVec z) := by
    obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
      (show (attainable U x).Nonempty from ⟨0,local_zero U x⟩) (sub_lt_self (f x) he)
    exact ⟨z,hz,ht.le⟩
  choose z hz ht using hh
  have hl (x y) : pairing (ratVec (signs idx x)) (ratVec (z y)) ≤ candMax idx z x :=
    le_sup' (f := fun i => pairing (ratVec (signs idx x)) (ratVec (z i))) (mem_univ y)
  refine ⟨candMax idx z,?_,?_⟩
  · intro x
    obtain ⟨y,_,hy⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i => pairing (ratVec (signs idx x)) (ratVec (z i)))
    exact ⟨z y,hz y,hy,fun a => hl a y⟩
  · have hx := expect_le_expect (s := univ) (fun x _ => (ht x).trans (hl x x))
    rw [expect_sub_distrib,Fintype.expect_const] at hx
    unfold ε at hx
    linarith only [hm,hx]

#print axioms finite_support

end Wd
end Certificate