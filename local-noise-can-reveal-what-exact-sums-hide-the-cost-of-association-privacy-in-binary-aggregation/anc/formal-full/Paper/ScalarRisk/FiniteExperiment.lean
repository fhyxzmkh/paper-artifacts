import Paper.Experiment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Paper.ScalarRisk

open scoped BigOperators

section FiniteExperiment

variable {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]

/-- The expected squared error of a deterministic rule in a finite experiment. -/
def squaredError (mass : X → Y → ℝ) (target : X → ℝ) (d : Y → ℝ) (x : X) : ℝ :=
  ∑ y, mass x y * (d y - target x) ^ 2

noncomputable def worstError (mass : X → Y → ℝ) (target : X → ℝ) (d : Y → ℝ) : ℝ :=
  ⨆ x, squaredError mass target d x

noncomputable def minimax (mass : X → Y → ℝ) (target : X → ℝ) : ℝ :=
  ⨅ d : Y → ℝ, worstError mass target d

omit [Nonempty X] in theorem squaredError_le_worstError (mass : X → Y → ℝ) (target : X → ℝ)
    (d : Y → ℝ) (x : X) :
    squaredError mass target d x ≤ worstError mass target d :=
  le_ciSup (Set.finite_range _).bddAbove x

omit [Fintype X] in theorem worstError_le (mass : X → Y → ℝ) (target : X → ℝ)
    (d : Y → ℝ) {b : ℝ} (h : ∀ x, squaredError mass target d x ≤ b) :
    worstError mass target d ≤ b :=
  ciSup_le h

theorem worstError_nonneg (mass : X → Y → ℝ) (target : X → ℝ)
    (d : Y → ℝ) (hm : ∀ x y, 0 ≤ mass x y) : 0 ≤ worstError mass target d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (Finset.sum_nonneg (fun y _ => mul_nonneg (hm x y) (sq_nonneg _))).trans
    (squaredError_le_worstError mass target d x)

theorem minimax_le (mass : X → Y → ℝ) (target : X → ℝ)
    (hm : ∀ x y, 0 ≤ mass x y) (d : Y → ℝ) :
    minimax mass target ≤ worstError mass target d :=
  ciInf_le ⟨0, fun _ ⟨e, he⟩ => he ▸ worstError_nonneg mass target e hm⟩ d

theorem minimax_nonneg (mass : X → Y → ℝ) (target : X → ℝ)
    (hm : ∀ x y, 0 ≤ mass x y) : 0 ≤ minimax mass target :=
  le_ciInf fun d => worstError_nonneg mass target d hm

theorem minimax_eq_clipped (mass : X → Y → ℝ) (target : X → ℝ)
    (hm : ∀ x y, 0 ≤ mass x y) (ht : ∀ x, target x ∈ Set.Icc (0 : ℝ) 1) :
    minimax mass target = ⨅ d : Y → Set.Icc (0 : ℝ) 1,
      worstError mass target (fun y => d y) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply le_antisymm
  · exact le_ciInf fun d => minimax_le mass target hm (fun y => d y)
  · apply le_ciInf
    intro d
    let clipped : Y → Set.Icc (0 : ℝ) 1 := fun y => ⟨clip (d y), clip_mem_Icc _⟩
    have hb : BddBelow (Set.range (fun e : Y → Set.Icc (0 : ℝ) 1 =>
        worstError mass target (fun y => e y))) :=
      ⟨0, fun _ ⟨e, he⟩ => he ▸ worstError_nonneg mass target (fun y => e y) hm⟩
    apply (ciInf_le hb clipped).trans
    apply worstError_le
    intro x
    apply le_trans _ (squaredError_le_worstError mass target d x)
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (clip_sq_le (d y) (target x) (ht x)) (hm x y)

/-- Conditional averaging derandomizes any finite randomized rule for squared loss. -/
theorem average_squared_error_le {w f : Z → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hs : ∑ z, w z = 1) (a : ℝ) :
    ((∑ z, w z * f z) - a)^2 ≤ ∑ z, w z * (f z - a)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset Z)) (f := w) (g := fun z => w z * (f z - a)^2)
    (r := fun z => w z * (f z - a))
    (fun z _ => hw z)
    (fun z _ => mul_nonneg (hw z) (sq_nonneg _))
    (fun z _ => le_of_eq (by ring))
  rw [hs, one_mul] at h
  convert h using 2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]

/-- Composing an experiment with a finite stochastic postprocessing cannot improve its minimax risk. -/
theorem minimax_le_postprocess (mass : X → Y → ℝ) (target : X → ℝ)
    (hm : ∀ x y, 0 ≤ mass x y) (post : Y → Z → ℝ)
    (hp : ∀ y z, 0 ≤ post y z) (hs : ∀ y, ∑ z, post y z = 1) :
    minimax mass target ≤ minimax (fun x z => ∑ y, mass x y * post y z) target := by
  apply le_ciInf
  intro d
  let average : Y → ℝ := fun y => ∑ z, post y z * d z
  apply (minimax_le mass target hm average).trans
  apply worstError_le
  intro x
  apply le_trans _ (squaredError_le_worstError _ _ _ x)
  unfold squaredError
  calc
    _ ≤ ∑ y, mass x y * (∑ z, post y z * (d z - target x)^2) :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (average_squared_error_le (hp y) (hs y) _) (hm x y)
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]

omit [Fintype X] in theorem constant_rule_half_le (mass : X → Y → ℝ) (target : X → ℝ)
    (hs : ∀ x, ∑ y, mass x y = 1)
    (ht : ∀ x, target x ∈ Set.Icc (0 : ℝ) 1) :
    worstError mass target (fun _ => 1 / 2) ≤ 1 / 4 := by
  apply worstError_le
  intro x
  unfold squaredError
  rw [← Finset.sum_mul, hs, one_mul]
  have h := mul_nonneg (ht x).1 (sub_nonneg.mpr (ht x).2)
  nlinarith

end FiniteExperiment
end Paper.ScalarRisk
