import BatchMean
open Real MeasureTheory Filter Topology InnerProductSpace
namespace Polar
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Y and the reference set K are in Frobenius units divided by sqrt(p).
Conditional second moments are represented by nonnegative functions g,m.
Only their total expectations and the conditional one-batch bound enter. -/
theorem process_witness (K : Set E) (Y O : ℕ → Ω → E) (B : ℕ) (z : ℝ)
    (init : ∀ w, Y 0 w = 0)
    (unit : ∀ y ∈ K, ‖y‖ = 1)
    (feas : ∀ j w, O j w ∈ K)
    (nearest : ∀ j w, ∀ y ∈ K, ‖Y j w-O j w‖ ≤ ‖Y j w-y‖)
    (my : ∀ j, MemLp (Y j) 2 μ)
    (mo : ∀ j, MemLp (O j) 2 μ)
    (budget : (∫ w, ‖Y B w‖^2 ∂μ) ≤ 1)
    (g m : ℕ → Ω → ℝ)
    (ig : ∀ j < B, Integrable (g j) μ)
    (im : ∀ j < B, Integrable (m j) μ)
    (pos : ∀ j < B, ∀ w, 0 ≤ g j w)
    (eg : ∀ j < B, (∫ w, g j w ∂μ) = ∫ w, ‖Y (j+1) w - O (j+1) w‖^2 ∂μ)
    (em : ∀ j < B, (∫ w, m j w ∂μ) = ∫ w, ‖Y j w - Y (j+1) w‖^2 ∂μ)
    (cond : ∀ j < B, ∀ᵐ w ∂μ, m j w ≤ (25/4)*quarter (√(g j w))+√z) :
    Nonempty (Witness B z (∫ w, ⟪Y B w,O B w⟫_ℝ ∂μ)) := by
  let r := fun j w => ‖Y j w-O j w‖
  let d := fun j => √(∫ w, (r j w)^2 ∂μ)
  let h := fun j w => ‖Y j w-Y (j+1) w‖
  let v := fun j => ∫ w, (h j w)^2 ∂μ
  have un (j w) := unit _ (feas j w)
  have ir (j) : Integrable (fun w => (r j w)^2) μ :=
    (memLp_two_iff_integrable_sq_norm ((my j).sub (mo j)).aestronglyMeasurable).mp
      ((my j).sub (mo j))
  refine ⟨⟨d,v,∫ w, ‖Y B w‖^2 ∂μ,?_,fun _ => sqrt_nonneg _,?_,?_,budget,?_⟩⟩
  · simp [d,r,init,un]
  · intro j hj
    have hh := condition_step (ig j hj) (pos j hj) (im j hj) (cond j hj)
    rw [eg j hj,em j hj] at hh
    exact hh
  · intro j _
    have ih := (my j).sub (my (j+1))
    exact rms_triangle (f:=r j) (g:=r (j+1)) (h:=h j)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      ((my _).sub (mo _)).aestronglyMeasurable.norm ih.aestronglyMeasurable.norm
      (ir (j+1)) ((memLp_two_iff_integrable_sq_norm ih.aestronglyMeasurable).mp ih)
      (fun w => (nearest j w _ (feas (j+1) w)).trans (by
        unfold r h
        rw [add_comm (‖Y (j+1) w-O (j+1) w‖)]
        have hw := norm_add_le (Y j w-Y (j+1) w) (Y (j+1) w-O (j+1) w)
        rwa [sub_add_sub_cancel] at hw))
  · have iy : Integrable (fun w => ‖Y B w‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (my B).aestronglyMeasurable).mp (my B)
    have eq (w) : ⟪Y B w,O B w⟫_ℝ = (1 + ‖Y B w‖^2 - r B w ^ 2)/2 := by
      unfold r
      rw [norm_sub_sq_real,un]
      ring
    have hi : Integrable (fun w => 1 + ‖Y B w‖^2) μ := (integrable_const _).add iy
    simp_rw [eq]
    unfold d
    rw [integral_div,integral_sub hi (ir B),integral_add (integrable_const _) iy,
      sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp only [integral_const,probReal_univ,one_smul]
    ring

end
end Polar

#print axioms Polar.process_witness
