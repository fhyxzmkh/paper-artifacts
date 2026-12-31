import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.Ranks
noncomputable section

def normalizedMeasure {α : Type*} [MeasurableSpace α] (P : Measure α) :=
  (P univ)⁻¹ • P

theorem normalizedMeasure_prob {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] (hP : P univ ≠ 0) : IsProbabilityMeasure (normalizedMeasure P) := by
  constructor
  rw [normalizedMeasure,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hP (measure_ne_top _ _)]

theorem pi_normalizedMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsFiniteMeasure (P i)] (hP : ∀ i, P i univ ≠ 0) :
    Measure.pi P = (∏ i, P i univ) • Measure.pi (fun i => normalizedMeasure (P i)) := by
  let (i : ι) : IsProbabilityMeasure (normalizedMeasure (P i)) := normalizedMeasure_prob _ (hP i)
  apply Measure.pi_eq
  intro B _
  rw [smul_apply,smul_eq_mul,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [normalizedMeasure,smul_apply,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (hP i) (measure_ne_top _ _),one_mul]



private theorem pi_coord_integrable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] (i : ι)
    {f : α → ℝ} (mf : Measurable f) (hf : Integrable f (P i)) :
    Integrable (fun u => f (u i)) (Measure.pi P) :=
  ((measurePreserving_eval P i).integrable_comp mf.aestronglyMeasurable).mpr hf

private theorem pi_coord_integral {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] (i : ι)
    {f : α → ℝ} (mf : Measurable f) :
    (∫ u, f (u i) ∂Measure.pi P) = ∫ x, f x ∂P i := by
  have h := measurePreserving_eval P i
  have hi := integral_map (μ := Measure.pi P) h.measurable.aemeasurable mf.aestronglyMeasurable
  rw [h.map_eq] at hi
  exact hi.symm

private theorem pi_coord_product {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] {i j : ι} (hij : i ≠ j)
    {f g : α → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f (P i)) (hg : Integrable g (P j)) :
    Integrable (fun u => f (u i)*g (u j)) (Measure.pi P) ∧
      (∫ u, f (u i)*g (u j) ∂Measure.pi P) = (∫ x, f x ∂P i)*(∫ x, g x ∂P j) := by
  have h := iIndepFun_pi (μ := P) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hp : IndepFun (fun u => f (u i)) (fun u => g (u j)) (Measure.pi P) :=
    (h.indepFun hij).comp mf mg
  refine ⟨hp.integrable_mul (pi_coord_integrable P i mf hf) (pi_coord_integrable P j mg hg),?_⟩
  rw [hp.integral_fun_mul_eq_mul_integral (mf.comp (measurable_pi_apply i)).aestronglyMeasurable
    (mg.comp (measurable_pi_apply j)).aestronglyMeasurable,pi_coord_integral P i mf,pi_coord_integral P j mg]

private theorem pi_disjoint_sums_product {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] (L R : Finset ι) (hLR : Disjoint L R)
    {f g : α → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ i, Integrable f (P i)) (hg : ∀ i, Integrable g (P i)) :
    Integrable (fun u => (∑ i ∈ L, f (u i))*(∑ j ∈ R, g (u j))) (Measure.pi P) ∧
    (∫ u, (∑ i ∈ L, f (u i))*(∑ j ∈ R, g (u j)) ∂Measure.pi P) =
      (∑ i ∈ L, ∫ x, f x ∂P i)*(∑ j ∈ R, ∫ x, g x ∂P j) := by
  let H (i j : ι) (u : ι → α) := f (u i)*g (u j)
  have hi (i : ι) (hiL : i ∈ L) (j : ι) (hjR : j ∈ R) : Integrable (H i j) (Measure.pi P) ∧
      (∫ u, H i j u ∂Measure.pi P) = (∫ x, f x ∂P i)*(∫ x, g x ∂P j) :=
    pi_coord_product P (by intro h; subst j; exact Finset.disjoint_left.mp hLR hiL hjR)
      mf mg (hf i) (hg j)
  have hE (u : ι → α) : (∑ i ∈ L, f (u i))*(∑ j ∈ R, g (u j)) =
      ∑ i ∈ L, ∑ j ∈ R, H i j u := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,H]
  simp_rw [hE]
  have hRow (i : ι) (hiL : i ∈ L) := integrable_finsetSum R fun j hjR => (hi i hiL j hjR).1
  refine ⟨integrable_finsetSum L hRow,?_⟩
  rw [integral_finsetSum L hRow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hiL
  rw [integral_finsetSum R (fun j hjR => (hi i hiL j hjR).1),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hjR => (hi i hiL j hjR).2

theorem pi_disjoint_group_product {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    (L R : Finset ι) (hLR : Disjoint L R)
    (A B : ℝ) {f g : α → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ i, Integrable f (P i)) (hg : ∀ i, Integrable g (P i)) :
    (∫ u, (A+(∑ i ∈ L, f (u i)))*(B+(∑ i ∈ R, g (u i))) ∂Measure.pi P) =
      (A+(∑ i ∈ L, ∫ x, f x ∂P i))*(B+(∑ i ∈ R, ∫ x, g x ∂P i)) := by
  let X (u : ι → α) := ∑ i ∈ L, f (u i)
  let Y (u : ι → α) := ∑ i ∈ R, g (u i)
  have hX : Integrable X (Measure.pi P) :=
    integrable_finsetSum L (fun i _ => pi_coord_integrable P i mf (hf i))
  have hY : Integrable Y (Measure.pi P) :=
    integrable_finsetSum R (fun i _ => pi_coord_integrable P i mg (hg i))
  have hS := pi_disjoint_sums_product P L R hLR mf mg hf hg
  have hX₁ : (∫ u, X u ∂Measure.pi P) = ∑ i ∈ L, ∫ x, f x ∂P i := by
    unfold X
    rw [integral_finsetSum L (fun i _ => pi_coord_integrable P i mf (hf i))]
    exact Finset.sum_congr rfl fun i _ => pi_coord_integral P i mf
  have hY₁ : (∫ u, Y u ∂Measure.pi P) = ∑ i ∈ R, ∫ x, g x ∂P i := by
    unfold Y
    rw [integral_finsetSum R (fun i _ => pi_coord_integrable P i mg (hg i))]
    exact Finset.sum_congr rfl fun i _ => pi_coord_integral P i mg
  let c : (ι → α) → ℝ := fun _ => A*B
  let l (u : ι → α) := A*Y u
  let r (u : ι → α) := B*X u
  let s (u : ι → α) := X u*Y u
  have hc : Integrable c (Measure.pi P) := integrable_const _
  have hl : Integrable l (Measure.pi P) := hY.const_mul _
  have hr : Integrable r (Measure.pi P) := hX.const_mul _
  have hs : Integrable s (Measure.pi P) := hS.1
  have h₁ := integral_add ((hc.add hl).add hr) hs
  have h₂ := integral_add (hc.add hl) hr
  have h₃ := integral_add hc hl
  simp only [Pi.add_apply] at h₁ h₂ h₃
  have he (u : ι → α) : (A+X u)*(B+Y u) = c u+l u+r u+s u := by unfold c l r s; ring
  change (∫ u, (A+X u)*(B+Y u) ∂Measure.pi P) = _
  simp_rw [he]
  rw [h₁,h₂,h₃]
  have hsI : (∫ u, X u*Y u ∂Measure.pi P) =
      (∑ i ∈ L, ∫ x, f x ∂P i)*(∑ j ∈ R, ∫ x, g x ∂P j) := hS.2
  unfold c l r s
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hsI,hX₁,hY₁]
  ring

end
end V8.RealModel.Ranks
