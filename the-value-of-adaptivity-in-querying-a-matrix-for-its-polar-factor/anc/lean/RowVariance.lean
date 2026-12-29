import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real MeasureTheory
namespace Polar
noncomputable section

variable {R : Type*} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]

lemma bounded_int {f : R → ℝ} {M : ℝ} (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ M) :
    Integrable f μ :=
  (integrable_const M).mono' mf.aestronglyMeasurable (ae_of_all _ bf)

lemma bounded_sq {f : R → ℝ} {M : ℝ} (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun x => f x^2) μ := by
  apply bounded_int μ (M:=M^2) (by fun_prop)
  intro x
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bf _) 2

lemma mean_gap {f g : R → ℝ} {K : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (diff : ∀ x, ‖f x-g x‖ ≤ K) :
    ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ K := by
  rw [← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun x => f x - g x) (ae_of_all _ diff)

lemma one_variance {f : R → ℝ} {M K : ℝ} (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ M)
    (diff : ∀ x y, ‖f x-f y‖ ≤ K) :
    (∫ x, f x^2 ∂μ) ≤ K^2 + (∫ x, f x ∂μ)^2 := by
  let m := ∫ x, f x ∂μ
  have hi := bounded_int μ mf bf
  have h (x) : f x^2 ≤ K^2-m^2+2*m*f x := by
    have hx : ‖f x-m‖ ≤ K := by
      simpa [m] using mean_gap μ (integrable_const (f x)) hi (diff x)
    have hy := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [Real.norm_eq_abs,sq_abs] at hy
    linarith
  have hh := integral_mono (bounded_sq μ mf bf)
    ((integrable_const (K^2-m^2)).add (hi.const_mul (2*m))) h
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  unfold m at hh
  linarith

abbrev iid (n : ℕ) := Measure.pi (fun _ : Fin n => μ)
abbrev joinRow {n : ℕ} (x : R) (y : Fin n → R) : Fin (n+1) → R :=
  (0 : Fin (n+1)).insertNth (α:=fun _ => R) x y

lemma row_split {n : ℕ} {f : (Fin (n+1) → R) → ℝ} (hf : Integrable f (iid μ (n+1))) :
    (∫ z, f z ∂iid μ (n+1)) = ∫ y, ∫ x, f (joinRow x y) ∂μ ∂iid μ n := by
  have mp := (measurePreserving_piFinSuccAbove (α:=fun _ => R) (fun _ => μ) (0:Fin (n+1))).symm
  rw [← mp.integral_comp' f]
  exact integral_prod_symm _ (mp.integrable_comp_of_integrable hf)

lemma meas_join (n : ℕ) : Measurable (fun z : R × (Fin n → R) => joinRow z.1 z.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => R) (0:Fin (n+1))).symm.measurable

theorem row_variance {n : ℕ} {M K : ℝ} {f : (Fin n → R) → ℝ}
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ M)
    (diff : ∀ i : Fin n, ∀ x y, (∀ j, j ≠ i → x j = y j) → ‖f x - f y‖ ≤ K) :
    (∫ x, f x^2 ∂iid μ n) ≤ n*K^2 + (∫ x, f x ∂iid μ n)^2 := by
  induction n with
  | zero =>
    let z : Fin 0 → R := Fin.elim0
    have e : f = fun _ => f z := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [e]
    simp
  | succ n ih =>
    let F := fun y x => f (joinRow (n:=n) x y)
    let g := fun y => ∫ x, F y x ∂μ
    have mF (y) : Measurable (F y) :=
      (mf.comp (meas_join n)).comp (measurable_id.prodMk measurable_const)
    have bF (y x) : ‖F y x‖ ≤ M := bf _
    have mg : Measurable g := ((mf.comp (meas_join n)).stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
    have bg (y) : ‖g y‖ ≤ M := by
      simpa [g] using norm_integral_le_of_norm_le_const
        (μ:=μ) (f:=F y) (ae_of_all _ (bF y))
    have dg (i : Fin n) (y z : Fin n → R) (e : ∀ j, j ≠ i → y j = z j) :
        ‖g y-g z‖ ≤ K := by
      apply mean_gap μ (bounded_int μ (mF y) (bF y)) (bounded_int μ (mF z) (bF z))
      intro x
      apply diff ((0:Fin (n+1)).succAbove i)
      intro j
      induction j using (0:Fin (n+1)).succAboveCases
      · simp [joinRow]
      · rename_i k
        intro hk
        simp only [joinRow,Fin.insertNth_apply_succAbove]
        exact e k (fun h => hk (congrArg _ h))
    have hstep (y) : (∫ x, F y x^2 ∂μ) ≤ K^2 + g y^2 := by
      apply one_variance μ (mF y) (bF y)
      intro x z
      apply diff 0
      intro j
      induction j using (0:Fin (n+1)).succAboveCases <;> simp [joinRow]
    have ip := bounded_sq (iid μ (n+1)) mf bf
    have mp := (measurePreserving_piFinSuccAbove (α:=fun _ => R)
      (fun _ => μ) (0:Fin (n+1))).symm
    have il : Integrable (fun y => ∫ x, F y x^2 ∂μ) (iid μ n) :=
      (mp.integrable_comp_of_integrable ip).integral_prod_right
    have ig := bounded_sq (iid μ n) mg bg
    have hh := integral_mono il ((integrable_const (K^2)).add ig) hstep
    simp only [Pi.add_apply] at hh
    rw [integral_add (integrable_const _) ig] at hh
    simp only [integral_const,probReal_univ,one_smul] at hh
    rw [row_split μ ip,row_split μ (bounded_int _ mf bf),Nat.cast_succ]
    change (∫ y, ∫ x, F y x ^ 2 ∂μ ∂iid μ n) ≤ _ + (∫ y, g y ∂iid μ n)^2
    linarith only [hh,ih mg bg dg]

end
end Polar

#print axioms Polar.bounded_int
#print axioms Polar.bounded_sq
#print axioms Polar.mean_gap
#print axioms Polar.one_variance
#print axioms Polar.row_split
#print axioms Polar.meas_join
#print axioms Polar.row_variance
