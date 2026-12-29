import BlockStep
import OrthoCols
open scoped Matrix.Norms.Frobenius
open Metric
open Unitary
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

lemma contract_upper (X W : Mat) (hw : matContraction W) :
    2*(Wᵀ*X).trace ≤ (Fintype.card I : ℝ) + fsq X - orthDistSq X := by
  obtain ⟨O,hO,e⟩ := orthogonal_dominates X W hw
  have m : O ∈ (unitary Mat : Set Mat) := by
    change O ∈ unitaryGroup I ℝ
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,hO]
  have h : infDist X (unitary Mat : Set Mat) ≤ dist X O := infDist_le_dist_of_mem m
  rw [dist_eq_norm] at h
  have a : orthDistSq X ≤ fsq (X-O) := by
    rw [fsq_norm]
    exact pow_le_pow_left₀ infDist_nonneg h 2
  have t : (Xᵀ*O).trace = (Oᵀ*X).trace := by
    rw [← trace_transpose,transpose_mul,transpose_transpose]
  simp only [fsq,transpose_sub,sub_mul,mul_sub,trace_sub,hO,t,trace_one] at a ⊢
  linarith

theorem scalar_capture {F : E →ₗ[ℝ] Mat} {p z : ℝ} (hp : 0 < p)
    (dim : (Fintype.card I : ℝ)=p) (hz : 0 < z)
    (scale : ∀ x, fsq (F x) = z*‖x‖^2) (q : Policy E) (b : ℕ → ℕ) (B : ℕ)
    (init : b 0 = 0) (ordered : Monotone b)
    (blocks : ∀ j < B, blockFixed q (b j) (b (j+1)))
    (budget : ∀ x, z*spent q (b B) x ≤ p)
    {f : E → ℝ} (hi : Integrable f γ)
    (pay : ∀ x, ∃ W : Mat, matContraction W ∧ f x = (Wᵀ*centerAt F q (b B) x).trace) :
    (∫ x, f x ∂γ) ≤ p * (1 - (barrier B (quarter z))^2/2) := by
  have h := batch_distance hp dim hz.le scale q b B init ordered blocks budget
  have m : 0 ≤ barrier B (quarter z) := by cases B <;> rw [barrier] <;> positivity
  let X := centerAt F q (b B)
  have a := center_int scale q (b B)
  have g := center_gap_int scale q (b B)
  have upper : (∫ x, fsq (X x) ∂γ) ≤ p := by
    have c := paid_bound (q:=q) (t:=b B) (k:=p/z)
      (fun x => (le_div_iff₀ hz).mpr (by rw [mul_comm];exact budget x))
    simp only [X,centerAt,scale,integral_const_mul]
    rw [mul_comm]
    exact (le_div_iff₀ hz).mp c
  have lower : (barrier B (quarter z))^2 * p ≤ ∫ x, orthDistSq (X x) ∂γ := by
    apply (le_div_iff₀ hp).mp
    have hg : 0 ≤ ∫ x, orthDistSq (X x) ∂γ := integral_nonneg (fun x => sq_nonneg _)
    exact (pow_le_pow_left₀ m h 2).trans_eq (sq_sqrt (div_nonneg hg hp.le))
  have tt (x : E) : 2*f x ≤ p + fsq (X x) - orthDistSq (X x) := by
    obtain ⟨W,c,e⟩ := pay x
    rw [e,← dim]
    exact contract_upper _ W c
  have k := integral_mono (hi.const_mul 2) (((integrable_const p).add a).sub g) tt
  erw [integral_const_mul,integral_sub ((integrable_const p).add a) g,
    integral_add (integrable_const p) a,integral_const,probReal_univ,one_smul] at k
  unfold X at upper lower
  linarith only [upper,lower,k]

end
end Polar

#print axioms Polar.contract_upper
#print axioms Polar.scalar_capture
