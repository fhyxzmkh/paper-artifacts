import CutGeometry
import BatchSpend
import RawDecision
open MeasureTheory ProbabilityTheory Matrix Real Finset InnerProductSpace Filter Topology
namespace Polar
noncomputable section
variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
local notation "V" => Ambient n
local notation "μG" => stdGaussian (Ambient n)

def unvec (x : V) : Mat := Matrix.of (fun i j => x (i,j))
def scaledFrame (n : ℕ) (u : ℝ) : Ambient n →ₗ[ℝ] Matrix (Fin (n+1)) (Fin (n+1)) ℝ where
  toFun x := (√(dim n)*√u)⁻¹ • unvec x
  map_add' := by intros;ext; simp [unvec,mul_add]
  map_smul' := by intros;ext; simp [unvec,mul_left_comm]

lemma frame_scale (u : ℝ) (hu : 0 < u) (x : V) :
    fsq (scaledFrame n u x) = (dim n*u)⁻¹ * ‖x‖^2 := by
  rw [fsq_sum,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [scaledFrame,unvec,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,
    of_apply,smul_eq_mul,mul_pow,inv_pow,sq_sqrt hu.le,sq_sqrt (dim_pos n).le,Finset.mul_sum]

lemma frame_pair (u : ℝ) (w x : V) :
    ((unvec w)ᵀ*scaledFrame n u x).trace = (√(dim n)*√u)⁻¹ * ⟪w,x⟫_ℝ := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,scaledFrame,unvec,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,of_apply,smul_eq_mul,Pi.star_apply,
    star_trivial,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (√(dim n)*√u)⁻¹]

def batched (q : Policy V) (k B : ℕ) (u : ℝ) :=
  ∃ b : ℕ → ℕ, b 0 = 0 ∧ Monotone b ∧ b B = k ∧
    (∀ j < B, blockFixed q (b j) (b (j+1))) ∧
    ∀ x, spent q k x ≤ u*(dim n)^2

lemma corrected_history (q : Policy V) (x : V) (i : ℕ) :
    (play (correctScale q) i).hist x = (play q i).hist ((√(dim n))⁻¹ • x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [play_answer,play_answer,ih]
    simp only [correctScale,real_inner_smul_left,real_inner_smul_right]
    rfl

lemma corrected_probe (q : Policy V) (x : V) (i : ℕ) :
    probeAt (correctScale q) i x =
      (√(dim n))⁻¹ • probeAt q i ((√(dim n))⁻¹ • x) := by
  unfold probeAt
  rw [corrected_history];rfl

lemma corrected_batched {q : Policy V} {B : ℕ} {u : ℝ} (h : batched q k B u) :
    batched (correctScale q) k B u := by
  obtain ⟨b,a,c,d,e,f⟩ := h
  refine ⟨b,a,c,d,?_,?_⟩
  · intro j hj x y hy i hi
    rw [corrected_history,corrected_history] at hy
    rw [corrected_probe,corrected_probe,e j hj _ _ hy i hi]
  intro x
  apply le_trans _ (f ((√(dim n))⁻¹ • x))
  apply sum_le_sum
  intro j _
  have hp := (sqrt_pos.mpr (dim_pos n)).ne'
  by_cases he : probeAt q j ((√(dim n))⁻¹ • x) = 0 <;> simp [charge,corrected_probe,hp,he]

end
end Polar

#print axioms Polar.frame_scale
#print axioms Polar.frame_pair
#print axioms Polar.corrected_history
#print axioms Polar.corrected_probe
#print axioms Polar.corrected_batched
