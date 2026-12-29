import Ensemble
import Resolvent
import TraceLimit
open scoped Matrix.Norms.Operator
open Matrix MeasureTheory Real Finset
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Vec" => (J → ℝ)
local notation "Sq" => (J → J → ℝ)
local notation "Mat" => Matrix J J ℝ

def axR (t : ℝ) (j : J) (x : Sq) := t * res t (Matrix.of x) j j
def axL (t : ℝ) (i : J) (x : Sq) := t * res t (Matrix.of x)ᵀ i i
def fj (t : ℝ) (i j : J) (x : Sq) := flux t (Matrix.of x) i j

variable {t : ℝ}

lemma mat_cont (n : ℕ) : Continuous (fun x : (Fin (n+1) → Fin (n+1) → ℝ) => Matrix.of x) :=
  continuous_matrixOf.mpr continuous_id

lemma cr (ht : 0 < t) (j : J) : Continuous (axR t j) :=
  continuous_const.mul (((diff_res ht).continuous.comp (mat_cont n)).matrix_elem j j)

lemma cl (ht : 0 < t) (i : J) : Continuous (axL t i) :=
  continuous_const.mul (((diff_res ht).continuous.comp (mat_cont n).matrix_transpose).matrix_elem i i)

lemma cfj (ht : 0 < t) (i j : J) : Continuous (fj t i j) :=
  ((diff_flux ht).continuous.comp (mat_cont n)).matrix_elem i j

lemma scaled_bound (ht : 0 < t) (X : Mat) (j : J) :
    ‖t * res t X j j‖ ≤ t*(1/t^2) := by
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (diag_res ht X j).1)]
  exact mul_le_mul_of_nonneg_left (diag_res ht X j).2 ht.le

lemma int_pair (ht : 0 < t) (i j : J) :
    Integrable (fun x => axL t i x * axR t j x) (ensemble n) := by
  apply bounded_int _ ((cl ht i).mul (cr ht j)).measurable (M:=(t*(1/t^2))*(t*(1/t^2)))
  intro x
  change ‖axL t i x * axR t j x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (scaled_bound ht _ _) (scaled_bound ht _ _) (norm_nonneg _) (by positivity)

lemma int_sqF (ht : 0 < t) (i j : J) :
    Integrable (fun x => (fj t i j x)^2) (ensemble n) :=
  bounded_sq _ (cfj ht i j).measurable (fun x => flux_bound ht (Matrix.of x) i j)

lemma int_gf (ht : 0 < t) (i j : J) :
    Integrable (fun x : Sq => x i j * fj t i j x) (ensemble n) := by
  apply ((entry_int i j).norm.mul_const (√(1/(4*t^2)))).mono'
    (show Continuous (fun x : Sq => x i j * fj t i j x) by have c := cfj ht i j; fun_prop).aestronglyMeasurable
  filter_upwards with x
  change ‖x i j * fj t i j x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (flux_bound ht _ _ _) (norm_nonneg _)

lemma slot_line (i j : J) (y : Fin n → Vec) (w : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun z => Matrix.of (plug i y (scaled (slot j w z))))
      (single i j (1/√(dim n))) s := by
  let X := fun z => Matrix.of (plug i y (scaled (slot j w z)))
  let A : Mat := single i j (1/√(dim n))
  have he : X = fun z => X 0 + z • A := by
    ext z k l
    induction k using i.succAboveCases
    · induction l using j.succAboveCases
      · simp [X,plug,scaled,slot,A,div_eq_mul_inv]
      · rename_i l
        simp [X,plug,scaled,slot,A,Ne.symm (Fin.succAbove_ne j l)]
    · rename_i k
      simp [X,plug,A,Ne.symm (Fin.succAbove_ne i k)]
  change HasDerivAt X A s
  rw [he]
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const A).const_add (X 0)

theorem matrix_parts (ht : 0 < t) (i j : J) :
    dim n * (∫ x : Sq, x i j * fj t i j x ∂ensemble n) =
      (∫ x, axL t i x * axR t j x ∂ensemble n) -
      (∫ x, (fj t i j x)^2 ∂ensemble n) := by
  have hsub : Integrable (fun x => axL t i x * axR t j x - (fj t i j x)^2) (ensemble n) :=
    (int_pair ht i j).sub (int_sqF ht i j)
  rw [← integral_sub (int_pair ht i j) (int_sqF ht i j),
    split_row i hsub,split_row i (int_gf ht i j),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let P := fun z => plug i y (scaled z)
  have cp : Continuous P := (c_plug i y).comp (c_scaled n)
  have b1 (z) : ‖axL t i (P z)‖ ≤ t*(1/t^2) := scaled_bound ht _ _
  have b2 (z) : ‖axR t j (P z)‖ ≤ t*(1/t^2) := scaled_bound ht _ _
  have bf (z) : ‖fj t i j (P z)‖ ≤ √(1/(4*t^2)) := flux_bound ht _ _ _
  have c1 := (cl ht i).comp cp
  have c2 := (cr ht j).comp cp
  have cf := (cfj ht i j).comp cp
  have h := entry_parts j (dim_pos n) cf c1 c2 bf b1 b2 (by
    intro w x
    have hd := flux_partial ht (slot_line i j y w x)
    simp only [Function.comp_apply,fj,axL,axR,P]
    simpa only [one_mul,div_eq_mul_inv, mul_comm (√(dim n))⁻¹] using hd)
  have hp : Integrable (fun z => axL t i (P z) * axR t j (P z)) (normals (n+1)) := by
    apply bounded_int _ (c1.mul c2).measurable (M:=(t*(1/t^2))*(t*(1/t^2)))
    intro z
    change ‖axL t i (P z) * axR t j (P z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (b1 z) (b2 z) (norm_nonneg _) (by positivity)
  have hf : Integrable (fun z => (fj t i j (P z))^2) (normals (n+1)) := bounded_sq (normals (n+1)) cf.measurable bf
  unfold rowLaw
  have cp' := c_plug i y
  have hc1 := cl ht i
  have hc2 := cr ht j
  have hc3 := cfj ht i j
  rw [integral_map (c_scaled n).measurable.aemeasurable
      (show Continuous (fun z => plug i y z i j * fj t i j (plug i y z)) by fun_prop).aestronglyMeasurable,
    integral_map (c_scaled n).measurable.aemeasurable
      (show Continuous (fun z => axL t i (plug i y z)*axR t j (plug i y z) -
        fj t i j (plug i y z)^2) by fun_prop).aestronglyMeasurable]
  change dim n * (∫ z, (P z i j)*fj t i j (P z) ∂normals (n+1)) =
    ∫ z, axL t i (P z)*axR t j (P z)-(fj t i j (P z))^2 ∂normals (n+1)
  rw [integral_sub hp hf]
  simp_rw [show ∀ z, P z i j = z j / √(dim n) from fun z => by simp [P,plug,scaled]]
  exact h

end
end Polar

#print axioms Polar.mat_cont
#print axioms Polar.cr
#print axioms Polar.cl
#print axioms Polar.cfj
#print axioms Polar.scaled_bound
#print axioms Polar.int_pair
#print axioms Polar.int_sqF
#print axioms Polar.int_gf
#print axioms Polar.slot_line
#print axioms Polar.matrix_parts
