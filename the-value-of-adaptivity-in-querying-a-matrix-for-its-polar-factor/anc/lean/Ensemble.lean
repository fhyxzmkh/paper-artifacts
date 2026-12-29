import ProductHeat
import RowVariance
import TraceVariance
open MeasureTheory Real ProbabilityTheory
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Vec" => (J → ℝ)
local notation "Sq" => (J → J → ℝ)

def dim (n : ℕ) : ℝ := (n:ℝ)+1
lemma dim_pos (n : ℕ) : 0 < dim n := by unfold dim; positivity

def scaled (z : Vec) : Vec := fun i => z i / √(dim n)
lemma c_scaled (n : ℕ) : Continuous (scaled (n:=n)) := by unfold scaled; fun_prop

def rowLaw (n : ℕ) := (normals (n+1)).map scaled
instance row_prob (n : ℕ) : IsProbabilityMeasure (rowLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (c_scaled n).measurable.aemeasurable).mpr inferInstance
abbrev ensemble (n : ℕ) := iid (rowLaw n) (n+1)

abbrev plug (i : J) (y : Fin n → Vec) (v : Vec) : Sq := i.insertNth (α:=fun _ => Vec) v y

lemma c_plug (i : J) (y : Fin n → Vec) : Continuous (plug i y) :=
  Continuous.finInsertNth (A:=fun _ => Vec) (g:=fun _ : Vec => y) i continuous_id continuous_const

lemma split_row (i : J) {f : Sq → ℝ} (hf : Integrable f (ensemble n)) :
    (∫ z, f z ∂ensemble n) = ∫ y, ∫ x, f (plug i y x) ∂rowLaw n ∂iid (rowLaw n) n := by
  have mp := (measurePreserving_piFinSuccAbove (α:=fun _ => Vec) (fun _ => rowLaw n) i).symm
  rw [← mp.integral_comp' f]
  exact integral_prod_symm _ (mp.integrable_comp_of_integrable hf)

lemma entry_law (i j : J) :
    MeasurePreserving (fun x : Sq => x i j) (ensemble n)
      (γ.map (fun x => x/√(dim n))) := by
  have h := measurePreserving_eval (α:=fun _ => ℝ) (fun _ : J => γ) j
  have g := measurePreserving_eval (α:=fun _ => Vec) (fun _ : J => rowLaw n) i
  have a : MeasurePreserving (fun z : Vec => z j) (rowLaw n) (γ.map (fun x => x/√(dim n))) := by
    refine ⟨by fun_prop,?_⟩
    unfold rowLaw
    rw [Measure.map_map (by fun_prop) (c_scaled n).measurable]
    conv_rhs => rw [← h.map_eq, Measure.map_map (by fun_prop) h.measurable]
    rfl
  exact a.comp g

lemma entry_int (i j : J) : Integrable (fun x : Sq => x i j) (ensemble n) := by
  have h : Integrable (fun z : ℝ => z) γ := (memLp_id_gaussianReal 1).integrable (by norm_num)
  apply (entry_law i j).integrable_comp_of_integrable (g:=fun z : ℝ => z)
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (h.div_const _)

lemma entry_sq_int (i j : J) : Integrable (fun x : Sq => (x i j)^2) (ensemble n) := by
  have h : Integrable (fun z : ℝ => z^2) γ :=
    (memLp_id_gaussianReal 2).integrable_sq
  apply (entry_law i j).integrable_comp_of_integrable (g:=fun z : ℝ => z^2)
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def,div_pow]
  exact h.div_const _

lemma entry_second (i j : J) :
    (∫ x : Sq, (x i j)^2 ∂ensemble n) = 1 / dim n := by
  have h : (∫ x, x^2 ∂γ) = 1 := by
    have e := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop)] at e
    simpa [γ,integral_id_gaussianReal] using e
  have e := entry_law i j
  rw [← integral_map e.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z : ℝ => z^2) _ by fun_prop), e.map_eq,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [div_pow,sq_sqrt (dim_pos n).le,integral_div,h]

end
end Polar

#print axioms Polar.dim_pos
#print axioms Polar.c_scaled
#print axioms Polar.c_plug
#print axioms Polar.split_row
#print axioms Polar.entry_law
#print axioms Polar.entry_int
#print axioms Polar.entry_sq_int
#print axioms Polar.entry_second
