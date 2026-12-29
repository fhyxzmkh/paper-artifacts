import Posterior
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

def moments (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Subring (E → ℝ) where
  carrier := {f | ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p (stdGaussian E)}
  zero_mem' := fun _ _ => memLp_const 0
  one_mem' := fun _ _ => memLp_const 1
  add_mem' := fun hf hg p hp => (hf p hp).add (hg p hp)
  neg_mem' := fun hf p hp => (hf p hp).neg
  mul_mem' := by
    intro f g hf hg p hp
    have hq : 2*p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
    have ht : ENNReal.HolderTriple (2*p) (2*p) p := by
      constructor
      rw [ENNReal.mul_inv (by norm_num) (by simp),← add_mul,← two_mul,
        ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
    exact (hf _ hq).mul (hg _ hq)

lemma mom_int {f : E → ℝ} (hf : f ∈ moments E) : Integrable f γ :=
  (hf 1 (by simp)).integrable le_rfl

def expectG (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : moments E →+ ℝ where
  toFun f := ∫ x, f.val x ∂stdGaussian E
  map_zero' := by simp
  map_add' f g := integral_add (mom_int f.property) (mom_int g.property)

def gvar (L : E →L[ℝ] ℝ) : moments E :=
  ⟨L,fun p hp => IsGaussian.memLp_dual γ L p hp⟩

omit [DecidableEq I] [Fintype I] in
lemma mom_entry (H : E →ₗ[ℝ] Mat) (i j : I) :
    (fun x => H x i j) ∈ moments E := by
  let L : E →ₗ[ℝ] ℝ := {
    toFun := fun x => H x i j
    map_add' := by simp
    map_smul' := by simp }
  exact (gvar L.toContinuousLinearMap).property

lemma mom_power (H : E →ₗ[ℝ] Mat) (k : ℕ) (i j : I) :
    (fun x => (H x ^ k) i j) ∈ moments E := by
  induction k generalizing i j with
  | zero => simp only [pow_zero]; exact fun _ _ => memLp_const _
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    intro p hp
    exact memLp_finsetSum _ (fun l _ =>
      ((moments E).mul_mem (ih i l) (mom_entry H l j)) p hp)

lemma trace_int (H : E →ₗ[ℝ] Mat) (k : ℕ) :
    Integrable (fun x => (H x ^ k).trace) γ := by
  exact integrable_finsetSum _ (fun i _ => mom_int (mom_power H k i i))

lemma pair_int (H : E →ₗ[ℝ] Mat) (k l : ℕ) :
    Integrable (fun z : E × E => (H z.1 ^ k * H z.2 ^ l).trace) ((γ).prod γ) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (mom_int (mom_power H k i j)).mul_prod (mom_int (mom_power H l j i))))

end
end Polar

#print axioms Polar.mom_int
#print axioms Polar.mom_entry
#print axioms Polar.mom_power
#print axioms Polar.trace_int
#print axioms Polar.pair_int
