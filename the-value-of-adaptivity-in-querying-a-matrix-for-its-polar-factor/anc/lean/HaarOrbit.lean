import GaussianRotation
import Mathlib.Analysis.Matrix.MeasurableSpace
open Matrix MeasureTheory
open scoped ENNReal
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Sq" => (J → J → ℝ)
local notation "Mat" => Matrix J J ℝ
local notation "Grp" => (unitaryGroup J ℝ × unitaryGroup J ℝ)

def act (g : Grp) (x : Sq) : Sq := spin g.1 g.2 x

lemma act_comp (g h : Grp) (x : Sq) :
    act g (act h x) = act (g*h) x := by
  change spin g.1 g.2 (spin h.1 h.2 x) =
    spin ((g.1:Mat)*(h.1:Mat)) ((g.2:Mat)*(h.2:Mat)) x
  ext i j
  unfold spin
  simp only [show ∀ Y : Mat, Matrix.of (fun i j => Y i j) = Y by intro Y; rfl,
    transpose_mul,Matrix.mul_assoc]

lemma act_inv (g : Grp) : MeasurePreserving (act g) (ensemble n) (ensemble n) := by
  apply spin_preserves
  · simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self g.1
  · simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self g.2

lemma act_cont (n : ℕ) :
    Continuous (Function.uncurry (act (n:=n))) := by
  have cu : Continuous (fun z : (unitaryGroup (Fin (n+1)) ℝ × unitaryGroup (Fin (n+1)) ℝ) × (Fin (n+1) → Fin (n+1) → ℝ) => (z.1.1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have cv : Continuous (fun z : (unitaryGroup (Fin (n+1)) ℝ × unitaryGroup (Fin (n+1)) ℝ) × (Fin (n+1) → Fin (n+1) → ℝ) => (z.1.2 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have cx : Continuous (fun z : (unitaryGroup (Fin (n+1)) ℝ × unitaryGroup (Fin (n+1)) ℝ) × (Fin (n+1) → Fin (n+1) → ℝ) => Matrix.of z.2) :=
    continuous_matrixOf.mpr continuous_snd
  exact continuous_pi fun i => continuous_pi fun j =>
    ((cu.mul cx).mul cv.matrix_transpose).matrix_elem i j

set_option maxHeartbeats 750000 in
/-- Randomizing an orbit representative recovers the iid law. The change of
basis need only exist pointwise. No measurable choice of singular vectors is used. -/
theorem haar_transfer [MeasurableSpace Grp] [BorelSpace Grp] [MeasurableMul Grp]
    (ρ : Measure Grp) [IsProbabilityMeasure ρ] [ρ.IsMulRightInvariant]
    (D : Sq → Sq) (repr : ∀ x, ∃ h : Grp, x = act h (D x))
    (f : Sq → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ g, f (act g (D x)) ∂ρ ∂ensemble n) =
      ∫⁻ x, f x ∂ensemble n := by
  have h (x : Sq) : (∫⁻ g, f (act g (D x)) ∂ρ) = ∫⁻ g, f (act g x) ∂ρ := by
    obtain ⟨k,hk⟩ := repr x
    conv_rhs => rw [hk]
    simp_rw [act_comp]
    exact (lintegral_mul_right_eq_self (μ:=ρ) (fun g => f (act g (D x))) k).symm
  simp_rw [h]
  have cm : Continuous (fun z : Sq × Grp => act z.2 z.1) := (act_cont n).comp continuous_swap
  have hm : Measurable (fun z : Sq × Grp => f (act z.2 z.1)) :=
    hf.comp cm.measurable
  rw [lintegral_lintegral_swap (f:=fun x g => f (act g x)) hm.aemeasurable]
  simp_rw [show ∀ g, (∫⁻ x, f (act g x) ∂ensemble n) = ∫⁻ x, f x ∂ensemble n from
    fun g => (act_inv g).lintegral_comp hf]
  simp

end
end Polar

#print axioms Polar.act_comp
#print axioms Polar.act_inv
#print axioms Polar.act_cont
#print axioms Polar.haar_transfer
