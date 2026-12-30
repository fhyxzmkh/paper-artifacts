import Transfer
import FaceSmooth
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper Sprint
namespace Comparison

variable {T n : ℕ}
structure LinearRow (T : ℕ) where
  base : MaskLaw T
  v : Row T → ℝ
  center : ∑ y, base.weight y * v y = 0
  small : ∀ y, |v y| ≤ 1/2

namespace LinearRow
variable (g : LinearRow T)
def z (y : Row T) := g.base.weight y * g.v y
def moment (k : ℕ) := ∑ y, g.base.weight y * |g.v y|^k
def energy := g.moment 2 + 2 * g.moment 3

lemma moment_nonneg (k : ℕ) : 0 ≤ g.moment k :=
  Finset.sum_nonneg fun y _ => mul_nonneg (g.base.nonneg y) (by positivity)

lemma third : (g.moment 3)^2 ≤ g.moment 2 * g.moment 4 := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s:=Finset.univ) (f:=fun y => g.base.weight y * |g.v y|^2)
    (g:=fun y => g.base.weight y * |g.v y|^4) (r:=fun y => g.base.weight y * |g.v y|^3)
    (fun y _ => mul_nonneg (g.base.nonneg y) (by positivity))
    (fun y _ => mul_nonneg (g.base.nonneg y) (by positivity))
    (fun _ _ => le_of_eq (by ring))

lemma point {θ : ℝ} (ht : θ ∈ Set.Icc (-1:ℝ) 1) (y : Row T) :
    g.base.weight y / 2 ≤ law g.base.weight g.z θ y := by
  have e := abs_le.mp ((abs_mul θ (g.v y)).le.trans
    (mul_le_mul (abs_le.mpr ht) (g.small y) (abs_nonneg _) zero_le_one))
  unfold law z
  nlinarith only [mul_le_mul_of_nonneg_left e.1 (g.base.nonneg y)]

def tilt (θ : ℝ) (ht : θ ∈ Set.Icc (-1:ℝ) 1) : MaskLaw T where
  weight := law g.base.weight g.z θ
  nonneg := fun y => (div_nonneg (g.base.nonneg y) (by norm_num)).trans (g.point ht y)
  mass := by
    simp only [law,z,Finset.sum_add_distrib,← Finset.mul_sum,g.base.mass,g.center,mul_zero,add_zero]

lemma info_point {θ : ℝ} (ht : θ ∈ Set.Icc (-1:ℝ) 1) (y : Row T) :
    g.z y ^ 2 ≤ law g.base.weight g.z θ y *
      (g.base.weight y * (|g.v y|^2 + 2*|g.v y|^3)) := by
  let u := |g.v y|
  have he : -u ≤ θ * g.v y := (abs_le.mp ((abs_mul θ _).le.trans
    ((mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg _)).trans_eq (one_mul _)))).1
  have hn : 0 ≤ u := abs_nonneg _
  have hu : u ≤ 1/2 := g.small y
  have a : u^2 ≤ (1+θ*g.v y)*(u^2+2*u^3) := by
    nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ u^2+2*u^3),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ u^3)]
  have f := mul_le_mul_of_nonneg_left a (sq_nonneg (g.base.weight y))
  rw [z,mul_pow,← sq_abs (g.v y)]
  exact f.trans_eq (by unfold law z u;ring)

theorem envelope {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) (h : g.energy ≤ m^2) :
    Envelope g.base.weight g.z m where
  pos := hm
  small := hu
  mass := g.base.mass
  center := g.center
  nonneg θ ht := (g.tilt θ ht).nonneg
  info θ ht := by
    refine ⟨fun y => g.base.weight y * (|g.v y|^2 + 2*|g.v y|^3),
      fun y => mul_nonneg (g.base.nonneg y) (by positivity),g.info_point ht,?_⟩
    refine le_trans (le_of_eq ?_) h
    simp only [energy,moment,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

end LinearRow

variable {t : Fin T} {θ : ℝ}
def Input.output (a : Input t θ) (Q : Channel T) : MaskLaw T where
  weight := a.out Q
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (a.nn x) (Q.nonneg _ _)
  mass := by unfold Input.out;rw [Finset.sum_comm];simp only [← Finset.mul_sum,Q.mass,mul_one,a.mass]

lemma Input.lower (a : Input t θ) (Q : Channel T) {ε : ℝ} (h : PureLDP Q ε) (y : Row T) :
    (Real.exp ε)⁻¹ * uniformAverage Q y ≤ (a.output Q).weight y := by
  have l (x : Row T) : (Real.exp ε)⁻¹ * uniformAverage Q y ≤ Q.weight x y := by
    rw [inv_mul_le_iff₀ (Real.exp_pos _), uniformAverage,div_le_iff₀ (cardPos T)]
    exact (Finset.sum_le_sum (s:=Finset.univ) fun w _ => h w x y).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm])
  exact le_trans (le_of_eq (by rw [← Finset.sum_mul,a.mass,one_mul]))
    (Finset.sum_le_sum (s:=Finset.univ) fun x _ => mul_le_mul_of_nonneg_left (l x) (a.nn x))

#print axioms LinearRow.envelope
#print axioms Input.lower
end Comparison
