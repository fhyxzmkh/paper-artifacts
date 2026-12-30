import LinearRow
import PriorRepair
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open Paper Sprint
namespace Comparison
variable {T n : ℕ} {r ε γ : ℝ} {t : Fin T} {Q : Channel T}

/-- A row prior, linear in the normalized parameter. -/
structure Path (t : Fin T) (r : ℝ) where
  a : Row T → ℝ
  u : Row T → ℝ
  prior : ∀ θ ∈ Set.Icc (-1:ℝ) 1, ∃ p : Input t (r*θ), ∀ y, p.w y = a y + θ * u y

theorem repaired_path (B v w : Row T → ℝ) (hm : ∑ x, B x = 1)
    (hb : ∀ x, B (neg x) = B x) (hv : ∀ x, v (neg x) = -v x)
    (hw : ∀ x, w (neg x) = -w x) (hdom : ∀ x, |v x| ≤ B x)
    (hr : r = (∑ x, w x * sign (x t)) / Positive.repairC v w) :
    ∃ f : Path t r, (∀ x, f.a x = (B x + |w x - v x|)/Positive.repairC v w) ∧
      (∀ x, f.u x = w x/Positive.repairC v w) := by
  refine ⟨⟨fun x => (B x+|w x-v x|)/Positive.repairC v w,fun x => w x/Positive.repairC v w,?_⟩,fun _ => rfl,fun _ => rfl⟩
  intro θ ht
  obtain ⟨nn,h,me⟩ := Positive.prior_repair B v w hm hb hv hw hdom θ (abs_le.mpr ht)
  refine ⟨⟨_,nn,h,?_⟩,?_⟩
  · rw [me t,hr];ring
  · intro x
    change Positive.repair B v w θ x = _
    unfold Positive.repair
    ring

def Path.report (f : Path t r) (Q : Channel T) (θ : ℝ) (ht : θ ∈ Set.Icc (-1:ℝ) 1) :=
  (f.prior θ ht).choose.output Q

lemma report_eq (f : Path t r) (Q : Channel T) (θ : ℝ) (ht : θ ∈ Set.Icc (-1:ℝ) 1) (y : Row T) :
    (f.report Q θ ht).weight y = (∑ x, f.a x * Q.weight x y) +
       θ * ∑ x, f.u x * Q.weight x y := by
  change (∑ x, (f.prior θ ht).choose.w x * Q.weight x y) = _
  simp only [(f.prior θ ht).choose_spec,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

/-- At proof time only the single positive endpoint is tested. -/
structure Model (Q : Channel T) (r : ℝ) where
  t : Fin T
  f : Path t r
  g : LinearRow T
  common : ∀ y, g.base.weight y = ∑ x, f.a x * Q.weight x y
  pos : 0 < r

namespace Model
def delta (D : Model Q r) (n : ℕ) (β : ℝ) : ℝ :=
  n * (Positive.cost (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) (n-1) β +
       T * Real.exp (-(((n-1:ℕ):ℝ)*β)/12))

lemma gap (D : Model Q r) (θ : ℝ) (ht : θ ∈ Set.Icc (-1:ℝ) 1)
    (I : Finset (Fin T)) :
    walshGap (D.g.tilt θ ht) (D.f.report Q θ ht) I =
      θ * walshGap (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) I := by
  simp only [walshGap_eq_moment_sub,MaskLaw.moment,← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearRow.tilt,law,report_eq,D.common]
  ring

lemma cost_le (D : Model Q r) (θ : ℝ) (ht : θ ∈ Set.Icc (-1:ℝ) 1)
    (k : ℕ) {β : ℝ} (hb : 0 < β) :
    Positive.cost (D.g.tilt θ ht) (D.f.report Q θ ht) k β ≤
      Positive.cost (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) k β := by
  unfold Positive.cost
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [D.gap θ ht,mul_pow]
  have hsq : θ^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)

theorem witness (D : Model Q r) (hn : 0 < n) (hQ : PureLDP Q ε)
    (hf : Faces Q γ) (hγ : 0 < γ) (hg : (Real.exp ε)⁻¹/2*γ ≤ 1)
    {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) (hi : D.g.energy ≤ m^2) :
    Nonempty (Witness Q n m r (D.delta n ((Real.exp ε)⁻¹/2*γ))) := by
  cases n with
  | zero => omega
  | succ k =>
    let β := (Real.exp ε)⁻¹/2
    have hb : 0 < β := by unfold β;positivity
    refine ⟨⟨D.t,D.g.base.weight,D.g.z,D.g.envelope hm hu hi,D.pos,?_⟩⟩
    intro θ ht
    have lo (y : Row T) : β * uniformAverage Q y ≤ (D.g.tilt θ ht).weight y := by
      have e := Input.lower (D.f.prior 0 (by norm_num)).choose Q hQ y
      change _ ≤ (D.f.report Q 0 (by norm_num)).weight y at e
      rw [report_eq,zero_mul,add_zero,← D.common] at e
      exact le_trans (by unfold β;linarith only [e]) (D.g.point ht y)
    have lo' (y : Row T) : β * uniformAverage Q y ≤ (D.f.report Q θ ht).weight y := by
      refine le_trans ?_ (Input.lower (D.f.prior θ ht).choose Q hQ y)
      exact mul_le_mul_of_nonneg_right (by unfold β;exact half_le_self (by positivity))
        (uniformAverage_nonneg Q y)
    refine ⟨(D.f.prior θ ht).choose,?_⟩
    have h := Positive.smooth (m:=k) _ _ hf hγ hb hg lo lo'
    refine h.trans ?_
    unfold delta
    rw [Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (add_le_add (D.cost_le θ ht k (mul_pos hb hγ)) le_rfl)
      (by positivity)

end Model
#print axioms repaired_path
#print axioms Model.witness
end Comparison
