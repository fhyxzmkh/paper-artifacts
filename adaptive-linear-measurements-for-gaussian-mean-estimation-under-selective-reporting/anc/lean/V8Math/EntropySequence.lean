import V8Math.EntropyEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
open InformationTheory
variable {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

theorem UniformBound.div_const {X : Type} {F : X → ℝ} (h : UniformBound F) (b : ℝ) :
    UniformBound (fun x => F x/b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (UniformBound.const _)

def HeatDatum.normalized (u : HeatDatum) : HeatDatum where
  f := unitMass u.f
  d := fun x => u.d x/gMass u.f
  e := fun x => u.e x/gMass u.f
  fc := u.fc.div_const _
  dc := u.dc.div_const _
  ec := u.ec.div_const _
  fd x := (u.fd x).div_const _
  dd x := (u.dd x).div_const _
  fb := u.fb.div_const _
  db := u.db.div_const _
  eb := u.eb.div_const _
  m := u.m / gMass u.f
  mp := div_pos u.mp u.weight.mass
  lower x := div_le_div_of_nonneg_right (u.lower x) u.weight.mass.le

theorem EntropyWeight.smooth_sequence (hf : EntropyWeight f) (hn : gMass f = 1)
    (bf : UniformBound f) :
    ∃ u : ℕ → HeatDatum, (∀ n, gMass (u n).f = 1) ∧ EntropyLimit (fun n => (u n).f) f := by
  obtain ⟨u,M,hM,hu,he⟩ := bounded_smooth_ae hf.meas bf hf.nonneg
  have hh : EntropyLimit (fun n => (u n).f) f :=
    EntropyLimit.dominated (EntropyWeight.const hM) (fun n => (u n).weight.meas)
      (fun n => (u n).weight.nonneg) hu he
  exact ⟨fun n => (u n).normalized,fun n => (u n).weight.unitMass_one,
    hh.normalize (fun n => (u n).weight) hf hn⟩

def clippedWeight (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := min (f x) (n+1:ℝ)

theorem EntropyWeight.clip_meas (hf : EntropyWeight f) (n : ℕ) : Measurable (clippedWeight f n) :=
  hf.meas.min measurable_const

theorem EntropyWeight.clip_nonneg (hf : EntropyWeight f) (n : ℕ) (x : ℝ) :
    0 ≤ clippedWeight f n x := le_min (hf.nonneg x) (by positivity)

theorem EntropyWeight.clip_bdd (hf : EntropyWeight f) (n : ℕ) : UniformBound (clippedWeight f n) :=
  ⟨n+1,by positivity,fun x => (abs_of_nonneg (hf.clip_nonneg n x)).trans_le (min_le_right _ _)⟩

theorem EntropyWeight.clip (hf : EntropyWeight f) (n : ℕ) : EntropyWeight (clippedWeight f n) := by
  refine hf.dominate (hf.clip_meas n) (hf.clip_nonneg n) (fun _ => min_le_left _ _) ?_
  have he : Function.support f ⊆ Function.support (clippedWeight f n) := by
    intro x hx
    have hp : 0 < f x := lt_of_le_of_ne (hf.nonneg _) (Ne.symm hx)
    exact (lt_min hp (show (0:ℝ)<n+1 by positivity)).ne'
  apply (integral_pos_iff_support_of_nonneg (hf.clip_nonneg n)
    ((hf.clip_bdd n).integrable (hf.clip_meas n))).mpr
  exact ((integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable).mp hf.mass).trans_le
    (measure_mono he)

theorem EntropyWeight.clip_sequence (hf : EntropyWeight f) (hn : gMass f = 1) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, EntropyWeight (g n)) ∧ (∀ n, gMass (g n) = 1) ∧
      (∀ n, UniformBound (g n)) ∧ EntropyLimit g f := by
  have hh : EntropyLimit (clippedWeight f) f := by
    apply EntropyLimit.dominated hf hf.clip_meas hf.clip_nonneg (fun _ _ => min_le_left _ _)
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn'
    exact (min_eq_left (by linarith : f x ≤ n+1)).symm
  exact ⟨fun n => unitMass (clippedWeight f n),fun n => (hf.clip n).normalize,
    fun n => (hf.clip n).unitMass_one,fun n => (hf.clip_bdd n).div_const _,
    hh.normalize hf.clip hf hn⟩

end
end V8.RealModel
