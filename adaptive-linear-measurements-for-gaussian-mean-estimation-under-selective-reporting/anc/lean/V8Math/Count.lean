import V8Math.Band
import V8Math.LogRisk

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

def logInput (n : ℕ) (ε : ℝ) (k : ℕ) := Real.log (((k:ℝ)+1)/n) - center ε

/-- The decoder in (inv) with the centering generalized to arbitrary band width. -/
def estimate (n : ℕ) (ε t : ℝ) (k : ℕ) := decode t (logInput n ε k)

theorem measurable_estimate (n : ℕ) (ε t : ℝ) : Measurable (estimate n ε t) :=
  Measurable.of_discrete

theorem estimate_mem (n : ℕ) (ε t : ℝ) (k : ℕ) :
    estimate n ε t k ∈ Icc (-1:ℝ) 1 := (decode_spec _ _).1

theorem loss_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (mY : ∀ i, Measurable (Y i)) (μ ε t : ℝ) :
    Integrable (fun ω => (estimate n ε t (hits Y t ω) - μ)^2) P :=
  test_integrable P mY t (fun k => (estimate n ε t k - μ)^2)

theorem count_local {μ ε : ℝ} (hn : 0 < n) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (he : ε ∈ Icc (0:ℝ) (1/2)) (mY : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y P) (hb : ∀ i, InBand μ ε (P.map (Y i))) (t : ℝ) :
    (∫ ω, (estimate n ε t (hits Y t ω) - μ)^2 ∂P) ≤
      (radius ε ^ 2 + 2/(n*Q (t-μ))) / localSlope t μ^2 := by
  let D := n*Q (t-μ)
  let L := rate P Y t
  let κ := L/D
  let c := Real.log κ - center ε
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD : 0 < D := mul_pos hn' (Q_pos _)
  have hb' := band_rate he.2 mY hb t
  have hL : 0 < L := lt_of_lt_of_le (mul_pos (by linarith [he.2] : 0 < 1-ε) hD) hb'.1
  have hk : κ ∈ Icc (1-ε) (1+ε) :=
    ⟨(le_div_iff₀ hD).mpr hb'.1, (div_le_iff₀ hD).mpr hb'.2⟩
  have heq (k : ℕ) :
      logInput n ε k - score t μ = Real.log (normalized L k) + c := by
    have h : 0 < (k:ℝ)+1 := by positivity
    unfold logInput score normalized c κ
    rw [Real.log_div h.ne' hn'.ne',Real.log_div h.ne' hL.ne',Real.log_div hL.ne' hD.ne']
    unfold D
    rw [Real.log_mul hn'.ne' (Q_pos _).ne']
    ring
  have hh := log_band he hk
  have hc : (1+2*max c 0)/L ≤ 2/(n*Q (t-μ)) := by
    calc
      _ ≤ 2*κ/L := div_le_div_of_nonneg_right hh.2 hL.le
      _ = 2/D := by unfold κ; field_simp
  rw [le_div_iff₀ (pow_pos (localSlope_pos _ _) 2),← integral_mul_const]
  calc
    _ ≤ ∫ ω, (Real.log (normalized L (hits Y t ω)) + c)^2 ∂P := by
      apply integral_mono ((loss_integrable P mY μ ε t).mul_const _)
        (test_integrable P mY t (fun k => (Real.log (normalized L k) + c)^2))
      intro ω
      change (estimate n ε t (hits Y t ω) - μ)^2 * localSlope t μ^2 ≤
        (Real.log (normalized L (hits Y t ω)) + c)^2
      rw [← heq]
      exact inverse_local t _ μ hμ
    _ ≤ c^2 + (1+2*max c 0)/L := log_mse mY ind t c hL
    _ ≤ _ := add_le_add hh.1 hc

theorem count_pointwise {μ ε : ℝ} (hn : 0 < n) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (he : ε ∈ Icc (0:ℝ) (1/2)) (mY : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y P) (hb : ∀ i, InBand μ ε (P.map (Y i))) (t : ℝ) :
    (∫ ω, (estimate n ε t (hits Y t ω) - μ)^2 ∂P) ≤
      (radius ε ^ 2 + 2/(n*Q (t+1))) / H (t-1)^2 := by
  apply (count_local hn hμ he mY ind hb t).trans
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  apply div_le_div₀
  · exact add_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (mul_pos h (Q_pos _)).le)
  · apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos h (Q_pos _))
      (mul_le_mul_of_nonneg_left (Q_anti.antitone (by linarith [hμ.1])) h.le)
  · exact pow_pos (H_pos _) _
  · exact pow_le_pow_left₀ (H_pos _).le (le_max_left _ _) _

/-- Range of risks over all means and all independent (possibly nonidentical) laws.
    The sample space here is the canonical vector of reports. -/
def countLosses (n : ℕ) (ε t : ℝ) : Set ℝ :=
  {x | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ p : Fin n → Measure ℝ,
    (∀ i, InBand μ ε (p i)) ∧
    x = ∫ y, (estimate n ε t (hits (fun i (y : Fin n → ℝ) => y i) t y) - μ)^2 ∂Measure.pi p}

theorem countLosses_nonempty (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) (t : ℝ) :
    (countLosses n ε t).Nonempty :=
  ⟨_, 0, ⟨by norm_num,by norm_num⟩, fun _ => gaussianReal 0 1,
    fun _ => gaussian_in_band 0 he, rfl⟩

theorem count_member {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2)) (t : ℝ)
    (x : ℝ) (hx : x ∈ countLosses n ε t) :
    x ≤ (radius ε ^ 2 + 2/(n*Q (t+1))) / H (t-1)^2 := by
  obtain ⟨μ,hμ,p,hp,rfl⟩ := hx
  let instances : ∀ i, IsProbabilityMeasure (p i) := fun i => (hp i).1
  have hi : iIndepFun (fun i (y : Fin n → ℝ) => y i) (Measure.pi p) :=
    iIndepFun_pi (μ:=p) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  apply count_pointwise hn hμ he (fun i => measurable_pi_apply i) hi
  intro i
  change InBand μ ε ((Measure.pi p).map (Function.eval i))
  rw [Measure.pi_map_eval]
  simpa using hp i

/-- counts.tex, Lemma (count) and the narrower-band extension. -/
theorem count {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    sSup (countLosses n ε t) ≤ (radius ε ^ 2 + 2/(n*Q (t+1))) / H (t-1)^2 := by
  exact csSup_le (countLosses_nonempty n he.1 t) (count_member hn he t)

theorem count_bounded {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    BddAbove (countLosses n ε t) :=
  ⟨_,fun _ hx => count_member hn he t _ hx⟩

/-- The displayed constants in (inv) and (finiteupper) at ε = 1/2. -/
theorem count_default {n : ℕ} (hn : 0 < n) (t : ℝ) :
    center (1/2) = Real.log (3/4) / 2 ∧
    sSup (countLosses n (1/2) t) ≤
      ((Real.log 3 / 2)^2 + 2/(n*Q (t+1))) / H (t-1)^2 := by
  constructor
  · norm_num [center]
  · have h := count hn (ε:=1/2) ⟨by norm_num, le_rfl⟩ t
    norm_num [radius] at h
    exact h

end
end V8.RealModel
