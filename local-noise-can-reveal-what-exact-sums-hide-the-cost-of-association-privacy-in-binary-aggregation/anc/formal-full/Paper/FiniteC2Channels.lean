import Paper.ExactBudget
import Paper.FiniteThresholdRows
import Paper.FiniteFrontierRows16
import Paper.FiniteFrontierRows64
import Paper.FiniteFrontierRows256
import Paper.FinitePair16Channel

set_option autoImplicit false

namespace Paper

/-- The independent channel compares at the exact homogeneous budget split. -/
def IndependentFrontierCertificate (T : ℕ) : Prop :=
  ∃ q : MaskLaw T, PureLDP q.channel 4 ∧
    Calibrated q.channel (fun _ => equalGain 4 T) ∧
    IndependentResponse q.channel (fun _ => equalGain 4 T) ∧
    ∀ I : Finset (Fin T), q.moment I = (equalGain 4 T) ^ I.card

theorem independentFrontierCertificate {T : ℕ} (hT : 0 < T) :
    IndependentFrontierCertificate T := by
  have hε : (0 : ℝ) < 4 := by norm_num
  refine ⟨equalGainMask hε hT, (equalGainMask_exact_private (n := 1) hε hT).1,
    equalGainMask_calibrated hε hT, productMask_independentResponse _ _, ?_⟩
  intro I
  simp [equalGainMask, productMask_moment]

/-- The five channels at each of the three Appendix C.2 dimensions. The T=16
order-two channel uses the exact root of the fractional threshold equation. -/
theorem finiteC2Channels_verified :
    ThresholdChannelCertificate 16 11 0.370387328637 0.370387328639 ∧
    FiniteFrontierCertificate 16 2 pairGain16 ∧
    FiniteFrontierCertificate 16 3 (5138150559735867 / 20000000000000000) ∧
    FiniteFrontierCertificate 16 4 (2541961558862501 / 10000000000000000) ∧
    IndependentFrontierCertificate 16 ∧
    ThresholdChannelCertificate 64 39 0.188266910572 0.188266910574 ∧
    FiniteFrontierCertificate 64 2 (376254872438721 / 2000000000000000) ∧
    FiniteFrontierCertificate 64 3 (125585240021157 / 1000000000000000) ∧
    FiniteFrontierCertificate 64 4 (502034094437247 / 4000000000000000) ∧
    IndependentFrontierCertificate 64 ∧
    ThresholdChannelCertificate 256 141 0.094634656270 0.094634656273 ∧
    FiniteFrontierCertificate 256 2 (3782677236577227 / 40000000000000000) ∧
    FiniteFrontierCertificate 256 3 (2504542246304623 / 40000000000000000) ∧
    FiniteFrontierCertificate 256 4 (5007936538478559 / 80000000000000000) ∧
    IndependentFrontierCertificate 256 :=
  ⟨finiteThresholdChannel_16, pairChannel16, frontierCertificate_16_3,
    frontierCertificate_16_4, independentFrontierCertificate (by decide),
    finiteThresholdChannel_64, frontierCertificate_64_2, frontierCertificate_64_3,
    frontierCertificate_64_4, independentFrontierCertificate (by decide),
    finiteThresholdChannel_256, frontierCertificate_256_2, frontierCertificate_256_3,
    frontierCertificate_256_4, independentFrontierCertificate (by decide)⟩

end Paper