import Paper.Feedback
import Paper.Experiment
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Asymptotics.Defs

/-! Statement targets for the two main theorems of the frozen manuscript. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory

namespace Paper

noncomputable def momentOrder (n T : ℕ) (δ : ℝ) : ℝ :=
  if δ = 0 then T else min (T : ℝ) (Real.log ((n : ℝ) / δ) / Real.log n)

noncomputable def rateTarget (n T : ℕ) (δ : ℝ) : ℝ :=
  min 1 ((T : ℝ) * momentOrder n T δ / n)

/-- The constants are chosen before n, T and δ. The upper-bound witness uses public feedback. -/
def ArbitraryToleranceTarget (ε γ B : ℝ) : Prop :=
  0 < ε → 0 < γ → γ ≤ 1 → 1 ≤ B →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        c * rateTarget n T δ ≤ optimalRegularJointRisk n T ε δ γ B ∧
        optimalRegularJointRisk n T ε δ γ B ≤ C * rateTarget n T δ ∧
        c * rateTarget n T δ ≤ optimalCoordinateRisk n T ε δ ∧
        optimalCoordinateRisk n T ε δ ≤ C * rateTarget n T δ ∧
        ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
          Regular q.channel γ B ∧ Dfb q n ≤ δ ∧
          jointRisk n q.channel ≤ C * rateTarget n T δ ∧
          coordinateRisk n q.channel ≤ C * rateTarget n T δ

def GaussianMomentFeasible (ε : ℝ) (k : ℕ) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∃ w : ℝ → ℝ, Measurable w ∧ (∀ z, 1 ≤ w z ∧ w z ≤ Real.exp ε) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∫ z, w z * z ^ j ∂gaussianReal 0 1) / (∫ z, w z ∂gaussianReal 0 1) =
        ∫ z, z ^ j ∂gaussianReal m 1

noncomputable def gaussianMomentValue (ε : ℝ) (k : ℕ) : ℝ :=
  sSup {m | GaussianMomentFeasible ε k m}

/-- The extended integral assigns infinite loss to a rule with nonintegrable squared error. -/
noncomputable def normalMinimax (b : ℝ) : ℝ :=
  (⨅ d : {d : ℝ → ℝ // Measurable d},
    ⨆ θ : Set.Icc (-1 : ℝ) 1,
      ∫⁻ z, ENNReal.ofReal ((d.val z - θ.val) ^ 2) ∂gaussianReal (b * θ.val) 1).toReal

inductive DecoderMode where
  | joint
  | coordinate

noncomputable def DecoderMode.risk {T : ℕ} (mode : DecoderMode) (n : ℕ) (Q : Channel T) : ℝ :=
  match mode with
  | .joint => jointRisk n Q
  | .coordinate => coordinateRisk n Q

def DecoderMode.admissible {T : ℕ} (mode : DecoderMode) (Q : Channel T) (ε γ B : ℝ) : Prop :=
  PureLDP Q ε ∧ (∃ μ, Calibrated Q μ) ∧
    match mode with
    | .joint => Regular Q γ B
    | .coordinate => True

inductive ScaleRegime where
  | highInformation
  | boundedInformation (ratio : ℝ) (hpos : 0 < ratio)
  | saturation

noncomputable def aspectRatio (n T : ℕ → ℕ) (l : ℕ) : ℝ :=
  (T l : ℝ) / (n l : ℝ)

def ScaleRegime.valid (s : ScaleRegime) (n T : ℕ → ℕ) : Prop :=
  match s with
  | .highInformation => Tendsto (aspectRatio n T) atTop (nhds 0)
  | .boundedInformation ratio _ => Tendsto (aspectRatio n T) atTop (nhds ratio)
  | .saturation => Tendsto (aspectRatio n T) atTop atTop

noncomputable def ScaleRegime.metric (s : ScaleRegime) (n T : ℕ) (r : ℝ) : ℝ :=
  match s with
  | .highInformation => ((n : ℝ) / T) * r
  | .boundedInformation _ _ | .saturation => r

noncomputable def ScaleRegime.value (s : ScaleRegime) (m : ℝ) : ℝ :=
  match s with
  | .highInformation => 1 / (4 * m ^ 2)
  | .boundedInformation ratio _ => normalMinimax (m / Real.sqrt ratio) / 4
  | .saturation => 1 / 4

def StaticOrderTarget (k : ℕ) (n : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  k = 1 ∨ (2 ≤ k ∧ Asymptotics.IsLittleO atTop d (fun l => (n l : ℝ) ^ (1 - (k : ℝ) / 2)))

def FeedbackOrderTarget (k : ℕ) (n : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  2 ≤ k → Asymptotics.IsBigO atTop d (fun l => (n l : ℝ) ^ ((1 - (k : ℝ)) / 2))

/-- Sequence-wise lower limit, a matching mask sequence, and the parity statement. -/
def SharpOrderTarget (ε γ B : ℝ) : Prop :=
  0 < ε → 0 < γ → γ ≤ 1 → 1 ≤ B →
    (∀ k : ℕ, 1 ≤ k → GaussianMomentFeasible ε k (gaussianMomentValue ε k)) ∧
    (∀ k : ℕ, Odd k →
      gaussianMomentValue ε k = gaussianMomentValue ε (k + 1) ∧
      gaussianMomentValue ε (k + 2) < gaussianMomentValue ε (k + 1)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (n T : ℕ → ℕ),
      (∀ l, 0 < n l ∧ 0 < T l) → Tendsto n atTop atTop → Tendsto T atTop atTop →
      ∀ (s : ScaleRegime), s.valid n T → ∀ (mode : DecoderMode),
        let r := s.value (gaussianMomentValue ε k)
        (∀ Q : (l : ℕ) → Channel (T l),
          (∀ l, mode.admissible (Q l) ε γ B) →
          StaticOrderTarget k n (fun l => D (Q l) (n l)) →
          (r : EReal) ≤ Filter.liminf
            (fun l => (s.metric (n l) (T l) (mode.risk (n l) (Q l)) : EReal)) atTop) ∧
        (∃ q : (l : ℕ) → MaskLaw (T l),
          (∀ l, mode.admissible (q l).channel ε γ B) ∧
          StaticOrderTarget k n (fun l => D (q l).channel (n l)) ∧
          FeedbackOrderTarget k n (fun l => Dfb (q l) (n l)) ∧
          Tendsto (fun l => s.metric (n l) (T l) (mode.risk (n l) (q l).channel)) atTop (nhds r))

end Paper