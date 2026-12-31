import V8Math.ProjectedRiskAssembly
import V8Math.ProjectedExchangeCurvature
import V8Math.ProjectedKernelRounding
import V8Math.ProjectedIndicatorDiagonal
import V8Math.ProjectedOffLinear
import V8Math.ProjectedScoreFourth
import V8Math.ProjectedIndividualTangent
import V8Math.ProjectedComparison
import V8Math.ProjectedScore

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.TailBridge
noncomputable section

/-- Constants appearing in equations (F.1) for the projected comparison. -/
structure ProjectedMomentConstants where
  lowerInformation : ℝ
  upperInformation : ℝ
  thirdMoment : ℝ
  fourthMoment : ℝ
  shift : ℝ
  scoreSpatial : ℝ
  spatialScoreSquare : ℝ
  velocity : ℝ
  crossVariance : ℝ

def ProjectedMomentConstants.Z (C : ProjectedMomentConstants) (m : ℕ) :=
  C.shift+C.thirdMoment/C.lowerInformation+
    (3/2)*((m:ℝ)*C.upperInformation+(C.fourthMoment+2*C.shift*C.thirdMoment)/C.lowerInformation+
      C.shift^2)

def ProjectedMomentConstants.diagonalPenalty (C : ProjectedMomentConstants) (m : ℕ) :=
  C.lowerInformation*exp (-C.Z m)

def ProjectedMomentConstants.Δ (C : ProjectedMomentConstants) (m : ℕ) :=
  C.diagonalPenalty m-(32/27)*C.crossVariance

def ProjectedMomentConstants.b₀ (C : ProjectedMomentConstants) :=
  (64/27)*C.scoreSpatial+10*C.spatialScoreSquare

def ProjectedMomentConstants.b₁ (C : ProjectedMomentConstants) :=
  10*C.scoreSpatial+46*C.spatialScoreSquare

def ProjectedMomentConstants.error (C : ProjectedMomentConstants) (m : ℕ) (e : ℝ) :=
  C.b₀*√((m:ℝ)*C.velocity)+C.b₁^2*(m:ℝ)*C.velocity*C.upperInformation/(4*C.Δ m)+(32/27)*(m:ℝ)*e^2

/-- Uniform hypotheses on actual TailBridge score, spatial score, and transport velocity. -/
structure ProjectedMomentBounds (b : TailBridge) (m : ℕ) (C : ProjectedMomentConstants) : Prop where
  positive : 0 < C.lowerInformation
  lower : ∀ a, |a| ≤ 1 → C.lowerInformation ≤ ∫ x, b.score a x^2 ∂b.law a
  upper : ∀ a, |a| ≤ 1 → (∫ x, b.score a x^2 ∂b.law a) ≤ C.upperInformation
  third : ∀ a, |a| ≤ 1 → |∫ x, b.score a x^3 ∂b.law a| ≤ C.thirdMoment
  fourth : ∀ a, |a| ≤ 1 → (∫ x, b.score a x^4 ∂b.law a) ≤ C.fourthMoment
  shift : ∀ a, |a| ≤ 1 → |b.projectedRiskShift m a| ≤ C.shift
  scoreVel : ∀ a, |a| ≤ 1 → |∫ x, b.space a x*b.score a x ∂b.law a| ≤ C.scoreSpatial
  scoreQuad : ∀ a, |a| ≤ 1 → (∫ x, |b.space a x| * b.score a x^2 ∂b.law a) ≤ C.spatialScoreSquare
  vel : ∀ a, |a| ≤ 1 → (∫ x, b.speed a x^2 ∂b.law a) ≤ C.velocity
  cross : ∀ a, |a| ≤ 1 → proxyVariance (b.law a) (b.space a) (b.speed a) ≤ C.crossVariance

theorem Safe.projected_design_gain_comparison {n m : ℕ} {b : TailBridge} (hs : b.Safe 1)
    (ht : b.h ≤ b.t) (hz : b.projectedScoreCentralRadius < 1) {C : ProjectedMomentConstants}
    (hC : ProjectedMomentBounds b m C) (hΔ : 0 < C.Δ m)
    {B : Fin m → Fin (n+1) → ℝ} (ho : OrthoRows B) {w : (Fin m → ℝ) → ℝ}
    (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) {a : ℝ} (ha : a ∈ pathInterval) :
    b.projectedDesignGain B w a ≤ b.projectedIndividualGain (I := Fin m) a+C.error m b.projectedScoreError := by
  let I := Fin (n+1)
  let P := b.law a
  let μ := repetitions I P
  let y := b.projectedRiskShift m a
  let ψ := b.projectedRiskPotential m a
  let s := b.score a
  let ρ := b.space a
  let v := b.speed a
  let p := leverage B
  let L (x : I → ℝ) := proxyDiagonal (gramEntry B) s x
  let H := proxyOff (gramEntry B) ρ v
  let T := ∑ i, p i*(1-p i)
  let _ := hs.prob (abs_le.mpr ha)
  have ha' : |a| ≤ 1 := abs_le.mpr ha
  have hReg := hs.regular ht
  have hs₂ : CenterTerm P s := hReg.center_score a ha
  have hρ : CenterTerm P ρ := hReg.center_space a ha
  have hv : CenterTerm P v := hReg.center_speed a ha
  have hs₄ : FourthLp s P := hs.projected_score_fourth_lp ha'
  have hψ : ψ ≤ 0 := hs.projected_risk_potential_nonpos ha' m
  have hY : -C.shift ≤ ψ-a*y := hs.projected_risk_potential_lower ha' m hC.shift
  have hx : MemLp (fun x => L x+y) 2 μ := (proxy_diag_lp (gramEntry B) hs₂).add (memLp_const y)
  have hH : MemLp H 2 μ := proxy_off_lp (gramEntry B) hρ hv
  have hA₂ : Integrable (fun x => |ρ x| * s x^2) P := by
    change Integrable ((fun x : ℝ => |ρ x|) * (fun x => s x^2)) P
    simpa only [Real.norm_eq_abs] using hρ.lp.norm.integrable_mul hs₄.square
  have hp : ∀ i, p i ∈ Icc (0:ℝ) 1 := leverage_range ho
  have htrace : (∑ i, p i) = (m:ℝ) := by simpa only [Fintype.card_fin] using leverage_trace ho
  have hL (x : I → ℝ) : L x = ∑ i, p i*s (x i) := by
    unfold L proxyDiagonal p
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gramEntry,readColumn,rowRead,leverage,pow_two]
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)
  have hdiagCurv (p' : I → ℝ) (hp' : ∀ k, p' k ∈ Icc (0:ℝ) 1) (hps : (∑ k,p' k) = (m:ℝ))
      (i j : I) (hij : i ≠ j) :
      4*C.diagonalPenalty m ≤ ∫ x, projectedCurvature a ψ ((∑ k, p' k*s (x k))+y)*
        (s (x i)-s (x j))^2 ∂μ :=
    projected_exchange_curvature_lower hs₂ hs₄ ha' hψ hY (hC.shift a ha')
      hC.positive (hC.lower a ha') (hC.upper a ha') (hC.third a ha') (hC.fourth a ha') m p' hp' hps hij
  obtain ⟨q,hq,hqm,hdiag⟩ := projected_kernel_rounding hs₂ ha' hψ y (C.diagonalPenalty m) m
    hdiagCurv hp htrace
  let Q (x : I → ℝ) := (∑ k, q k*s (x k))+y
  have hdiag' : (∫ x, projectedKernel a ψ (L x+y) ∂μ) ≤
      (∫ x, projectedKernel a ψ (Q x) ∂μ)-C.diagonalPenalty m*T := by
    simpa only [hL] using hdiag
  have hqEval : (∫ x, projectedKernel a ψ (Q x) ∂μ) =
      ∫ x : Fin m → ℝ, projectedKernel a ψ ((∑ k, s (x k))+y) ∂repetitions (Fin m) P :=
    projected_indicator_diagonal_integral hq hqm (fun u => projectedKernel a ψ (u+y)) s
  have hsecond : (∫ x, H x^2 ∂μ) ≤ C.crossVariance*T := by
    rw [mul_comm]
    exact (projected_off_second_le ho hρ hv).trans (mul_le_mul_of_nonneg_left (hC.cross a ha') hT)
  let V := ∫ x, v x^2 ∂P
  let II := ∫ x, s x^2 ∂P
  let W1 := |∫ x, ρ x*s x ∂P|
  let W2 := ∫ x, |ρ x| * s x^2 ∂P
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hI : 0 ≤ II := integral_nonneg fun _ => sq_nonneg _
  have hW1 : 0 ≤ W1 := abs_nonneg _
  have hW2 : 0 ≤ W2 := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hV' : 0 ≤ C.velocity := hV.trans (hC.vel a ha')
  have hI' : 0 ≤ C.upperInformation := hI.trans (hC.upper a ha')
  have hMV : 0 ≤ (m:ℝ)*C.velocity := mul_nonneg (Nat.cast_nonneg _) hV'
  have hL₀ : (64/27)*W1+10*W2 ≤ C.b₀ :=
    add_le_add (mul_le_mul_of_nonneg_left (hC.scoreVel a ha') (by norm_num))
      (mul_le_mul_of_nonneg_left (hC.scoreQuad a ha') (by norm_num))
  have hL₁ : 10*W1+46*W2 ≤ C.b₁ :=
    add_le_add (mul_le_mul_of_nonneg_left (hC.scoreVel a ha') (by norm_num))
      (mul_le_mul_of_nonneg_left (hC.scoreQuad a ha') (by norm_num))
  have hM' : (m:ℝ)*V ≤ (m:ℝ)*C.velocity := mul_le_mul_of_nonneg_left (hC.vel a ha') (Nat.cast_nonneg _)
  have hS' : (m:ℝ)*V*II*T ≤ (m:ℝ)*C.velocity*C.upperInformation*T :=
    mul_le_mul_of_nonneg_right (mul_le_mul hM' (hC.upper a ha') hI hMV) hT
  have hAbs : |∫ x, H x*projectedKernelSlope a ψ (L x+y) ∂μ| ≤
      ((64/27)*W1+10*W2)*√((m:ℝ)*V)+(10*W1+46*W2)*√((m:ℝ)*V*II*T) :=
    by simpa only [Fintype.card_fin] using projected_off_linear ho ha' hψ hs₂ hρ hv hA₂ y
  have hlinear : -(∫ x, H x*projectedKernelSlope a ψ (L x+y) ∂μ) ≤
      C.b₀*√((m:ℝ)*C.velocity)+C.b₁*√((m:ℝ)*C.velocity*C.upperInformation*T) := by
    have hB0 := mul_le_mul hL₀ (sqrt_le_sqrt hM') (sqrt_nonneg _)
      ((add_nonneg (mul_nonneg (by norm_num) hW1) (mul_nonneg (by norm_num) hW2)).trans hL₀)
    have hB1 := mul_le_mul hL₁ (sqrt_le_sqrt hS') (sqrt_nonneg _)
      ((add_nonneg (mul_nonneg (by norm_num) hW1) (mul_nonneg (by norm_num) hW2)).trans hL₁)
    exact (neg_le_abs _).trans (hAbs.trans (add_le_add hB0 hB1))
  have hK := projected_compare_kernel ha' hψ hx hH hT hMV hI' hΔ hdiag' hsecond hlinear
  have hB := hReg.projected_design_expected_tangent ha (hs.projected_risk_shift_continuous m)
    (hs.projected_risk_potential_deriv m) hψ (B := B) (C := gramEntry B) mw hw
  have hB' : b.projectedDesignGain B w a ≤
      ∫ x, projectedKernel a ψ ((L x+y)-H x) ∂μ := by
    have harg (x : I → ℝ) : b.path.representative (gramEntry B) a x+y = L x+y-H x := by
      change L x-H x+y = _
      ring
    change _ ≤
      ∫ x : I → ℝ, projectedKernel a ψ (b.path.representative (gramEntry B) a x+y) ∂μ at hB
    simp_rw [harg] at hB
    simpa only [projectedDesignGain,Fintype.card_fin,path] using hB
  have hIndividual := hs.projected_individual_expected_tangent (I := Fin m) hz ha'
  let F := ∫ x : Fin m → ℝ, projectedKernel a ψ ((∑ k, s (x k))+y) ∂repetitions (Fin m) P
  have hIndividual' : F ≤ b.projectedIndividualGain (I := Fin m) a +
      (32/27)*(m:ℝ)*b.projectedScoreError^2 := by
    simpa only [projectedIndividualGain,Fintype.card_fin,F,ψ,s,y,P] using hIndividual
  rw [hqEval] at hK
  calc
    _ ≤ ∫ x, projectedKernel a ψ ((L x+y)-H x) ∂μ := hB'
    _ ≤ F + C.b₀*√((m:ℝ)*C.velocity) +
        C.b₁^2*((m:ℝ)*C.velocity)*C.upperInformation/(4*C.Δ m) := hK
    _ ≤ _ := by
      unfold ProjectedMomentConstants.error
      have hAdd := add_le_add_right (add_le_add_right hIndividual' (C.b₀*√((m:ℝ)*C.velocity)))
        (C.b₁^2*((m:ℝ)*C.velocity)*C.upperInformation/(4*C.Δ m))
      convert hAdd using 1 <;> ring

/-- Analytic fixed lower bound in eq:projectedrisk for the calibrated TailBridge and
the manuscript's uniform score and velocity bounds. -/
theorem projected_risk_bound {N m : ℕ} (hm : m ≤ N) {b : TailBridge}
    (ht : b.h ≤ b.t) (hwidth : b.h*b.t = log 3/2)
    (hscale : b.c = √(3/4)*exp (-b.h^2/2))
    (hcenter : b.k 1*b.t ≤ b.d 1) (hslope : (b.d 1+b.dMax)/b.t+b.k 1 ≤ b.h)
    (hz : b.projectedScoreCentralRadius < 1) {C : ProjectedMomentConstants}
    (hC : ProjectedMomentBounds b m C) (hΔ : 0 < C.Δ m) :
    b.h^2*(b.projectedIndividualRisk (b.projectedIndividualAction : (Fin m → ℝ) → ℝ) -
      C.error m b.projectedScoreError) ≤ fixedMinimax N m (1/2) := by
  have hs := b.safe_of_positive hcenter hslope
  obtain ⟨_,hp,hn⟩ := b.projected_finite_path ht hwidth hscale hcenter hslope
  have hh : b.h ∈ Icc (-1:ℝ) 1 := by
    refine ⟨by linarith only [b.hp],?_⟩
    have hexp : (3:ℝ) ≤ exp 2 := by
      linarith only [Real.add_one_le_exp (2:ℝ)]
    have hlog : log 3 ≤ 2 := (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp 2)
    have hsq : b.h^2 ≤ b.h*b.t := by rw [pow_two]; exact mul_le_mul_of_nonneg_left ht b.hp.le
    by_contra! hgt
    have hgt' := mul_lt_mul_of_pos_right hgt b.hp
    rw [one_mul,← pow_two] at hgt'
    nlinarith only [hgt,hgt',hsq,hwidth,hlog]
  cases N with
  | zero =>
      have hzero : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      simpa only [hs.projected_individual_zero_risk,ProjectedMomentConstants.error,Nat.cast_zero,
        mul_zero,zero_mul,sqrt_zero,zero_div,zero_add,sub_zero,mul_one] using
        (b.projected_fixed_zero_risk hh hp hn : b.h^2 ≤ fixedMinimax 0 0 (1/2))
  | succ n =>
      exact hs.projected_fixed_risk_from_gain hm ht hh hp hn fun B ho w mw hw a ha =>
        hs.projected_design_gain_comparison ht hz hC hΔ ho mw hw ha

end
end V8.RealModel.TailBridge


