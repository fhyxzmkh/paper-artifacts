import V8Math.ProjectedFixedGridCells
import V8Math.ProjectedBayesBounds

open Real MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace V8.RealModel.QuadCheck

structure FixedRowBoxes.Holds (q : FixedRowBoxes) (b : TailBridge) (m : ℕ) : Prop where
  lowerInformation : q.lowerInformation.Holds (b.projectedFixedMomentConstants m).lowerInformation
  curvatureRatio : q.curvatureRatio.Holds ((b.projectedFixedMomentConstants m).Δ m/
    (b.projectedFixedMomentConstants m).lowerInformation)
  curvatureGap : q.curvatureGap.Holds ((b.projectedFixedMomentConstants m).Δ m)
  affinityLower : q.affinityLower.Holds b.projectedAffinityLower
  coordinateBracket : q.coordinateBracket.Holds (b.projectedCoordinateBracket m)
  bayesLower : q.bayesLower.Holds (b.projectedCoordinateRiskLower m)
  error : q.error.Holds ((b.projectedFixedMomentConstants m).error m b.projectedScoreError)
  riskLower : q.riskLower.Holds (b.h^2*(b.projectedCoordinateRiskLower m -
    (b.projectedFixedMomentConstants m).error m b.projectedScoreError))

abbrev FixedRiskChecks (m H : ℕ) : Prop :=
  let h := fixedPriorHeightBox H
  let t := fixedPriorCutoff h
  let c := fixedPriorWeight h
  let p := fixedPathEvaluate h t c
  let z := p.scoreRadius
  let q := 1-z.power 2
  let f := fixedRowEvaluate m H
  let T4 := fixedTiltMoment h t c 0 4
  let T2 := fixedTiltMoment h t c 0 2
  let T6 := fixedTiltMoment h t c 0 6
  let C := fixedTentSquare t c
  let z1 := (2*T2+(p.k.power 2*C).div (q.power 2)).div f.affinityLower
  let z2 := (2*T4+(z.power 4).div (q.power 4)).div f.affinityLower
  let z3 := (2*T6+(z.power 6).div (q.power 6)).div f.affinityLower
  let L₄ := 2*Box.whole m*T4+3*Box.whole m*Box.whole (m-1)*(2*T2).power 2
  let U₆ := Box.whole m*z3+15*Box.whole m*Box.whole (m-1)*z1*z2+
    15*Box.whole m*Box.whole (m-1)*Box.whole (m-2)*z1.power 3
  2 ≤ m ∧ 0 < (h.power 2).lo ∧ 0 < (t.power 2).lo ∧
    0 < (pdf (t-h)).lo ∧ (∀ i : Fin 96, 0 < (pdf ((t+frac (i.val+1) 32)-h)).lo) ∧
    0 < q.lo ∧ 0 < (q.power 2).lo ∧ 0 < (q.power 4).lo ∧ 0 < (q.power 6).lo ∧
    0 < (2-z.power 2).lo ∧ 0 < f.lowerInformation.lo ∧ 0 < f.curvatureGap.lo ∧
    0 < (4*f.curvatureGap).lo ∧ 0 < f.affinityLower.lo ∧ 0 < (24*L₄+10*U₆).lo ∧
    0 ≤ f.coordinateBracket.lo

private theorem exp_neg_eq_pdf_quotient {Z : ℝ} (hZ : 0 ≤ Z) :
    exp (-Z) = phi (√(2*Z))/phi 0 := by
  rw [phi_eq,phi_eq,sq_sqrt (mul_nonneg (by norm_num) hZ),
    show -(2*Z)/2 = -Z by ring,show -(0:ℝ)^2/2=0 by norm_num,exp_zero,mul_one]
  have h : 0 < √(2*π) := sqrt_pos_of_pos (by positivity)
  field_simp

theorem fixedRowEvaluate_holds {m H : ℕ} (hp : FixedPriorChecks H) (hn : FixedRiskChecks m H) :
    ∃ b : TailBridge, FixedPriorProperties H b ∧ (fixedRowEvaluate m H).Holds b m := by
  rcases hp with ⟨hHp,hh₀,hP0,ht₀,hc₀,hht,ht₁,ht₂,hB₀,hB₂,hT,hP,hU,hc,hs,hf,hZ₀,hZ₁⟩
  rcases hn with ⟨hm,hH₂,hT₂,hMP,hSP,hq,hq2,hq4,hq6,haDen,hIm,hGap,hGap4,hAlpha,hBden,hBracket⟩
  have hReal : 0 < fixedPriorHeight H := div_pos (by exact_mod_cast hHp) (by norm_num)
  let b := projectedFixedPrior (fixedPriorHeight H) hReal
  let h := fixedPriorHeightBox H
  let t := fixedPriorCutoff h
  let c := fixedPriorWeight h
  let p := fixedPathEvaluate h t c
  let z := p.scoreRadius
  let q := 1-z.power 2
  let zR := b.projectedScoreCentralRadius
  let qR := 1-zR^2
  let f := fixedRowEvaluate m H
  let M := Box.whole m
  let B (j : ℕ) := fixedTentMoment t c j
  let C := fixedTentSquare t c
  let T (j : ℕ) := fixedTiltMoment h t c 0 j
  let P (j : ℕ) := fixedTiltMoment h t c 1 j
  let U (j : ℕ) := fixedTiltMoment h t c (-1) j
  let K := b.projectedFixedMomentConstants m
  have hBox : h.Holds b.h := fixedPriorHeightBox_holds H
  have ht : t.Holds b.t := fixedPriorCutoff_holds hReal hBox hh₀
  have hc' : c.Holds b.c := fixedPriorWeight_holds hReal hBox hP0
  have hPath : p.Holds b := fixedPathEvaluate_holds hBox ht hc' ht₀ hB₀ hB₂ hT hP hU
  obtain ⟨hp₁,hp₂,hp₃,hp₄,hp₅⟩ := hPath.margin_conditions hc hs hf hZ₀ hZ₁
  have hL : (frac 5 4).Holds (5/4:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 5 (by decide : 0 < 4)
  have hU' : (Box.whole 4).Holds (4:ℝ) := by
    norm_num [Box.Holds,Box.whole,Box.point]
  have hCal := projectedFixedPrior_calibration (fixedPriorHeight H) hReal
  have hPrior : FixedPriorProperties H b :=
    ⟨rfl,hCal.1,hCal.2,hL.lt ht ht₁,ht.lt hU' ht₂,hBox.lt ht hht,hp₁,hp₂,hp₃,hp₄,hp₅⟩
  have hS := b.safe_of_positive hp₁.le hp₂.le
  have hM := hS.projected_fixed_moment_bounds hPrior.belowCutoff.le hPrior.lowCutoff.le hp₅ hp₃.le m
  have hTbound : b.t^2/2 ≤ 10 := by
    have hh := pow_le_pow_left₀ b.tp.le hPrior.highCutoff.le 2
    linarith only [hh]
  have h₀ : (0:Box).Holds 0 := by change (Box.whole (0:ℤ)).Holds 0; norm_num [Box.Holds,Box.whole,Box.point]
  have h₁ : (1:Box).Holds 1 := by change (Box.whole (1:ℤ)).Holds 1; norm_num [Box.Holds,Box.whole,Box.point]
  have h₂ : (2:Box).Holds 2 := by change (Box.whole (2:ℤ)).Holds 2; norm_num [Box.Holds,Box.whole,Box.point]
  have h₃ : (3:Box).Holds 3 := by change (Box.whole (3:ℤ)).Holds 3; norm_num [Box.Holds,Box.whole,Box.point]
  have h₄ : (4:Box).Holds 4 := by change (Box.whole (4:ℤ)).Holds 4; norm_num [Box.Holds,Box.whole,Box.point]
  have h₅ : (5:Box).Holds 5 := by change (Box.whole (5:ℤ)).Holds 5; norm_num [Box.Holds,Box.whole,Box.point]
  have h₁₀ : (10:Box).Holds 10 := by change (Box.whole (10:ℤ)).Holds 10; norm_num [Box.Holds,Box.whole,Box.point]
  have h₁₅ : (15:Box).Holds 15 := by change (Box.whole (15:ℤ)).Holds 15; norm_num [Box.Holds,Box.whole,Box.point]
  have h₂₄ : (24:Box).Holds 24 := by change (Box.whole (24:ℤ)).Holds 24; norm_num [Box.Holds,Box.whole,Box.point]
  have h₄₆ : (46:Box).Holds 46 := by change (Box.whole (46:ℤ)).Holds 46; norm_num [Box.Holds,Box.whole,Box.point]
  have hM₀ : M.Holds (m:ℝ) := nat_holds m
  have hM₁ : (Box.whole (m-1)).Holds (m-1:ℝ) := by
    simpa only [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] using nat_holds (m-1)
  have hM₂ : (Box.whole (m-2)).Holds (m-2:ℝ) := by
    simpa only [Nat.cast_sub hm,Nat.cast_ofNat] using nat_holds (m-2)
  have hB (j : ℕ) : (B j).Holds (b.B j) := fixedTentMoment_holds ht hc' ht₀ j
  have hC : C.Holds b.C := fixedTentSquare_holds ht hc' ht₀ hT₂
  have hT' (j : ℕ) : (T j).Holds (b.D j 0) := fixedTiltMoment_holds hBox ht hc' h₀ hT j
  have hP' (j : ℕ) : (P j).Holds (b.D j 1) := fixedTiltMoment_holds hBox ht hc' h₁ hP j
  have hU'' (j : ℕ) : (U j).Holds (b.D j (-1)) := fixedTiltMoment_holds hBox ht hc' h₁.neg hU j
  have hOdd (j : ℕ) : (P j-U j).Holds (b.oddD j 1) := (hP' j).sub (hU'' j)
  have hEven (j : ℕ) : (P j+U j).Holds (b.evenD j 1) := (hP' j).add (hU'' j)
  have hQ : q.Holds qR := h₁.sub (hPath.scoreRadius.power 2)
  have hImin : f.lowerInformation.Holds K.lowerInformation := h₂.mul (hT' 2)
  let Imax := P 2+U 2+p.dMax.power 2*B 0+2*p.dMax*p.kMax*B 1+p.kMax.power 2*C
  have hImax : Imax.Holds K.upperInformation := by
    have h := (((hEven 2).add ((hPath.dMax.power 2).mul (hB 0))).add
      (((h₂.mul hPath.dMax).mul hPath.kMax).mul (hB 1))).add ((hPath.kMax.power 2).mul hC)
    simpa only [K,TailBridge.projectedFixedMomentConstants,TailBridge.info,TailBridge.corrInfo,div_one,add_assoc] using h
  let R := p.dMax+(p.kMax*t).divNat 4
  have hR := hPath.dMax.add ((hPath.kMax.mul ht).divNat (by decide : 0 < 4))
  have hI3 : (P 3-U 3+R.power 3).Holds K.thirdMoment := (hOdd 3).add (hR.power 3)
  have hI4 : (P 4+U 4+R.power 4).Holds K.fourthMoment := (hEven 4).add (hR.power 4)
  have hY := hM₀.mul ((hOdd 1).add (((hPath.k.power 2).mul hC).div hQ hq))
  have hA1 := (hBox.mul (hOdd 1)).add (hPath.spatialRadius.mul
    ((hPath.dMax.mul (hB 0)).add (hPath.kMax.mul (hB 1))))
  have hA2 := ((ht.add hBox).mul hImax).add ((hEven 3).div hBox hh₀)
  have hX := ((((hPath.dMax.mul (hB 2)).add ((ht.power 2).mul (hOdd 1))).add
    (((h₂.mul ht).mul (hOdd 2)).div hBox hh₀)).add ((hOdd 3).div (hBox.power 2) hH₂)).divNat
      (by decide : 0 < 2)
  have hX' : _root_.V8.RealModel.QuadCheck.Box.Holds _ b.projectedVelocityCovarianceBound := hX
  have hV := fixedVelocityAt_holds ht hc' hBox hPath.dMax hPath.kMax (hU'' 1) (hP' 1)
    ht₀ hc₀ hP0 hPrior.lowCutoff.le hTbound hMP (fun i hi => hSP ⟨i,hi⟩)
  have hV0 : 0 ≤ b.projectedVelocityBound := (integral_nonneg fun _ => sq_nonneg _).trans (hM.vel 0 (by norm_num))
  have hW := (((h₂.sub hc').add (hBox.power 2)).mul hV).add
    (((hBox.mul (hV.sqrt hV0)).add hX').power 2)
  have h32 : (frac 32 27).Holds (32/27:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 32 (by decide : 0 < 27)
  have h64 : (frac 64 27).Holds (64/27:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 64 (by decide : 0 < 27)
  have h32' : (frac 3 2).Holds (3/2:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 3 (by decide : 0 < 2)
  have hZ := (hY.add (hI3.div hImin hIm)).add (h32'.mul
    (((hM₀.mul hImax).add ((hI4.add ((h₂.mul hY).mul hI3)).div hImin hIm)).add (hY.power 2)))
  have hZ' : _root_.V8.RealModel.QuadCheck.Box.Holds _ (K.Z m) := hZ
  have hZnonneg : 0 ≤ K.Z m := by
    have hI0 := (integral_nonneg fun _ => sq_nonneg _).trans (hM.upper 0 (by norm_num))
    have hI3 := (abs_nonneg _).trans (hM.third 0 (by norm_num))
    have hI4 := (integral_nonneg fun _ => by positivity).trans (hM.fourth 0 (by norm_num))
    have hY0 := (abs_nonneg _).trans (hM.shift 0 (by norm_num))
    have hIpos := hM.positive
    unfold TailBridge.ProjectedMomentConstants.Z
    positivity
  have hExp := ((h₂.mul hZ').sqrt (mul_nonneg (by norm_num) hZnonneg)).pdf.div h₀.pdf hP0
  rw [← exp_neg_eq_pdf_quotient hZnonneg] at hExp
  have hΔ : f.curvatureGap.Holds (K.Δ m) := ((hImin.mul hExp).sub (h32.mul hW))
  have hRatio : f.curvatureRatio.Holds (K.Δ m/K.lowerInformation) := hΔ.div hImin hIm
  have hErr1 := ((h64.mul hA1).add (h₁₀.mul hA2)).mul
    ((hM₀.mul hV).sqrt (mul_nonneg (Nat.cast_nonneg _) hV0))
  have hB1 := (h₁₀.mul hA1).add (h₄₆.mul hA2)
  have hErr2 := ((((hB1.power 2).mul hM₀).mul hV).mul hImax).div (h₄.mul hΔ) hGap4
  have he := (((hPath.dMax.add
    (((hPath.kMax.sub hPath.k).mul ht).divNat (by decide : 0 < 4))).add
    (hPath.scoreRadius.mul (hPath.dMax.add hPath.scoreRadius))).add
    ((hPath.scoreRadius.power 3).div hQ hq))
  have hErr : f.error.Holds (K.error m b.projectedScoreError) :=
    (hErr1.add hErr2).add ((h32.mul hM₀).mul (he.power 2))
  have hAlpha' : f.affinityLower.Holds b.projectedAffinityLower :=
    ((h₁.sub (hEven 0)).add (h₂.mul (hT' 0))).sub
      (((hPath.k.power 2).mul hC).div (h₂.sub (hPath.scoreRadius.power 2)) haDen)
  have hq₂ := hQ.power 2
  have hz₁ := ((h₂.mul (hT' 2)).add (((hPath.k.power 2).mul hC).div hq₂ hq2)).div hAlpha' hAlpha
  have hz₂ := ((h₂.mul (hT' 4)).add ((hPath.scoreRadius.power 4).div (hQ.power 4) hq4)).div hAlpha' hAlpha
  have hz₃ := ((h₂.mul (hT' 6)).add ((hPath.scoreRadius.power 6).div (hQ.power 6) hq6)).div hAlpha' hAlpha
  have hz₁' : _root_.V8.RealModel.QuadCheck.Box.Holds _ b.projectedGeometricSecondUpper := hz₁
  have hz₂' : _root_.V8.RealModel.QuadCheck.Box.Holds _ (b.projectedGeometricEvenUpper 2) := hz₂
  have hz₃' : _root_.V8.RealModel.QuadCheck.Box.Holds _ (b.projectedGeometricEvenUpper 3) := hz₃
  have hU₂ := hM₀.mul hz₁'
  have hL₄ := ((h₂.mul hM₀).mul (hT' 4)).add
    ((((h₃.mul hM₀).mul hM₁).mul ((h₂.mul (hT' 2)).power 2)))
  have hU₆ := ((hM₀.mul hz₃').add ((((h₁₅.mul hM₀).mul hM₁).mul hz₁').mul hz₂')).add
    (((((h₁₅.mul hM₀).mul hM₁).mul hM₂).mul (hz₁'.power 3)))
  have hBracket' : f.coordinateBracket.Holds (b.projectedCoordinateBracket m) :=
    (h₁.sub (hU₂.divNat (by decide : 0 < 2))).add
      ((h₅.mul (hL₄.power 2)).div ((h₂₄.mul hL₄).add (h₁₀.mul hU₆)) hBden)
  have hBayes : f.bayesLower.Holds (b.projectedCoordinateRiskLower m) :=
    (hAlpha'.power m).mul hBracket'
  have hRisk := (hBox.power 2).mul (hBayes.sub hErr)
  exact ⟨b,hPrior,hImin,hRatio,hΔ,hAlpha',hBracket',hBayes,hErr,hRisk⟩

theorem fixedRow_lower_fraction {N m H L D : ℕ} (hm : m ≤ N)
    (hp : FixedPriorChecks H) (hn : FixedRiskChecks m H) (hD : 0 < D)
    (hL : (frac L D).hi < (fixedRowEvaluate m H).riskLower.lo) :
    (L:ℝ)/D < fixedMinimax N m (1/2) := by
  obtain ⟨b,hP,h⟩ := fixedRowEvaluate_holds hp hn
  have hC : (frac L D).Holds ((L:ℝ)/D) := by
    simpa only [Int.cast_natCast] using frac_holds ((L:ℤ)) hD
  rcases hn with ⟨hm',_,_,_,_,_,_,_,_,_,_,hGap,_,hAlpha,_,hBracket⟩
  have hBr : 0 ≤ b.projectedCoordinateBracket m := by
    have h₀ : (0:ℝ) ≤ (fixedRowEvaluate m H).coordinateBracket.lo := by exact_mod_cast hBracket
    by_contra! hneg
    exact not_lt_of_ge (h₀.trans h.coordinateBracket.1)
      (mul_neg_of_neg_of_pos hneg grid_pos)
  exact (hC.lt h.riskLower hL).trans_le
    (TailBridge.projected_fixed_bayes_lower (b := b) hm hm' hP.belowCutoff.le hP.lowCutoff.le hP.width
      hP.scale hP.central.le hP.spatial.le hP.flux.le hP.scoreSmall
      (h.curvatureGap.positive hGap) (h.affinityLower.positive hAlpha) hBr)

theorem fixedRow_lower {N m H L : ℕ} (hm : m ≤ N)
    (hp : FixedPriorChecks H) (hn : FixedRiskChecks m H)
    (hL : (frac L 1000000).hi < (fixedRowEvaluate m H).riskLower.lo) :
    (L:ℝ)/1000000 < fixedMinimax N m (1/2) := by
  simpa only [Nat.cast_ofNat] using fixedRow_lower_fraction hm hp hn (by decide : 0 < 1000000) hL

theorem fixedRow_analytic_bounds {m H J K A B : ℕ} (hp : FixedPriorChecks H) (hn : FixedRiskChecks m H)
    (hK : 0 < K) (hB : 0 < B)
    (hBayes : (frac J K).hi < (fixedRowEvaluate m H).bayesLower.lo)
    (hError : (fixedRowEvaluate m H).error.hi < (frac A B).lo)
    (hCurvature : (frac 149 1000).hi < (fixedRowEvaluate m H).curvatureRatio.lo) :
    ∃ b : TailBridge, FixedPriorProperties H b ∧
      (J:ℝ)/K < b.projectedIndividualRisk (b.projectedIndividualAction : (Fin m → ℝ) → ℝ) ∧
      (b.projectedFixedMomentConstants m).error m b.projectedScoreError < (A:ℝ)/B ∧
      (149:ℝ)/1000 < (b.projectedFixedMomentConstants m).Δ m/
        (b.projectedFixedMomentConstants m).lowerInformation := by
  obtain ⟨b,hP,h⟩ := fixedRowEvaluate_holds hp hn
  rcases hn with ⟨hm,_,_,_,_,_,_,_,_,_,_,_,_,hAlpha,_,hBracket⟩
  have hBr : 0 ≤ b.projectedCoordinateBracket m := by
    have h₀ : (0:ℝ) ≤ (fixedRowEvaluate m H).coordinateBracket.lo := by exact_mod_cast hBracket
    by_contra! hneg
    exact not_lt_of_ge (h₀.trans h.coordinateBracket.1) (mul_neg_of_neg_of_pos hneg grid_pos)
  have hSafe := b.safe_of_positive hP.central.le hP.spatial.le
  have hLower := hSafe.projected_individual_risk_lower hm hP.scoreSmall
    (h.affinityLower.positive hAlpha) hBr
  have h1 := (frac_holds ((J:ℤ)) hK).lt h.bayesLower hBayes
  have h2 := h.error.lt (frac_holds ((A:ℤ)) hB) hError
  have hc : (frac 149 1000).Holds (149/1000:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 149 (by decide : 0 < 1000)
  exact ⟨b,hP,(by simpa only [Int.cast_natCast] using h1.trans_le hLower),
    (by simpa only [Int.cast_natCast] using h2),hc.lt h.curvatureRatio hCurvature⟩

end V8.RealModel.QuadCheck

