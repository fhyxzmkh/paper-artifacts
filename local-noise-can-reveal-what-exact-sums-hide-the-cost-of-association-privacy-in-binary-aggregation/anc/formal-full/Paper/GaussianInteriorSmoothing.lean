import Paper.GaussianMomentBody
import Paper.GaussianSmoothing
import Paper.NormalTools

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Polynomial ProbabilityTheory
open scoped Polynomial NNReal RealInnerProductSpace

theorem gaussian_hermite_centered (j : ℕ) (hj : 0 < j) :
    (∫ x, (realHermitePolynomial j).eval x ∂standardGaussian) = 0 := by
  simp only [← hermiteEval_eq_realHermitePolynomial]
  exact (integral_hermiteEval_gaussian_shift j 0).trans (zero_pow hj.ne')

theorem gaussianMomentCapacity_pos_and_isGreatest {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R) :
    0 < gaussianMomentCapacity k R ∧
      IsGreatest (momentCurveGains (gaussianMomentBody k R)) (gaussianMomentCapacity k R) :=
  gaussianMomentCapacity_pos_and_isGreatest_of_centered hk hR (fun j => gaussian_hermite_centered _ (by omega))

noncomputable def gaussianSmoothedWeight (c : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, w (c*x+Real.sqrt (1-c^2)*y) ∂standardGaussian

theorem measurable_gaussianSmoothedWeight (c : ℝ) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (gaussianSmoothedWeight c w) := by
  let G (p : ℝ × ℝ) := w (c*p.1+Real.sqrt (1-c^2)*p.2)
  have hG : Measurable G := hw.comp (by fun_prop)
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

private theorem gaussianSmoothedWeight_strict {c R : ℝ} (hc : 0 < 1-c^2) {w : ℝ → ℝ}
    (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (1 : ℝ) R)
    (hn₁ : ¬ w =ᵐ[standardGaussian] (fun _ => 1))
    (hnR : ¬ w =ᵐ[standardGaussian] (fun _ => R)) (x : ℝ) :
    gaussianSmoothedWeight c w x ∈ Ioo (1 : ℝ) R := by
  let s := Real.sqrt (1-c^2)
  let v : ℝ≥0 := ⟨1-c^2,hc.le⟩
  have hv : v ≠ 0 := by
    intro hz
    have he : (v : ℝ) = 0 := by simp [hz]
    exact hc.ne' he
  have hb' : s^2 = (v : ℝ) := Real.sq_sqrt hc.le
  have hMap : standardGaussian.map (fun y => c*x+s*y) = gaussianReal (c*x) v := by
    rw [show (fun y => c*x+s*y) = (fun z => c*x+z) ∘ (fun y => s*y) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,gaussianReal_map_const_add]
    have hv' : NNReal.mk (s^2) (sq_nonneg s) = v := NNReal.eq hb'
    rw [mul_one,mul_zero,zero_add,hv']
  have hAc : standardGaussian ≪ gaussianReal (c*x) v :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans (gaussianReal_absolutelyContinuous' (c*x) hv)
  have hn₁' : ¬ w =ᵐ[gaussianReal (c*x) v] (fun _ => 1) := fun h => hn₁ (hAc.ae_eq h)
  have hnR' : ¬ w =ᵐ[gaussianReal (c*x) v] (fun _ => R) := fun h => hnR (hAc.ae_eq h)
  unfold gaussianSmoothedWeight
  change (∫ y, w (c*x+s*y) ∂standardGaussian) ∈ _
  rw [← integral_map (show Measurable (fun y : ℝ => c*x+s*y) by fun_prop).aemeasurable hw.aestronglyMeasurable,hMap]
  exact strict_integral_of_weight_bounds hw hb hn₁' hnR'

theorem integral_gaussianSmoothedWeight_hermite (n : ℕ) {c R : ℝ} (hc : 0 ≤ 1-c^2)
    {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (1 : ℝ) R) :
    (∫ x, hermiteEval n x*gaussianSmoothedWeight c w x ∂standardGaussian) =
      c^n*(∫ x, hermiteEval n x*w x ∂standardGaussian) := by
  let s := Real.sqrt (1-c^2)
  let φ (p : ℝ × ℝ) := (p.1,c*p.1+s*p.2)
  let ψ (p : ℝ × ℝ) := (c*p.1+s*p.2,p.1)
  let F (p : ℝ × ℝ) := hermiteEval n p.1*w p.2
  let γ := standardGaussian
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hF : Measurable F := ((continuous_hermiteEval n).measurable.comp measurable_fst).mul (hw.comp measurable_snd)
  have hs : c^2+s^2 = 1 := by unfold s; rw [Real.sq_sqrt hc]; ring
  have hRev : (γ.prod γ).map φ = (γ.prod γ).map ψ :=
    standardGaussian_pair_smoothing_reversible c s hs
  have hH : Integrable (hermiteEval n) γ := by
    rw [show hermiteEval n = (fun x => (realHermitePolynomial n).eval x) from
      funext (hermiteEval_eq_realHermitePolynomial n)]
    exact polynomialEval_integrable_gaussian (realHermitePolynomial n) 0 1
  have hBound : ∀ᵐ p : ℝ × ℝ ∂γ.prod γ, ‖w (c*p.1+s*p.2)‖ ≤ R :=
    Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb _).1)]
      exact (hb _).2
  have hP : Integrable (F ∘ φ) (γ.prod γ) :=
    (hH.comp_fst γ).mul_bdd (hw.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => c*p.1+s*p.2))).aestronglyMeasurable hBound
  have hQ : Integrable (F ∘ ψ) (γ.prod γ) := by
    apply (integrable_map_measure hF.aestronglyMeasurable hψ.aemeasurable).mp
    rw [← hRev]
    exact (integrable_map_measure hF.aestronglyMeasurable hφ.aemeasurable).mpr hP
  calc
    _ = ∫ p, F (φ p) ∂γ.prod γ := by
      rw [integral_prod (fun p => F (φ p)) hP]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp [F,φ,gaussianSmoothedWeight,← integral_const_mul,s,γ]
    _ = ∫ p, F p ∂(γ.prod γ).map φ := (integral_map hφ.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(γ.prod γ).map ψ := by rw [hRev]
    _ = ∫ p, F (ψ p) ∂γ.prod γ := integral_map hψ.aemeasurable hF.aestronglyMeasurable
    _ = _ := by
      rw [integral_prod (fun p => F (ψ p)) hQ,← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (∫ y, hermiteEval n (c*x+s*y)*w x ∂γ) = c^n*(hermiteEval n x*w x)
        rw [integral_mul_const]
        rw [show (∫ y, hermiteEval n (c*x+s*y) ∂γ) = c^n*hermiteEval n x from
          integral_hermiteEval_gaussian_smoothing n x c hc]
        ring

theorem integral_gaussianSmoothedWeight {c R : ℝ} (hc : 0 ≤ 1-c^2)
    {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (1 : ℝ) R) :
    (∫ x, gaussianSmoothedWeight c w x ∂standardGaussian) = ∫ x, w x ∂standardGaussian := by
  simpa [hermiteEval,Polynomial.hermite_zero] using integral_gaussianSmoothedWeight_hermite 0 hc hw hb

theorem gaussianMomentCurve_interior_of_lt_capacity {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 1 < R)
    {m : ℝ} (hm : 0 < m) (hM : m < gaussianMomentCapacity k R) :
    hermiteMomentCurve k m ∈ interior (gaussianMomentBody k R) := by
  let M := gaussianMomentCapacity k R
  let c := m/M
  have hM₀ : 0 < M := hm.trans hM
  have hc : 0 < c := div_pos hm hM₀
  have hc₁ : c < 1 := (div_lt_one hM₀).mpr hM
  have hc' : 0 < 1-c^2 := by nlinarith [mul_pos hc (sub_pos.mpr hc₁)]
  have hgreat := (gaussianMomentCapacity_pos_and_isGreatest hk hR).2
  obtain ⟨w,hw,hb,hMom⟩ := (mem_gaussianMomentBody_iff hR.le (hermiteMomentCurve k M)).mp hgreat.1.2
  have hnot (r : ℝ) : ¬ w =ᵐ[standardGaussian] (fun _ => r) := by
    intro h
    let j : Fin k := ⟨0,hk⟩
    have hzero : (∫ x, (realHermitePolynomial 1).eval x*w x ∂standardGaussian) = 0 := by
      rw [integral_congr_ae (h.mono fun x hx => congrArg ((realHermitePolynomial 1).eval x * ·) hx),
        integral_mul_const,gaussian_hermite_centered 1 (by norm_num),zero_mul]
    have hj := hMom j
    simp [hermiteMomentCurve,j,hzero] at hj
    exact hM₀.ne' hj
  let w' := gaussianSmoothedWeight c w
  have hw' := measurable_gaussianSmoothedWeight c hw
  have hb' (x : ℝ) : w' x ∈ Ioo (1 : ℝ) R :=
    gaussianSmoothedWeight_strict hc' hw hb (hnot 1) (hnot R) x
  have hLp : MemLp w' 2 standardGaussian :=
    MemLp.of_bound hw'.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hb' x).1.le)]
      exact (hb' x).2.le)
  let W := hLp.toLp w'
  have hW : ∀ᵐ x ∂standardGaussian, 1 < W x ∧ W x < R := hLp.coeFn_toLp.mono fun x hx => by
    rw [show W x = w' x from hx]
    exact hb' x
  have he : l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) W =
      hermiteMomentCurve k m := by
    funext j
    rw [l2MomentVector_eq_integrals,integral_congr_ae hLp.coeFn_toLp]
    have hn : (∫ x, gaussianHermiteL2 (j.val+1) x*W x ∂standardGaussian) =
        ∫ x, hermiteEval (j.val+1) x*w' x ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp,gaussianHermiteL2_ae (j.val+1)] with x hx hy
      rw [show W x = w' x from hx,hy,hermiteEval_eq_realHermitePolynomial]
    rw [hn,integral_gaussianSmoothedWeight_hermite _ hc'.le hw hb,integral_gaussianSmoothedWeight hc'.le hw hb]
    simp only [hermiteEval_eq_realHermitePolynomial, mul_div_assoc, ← hMom j,hermiteMomentCurve,← mul_pow]
    unfold c
    rw [div_mul_cancel₀ _ hM₀.ne']
  rw [← he]
  exact gaussianMomentVector_mem_interior hR.le W hW

end Paper

