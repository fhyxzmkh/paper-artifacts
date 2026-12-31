import V8Math.ProjectedBayesAux
import V8Math.ProjectedMomentEnvelopes


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 460000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedAffinityLower (b : TailBridge) :=
  1-b.evenD 0 1+2*b.D 0 0-b.k 1^2*b.C/(2-b.projectedScoreCentralRadius^2)

theorem Safe.projected_geom_le_average {b : TailBridge} {l : ℝ} (hs : b.Safe l) (x : ℝ) :
    b.projectedGeometricDensity x ≤ (b.pdf 1 x+b.pdf (-1) x)/2 := by
  have hp := hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) x
  have hq := hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) x
  rw [projectedGeometricDensity,sqrt_mul hp.le]
  nlinarith only [sq_nonneg (√(b.pdf 1 x)-√(b.pdf (-1) x)),sq_sqrt hp.le,sq_sqrt hq.le]

theorem Safe.projected_affinity_le_one {b : TailBridge} {l : ℝ} (hs : b.Safe l) :
    b.projectedAffinity ≤ 1 := by
  let _ := hs.prob (a := 1) (by norm_num)
  let _ := hs.prob (a := -1) (by norm_num)
  have h₀ := b.pdf_int 1
  have h₁ := b.pdf_int (-1)
  have h := integral_mono hs.projected_geometric_density_integrable ((h₀.add h₁).div_const 2)
    hs.projected_geom_le_average
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_add h₀ h₁,density_norm (hs.density (a := 1) (by norm_num)),
    density_norm (hs.density (a := -1) (by norm_num))] at h
  simpa only [projectedAffinity,show (1+1:ℝ)/2 = 1 by norm_num] using h

theorem projected_C_density (b : TailBridge) :
    b.C = b.c*(∫ x, x^2*b.tent x^2*phi x) := by
  unfold C
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  rfl

private theorem Safe.projected_pdf_central_mass {b : TailBridge} {l a : ℝ}
    (hs : b.Safe l) (ha : |a| ≤ 1) :
    (∫ x in Icc (-b.t) b.t, b.pdf a x) = 1-b.evenD 0 a := by
  let _ := hs.prob ha
  have hr : (∫ x in Ioi b.t, b.pdf a x) = b.D 0 a := by
    simpa only [pow_zero,one_mul] using hs.score_upper ha 0
  have hl : (∫ x in Ioi b.t, b.pdf (-a) x) = b.D 0 (-a) := by
    simpa only [pow_zero,one_mul] using hs.score_upper (a := -a) (by rwa [abs_neg]) 0
  have h := b.central_split (b.pdf_int a)
  simp only [b.pdf_neg,hr,hl,density_norm (hs.density ha)] at h
  unfold evenD
  linarith only [h]

private theorem projected_sqrt_loss {r z : ℝ} (hr : |r| ≤ z) (hz : z < 1) :
    1-√(1-r^2) ≤ r^2/(2-z^2) := by
  have hz₀ := (abs_nonneg _).trans hr
  have hR : r^2 ≤ z^2 := by rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hz₁ : z^2 < 1 := (sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz₀])
  have hs : 0 ≤ 1-r^2 := by linarith only [hR,hz₁]
  have h₀ := sq_sqrt hs
  have hS : 1-r^2 ≤ √(1-r^2) := by
    have hle : 1-r^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hU := sqrt_le_sqrt hle
    rw [sqrt_one] at hU
    have hProd := mul_le_of_le_one_right (sqrt_nonneg (1-r^2)) hU
    nlinarith only [h₀,hProd]
  have hF : 1-√(1-r^2) = r^2/(1+√(1-r^2)) := by
    apply (eq_div_iff (by positivity)).mpr
    nlinarith only [h₀]
  rw [hF]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hz₁]) (by linarith only [hR,hS])

/-- Lower Hellinger affinity of the two calibrated endpoint laws, with the exact central loss. -/
theorem Safe.projected_affinity_lower {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) : b.projectedAffinityLower ≤ b.projectedAffinity := by
  let C := Icc (-b.t) b.t
  let A (x : ℝ) := b.projectedCenterFactor x
  let r (x : ℝ) := b.projectedCenterRatio x
  let z := b.projectedScoreCentralRadius
  let G := b.projectedGeometricDensity
  let M (x : ℝ) := (b.pdf 1 x+b.pdf (-1) x)/2
  let E (x : ℝ) := (b.k 1^2/(2-z^2))*b.c*(x^2*b.tent x^2*phi x)
  have h₀ := b.pdf_int 1
  have h₁ := b.pdf_int (-1)
  have hG := hs.projected_geometric_density_integrable
  have hM : Integrable M := (h₀.add h₁).div_const _
  have hE : Integrable E := by
    have hi : Integrable (fun x => x^2*b.tent x^2*phi x) := by
      simpa only [sq_abs] using gaussian_integrable_density (b.tent_integrable 2 2)
    exact hi.const_mul _
  have hz₀ : 0 ≤ z := (abs_nonneg _).trans (hs.projected_center_ratio_bound 0)
  have hz₁ : z^2 < 1 := (sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz₀])
  have hpZ : 0 < 2-z^2 := by linarith only [hz₁]
  have hPoint (x : ℝ) (hx : x ∈ C) : M x-G x ≤ E x := by
    have hx' : |x| ≤ b.t := abs_le.mpr hx
    obtain ⟨hP,hN⟩ := hs.projected_center_pdf_endpoints hx'
    have hA := hs.projected_center_factor_lower x
    have hA' : 0 < A x := zero_lt_one.trans_le hA
    have hGeom := hs.projected_geometric_density_center hx'
    have hMean : M x = b.c*phi x*A x := by
      unfold M A
      rw [hP,hN]
      ring
    have hLoss := projected_sqrt_loss (hs.projected_center_ratio_bound x) hz
    have hFact : 0 ≤ b.c*phi x*A x := mul_nonneg (mul_nonneg b.cp.le (phi_pos x).le) hA'.le
    have hP₀ : M x-G x = b.c*phi x*A x*(1-√(1-(r x)^2)) := by
      unfold G
      rw [hMean,hGeom]
      unfold A r
      ring
    rw [hP₀]
    apply (mul_le_mul_of_nonneg_left hLoss hFact).trans
    have hNorm : (r x)^2 = b.k 1^2*x^2*b.tent x^2/(A x)^2 := by
      unfold r A projectedCenterRatio
      rw [div_pow,mul_pow,mul_pow]
    rw [hNorm]
    have hEq : b.c*phi x*A x*(b.k 1^2*x^2*b.tent x^2/(A x)^2/(2-z^2)) = E x/(A x) := by
      unfold E
      field_simp [hA'.ne',hpZ.ne']
    rw [hEq]
    exact div_le_self (by unfold E; have := b.cp; have := phi_pos x; positivity) hA
  have hInt := setIntegral_mono_on (hM.sub hG).integrableOn hE.integrableOn measurableSet_Icc hPoint
  simp only [Pi.sub_apply] at hInt
  rw [integral_sub hM.integrableOn hG.integrableOn] at hInt
  have hCE := setIntegral_le_integral (μ := volume) (s := C) hE (ae_of_all _ fun x => by
    unfold E
    have := b.cp
    have := phi_pos x
    positivity)
  have hE' : (∫ x, E x) = b.k 1^2*b.C/(2-z^2) := by
    unfold E
    rw [integral_const_mul,b.projected_C_density]
    ring
  rw [hE'] at hCE
  have hMean : (∫ x in C, M x) = 1-b.evenD 0 1 := by
    unfold M
    rw [integral_div,integral_add h₀.integrableOn h₁.integrableOn,
      hs.projected_pdf_central_mass (a := 1) (by norm_num),
      hs.projected_pdf_central_mass (a := -1) (by norm_num)]
    simp only [evenD,neg_neg]
    ring
  have hTail : (∫ x in Ioi b.t, G x) = b.D 0 0 := by
    rw [b.std_moment]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change b.projectedGeometricDensity x = b.c*(b.factor 0 0 x*phi x)
    rw [b.projected_geometric_density_tail (mem_Ioi.mp hx).le,factor]
    simp
  have hSplit := b.central_split hG
  simp only [b.projected_geometric_density_even] at hSplit
  change b.projectedAffinity = (∫ x in C, G x)+((∫ x in Ioi b.t, G x)+(∫ x in Ioi b.t, G x)) at hSplit
  rw [hTail] at hSplit
  rw [projectedAffinityLower,hSplit]
  linarith only [hInt,hCE,hMean]

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.TailBridge
noncomputable section

theorem Safe.projected_geometric_density_rep {b : TailBridge} {l : ℝ} (hs : b.Safe l) :
    ProjectedDensity id b.projectedGeometricLaw volume
      (fun x => b.projectedGeometricDensity x/b.projectedAffinity) :=
  ⟨b.projected_geometric_density_continuous.measurable.div_const _,
    fun _ => div_nonneg (sqrt_nonneg _) hs.projected_affinity_pos.le,
    by rw [Measure.map_id,projectedGeometricLaw]⟩

theorem Safe.projected_log_geometric_int {b : TailBridge} {l : ℝ} (hs : b.Safe l) (j : ℕ) :
    Integrable (fun x => b.projectedLogRatio x^j*b.projectedGeometricDensity x) := by
  obtain ⟨C,hC,hlog⟩ := hs.projected_log_ratio_growth
  let F (a x : ℝ) := (|x|^j+1)*b.pdf a x
  have hi (a : ℝ) (ha : |a| ≤ 1) : Integrable (F a) := by
    let _ := hs.prob ha
    have hm : Measurable (fun x : ℝ => |x|^j+1) := (continuous_abs.pow j |>.add continuous_const).measurable
    apply hs.real_int ha hm
    have hup : Integrable (fun x : ℝ => |x|^j) (b.law a) := by
      simpa only [abs_pow] using (hs.power_int ha j).abs
    exact hup.add (integrable_const _)
  have hI : Integrable (fun x => (2*C)^j*((F 1 x+F (-1) x)/2)) :=
    (((hi 1 (by norm_num)).add (hi (-1) (by norm_num))).div_const _).const_mul _
  apply hI.mono' (((hs.projected_log_ratio_continuous.pow j).mul
    b.projected_geometric_density_continuous).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  have hp : |x|+1 ≤ 2*max |x| (1:ℝ) := by linarith only [le_max_left |x| (1:ℝ),le_max_right |x| (1:ℝ)]
  have hg : |b.projectedLogRatio x|^j ≤ (2*C)^j*(|x|^j+1) := by
    have h₀ := (hlog x).trans (mul_le_mul_of_nonneg_left hp hC)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ j
    rw [show C*(2*max |x| (1:ℝ)) = (2*C)*max |x| (1:ℝ) by ring,mul_pow] at h₁
    apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (by norm_num) hC) j)
    rcases le_total |x| (1:ℝ) with hx|hx
    · rw [max_eq_right hx,one_pow]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left hx]
      exact le_add_of_nonneg_right zero_le_one
  rw [Real.norm_eq_abs]
  change |b.projectedLogRatio x^j*b.projectedGeometricDensity x| ≤ _
  have hGeo0 : 0 ≤ b.projectedGeometricDensity x := sqrt_nonneg _
  rw [abs_mul,abs_pow,abs_of_nonneg hGeo0]
  have h₀ : 0 ≤ (2*C)^j*(|x|^j+1) := by positivity
  apply (mul_le_mul hg (hs.projected_geom_le_average x) hGeo0 h₀).trans_eq
  unfold F
  ring

theorem Safe.projected_geometric_score_power_int {b : TailBridge} {l : ℝ}
    (hs : b.Safe l) (j : ℕ) : Integrable (fun x => b.projectedLogRatio x^j) b.projectedGeometricLaw := by
  unfold projectedGeometricLaw
  rw [integrable_withDensity_iff
    ((b.projected_geometric_density_continuous.measurable.div_const _).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h (x : ℝ) : (ENNReal.ofReal (b.projectedGeometricDensity x/b.projectedAffinity)).toReal =
      b.projectedGeometricDensity x/b.projectedAffinity :=
    ENNReal.toReal_ofReal (div_nonneg (sqrt_nonneg _) hs.projected_affinity_pos.le)
  change Integrable (fun x => b.projectedLogRatio x^j*
    (ENNReal.ofReal (b.projectedGeometricDensity x/b.projectedAffinity)).toReal)
  simp_rw [h]
  have he (x : ℝ) : b.projectedLogRatio x^j*(b.projectedGeometricDensity x/b.projectedAffinity) =
      (b.projectedLogRatio x^j*b.projectedGeometricDensity x)/b.projectedAffinity := by ring
  simp_rw [he]
  exact (hs.projected_log_geometric_int j).div_const _

theorem Safe.projected_geometric_score_six_lp {b : TailBridge} {l : ℝ} (hs : b.Safe l) :
    MemLp b.projectedLogRatio 6 b.projectedGeometricLaw := by
  apply (integrable_norm_rpow_iff hs.projected_log_ratio_continuous.measurable.aestronglyMeasurable
    (by norm_num : (6:ENNReal) ≠ 0) (by norm_num : (6:ENNReal) ≠ ⊤)).mp
  have hi : Integrable (fun x => |b.projectedLogRatio x|^(6:ℕ)) b.projectedGeometricLaw := by
    simpa only [abs_pow] using (hs.projected_geometric_score_power_int 6).abs
  have he (x : ℝ) : ‖b.projectedLogRatio x‖^(6:ENNReal).toReal = |b.projectedLogRatio x|^(6:ℕ) := by
    have hExp : (6:ENNReal).toReal = ((6:ℕ):ℝ) := by norm_num
    rw [Real.norm_eq_abs,hExp,Real.rpow_natCast]
  simp_rw [he]
  exact hi

theorem Safe.projected_geometric_moment_eq {b : TailBridge} {l : ℝ} (hs : b.Safe l) (j : ℕ) :
    (∫ x, b.projectedLogRatio x^j ∂b.projectedGeometricLaw) =
      (∫ x, b.projectedLogRatio x^j*b.projectedGeometricDensity x)/b.projectedAffinity := by
  have hm : Measurable (fun x => b.projectedLogRatio x^j) :=
    hs.projected_log_ratio_continuous.measurable.pow_const _
  have h := hs.projected_geometric_density_rep.expect measurable_id hm
  simp only [id_eq] at h
  rw [h]
  simp_rw [← mul_div_assoc,integral_div]

theorem Safe.projected_geometric_odd_moment {b : TailBridge} {l : ℝ}
    (hs : b.Safe l) {j : ℕ} (hj : Odd j) :
    (∫ x, b.projectedLogRatio x^j ∂b.projectedGeometricLaw) = 0 := by
  rw [hs.projected_geometric_moment_eq j,pair_split (hs.projected_log_geometric_int j)]
  simp_rw [hs.projected_log_ratio_odd,b.projected_geometric_density_even,hj.neg_pow,neg_mul,integral_neg,
    add_neg_cancel,zero_div]

private theorem Safe.projected_geometric_tail_moment {b : TailBridge} (hs : b.Safe 1) (j : ℕ) :
    (∫ x in Ioi b.t, b.projectedLogRatio x^j*b.projectedGeometricDensity x) = b.D j 0 := by
  rw [b.std_moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change b.projectedLogRatio x^j*b.projectedGeometricDensity x = b.c*(b.factor j 0 x*phi x)
  have hxt := (mem_Ioi.mp hx).le
  have hx' : b.t ≤ |x| := hxt.trans (le_abs_self _)
  have h₀ : |(0:ℝ)| ≤ 1 := by norm_num
  rw [b.projected_geometric_density_tail hxt,← hs.projected_score_tail h₀ hx',hs.score_right h₀ hxt,factor,
    zero_mul,exp_zero,mul_one]
  ring

theorem Safe.projected_geometric_even_moment_eq {b : TailBridge} (hs : b.Safe 1) (j : ℕ) :
    (∫ x, b.projectedLogRatio x^(2*j) ∂b.projectedGeometricLaw) =
      ((∫ x in Icc (-b.t) b.t, b.projectedLogRatio x^(2*j)*b.projectedGeometricDensity x)+
        2*b.D (2*j) 0)/b.projectedAffinity := by
  rw [hs.projected_geometric_moment_eq,b.central_split (hs.projected_log_geometric_int (2*j))]
  have he (x : ℝ) : b.projectedLogRatio (-x)^(2*j)*b.projectedGeometricDensity (-x) =
      b.projectedLogRatio x^(2*j)*b.projectedGeometricDensity x := by
    rw [hs.projected_log_ratio_odd,b.projected_geometric_density_even,pow_mul,pow_mul,neg_sq]
  simp_rw [he,hs.projected_geometric_tail_moment]
  ring

theorem Safe.projected_geometric_even_moment_lower {b : TailBridge} (hs : b.Safe 1) (j : ℕ) :
    2*b.D (2*j) 0 ≤ ∫ x, b.projectedLogRatio x^(2*j) ∂b.projectedGeometricLaw := by
  rw [hs.projected_geometric_even_moment_eq]
  have h : 0 ≤ (∫ x in Icc (-b.t) b.t, b.projectedLogRatio x^(2*j)*b.projectedGeometricDensity x) := by
    apply integral_nonneg
    intro x
    change 0 ≤ b.projectedLogRatio x^(2*j)*b.projectedGeometricDensity x
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (sqrt_nonneg _)
  have hD : 0 ≤ 2*b.D (2*j) 0 := mul_nonneg (by norm_num) (b.D_nonneg _ _)
  exact (le_div_self hD hs.projected_affinity_pos hs.projected_affinity_le_one).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left h) hs.projected_affinity_pos.le)

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedGeometricSecondUpper (b : TailBridge) :=
  (2*b.D 2 0+b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2)^2)/b.projectedAffinityLower

def projectedGeometricEvenUpper (b : TailBridge) (j : ℕ) :=
  (2*b.D (2*j) 0+b.projectedScoreCentralRadius^(2*j)/(1-b.projectedScoreCentralRadius^2)^(2*j))/
    b.projectedAffinityLower

private theorem Safe.projected_geometric_center_second {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) :
    (∫ x in Icc (-b.t) b.t, b.projectedLogRatio x^2*b.projectedGeometricDensity x) ≤
      b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2)^2 := by
  let z := b.projectedScoreCentralRadius
  let q := 1-z^2
  let U (x : ℝ) := b.c*(b.k 1^2/q^2)*(x^2*b.tent x^2*phi x)
  have hz0 : 0 ≤ z := (abs_nonneg _).trans (hs.projected_center_ratio_bound 0)
  have hq : 0 < q := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz0]))
  have hiU : Integrable U := by
    have hi : Integrable (fun x => x^2*b.tent x^2*phi x) := by
      simpa only [sq_abs] using gaussian_integrable_density (b.tent_integrable 2 2)
    exact hi.const_mul _
  have hN (x : ℝ) : 0 ≤ U x := by
    unfold U
    exact mul_nonneg (mul_nonneg b.cp.le (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (phi_pos x).le)
  have h := setIntegral_mono_on (hs.projected_log_geometric_int 2).integrableOn
    hiU.integrableOn measurableSet_Icc fun x hx => by
      let A := b.projectedCenterFactor x
      let r := b.projectedCenterRatio x
      have hA : 1 ≤ A := hs.projected_center_factor_lower x
      have ha := zero_lt_one.trans_le hA
      have hL := hs.projected_artanh_center_bound hz (abs_le.mpr hx)
      have hB : b.projectedLogRatio x^2 ≤ (|r|/q)^2 := by
        have hS := pow_le_pow_left₀ (abs_nonneg _) hL 2
        simpa only [sq_abs] using hS
      have hGeo : b.projectedGeometricDensity x ≤ b.c*phi x*A := by
        rw [hs.projected_geometric_density_center (abs_le.mpr hx)]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg b.cp.le (phi_pos x).le) ha.le)
          (by simpa only [sqrt_one] using sqrt_le_sqrt (sub_le_self 1 (sq_nonneg r)))
      apply (mul_le_mul hB hGeo (sqrt_nonneg _) (sq_nonneg _)).trans
      have hEq : (|r|/q)^2*(b.c*phi x*A) = U x/A := by
        unfold r A projectedCenterRatio U
        rw [div_pow,sq_abs,div_pow,mul_pow,mul_pow]
        field_simp [ha.ne',hq.ne']
      rw [hEq]
      exact div_le_self (hN x) hA
  apply h.trans
  have hAll := setIntegral_le_integral (μ := volume) (s := Icc (-b.t) b.t) hiU (ae_of_all _ hN)
  apply hAll.trans_eq
  unfold U
  rw [integral_const_mul,b.projected_C_density]
  ring

theorem Safe.projected_geometric_second_upper {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) (hα : 0 < b.projectedAffinityLower) :
    (∫ x, b.projectedLogRatio x^2 ∂b.projectedGeometricLaw) ≤ b.projectedGeometricSecondUpper := by
  have hE := hs.projected_geometric_even_moment_eq 1
  norm_num at hE
  rw [hE,projectedGeometricSecondUpper]
  have hI := hs.projected_geometric_center_second hz
  have hp := hs.projected_affinity_pos
  apply (div_le_div_of_nonneg_right (add_le_add hI le_rfl) hp.le).trans
  rw [add_comm (b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2)^2)]
  have hC : 0 ≤ b.C := by
    rw [b.projected_C_density]
    exact mul_nonneg b.cp.le
      (integral_nonneg fun x => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (phi_pos x).le)
  have hN : 0 ≤ 2*b.D 2 0+b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2)^2 :=
    add_nonneg (mul_nonneg (by norm_num) (b.D_nonneg _ _)) (div_nonneg (mul_nonneg (sq_nonneg _) hC) (sq_nonneg _))
  exact div_le_div_of_nonneg_left hN hα (hs.projected_affinity_lower hz)

theorem Safe.projected_geometric_even_upper {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) (hα : 0 < b.projectedAffinityLower) (j : ℕ) :
    (∫ x, b.projectedLogRatio x^(2*j) ∂b.projectedGeometricLaw) ≤ b.projectedGeometricEvenUpper j := by
  let z := b.projectedScoreCentralRadius
  let q := 1-z^2
  let R := z^(2*j)/q^(2*j)
  have hz0 : 0 ≤ z := (abs_nonneg _).trans (hs.projected_center_ratio_bound 0)
  have hq : 0 < q := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz0]))
  have hR : 0 ≤ R := div_nonneg (pow_nonneg hz0 _) (pow_nonneg hq.le _)
  have hG := hs.projected_geometric_density_integrable
  have hpt (x : ℝ) (hx : x ∈ Icc (-b.t) b.t) :
      b.projectedLogRatio x^(2*j)*b.projectedGeometricDensity x ≤ R*b.projectedGeometricDensity x := by
    have hL := (hs.projected_artanh_center_bound hz (abs_le.mpr hx)).trans
      (div_le_div_of_nonneg_right (hs.projected_center_ratio_bound x) hq.le)
    have h := pow_le_pow_left₀ (abs_nonneg _) hL (2*j)
    unfold R
    rw [div_pow,show |b.projectedLogRatio x|^(2*j) = b.projectedLogRatio x^(2*j) by rw [pow_mul,pow_mul,sq_abs]] at h
    exact mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
  have h := setIntegral_mono_on (hs.projected_log_geometric_int (2*j)).integrableOn
    (hG.const_mul R).integrableOn measurableSet_Icc hpt
  rw [integral_const_mul] at h
  have hM : (∫ x in Icc (-b.t) b.t, b.projectedGeometricDensity x) ≤ 1 :=
    (setIntegral_le_integral hG (ae_of_all _ fun _ => sqrt_nonneg _)).trans hs.projected_affinity_le_one
  have hC := h.trans (mul_le_of_le_one_right hR hM)
  rw [hs.projected_geometric_even_moment_eq,projectedGeometricEvenUpper]
  have hA := hs.projected_affinity_pos
  apply (div_le_div_of_nonneg_right (add_le_add hC le_rfl) hA.le).trans
  rw [add_comm R]
  exact div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num) (b.D_nonneg _ _)) hR)
    hα (hs.projected_affinity_lower hz)

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

namespace V8.RealModel.TailBridge
noncomputable section

def projectedCoordinateSecondUpper (b : TailBridge) (m : ℕ) :=
  (m:ℝ)*b.projectedGeometricSecondUpper

def projectedCoordinateFourthLower (b : TailBridge) (m : ℕ) :=
  2*(m:ℝ)*b.D 4 0+3*(m:ℝ)*(m-1:ℝ)*(2*b.D 2 0)^2

def projectedCoordinateSixthUpper (b : TailBridge) (m : ℕ) :=
  (m:ℝ)*b.projectedGeometricEvenUpper 3+
    15*(m:ℝ)*(m-1:ℝ)*b.projectedGeometricSecondUpper*b.projectedGeometricEvenUpper 2+
    15*(m:ℝ)*(m-1:ℝ)*(m-2:ℝ)*b.projectedGeometricSecondUpper^3

def projectedCoordinateBracket (b : TailBridge) (m : ℕ) :=
  1-b.projectedCoordinateSecondUpper m/2+
    5*(b.projectedCoordinateFourthLower m)^2/
      (24*b.projectedCoordinateFourthLower m+10*b.projectedCoordinateSixthUpper m)

def projectedCoordinateRiskLower (b : TailBridge) (m : ℕ) :=
  b.projectedAffinityLower^m*b.projectedCoordinateBracket m

/-- The fixed independent coordinate experiment's certified Bayes risk lower bound. -/
theorem Safe.projected_individual_risk_lower {b : TailBridge} (hs : b.Safe 1)
    {m : ℕ} (hm : 2 ≤ m) (hz : b.projectedScoreCentralRadius < 1)
    (hα : 0 < b.projectedAffinityLower) (hBr : 0 ≤ b.projectedCoordinateBracket m) :
    b.projectedCoordinateRiskLower m ≤
      b.projectedIndividualRisk (b.projectedIndividualAction : (Fin m → ℝ) → ℝ) := by
  let P := b.projectedGeometricLaw
  let _ := hs.projected_geometric_prob
  let f := b.projectedLogRatio
  let Z (x : Fin m → ℝ) := ∑ i, f (x i)
  let v₂ := ∫ x, f x^2 ∂P
  let v₄ := ∫ x, f x^4 ∂P
  let v₆ := ∫ x, f x^6 ∂P
  let U₁ := b.projectedGeometricSecondUpper
  let U₂ := b.projectedGeometricEvenUpper 2
  let U₃ := b.projectedGeometricEvenUpper 3
  have h0 : (∫ x, f x ∂P) = 0 := by simpa only [pow_one] using hs.projected_geometric_odd_moment (j := 1) (by decide)
  have h3 : (∫ x, f x^3 ∂P) = 0 := hs.projected_geometric_odd_moment (by decide)
  have h5 : (∫ x, f x^5 ∂P) = 0 := hs.projected_geometric_odd_moment (by decide)
  have hf : MemLp f 6 P := hs.projected_geometric_score_six_lp
  have hZ : MemLp Z 6 (copies P m) := projected_copies_sixth_lp hf _
  have mf : Measurable f := hs.projected_log_ratio_continuous.measurable
  have mZ : Measurable Z :=
    Finset.measurable_sum _ fun i _ => mf.comp (measurable_pi_apply i)
  have hf₄ : FourthLp f P := projected_fourth_from_sixth hf
  have hM₂ : (∫ x, Z x^2 ∂copies P m) = (m:ℝ)*v₂ := by
    simpa only [Z,v₂,h0,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      using copies_second mf hf₄.second m
  have hM₄ : (∫ x, Z x^4 ∂copies P m) = (m:ℝ)*v₄+3*(m:ℝ)*(m-1:ℝ)*v₂^2 :=
    copies_fourth mf hf₄ h0 m
  have hM₆ : (∫ x, Z x^6 ∂copies P m) = (m:ℝ)*v₆+
      15*(m:ℝ)*(m-1:ℝ)*v₂*v₄+15*(m:ℝ)*(m-1:ℝ)*(m-2:ℝ)*v₂^3 :=
    projected_copies_sixth mf hf h0 h3 h5 m
  have hV₂ : 0 ≤ v₂ := integral_nonneg fun _ => sq_nonneg _
  have hV₄ : 0 ≤ v₄ := integral_nonneg fun _ => by positivity
  have hU1 : v₂ ≤ U₁ := hs.projected_geometric_second_upper hz hα
  have hU2 : v₄ ≤ U₂ := by simpa only [Nat.reduceMul] using hs.projected_geometric_even_upper hz hα 2
  have hU3 : v₆ ≤ U₃ := by simpa only [Nat.reduceMul] using hs.projected_geometric_even_upper hz hα 3
  have hT2 : 2*b.D 2 0 ≤ v₂ := by simpa only [Nat.reduceMul] using hs.projected_geometric_even_moment_lower 1
  have hT4 : 2*b.D 4 0 ≤ v₄ := by simpa only [Nat.reduceMul] using hs.projected_geometric_even_moment_lower 2
  have hm₀ : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hm₃ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 0 ≤ (m-1:ℝ) := by
    have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [hh]
  have hm₂ : 0 ≤ (m-2:ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  have hLower₄ : 0 < b.projectedCoordinateFourthLower m := by
    unfold projectedCoordinateFourthLower
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hm₃) (b.projected_D_pos 4 0))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm₀) hm₁) (sq_nonneg _))
  have hB₂ : (∫ x, Z x^2 ∂copies P m) ≤ b.projectedCoordinateSecondUpper m := by
    rw [hM₂]
    exact mul_le_mul_of_nonneg_left hU1 hm₀
  have hB₄ : b.projectedCoordinateFourthLower m ≤ ∫ x, Z x^4 ∂copies P m := by
    rw [hM₄,projectedCoordinateFourthLower,
      show 2*(m:ℝ)*b.D 4 0 = (m:ℝ)*(2*b.D 4 0) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hT4 hm₀)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) (b.D_nonneg _ _)) hT2 2)
        (mul_nonneg (mul_nonneg (by norm_num) hm₀) hm₁))
  have hB₆ : (∫ x, Z x^6 ∂copies P m) ≤ b.projectedCoordinateSixthUpper m := by
    rw [hM₆,projectedCoordinateSixthUpper]
    have hP₂ : 0 ≤ 15*(m:ℝ)*(m-1:ℝ) := mul_nonneg (mul_nonneg (by norm_num) hm₀) hm₁
    have hP₃ : 0 ≤ 15*(m:ℝ)*(m-1:ℝ)*(m-2:ℝ) := mul_nonneg hP₂ hm₂
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU3 hm₀) ?_)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV₂ hU1 3) hP₃)
    calc
      _ = (15*(m:ℝ)*(m-1:ℝ))*(v₂*v₄) := by ring
      _ ≤ (15*(m:ℝ)*(m-1:ℝ))*(U₁*U₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hU1 hU2 hV₄ (hV₂.trans hU1)) hP₂
      _ = _ := by unfold U₁ U₂; ring
  have hBracket := projected_expected_sech_lower mZ (projected_power_integrable hZ (by decide : 2 ≤ 6))
    (projected_power_integrable hZ (by decide : 4 ≤ 6)) (projected_power_integrable hZ (by decide : 6 ≤ 6))
    hLower₄ hB₂ hB₄ hB₆
  have hBayes := hs.projected_individual_bayes_geometric (I := Fin m)
  simp only [Fintype.card_fin] at hBayes
  rw [hBayes,projectedCoordinateRiskLower]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.le (hs.projected_affinity_lower hz) m) hBr).trans
  exact mul_le_mul_of_nonneg_left hBracket (pow_nonneg hs.projected_affinity_pos.le _)

/-- The printed fixed-risk expression with the fully explicit F.1 Bayes and error quantities. -/
theorem projected_fixed_bayes_lower {N m : ℕ} (hm : m ≤ N) (hm' : 2 ≤ m) {b : TailBridge}
    (ht : b.h ≤ b.t) (ht' : (5:ℝ)/4 ≤ b.t) (hwidth : b.h*b.t = log 3/2)
    (hscale : b.c = √(3/4)*exp (-b.h^2/2)) (hcenter : b.k 1*b.t ≤ b.d 1)
    (hslope : b.projectedSpatialRadius ≤ b.h) (hD : b.dMax*b.B 0 ≤ b.kMin*b.B 1)
    (hz : b.projectedScoreCentralRadius < 1) (hΔ : 0 < (b.projectedFixedMomentConstants m).Δ m)
    (hα : 0 < b.projectedAffinityLower) (hBr : 0 ≤ b.projectedCoordinateBracket m) :
    b.h^2*(b.projectedCoordinateRiskLower m -
      (b.projectedFixedMomentConstants m).error m b.projectedScoreError) ≤ fixedMinimax N m (1/2) := by
  have hBayes := (b.safe_of_positive hcenter hslope).projected_individual_risk_lower hm' hz hα hBr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hBayes _) (sq_nonneg _)).trans
    (projected_fixed_risk_bound hm ht ht' hwidth hscale hcenter hslope hD hz hΔ)

end
end V8.RealModel.TailBridge

