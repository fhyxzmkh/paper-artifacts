import V8Math.ProjectedRiskPotential
import V8Math.ProjectedScoreError
import V8Math.BridgeInfoBound
import V8Math.BridgeSpaceBound
import V8Math.CapFiber
import V8Math.PilotGood
import V8Math.ProjectedScoreFourth
import V8Math.ProjectedRiskBound
import V8Math.ProjectedVelocityBound
import V8Math.ProjectedScoreMoments


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.TailBridge
noncomputable section

theorem Safe.projected_log_ratio_center_bound {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) {x : ℝ} (hx : |x| ≤ b.t) :
    |b.projectedLogRatio x| ≤ b.k 1*|x| *b.tent x/(1-b.projectedScoreCentralRadius^2) := by
  let z := b.projectedScoreCentralRadius
  let q := b.tent x
  let A := 1+b.d 1*q
  let N := b.k 1*x*q
  let r := N/A
  have hq := b.tent_ge x
  have hd : 0 ≤ b.d 1 := by
    have h := hs.floor 1 (by norm_num) 0 (by simpa using b.tp.le)
    rw [b.weight_inside 1 (by simpa using b.tp.le)] at h
    simpa [tent] using h
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hd hq)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hNz : |N| ≤ z := by
    unfold N z projectedScoreCentralRadius
    rw [abs_mul,abs_mul,abs_of_nonneg b.k_nonneg,abs_of_nonneg hq,mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (b.tent_width x) b.k_nonneg
  have hNr : |r| ≤ |N| := by
    unfold r
    rw [abs_div,abs_of_pos hA0]
    exact div_le_self (abs_nonneg _) hA
  have hr := hNr.trans hNz
  have hrlt : |r| < 1 := hr.trans_lt hz
  have hzp : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr
    (by exact (abs_of_nonneg ((abs_nonneg _).trans hNz)).trans_lt hz))
  have hrp : 0 < 1-|r|^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one |r|).mpr (by rwa [abs_abs]))
  have hp : b.weight 1 x = A-N := by rw [b.weight_inside 1 hx]; unfold A N q; ring
  have hn : b.weight (-1) x = A+N := by
    rw [b.weight_inside (-1) hx,b.d_neg,b.k_neg]
    unfold A N q
    ring
  have hplus : 0 < A+N := by linarith only [(abs_le.mp hNz).1,hA,hz]
  have hminus : 0 < A-N := by linarith only [(abs_le.mp hNz).2,hA,hz]
  have hell : b.projectedLogRatio x = -artanh r := by
    have hratio : b.pdf 1 x / b.pdf (-1) x = (A-N)/(A+N) := by
      rw [pdf,pdf,rel,rel,hp,hn]
      field_simp [b.cp.ne',hplus.ne',(phi_pos x).ne']
    have hrr : (1+r)/(1-r) = (A+N)/(A-N) := by
      unfold r
      field_simp [hA0.ne',hminus.ne']
    rw [projectedLogRatio,hratio,artanh_eq_half_log (abs_le.mp hrlt.le),hrr,
      log_div hminus.ne' hplus.ne',log_div hplus.ne' hminus.ne']
    ring
  have hf : |artanh r| ≤ |r|/(1-|r|^2) := calc
    _ = |artanh r-r+r| := by rw [sub_add_cancel]
    _ ≤ |artanh r-r|+|r| := abs_add_le _ _
    _ ≤ |r|^3/(1-|r|^2)+|r| := add_le_add (projected_artanh_error le_rfl hrlt) le_rfl
    _ = _ := by field_simp [hrp.ne']; ring
  rw [hell,abs_neg]
  have hden : 1-z^2 ≤ 1-|r|^2 := sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) hr 2) 1
  apply (hf.trans (div_le_div_of_nonneg_left (abs_nonneg _) hzp hden)).trans
  apply div_le_div_of_nonneg_right _ hzp.le
  exact hNr.trans_eq (by unfold N q; rw [abs_mul,abs_mul,abs_of_nonneg b.k_nonneg,abs_of_nonneg hq])

theorem projected_tent_square_half (b : TailBridge) :
    b.C = 2*b.c*(∫ x in Ioi (0:ℝ), x^2*b.tent x^2*phi x) := by
  let F (x : ℝ) := x^2*b.tent x^2*phi x
  have hi : Integrable F := by simpa only [sq_abs] using gaussian_integrable_density (b.tent_integrable 2 2)
  have hneg (x : ℝ) : F (-x) = F x := by simp only [F,neg_sq,b.tent_neg,phi_eq,neg_sq]
  unfold C
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  change b.c*(∫ x, F x) = _
  rw [pair_split hi]
  simp_rw [hneg]
  ring

theorem Safe.projected_risk_shift_bound {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) (m : ℕ) {a : ℝ} (ha : |a| ≤ 1) :
    |b.projectedRiskShift m a| ≤ (m:ℝ)*(b.oddD 1 1+b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2)) := by
  let z := b.projectedScoreCentralRadius
  let G (x : ℝ) := b.projectedLogRatio x*(b.pdf a x-b.pdf (-a) x)
  let F (x : ℝ) := x^2*b.tent x^2*phi x
  let C₀ := 2*b.c*b.k 1^2/(1-z^2)
  have hz₀ : 0 ≤ z := div_nonneg (mul_nonneg b.k_nonneg b.tp.le) (by norm_num)
  have hsZ : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz₀]))
  have ha' : |-a| ≤ 1 := by rwa [abs_neg]
  have ha₂ : |a| ≤ 2 := ha.trans (by norm_num)
  have hn₂ : |-a| ≤ 2 := ha'.trans (by norm_num)
  have h₀ := hs.projected_log_density_integrable ha₂
  have h₁ := hs.projected_log_density_integrable hn₂
  have hG : Integrable G := by unfold G; simp_rw [mul_sub]; exact h₀.sub h₁
  have hF : Integrable F := by simpa only [sq_abs] using gaussian_integrable_density (b.tent_integrable 2 2)
  have hExp : (∫ x, b.projectedLogRatio x ∂b.law a) = ∫ x in Ioi (0:ℝ), G x := by
    rw [hs.real_expect ha hs.projected_log_ratio_continuous.measurable,pair_split h₀]
    simp only [hs.projected_log_ratio_odd,b.pdf_neg,neg_mul,integral_neg]
    unfold G
    simp_rw [mul_sub,integral_sub h₀.integrableOn h₁.integrableOn,sub_eq_add_neg]
  have hTail : (∫ x in Ioi b.t, G x) = b.oddD 1 a := by
    have h (u : ℝ) (hu : |u| ≤ 1) : (∫ x in Ioi b.t, b.projectedLogRatio x*b.pdf u x) = b.D 1 u := by
      rw [← hs.score_upper hu 1]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hh : b.t ≤ x := (mem_Ioi.mp hx).le
      have hAbs : b.t ≤ |x| := hh.trans (le_abs_self _)
      change b.projectedLogRatio x*b.pdf u x = b.score u x^1*b.pdf u x
      rw [← hs.projected_score_tail hu hAbs,pow_one]
    unfold G oddD
    simp_rw [mul_sub,integral_sub h₀.integrableOn h₁.integrableOn,h a ha,h (-a) ha']
  have hCenter (x : ℝ) (hx : x ∈ Ioc (0:ℝ) b.t) : |G x| ≤ C₀*F x := by
    have hxt : |x| ≤ b.t := by simpa only [abs_of_pos hx.1] using hx.2
    have hsx := hs.projected_log_ratio_center_bound hz hxt
    have hdens : b.pdf a x-b.pdf (-a) x = -2*b.c*b.k a*x*b.tent x*phi x := by
      rw [pdf,pdf,rel,rel,b.weight_inside a hxt,b.weight_inside (-a) hxt,b.d_neg,b.k_neg]
      ring
    have hpd : |b.pdf a x-b.pdf (-a) x| ≤ 2*b.c*b.k 1*|x| *b.tent x*phi x := by
      rw [hdens]
      simp only [abs_mul,abs_neg,abs_of_nonneg b.cp.le,abs_of_nonneg (b.tent_ge x),
        abs_of_nonneg (phi_pos x).le,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      gcongr <;> first | exact (phi_pos x).le | exact b.tent_ge x |
        exact mul_nonneg (by norm_num) b.cp.le | exact b.k_bound ha
    unfold G
    rw [abs_mul]
    have hPos := mul_nonneg (mul_nonneg b.k_nonneg (abs_nonneg x)) (b.tent_ge x)
    apply (mul_le_mul hsx hpd (abs_nonneg _) (div_nonneg hPos hsZ.le)).trans_eq
    unfold C₀ F
    rw [← sq_abs x]
    ring
  have hC : |∫ x in Ioc (0:ℝ) b.t, G x| ≤ b.k 1^2*b.C/(1-z^2) := by
    have hN : |∫ x in Ioc (0:ℝ) b.t, G x| ≤ ∫ x in Ioc (0:ℝ) b.t, |G x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) b.t)) G
    have hI := setIntegral_mono_on hG.abs.integrableOn (hF.const_mul C₀).integrableOn measurableSet_Ioc hCenter
    have hCut : (∫ x in Ioc (0:ℝ) b.t, F x) = ∫ x in Ioi (0:ℝ), F x := by
      rw [b.positive_split hF]
      have hZero : (∫ x in Ioi b.t, F x) = 0 := by
        calc
          _ = ∫ x in Ioi b.t, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            have hxt : b.t ≤ |x| := (mem_Ioi.mp hx).le.trans (le_abs_self _)
            simp only [F,b.tent_outside hxt,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
          _ = _ := by simp
      rw [hZero,add_zero]
    apply (hN.trans hI).trans_eq
    rw [integral_const_mul,hCut,b.projected_tent_square_half]
    unfold C₀ F
    ring
  rw [hs.projected_risk_shift_eq ha,hExp,b.positive_split hG,hTail,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hO := (b.oddD_abs 1 a).trans_le (b.oddD_mono 1 ha)
  exact (abs_add_le _ _).trans ((add_le_add hC hO).trans_eq (add_comm _ _))

end
end V8.RealModel.TailBridge


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace V8.RealModel.TailBridge
noncomputable section

theorem Safe.projected_even_density_lower {b : TailBridge} (hs : b.Safe 1) {a x : ℝ}
    (ha : |a| ≤ 1) (hx : 0 ≤ x) : 2*b.c*phi x ≤ b.pdf a x+b.pdf (-a) x := by
  by_cases hxt : x ≤ b.t
  · have habs : |x| ≤ b.t := by rwa [abs_of_nonneg hx]
    have h₀ := hs.floor a ha x habs
    have h₁ := hs.floor (-a) (by rwa [abs_neg]) x habs
    have h : 2 ≤ b.weight a x+b.weight (-a) x := by linarith only [h₀,h₁]
    unfold pdf rel
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg b.cp.le (phi_pos x).le)
    calc
      _ = 2*(b.c*phi x) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  · have ht := (lt_of_not_ge hxt).le
    unfold pdf rel
    rw [b.weight_right a ht,b.weight_right (-a) ht]
    have h : 2 ≤ exp (a*(b.h*(x-b.t)))+exp (-a*(b.h*(x-b.t))) := by
      have h₀ := add_one_le_exp (a*(b.h*(x-b.t)))
      have h₁ := add_one_le_exp (-a*(b.h*(x-b.t)))
      rw [neg_mul] at h₁
      rw [neg_mul]
      linarith only [h₀,h₁]
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg b.cp.le (phi_pos x).le)
    calc
      _ = 2*(b.c*phi x) := by ring
      _ ≤ _ := h'
      _ = _ := by simp only [excess]; ring

/-- The even part of the calibrated density retains at least c times the Gaussian second moment. -/
theorem Safe.projected_spatial_second_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) : (∫ x, b.space a x^2 ∂b.law a) ≤ 2-b.c+b.h^2 := by
  have hm : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  let R (u x : ℝ) := x^2*b.pdf u x
  let N (x : ℝ) := b.c*(x^2*phi x)
  have hR {u : ℝ} (hu : |u| ≤ 1) : Integrable (R u) := hs.real_int hu hm (hs.power_int hu 2)
  have hN : Integrable N := by
    simpa only [sq_abs] using (gaussian_integrable_density (standardG_power_int 2)).const_mul b.c
  have hpair := pair_split (hR ha)
  have hpair' := pair_split hN
  have he (x : ℝ) : N (-x) = N x := by simp only [N,neg_sq,phi_eq]
  have hr (x : ℝ) : R a (-x) = R (-a) x := by simp only [R,neg_sq,b.pdf_neg]
  simp_rw [he] at hpair'
  simp_rw [hr] at hpair
  have hcomp (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : N x+N x ≤ R a x+R (-a) x := by
    have h := mul_le_mul_of_nonneg_left (hs.projected_even_density_lower ha (mem_Ioi.mp hx).le) (sq_nonneg x)
    convert h using 1 <;> simp only [N,R] <;> ring
  have hInt := setIntegral_mono_on (hN.add hN).integrableOn
    ((hR ha).add (hR (by rwa [abs_neg] : |-a| ≤ 1))).integrableOn measurableSet_Ioi hcomp
  simp only [Pi.add_apply] at hInt
  rw [integral_add hN.integrableOn hN.integrableOn,
    integral_add (hR ha).integrableOn (hR (by rwa [abs_neg] : |-a| ≤ 1)).integrableOn,
    ← hpair',← hpair] at hInt
  have hNc : (∫ x, N x) = b.c := by
    unfold N
    rw [integral_const_mul]
    have h := standardG_second
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)] at h
    simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)] at h
    change (∫ x, x^2*phi x) = 1 at h
    rw [h,mul_one]
  rw [hNc,← hs.real_expect ha hm] at hInt
  linarith only [hInt,hs.space_info ha]

/-- The sharp covariance-variance constant in the projected comparison. -/
theorem Safe.projected_cross_variance_bound {b : TailBridge} (hs : b.Safe 1)
    (ht : b.h ≤ b.t) {a V X : ℝ} (ha : |a| ≤ 1)
    (hV : (∫ x, b.speed a x^2 ∂b.law a) ≤ V)
    (hX : |∫ x, x*b.speed a x ∂b.law a| ≤ X) :
    proxyVariance (b.law a) (b.space a) (b.speed a) ≤ (2-b.c+b.h^2)*V+(b.h*√V+X)^2 := by
  let P := b.law a
  let f := b.space a
  let g := b.speed a
  let u (x : ℝ) := f x+x
  let _ := hs.prob ha
  have hf : MemLp f 2 P := hs.space_lp ha
  have hg : MemLp g 2 P := hs.speed_lp ha ht
  have hx : MemLp id 2 P := hs.id_lp ha
  have hu : MemLp u 2 P := hf.add hx
  have hU : (∫ x, u x^2 ∂P) ≤ b.h^2 := by
    have hone : Integrable (fun _ : ℝ => b.h^2) P := integrable_const _
    have h := integral_mono hu.integrable_sq hone fun x => by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hs.space_bound ha x) 2
      rwa [sq_abs] at he
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hProduct := integral_cauchy hu hg
  have hUV : |∫ x, u x*g x ∂P| ≤ b.h*√V := by
    have hv : 0 ≤ ∫ x, g x^2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hwu : √(∫ x, u x^2 ∂P) ≤ b.h := by
      simpa only [sqrt_sq b.hp.le] using sqrt_le_sqrt hU
    exact hProduct.trans (mul_le_mul hwu (sqrt_le_sqrt hV) (sqrt_nonneg _) b.hp.le)
  have hAdd : (∫ x, f x*g x ∂P) = (∫ x, u x*g x ∂P)-(∫ x, x*g x ∂P) := by
    have h (x : ℝ) : u x*g x = f x*g x+x*g x := by unfold u; ring
    simp_rw [h]
    have hfG : Integrable (fun x => f x*g x) P := hf.integrable_mul hg
    have hxG : Integrable (fun x => x*g x) P := hx.integrable_mul hg
    rw [integral_add hfG hxG,add_sub_cancel_right]
  have hrv : |∫ x, f x*g x ∂P| ≤ b.h*√V+X := by
    rw [hAdd]
    exact (abs_sub _ _).trans (add_le_add hUV hX)
  have hS := hs.projected_spatial_second_bound ha
  have hS0 : 0 ≤ 2-b.c+b.h^2 := (integral_nonneg (fun _ => sq_nonneg _)).trans hS
  have hV0 : 0 ≤ (∫ x, g x^2 ∂P) := integral_nonneg fun _ => sq_nonneg _
  have hVprod := mul_le_mul hS hV hV0 hS0
  have hc := pow_le_pow_left₀ (abs_nonneg _) hrv 2
  rw [sq_abs] at hc
  exact add_le_add hVprod hc

end
end V8.RealModel.TailBridge


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedSpatialRadius (b : TailBridge) := (b.d 1+b.dMax)/b.t+b.k 1

theorem Safe.projected_space_tail_add {b : TailBridge} (hs : b.Safe 1) {a x : ℝ}
    (ha : |a| ≤ 1) (hx : x < -b.t ∨ b.t ≤ x) : b.space a x+x = a*b.h := by
  rw [space,sub_add_cancel,b.slope_tail a hx,mul_div_cancel_right₀ _ (hs.positive ha x).ne']

theorem Safe.projected_space_center_add {b : TailBridge} (hs : b.Safe 1) {a x : ℝ}
    (ha : |a| ≤ 1) (hx : x ∈ Ioo (-b.t) b.t) : |b.space a x+x| ≤ b.projectedSpatialRadius := by
  have hd0 : 0 ≤ b.d 1 := by
    have h := hs.floor 1 (by norm_num) 0 (by simpa using b.tp.le)
    rw [b.weight_inside 1 (by simpa using b.tp.le)] at h
    simpa [tent] using h
  have hD := b.d_bounds ha
  have hk := b.k_bound ha
  have hF := hs.floor a ha x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  rw [space,sub_add_cancel,abs_div,abs_of_pos (hs.positive ha x)]
  apply (div_le_self (abs_nonneg _) hF).trans
  apply (b.slope_core a hx.1.le hx.2).trans
  unfold amplitude projectedSpatialRadius
  rw [add_div,mul_div_cancel_left₀ _ b.tp.ne',abs_of_nonneg (hd0.trans hD.1)]
  exact add_le_add (div_le_div_of_nonneg_right hD.2 b.tp.le) hk

private theorem Safe.projected_score_first_weight {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) : (∫ x, x*b.score a x ∂b.law a) = 0 := by
  have hm : Measurable (fun x => x*b.score a x) := measurable_id.mul (b.score_meas a)
  rw [hs.real_expect ha hm]
  simp_rw [mul_assoc,hs.flow_eq ha]
  exact b.flow_first a

theorem Safe.projected_score_spatial_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    |∫ x, b.space a x*b.score a x ∂b.law a| ≤
      b.h*b.oddD 1 1+b.projectedSpatialRadius*(b.dMax*b.B 0+b.kMax*b.B 1) := by
  let P := b.law a
  let _ := hs.prob ha
  let A := b.projectedSpatialRadius
  let G (x : ℝ) := ((b.space a x+x)*b.score a x)*b.pdf a x
  let R (x : ℝ) := b.c*(b.dMax*b.tent x+b.kMax*(|x| *b.tent x))*phi x
  have ha' : |-a| ≤ 1 := by rwa [abs_neg]
  have hS := hs.score_lp ha
  have hF : Integrable (fun x => b.space a x*b.score a x) P := (hs.space_lp ha).integrable_mul hS
  have hX : Integrable (fun x => x*b.score a x) P := (hs.id_lp ha).integrable_mul hS
  have mG : Measurable (fun x => (b.space a x+x)*b.score a x) :=
    ((b.space_meas a).add measurable_id).mul (b.score_meas a)
  have hiG : Integrable G := hs.real_int ha mG (((hs.space_lp ha).add (hs.id_lp ha)).integrable_mul hS)
  have hiR₀ : Integrable (fun x => b.tent x*phi x) := gaussian_integrable_density b.tent_moments.int
  have hiR₁ : Integrable (fun x => (|x| *b.tent x)*phi x) := by
    simpa only [pow_one] using gaussian_integrable_density (b.tent_int 1)
  have hiR : Integrable R := by
    unfold R
    have he (x : ℝ) : b.c*(b.dMax*b.tent x+b.kMax*(|x| *b.tent x))*phi x =
        b.c*(b.dMax*(b.tent x*phi x)+b.kMax*((|x| *b.tent x)*phi x)) := by ring
    simp_rw [he]
    exact ((hiR₀.const_mul b.dMax).add (hiR₁.const_mul b.kMax)).const_mul b.c
  have hR0 (x : ℝ) : 0 ≤ R x := by
    unfold R
    exact mul_nonneg (mul_nonneg b.cp.le (add_nonneg (mul_nonneg b.dMax_nonneg (b.tent_ge x))
      (mul_nonneg b.kMax_nonneg (mul_nonneg (abs_nonneg x) (b.tent_ge x))))) (phi_pos x).le
  have hA : 0 ≤ A := (abs_nonneg _).trans
    (hs.projected_space_center_add ha ⟨by linarith only [b.tp],b.tp⟩)
  have hCenter : |∫ x in Icc (-b.t) b.t, G x| ≤ A*(b.dMax*b.B 0+b.kMax*b.B 1) := by
    rw [integral_Icc_eq_integral_Ioo]
    have hNorm : |∫ x in Ioo (-b.t) b.t, G x| ≤ ∫ x in Ioo (-b.t) b.t, |G x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioo (-b.t) b.t)) G
    apply hNorm.trans
    have hPoint (x : ℝ) (hx : x ∈ Ioo (-b.t) b.t) : |G x| ≤ A*R x := by
      have hq := b.tent_ge x
      have hK := b.kp_bounds ha
      have habs := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
      have hh :
          |b.dp a-b.kp a*x| ≤ b.dMax+b.kMax*|x| := by
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_of_nonneg (b.kMin_nonneg.trans hK.1)]
        exact add_le_add (b.dp_bound ha) (mul_le_mul_of_nonneg_right hK.2 (abs_nonneg _))
      have hFlow : |b.flow a x| ≤ R x := by
        unfold flow R
        rw [b.change_inside a habs,abs_mul,abs_mul,abs_mul,abs_of_nonneg b.cp.le,
          abs_of_nonneg hq,abs_of_nonneg (phi_pos x).le]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh hq) b.cp.le) (phi_pos x).le
        exact h.trans_eq (by ring)
      unfold G
      rw [mul_assoc,hs.flow_eq ha,abs_mul]
      exact mul_le_mul (hs.projected_space_center_add ha hx) hFlow (abs_nonneg _) hA
    have hI := setIntegral_mono_on hiG.abs.integrableOn (hiR.const_mul A).integrableOn measurableSet_Ioo hPoint
    apply hI.trans
    have hAll := setIntegral_le_integral (μ := volume) (s := Ioo (-b.t) b.t)
      (hiR.const_mul A) (ae_of_all _ fun x => mul_nonneg hA (hR0 x))
    apply hAll.trans_eq
    unfold R B
    have h₀ : (∫ x, b.tent x*phi x) = ∫ x, b.tent x ∂standardG := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
      simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
      rfl
    have h₁ : (∫ x, (|x| *b.tent x)*phi x) = ∫ x, |x| *b.tent x ∂standardG := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
      simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
      rfl
    have he (x : ℝ) : A*R x = (A*b.c)*(b.dMax*(b.tent x*phi x)+b.kMax*((|x| *b.tent x)*phi x)) := by
      unfold R
      ring
    change (∫ x, A*R x) = _
    simp_rw [he]
    rw [integral_const_mul,
      integral_add (hiR₀.const_mul b.dMax) (hiR₁.const_mul b.kMax),integral_const_mul,integral_const_mul,h₀,h₁]
    simp only [pow_zero,pow_one,one_mul]
    ring
  have hRight : (∫ x in Ioi b.t, G x) = (a*b.h)*b.D 1 a := by
    rw [← hs.score_upper ha 1,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [G,hs.projected_space_tail_add ha (Or.inr (mem_Ioi.mp hx).le),pow_one,mul_assoc]
  have hLeft : (∫ x in Ioi b.t, G (-x)) = -(a*b.h)*b.D 1 (-a) := by
    rw [← hs.score_upper ha' 1,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [G,hs.projected_space_tail_add ha (Or.inl (neg_lt_neg (mem_Ioi.mp hx))),
      b.pdf_neg,b.score_neg,pow_one,mul_neg,neg_mul,mul_assoc]
  have hM : (∫ x, b.space a x*b.score a x ∂P) = ∫ x, G x := by
    rw [← hs.real_expect ha mG]
    have hExp (x : ℝ) : (b.space a x+x)*b.score a x = b.space a x*b.score a x+x*b.score a x := add_mul _ _ _
    simp_rw [hExp]
    rw [integral_add hF hX,hs.projected_score_first_weight ha,add_zero]
  rw [hM,b.central_split hiG,hRight,hLeft,
    show a*b.h*b.D 1 a + -(a*b.h)*b.D 1 (-a) = a*b.h*b.oddD 1 a by unfold oddD; ring]
  have hh : |a*b.h*b.oddD 1 a| ≤ b.h*b.oddD 1 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg b.hp.le]
    have h := (b.oddD_abs 1 a).trans_le (b.oddD_mono 1 ha)
    exact mul_le_mul ((mul_le_mul_of_nonneg_right ha b.hp.le).trans_eq (one_mul _)) h
      (abs_nonneg _) b.hp.le
  exact (abs_add_le _ _).trans ((add_le_add hCenter hh).trans_eq (add_comm _ _))

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.TailBridge
noncomputable section

private theorem Safe.projected_tail_excess_abs {b : TailBridge} (hs : b.Safe 1) {a x : ℝ}
    (ha : |a| ≤ 1) (hx : b.t ≤ |x|) : |b.score a x| = b.h*(|x|-b.t) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [hs.score_right ha hx,excess,abs_of_nonneg (mul_nonneg b.hp.le (sub_nonneg.mpr hx))]
  · rw [abs_of_nonpos h] at hx ⊢
    rw [hs.score_left ha (by linarith only [hx]),abs_neg,excess,
      abs_of_nonneg (mul_nonneg b.hp.le (sub_nonneg.mpr hx))]

/-- The exact uniform absolute spatial-score times squared score bound in F.1. -/
theorem Safe.projected_score_spatial_square_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    (∫ x, |b.space a x| *b.score a x^2 ∂b.law a) ≤ (b.t+b.h)*b.info 1+b.evenD 3 1/b.h := by
  let P := b.law a
  let s := b.score a
  let U : Set ℝ := {x | b.t < |x|}
  let R : ℝ → ℝ := U.indicator fun x => |s x|^3
  let F (x : ℝ) := R x*b.pdf a x
  have mU : MeasurableSet U := measurableSet_lt measurable_const continuous_abs.measurable
  have mR : Measurable R := ((continuous_abs.measurable.comp (b.score_meas a)).pow_const (3:ℕ)).indicator mU
  have hs₄ := hs.projected_score_fourth_lp ha
  have hiR : Integrable R P := by
    refine ((?_) : Integrable (fun x => |s x|^3) P).indicator mU
    simpa only [abs_pow] using hs₄.int_cube.abs
  have hiF := hs.real_int ha mR hiR
  have hC : (∫ x in Icc (-b.t) b.t, F x) = 0 := by
    calc
      _ = ∫ x in Icc (-b.t) b.t, (0:ℝ) := setIntegral_congr_fun measurableSet_Icc fun x hx => by
        have ht : x ∉ U := not_lt.mpr (abs_le.mpr hx)
        unfold F
        change U.indicator (fun x => |s x|^3) x*b.pdf a x = 0
        rw [indicator_of_notMem ht,zero_mul]
      _ = _ := by simp
  have hR (a' : ℝ) (ha' : |a'| ≤ 1) (x : ℝ) (hx : b.t < x) : 0 ≤ b.score a' x := by
    rw [hs.score_right ha' hx.le,excess]
    exact mul_nonneg b.hp.le (sub_nonneg.mpr hx.le)
  have hPos : (∫ x in Ioi b.t, F x) = b.D 3 a := by
    rw [← hs.score_upper ha 3]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have ht : x ∈ U := (mem_Ioi.mp hx).trans_le (le_abs_self _)
    unfold F
    change U.indicator (fun x => |s x|^3) x*b.pdf a x = _
    rw [indicator_of_mem ht,abs_of_nonneg (hR a ha x (mem_Ioi.mp hx))]
  have ha' : |-a| ≤ 1 := by rwa [abs_neg]
  have hNeg : (∫ x in Ioi b.t, F (-x)) = b.D 3 (-a) := by
    rw [← hs.score_upper ha' 3]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have ht : -x ∈ U := by change b.t < |-x|; rw [abs_neg]; exact (mem_Ioi.mp hx).trans_le (le_abs_self _)
    unfold F
    change U.indicator (fun x => |s x|^3) (-x)*b.pdf a (-x) = _
    rw [indicator_of_mem ht,b.pdf_neg,show s (-x) = -b.score (-a) x from b.score_neg a x,abs_neg,
      abs_of_nonneg (hR (-a) ha' x (mem_Ioi.mp hx))]
  have hTail : (∫ x, R x ∂P) = b.evenD 3 a := by
    rw [hs.real_expect ha mR,b.central_split hiF,hC,hPos,hNeg,zero_add,evenD]
  have hi : Integrable (fun x => |b.space a x| *s x^2) P := by
    change Integrable ((fun x => |b.space a x|)*(fun x => s x^2)) P
    simpa only [Real.norm_eq_abs] using (hs.space_lp ha).norm.integrable_mul hs₄.square
  have hI := hs₄.second.integrable_sq
  have hN : Integrable (fun x => (b.t+b.h)*s x^2+R x/b.h) P := (hI.const_mul _).add (hiR.div_const _)
  have hpt (x : ℝ) : |b.space a x| *s x^2 ≤ (b.t+b.h)*s x^2+R x/b.h := by
    have hSpace := hs.space_abs ha x
    change |b.space a x| *s x^2 ≤ (b.t+b.h)*s x^2+(U.indicator (fun y => |s y|^3) x)/b.h
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
      have hAbs : |x| = b.t+|s x|/b.h := by
        rw [hs.projected_tail_excess_abs ha (show b.t ≤ |x| from le_of_lt hu),mul_div_cancel_left₀ _ b.hp.ne']
        ring
      rw [hAbs] at hSpace
      apply (mul_le_mul_of_nonneg_right hSpace (sq_nonneg _)).trans_eq
      rw [← sq_abs (s x)]
      ring
    · have hx : |x| ≤ b.t := le_of_not_gt hu
      rw [indicator_of_notMem hu,zero_div,add_zero]
      exact mul_le_mul_of_nonneg_right (hSpace.trans (add_le_add hx le_rfl)) (sq_nonneg _)
  have hbound := integral_mono hi hN hpt
  rw [integral_add (hI.const_mul _) (hiR.div_const _),integral_const_mul,integral_div,hTail] at hbound
  apply hbound.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (hs.info_bound ha) (add_nonneg b.tp.le b.hp.le))
    (div_le_div_of_nonneg_right (b.evenD_high 3 ha) b.hp.le)

end
end V8.RealModel.TailBridge


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedVelocityCovarianceBound (b : TailBridge) :=
  (b.dMax*b.B 2+b.t^2*b.oddD 1 1+2*b.t*b.oddD 2 1/b.h+b.oddD 3 1/b.h^2)/2

private theorem Safe.projected_tail_score_second_raw {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    (∫ x in Ioi b.t, x^2*b.score a x*b.pdf a x) =
      b.t^2*b.D 1 a+(2*b.t/b.h)*b.D 2 a+(1/b.h^2)*b.D 3 a := by
  let F (j : ℕ) (x : ℝ) := b.score a x^j*b.pdf a x
  let t := b.t
  let h := b.h
  let _ := hs.prob ha
  have hl := hs.projected_score_fourth_lp ha
  have i₁ : Integrable (F 1) := hs.real_int ha ((b.score_meas a).pow_const 1) (by simpa only [pow_one] using hl.integrable)
  have i₂ : Integrable (F 2) := hs.real_int ha ((b.score_meas a).pow_const 2) hl.second.integrable_sq
  have i₃ : Integrable (F 3) := hs.real_int ha ((b.score_meas a).pow_const 3) hl.int_cube
  have he (j : ℕ) : (∫ x in Ioi b.t, F j x) = b.D j a := hs.score_upper ha j
  have hpt (x : ℝ) (hx : x ∈ Ioi b.t) :
      x^2*b.score a x*b.pdf a x = t^2*F 1 x+(2*t/h)*F 2 x+(1/h^2)*F 3 x := by
    have hX : x = t+b.score a x/h := by
      rw [hs.score_right ha (mem_Ioi.mp hx).le,excess]
      change x = t+(h*(x-t))/h
      rw [mul_div_cancel_left₀ _ b.hp.ne']
      ring
    unfold F
    nth_rw 1 [hX]
    simp only [pow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hA : Integrable (fun x => t^2*F 1 x) := i₁.const_mul _
  have hB : Integrable (fun x => (2*t/h)*F 2 x) := i₂.const_mul _
  have hC : Integrable (fun x => (1/h^2)*F 3 x) := i₃.const_mul _
  have hAB : Integrable (fun x => t^2*F 1 x+(2*t/h)*F 2 x) := hA.add hB
  rw [integral_add hAB.integrableOn hC.integrableOn,
    integral_add hA.integrableOn hB.integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,he,he,he]

private theorem Safe.projected_central_score_second_raw {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    (∫ x in Icc (-b.t) b.t, x^2*b.score a x*b.pdf a x) = b.dp a*b.B 2 := by
  let R (j : ℕ) (x : ℝ) := x^j*b.tent x
  let F (x : ℝ) := b.c*(b.dp a*R 2 x-b.kp a*R 3 x)*phi x
  have hi₂ : Integrable (R 2) standardG := by simpa only [R,sq_abs] using b.tent_int 2
  have hi₃ : Integrable (R 3) standardG := by
    refine (b.tent_int 3).mono' ((continuous_id.pow 3).mul b.tent_cont).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp only [Real.norm_eq_abs,R,abs_mul,abs_pow,abs_of_nonneg (b.tent_ge x),le_refl]
  have hpt (x : ℝ) (hx : x ∈ Icc (-b.t) b.t) : x^2*b.score a x*b.pdf a x = F x := by
    rw [mul_assoc,hs.flow_eq ha,flow,b.change_inside a (abs_le.mpr hx)]
    unfold F R
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hpt,← integral_indicator measurableSet_Icc]
  have hEq (x : ℝ) : (Icc (-b.t) b.t).indicator F x = F x := by
    by_cases hx : x ∈ Icc (-b.t) b.t
    · rw [indicator_of_mem hx]
    · have ht : b.t ≤ |x| := le_of_lt (lt_of_not_ge (fun h => hx (abs_le.mp h)))
      rw [indicator_of_notMem hx]
      simp only [F,R,b.tent_outside ht,mul_zero,sub_zero,zero_mul]
  simp_rw [hEq]
  have h₃ : (∫ x, R 3 x ∂standardG) = 0 := by
    have hm : Measurable (R 3) := ((continuous_id.pow 3).mul b.tent_cont).measurable
    apply integral_odd_standardG hm
    intro x
    change (-x)^3*b.tent (-x) = -(x^3*b.tent x)
    rw [b.tent_neg]
    ring
  have h₂ : b.c*(∫ x, R 2 x ∂standardG) = b.B 2 := by simp only [R,B,sq_abs]
  have h := integral_gaussianReal_eq_integral_smul (μ := (0:ℝ))
    (f := fun x => b.dp a*R 2 x-b.kp a*R 3 x) (by norm_num : (1:NNReal) ≠ 0)
  unfold F
  simp_rw [mul_assoc b.c]
  rw [integral_const_mul]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)] at h
  change (∫ x, b.dp a*R 2 x-b.kp a*R 3 x ∂standardG) =
    ∫ x, (b.dp a*R 2 x-b.kp a*R 3 x)*phi x at h
  rw [← h,integral_sub (hi₂.const_mul _) (hi₃.const_mul _),integral_const_mul,integral_const_mul,h₃,
    mul_zero,sub_zero,mul_left_comm,h₂]

theorem Safe.projected_velocity_covariance_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) : |∫ x, x*b.speed a x ∂b.law a| ≤ b.projectedVelocityCovarianceBound := by
  let Q (x : ℝ) := x^2*b.score a x*b.pdf a x
  have h₄ : MemLp (fun x : ℝ => x^2) 2 (b.law a) := by
    apply (memLp_two_iff_integrable_sq (measurable_id.pow_const (2:ℕ)).aestronglyMeasurable).mpr
    simpa only [id_eq,← pow_mul,show (2:ℕ)*2 = 4 from rfl] using hs.power_int ha 4
  have hi : Integrable Q := hs.real_int ha ((measurable_id.pow_const 2).mul (b.score_meas a))
    (h₄.integrable_mul (hs.score_lp ha))
  have he (x : ℝ) : Q (-x) = -(x^2*b.score (-a) x*b.pdf (-a) x) := by
    simp only [Q,neg_sq,b.score_neg,b.pdf_neg,mul_neg,neg_mul]
  have ht' : |-a| ≤ 1 := by rwa [abs_neg]
  have hEq : (∫ x, x*b.speed a x ∂b.law a) =
      (b.dp a*b.B 2+b.t^2*b.oddD 1 a+(2*b.t/b.h)*b.oddD 2 a+(1/b.h^2)*b.oddD 3 a)/2 := by
    have hm : Measurable (fun x => x^2*b.score a x) := (measurable_id.pow_const 2).mul (b.score_meas a)
    rw [hs.speed_cov ha,hs.real_expect ha hm]
    change (∫ x, Q x)/2 = _
    rw [b.central_split hi]
    simp_rw [he,integral_neg]
    rw [hs.projected_central_score_second_raw ha,hs.projected_tail_score_second_raw ha,
      hs.projected_tail_score_second_raw ht']
    unfold oddD
    ring
  rw [hEq,abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),projectedVelocityCovarianceBound]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hD (j : ℕ) : |b.oddD j a| ≤ b.oddD j 1 := (b.oddD_abs j a).trans_le (b.oddD_mono j ha)
  have h₀ : |b.dp a*b.B 2| ≤ b.dMax*b.B 2 := by
    rw [abs_mul,abs_of_nonneg (b.B_pos 2).le]
    exact mul_le_mul_of_nonneg_right (b.dp_bound ha) (b.B_pos 2).le
  have h₁ : |b.t^2*b.oddD 1 a| ≤ b.t^2*b.oddD 1 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hD 1) (sq_nonneg _)
  have h₂ : |(2*b.t/b.h)*b.oddD 2 a| ≤ 2*b.t*b.oddD 2 1/b.h := by
    have hl : 0 ≤ 2*b.t/b.h := div_nonneg (mul_nonneg (by norm_num) b.tp.le) b.hp.le
    rw [abs_mul,abs_of_nonneg hl,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD 2) (mul_nonneg (by norm_num) b.tp.le)) b.hp.le
  have h₃ : |(1/b.h^2)*b.oddD 3 a| ≤ b.oddD 3 1/b.h^2 := by
    rw [one_div,mul_comm,← div_eq_mul_inv,abs_div,abs_of_pos (pow_pos b.hp _)]
    exact div_le_div_of_nonneg_right (hD 3) (sq_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃)

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace V8.RealModel.TailBridge
noncomputable section

theorem projected_D_pos (b : TailBridge) (j : ℕ) (a : ℝ) : 0 < b.D j a := by
  rw [b.std_moment,← integral_indicator measurableSet_Ioi]
  let F (x : ℝ) := b.c*(b.factor j a x*phi x)
  have hF (x : ℝ) (hx : x ∈ Ioi b.t) : 0 < F x := by
    unfold F factor excess
    exact mul_pos b.cp (mul_pos (mul_pos
      (pow_pos (mul_pos b.hp (sub_pos.mpr (mem_Ioi.mp hx))) _) (exp_pos _)) (phi_pos _))
  have hi := (b.factor_density_int j a).indicator (measurableSet_Ioi (a := b.t))
  have hn (x : ℝ) : 0 ≤ (Ioi b.t).indicator F x := by
    by_cases hx : x ∈ Ioi b.t
    · rw [indicator_of_mem hx]
      exact (hF x hx).le
    · rw [indicator_of_notMem hx]
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  have hm := isOpen_Ioi.measure_pos (μ := (volume : Measure ℝ))
    (nonempty_Ioi : (Ioi b.t).Nonempty)
  apply hm.trans_le (measure_mono _)
  intro x hx
  rw [Function.mem_support,indicator_of_mem hx]
  exact (hF x hx).ne'

def projectedFixedMomentConstants (b : TailBridge) (m : ℕ) : ProjectedMomentConstants where
  lowerInformation := 2*b.D 2 0
  upperInformation := b.info 1
  thirdMoment := b.oddD 3 1+(b.dMax+b.kMax*b.t/4)^3
  fourthMoment := b.evenD 4 1+(b.dMax+b.kMax*b.t/4)^4
  shift := (m:ℝ)*(b.oddD 1 1+b.k 1^2*b.C/(1-b.projectedScoreCentralRadius^2))
  scoreSpatial := b.h*b.oddD 1 1+b.projectedSpatialRadius*(b.dMax*b.B 0+b.kMax*b.B 1)
  spatialScoreSquare := (b.t+b.h)*b.info 1+b.evenD 3 1/b.h
  velocity := b.projectedVelocityBound
  crossVariance := (2-b.c+b.h^2)*b.projectedVelocityBound+
    (b.h*√b.projectedVelocityBound+b.projectedVelocityCovarianceBound)^2

theorem Safe.projected_fixed_moment_bounds {b : TailBridge} (hs : b.Safe 1)
    (ht : b.h ≤ b.t) (ht' : (5:ℝ)/4 ≤ b.t) (hz : b.projectedScoreCentralRadius < 1)
    (hD : b.dMax*b.B 0 ≤ b.kMin*b.B 1) (m : ℕ) :
    b.ProjectedMomentBounds m (b.projectedFixedMomentConstants m) := by
  have hn (a : ℝ) (ha : |a| ≤ 1) := hs.projected_velocity_bound ht ht' hD ha
  exact ⟨mul_pos (by norm_num) (b.projected_D_pos 2 0),fun _ ha => hs.info_low ha,
    fun _ ha => hs.info_bound ha,fun _ ha => hs.projected_score_third_bound ha,
    fun _ ha => hs.projected_score_fourth_bound ha,fun _ ha => hs.projected_risk_shift_bound hz m ha,
    fun _ ha => hs.projected_score_spatial_bound ha,fun _ ha => hs.projected_score_spatial_square_bound ha,
    hn,fun a ha => hs.projected_cross_variance_bound ht ha (hn a ha) (hs.projected_velocity_covariance_bound ha)⟩

/-- The fixed comparison with the manuscript's explicit analytic moment constants. -/
theorem projected_fixed_risk_bound {N m : ℕ} (hm : m ≤ N) {b : TailBridge}
    (ht : b.h ≤ b.t) (ht' : (5:ℝ)/4 ≤ b.t) (hwidth : b.h*b.t = log 3/2)
    (hscale : b.c = √(3/4)*exp (-b.h^2/2)) (hcenter : b.k 1*b.t ≤ b.d 1)
    (hslope : b.projectedSpatialRadius ≤ b.h) (hD : b.dMax*b.B 0 ≤ b.kMin*b.B 1)
    (hz : b.projectedScoreCentralRadius < 1) (hΔ : 0 < (b.projectedFixedMomentConstants m).Δ m) :
    b.h^2*(b.projectedIndividualRisk (b.projectedIndividualAction : (Fin m → ℝ) → ℝ) -
      (b.projectedFixedMomentConstants m).error m b.projectedScoreError) ≤ fixedMinimax N m (1/2) := by
  have hs := b.safe_of_positive hcenter hslope
  have hMoments : b.ProjectedMomentBounds m (b.projectedFixedMomentConstants m) :=
    hs.projected_fixed_moment_bounds ht ht' hz hD m
  exact projected_risk_bound hm (C := b.projectedFixedMomentConstants m)
    ht hwidth hscale hcenter hslope hz hMoments hΔ

end
end V8.RealModel.TailBridge

