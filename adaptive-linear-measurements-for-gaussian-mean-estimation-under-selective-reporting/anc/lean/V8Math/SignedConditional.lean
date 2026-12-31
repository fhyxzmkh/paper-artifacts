import V8Math.AxisParts
import V8Math.AffineTilt
import V8Math.LinearGaussianLaw
import V8Math.SignedProtocol
import V8Math.RowTranslate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedGaussianKernel (q η x : ℝ) := Real.exp (-q*(η+x)^2)

private theorem signed_gaussianKernel_bound {q : ℝ} (hq : 0 ≤ q) (η : ℝ) :
    UniformBound (signedGaussianKernel q η) := by
  refine ⟨1,zero_le_one,fun x => ?_⟩
  unfold signedGaussianKernel
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sq_nonneg _)

variable {κ : Type} [Fintype κ]

theorem signed_gaussian_kernel_integral (a : κ → ℝ) (η : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ z, signedGaussianKernel q η (rowRead a z) ∂gaussianRows κ) =
      Real.exp (-q*η^2/(1+2*q*rowRead a a))/√(1+2*q*rowRead a a) := by
  let σ := normRow a
  let H := 1+2*q*σ^2
  have hσ : σ^2 = rowRead a a := by
    unfold σ normRow
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have hH : 0 < H := by dsimp [H]; positivity
  have hm : Measurable (signedGaussianKernel q η) := by unfold signedGaussianKernel; fun_prop
  rw [← integral_map (rowRead_meas a).aemeasurable hm.aestronglyMeasurable,
    rowRead_law,integral_map (measurable_id'.const_mul σ).aemeasurable hm.aestronglyMeasurable]
  have hx (x : ℝ) : signedGaussianKernel q η (σ*x) =
      Real.exp ((-q*η^2)+(-2*q*η*σ)*x+(1-H)*x^2/2) := by
    unfold signedGaussianKernel H
    congr 1
    ring
  simp_rw [hx]
  rw [gaussian_affine_tilt hH]
  have he : -q*η^2+(-2*q*η*σ)^2/(2*H) = -q*η^2/H := by
    field_simp
    unfold H
    ring
  rw [he,show H = 1+2*q*rowRead a a by unfold H; rw [hσ]]

theorem signed_gaussian_kernel_linear (a v : κ → ℝ) (η : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ z, rowRead v z * signedGaussianKernel q η (rowRead a z) ∂gaussianRows κ) =
      (-2*q*rowRead a v*η/(1+2*q*rowRead a a)) *
        (Real.exp (-q*η^2/(1+2*q*rowRead a a))/√(1+2*q*rowRead a a)) := by
  let F : (κ → ℝ) → ℝ := fun z => signedGaussianKernel q η (rowRead a z)
  let S : (κ → ℝ) → ℝ := fun z => (η+rowRead a z)*F z
  let H := 1+2*q*rowRead a a
  have haa : 0 ≤ rowRead a a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have hH : 0 < H := by unfold H; positivity
  have hm : Measurable F := by
    unfold F
    exact (by unfold signedGaussianKernel; fun_prop : Measurable (signedGaussianKernel q η)).comp
      (rowRead_meas a)
  have hb : UniformBound F := by
    obtain ⟨B,hB,h⟩ := signed_gaussianKernel_bound hq η
    exact ⟨B,hB,fun z => h (rowRead a z)⟩
  have hI (w : κ → ℝ) : Integrable (rowRead w) (gaussianRows κ) :=
    (rowRead_lp standardG_memLp w).integrable (by norm_num)
  have hf : Integrable F (gaussianRows κ) := by
    obtain ⟨B,_,hB⟩ := hb
    exact Integrable.of_bound hm.aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  have hIF (w : κ → ℝ) : Integrable (fun z => rowRead w z * F z) (gaussianRows κ) :=
    hb.mul_integrable hm (hI w)
  have hIS : Integrable S (gaussianRows κ) :=
    hb.mul_integrable hm ((integrable_const _).add (hI a))
  have hstein (w : κ → ℝ) :
      (∫ z, rowRead w z * F z ∂gaussianRows κ) =
        (-2*q*rowRead a w)*(∫ z, S z ∂gaussianRows κ) := by
    rw [← integral_const_mul]
    refine gaussianRows_stein w hf (hIS.const_mul _) (hIF w) ?_
    intro z t
    have hd : HasDerivAt (fun r : ℝ => η + (rowRead a z+r*rowRead a w)) (rowRead a w) t := by
      convert (hasDerivAt_const t η).add ((hasDerivAt_const t (rowRead a z)).add
        ((hasDerivAt_id' t).mul_const (rowRead a w))) using 1
      ring
    simp only [F,S,signedGaussianKernel,rowRead_snd_add,rowRead_snd_scale]
    convert (((hd.pow 2).const_mul (-q)).exp) using 1
    simp only [Pi.pow_apply]
    ring
  have hs : (∫ z, S z ∂gaussianRows κ) =
      η/H*(∫ z, F z ∂gaussianRows κ) := by
    have he : (∫ z, S z ∂gaussianRows κ) =
        η*(∫ z, F z ∂gaussianRows κ)+(∫ z, rowRead a z*F z ∂gaussianRows κ) := by
      simp only [S,add_mul]
      rw [integral_add (hf.const_mul _) (hIF a),integral_const_mul]
    rw [hstein a] at he
    have he' : (∫ z, S z ∂gaussianRows κ)*H = η*(∫ z, F z ∂gaussianRows κ) := by
      unfold H
      linarith only [he]
    rw [div_mul_eq_mul_div,eq_div_iff hH.ne',he']
  change _ = (-2*q*rowRead a v*η/H)*(Real.exp (-q*η^2/H)/√H)
  rw [hstein v,hs,show (∫ z, F z ∂gaussianRows κ) = Real.exp (-q*η^2/H)/√H
    from signed_gaussian_kernel_integral a η hq]
  ring

private theorem signed_weight_kernel_mean
    (a v : κ → ℝ) (vi η d : ℝ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) :
    (∫ z, (vi+rowRead v z) * signedWeight d p (η+rowRead a z) ∂gaussianRows κ) =
      (capBiasUnit*√d) * (vi-(1/√(1-p)) *
      (vi - 2*(p/(2*(1-p)))*rowRead a v*η/(1+2*(p/(2*(1-p)))*rowRead a a)) *
        (Real.exp (-(p/(2*(1-p)))*η^2/(1+2*(p/(2*(1-p)))*rowRead a a)) /
          √(1+2*(p/(2*(1-p)))*rowRead a a))) := by
  let q := p/(2*(1-p))
  let F : (κ → ℝ) → ℝ := fun z => signedGaussianKernel q η (rowRead a z)
  let G : (κ → ℝ) → ℝ := fun z => vi+rowRead v z
  let H := 1+2*q*rowRead a a
  have hq : 0 ≤ q := div_nonneg hp.1 (by linarith [hp.2])
  have hv : Integrable (rowRead v) (gaussianRows κ) :=
    (rowRead_lp standardG_memLp v).integrable (by norm_num)
  have hG : Integrable G (gaussianRows κ) := (integrable_const _).add hv
  have mF : Measurable F := by
    unfold F
    exact (by unfold signedGaussianKernel; fun_prop : Measurable (signedGaussianKernel q η)).comp
      (rowRead_meas a)
  have hb : UniformBound F := by
    obtain ⟨B,hB,h⟩ := signed_gaussianKernel_bound hq η
    exact ⟨B,hB,fun z => h (rowRead a z)⟩
  have hF : Integrable F (gaussianRows κ) := by
    obtain ⟨B,_,hB⟩ := hb
    exact Integrable.of_bound mF.aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  have hGF := hb.mul_integrable mF hG
  have hvF := hb.mul_integrable mF hv
  have he (z : κ → ℝ) :
      G z * signedWeight d p (η+rowRead a z) =
        (capBiasUnit*√d)*(G z - (1/√(1-p))*(G z*F z)) := by
    unfold signedWeight F signedGaussianKernel q
    rw [show -p*(η+rowRead a z)^2/(2*(1-p)) =
      -(p/(2*(1-p)))*(η+rowRead a z)^2 by ring]
    ring
  change (∫ z, G z * _ ∂gaussianRows κ) = (capBiasUnit*√d) *
    (vi-(1/√(1-p))*(vi-2*q*rowRead a v*η/H)*(Real.exp (-q*η^2/H)/√H))
  simp_rw [he]
  rw [integral_const_mul,integral_sub hG (hGF.const_mul _),integral_const_mul]
  have hG' : (∫ z, G z ∂gaussianRows κ) = vi := by
    simp only [G]
    rw [integral_add (integrable_const _) hv,integral_const,probReal_univ,one_smul,
      rowRead_zero_mean,add_zero]
  have hGF' : (∫ z, G z*F z ∂gaussianRows κ) =
      (vi-2*q*rowRead a v*η/H)*(Real.exp (-q*η^2/H)/√H) := by
    simp only [G,add_mul]
    rw [integral_add (hF.const_mul _) hvF,integral_const_mul,
      show (∫ z, F z ∂gaussianRows κ) = Real.exp (-q*η^2/H)/√H from
        signed_gaussian_kernel_integral a η hq,
      show (∫ z, rowRead v z * F z ∂gaussianRows κ) =
        (-2*q*rowRead a v*η/H)*(Real.exp (-q*η^2/H)/√H) from
        signed_gaussian_kernel_linear a v η hq]
    ring
  rw [hG',hGF']
  ring

theorem signed_weight_active_conditional
    (a v : κ → ℝ) (ai vi x d : ℝ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (hai : ai^2 = p) (ha : rowRead a a = 1-p) (hav : rowRead a v = -ai*vi) :
    (∫ z, (vi*x+rowRead v z) * signedWeight d p (ai*x+rowRead a z) ∂gaussianRows κ) =
      (capBiasUnit*√d)*vi*x *
        (1-Real.exp (-p^2*x^2/(2*(1-p^2)))/((1-p^2)*√(1-p^2))) := by
  have hp' : 0 < 1-p := sub_pos.mpr hp.2
  have hp'' : 0 < 1+p := by linarith [hp.1]
  have hp''' : 0 < 1-p^2 := by nlinarith only [mul_pos hp' hp'']
  have hH : 1+2*(p/(2*(1-p)))*rowRead a a = 1+p := by
    rw [ha]
    field_simp
  have he : -(p/(2*(1-p)))*(ai*x)^2/(1+p) = -p^2*x^2/(2*(1-p^2)) := by
    rw [mul_pow,hai]
    field_simp
    ring
  have hs : √(1-p)*√(1+p) = √(1-p^2) := by
    rw [← Real.sqrt_mul hp'.le,show (1-p)*(1+p) = 1-p^2 by ring]
  have hc : vi*x-2*(p/(2*(1-p)))*(-ai*vi)*(ai*x)/(1+p) =
      vi*x/(1-p^2) := by
    field_simp
    nlinarith only [congrArg (fun t => t*p*vi*x) hai]
  rw [signed_weight_kernel_mean a v (vi*x) (ai*x) d hp,hH,hav,he,hc,← hs]
  field_simp

theorem signed_weight_inactive_conditional
    (a v : κ → ℝ) (η d : ℝ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (hav : rowRead a v = 0) :
    (∫ z, rowRead v z * signedWeight d p (η+rowRead a z) ∂gaussianRows κ) = 0 := by
  simpa [hav] using signed_weight_kernel_mean a v 0 η d hp

end
end V8.RealModel
