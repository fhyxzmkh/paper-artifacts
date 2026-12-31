import V8Math.SignedCenteredInput
import V8Math.SignedMomentTable
import V8Math.SignedRiskScalar

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace V8.RealModel
noncomputable section

theorem signed_centered_total_lp {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1)
    (a v : Fin 4 → ℝ) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) :
    MemLp (signedCenteredTotal a v d p ε h) 2 (SignedGroupLaw ε h) := by
  let c := capBiasUnit*√d
  let U := fun z => rowRead v z-c*ε*shapeBias h
  let _ := hh.prob he
  have hU : MemLp U 2 (gaussianRows (Fin 4)) :=
    (rowRead_lp standardG_memLp v).sub (memLp_const _)
  have hW : UniformBound (fun z => signedOmega a d p z^2) := by
    refine ⟨c^2,sq_nonneg _,fun z => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [c,signedOmega,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (signedWeight_bound (d := d) hp (rowRead a z)) 2
  have hIntegrable := hW.mul_integrable ((signed_omega_meas a d p).pow_const (2:ℕ)) hU.integrable_sq
  have h' : Integrable (fun z => signedCenteredTotal a v d p ε h z^2) (gaussianRows (Fin 4)) := by
    simpa only [signedCenteredTotal,U,c,signedOmega,mul_pow] using hIntegrable
  exact (memLp_two_iff_integrable_sq (signed_centered_total_meas a v d p ε h).aestronglyMeasurable).mpr
    (signed_group_integrable hh he h')

theorem signed_omega_lp {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1)
    (a : Fin 4 → ℝ) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) :
    MemLp (signedOmega a d p) 2 (SignedGroupLaw ε h) := by
  let _ := hh.prob he
  refine MemLp.of_bound (signed_omega_meas a d p).aestronglyMeasurable (capBiasUnit*√d)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact signedWeight_bound hp _

theorem signed_centered_ideal_decomposition {n k : ℕ} (a v : Fin 4 → ℝ)
    (d p y ε : ℝ) (h : ℝ → ℝ) (z : SignedInputs n k) :
    signedCenteredIdeal a v d p y z =
      (capBiasUnit*ε*shapeBias h+capBiasUnit*y*signedAverage (signedCenteredTotal a v d p ε h) z.2) +
      (signedPilotResidual z.1-capBiasUnit*ε*shapeBias h) *
        (1-(capBiasUnit*√d)*y*signedAverage (signedOmega a d p) z.2) := by
  let ν := signedPilotResidual z.1
  let c := capBiasUnit*√d
  let W := signedOmega a d p
  let Z := signedCenteredTotal a v d p ε h
  let u := capBiasUnit*ε
  let β := shapeBias h
  unfold signedCenteredIdeal signedAverage
  change ν+(capBiasUnit*y/k)*(∑ j, W (z.2 j)*(rowRead v (z.2 j)-√d*ν)) =
    u*β + capBiasUnit*y*((∑ j, Z (z.2 j))/k)+(ν-u*β)*(1-c*y*((∑ j, W (z.2 j))/k))
  have he (j : Fin k) :
      W (z.2 j)*(rowRead v (z.2 j)-√d*ν) =
        Z (z.2 j) - (√d*(ν-u*β))*W (z.2 j) := by
    unfold W Z u β
    simp only [signedOmega,signedCenteredTotal]
    ring
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold c
  ring

theorem signed_centered_ideal_sq_integrable {n k : ℕ} {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) (a v : Fin 4 → ℝ) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (y : ℝ) :
    Integrable (fun z => signedCenteredIdeal (n := n) (k := k) a v d p y z^2) (signedInputLaw n k ε h) := by
  let _ := hh.prob he
  let e := fun z : Fin n → ℝ => signedPilotResidual z-capBiasUnit*ε*shapeBias h
  let F := fun z : Fin k → Fin 4 → ℝ =>
    capBiasUnit*ε*shapeBias h+capBiasUnit*y*signedAverage (signedCenteredTotal a v d p ε h) z
  let G := fun z : Fin k → Fin 4 → ℝ =>
    1-(capBiasUnit*√d)*y*signedAverage (signedOmega a d p) z
  have he' : MemLp e 2 (copies (shapeLaw ε h) n) :=
    (signed_average_lp (hh.lp he) n).sub (memLp_const _)
  have hF : MemLp F 2 (copies (SignedGroupLaw ε h) k) :=
    (memLp_const _).add ((signed_average_lp (signed_centered_total_lp hh he a v hp) k).const_mul _)
  have hG : MemLp G 2 (copies (SignedGroupLaw ε h) k) :=
    (memLp_const _).sub ((signed_average_lp (signed_omega_lp hh he a hp) k).const_mul _)
  have hFF : Integrable (fun z : SignedInputs n k => F z.2^2) (signedInputLaw n k ε h) :=
    (measurePreserving_snd (μ := copies (shapeLaw ε h) n)).integrable_comp_of_integrable hF.integrable_sq
  have hi : Integrable (fun z : SignedInputs n k => e z.1^2*G z.2^2) (signedInputLaw n k ε h) :=
    he'.integrable_sq.mul_prod hG.integrable_sq
  have hj : Integrable (fun z : SignedInputs n k => e z.1*(F z.2*G z.2)) (signedInputLaw n k ε h) :=
    (he'.integrable (by norm_num)).mul_prod (hF.integrable_mul hG)
  refine ((hFF.add hi).add (hj.const_mul 2)).congr (ae_of_all _ fun z => ?_)
  have heq : signedCenteredIdeal a v d p y z = F z.2+e z.1*G z.2 :=
    signed_centered_ideal_decomposition a v d p y ε h z
  simp only [Pi.add_apply]
  rw [heq]
  ring

theorem signed_centered_ideal_risk {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {ε : ℝ} {h : ℝ → ℝ}
    (hh : BandShape h) (he : ε ∈ Ioc (0:ℝ) 1) (a v : Fin 4 → ℝ)
    {d p y : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hy : 0 ≤ y)
    (hW : |∫ z, signedOmega a d p z ∂SignedGroupLaw ε h| ≤ 0.014)
    (hW2 : (∫ z, signedOmega a d p z^2 ∂SignedGroupLaw ε h) ≤ 0.21) :
    let A := signedMeanCoeff a v d p ε h
    let V := signedSecondCoeff a v d p ε h
    let c := capBiasUnit*√d
    (∫ z, signedCenteredIdeal (n := n) (k := k) a v d p y z^2 ∂signedInputLaw n k ε h) ≤
      capSquare ε * ((shapeBias h+y*A)^2 + (y^2/((k:ℝ)*ε^2))*V +
      ((1+ε)/((capBiasUnit^2)*(n:ℝ)*ε^2))*((1+0.014*c*y)^2+0.21*c^2*y^2/k)) := by
  intro A V c
  let β := shapeBias h
  let u := capBiasUnit*ε
  let e := fun z : Fin n → ℝ => signedPilotResidual z-u*β
  let F := fun z : Fin k → Fin 4 → ℝ =>
    u*β+capBiasUnit*y*signedAverage (signedCenteredTotal a v d p ε h) z
  let G := fun z : Fin k → Fin 4 → ℝ => 1-c*y*signedAverage (signedOmega a d p) z
  let P := copies (shapeLaw ε h) n
  let Q := copies (SignedGroupLaw ε h) k
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  let _ := hh.prob he'
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have heu : 0 < u := mul_pos biasUnit_pos he.1
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have heLp : MemLp e 2 P :=
    (signed_average_lp (hh.lp he') n).sub (memLp_const _)
  have hZ := signed_centered_total_lp hh he' a v (d := d) hp
  have hΩ := signed_omega_lp hh he' a (d := d) hp
  have hFLp : MemLp F 2 Q :=
    (memLp_const _).add ((signed_average_lp hZ k).const_mul _)
  have hGLp : MemLp G 2 Q :=
    (memLp_const _).sub ((signed_average_lp hΩ k).const_mul _)
  have hνmean : (∫ z, signedPilotResidual z ∂P) = u*β :=
    (signed_average_mean (hh.lp he') measurable_id hn).trans (hh.mean he')
  have hn0 : (∫ z, e z ∂P) = 0 := by
    unfold e
    have hνi : Integrable signedPilotResidual P := (signed_average_lp (hh.lp he') n).integrable (by norm_num)
    rw [integral_sub hνi (integrable_const _),
      hνmean,integral_const,probReal_univ,one_smul,sub_self]
  have he2 : (∫ z, e z^2 ∂P) ≤ (1+ε)/n := by
    have hAffine := signed_average_affine_moment (hh.lp he') measurable_id hn (-(u*β)) 1
    rw [hh.mean he'] at hAffine
    have h' : (∫ z, e z^2 ∂P) = ((∫ x, x^2 ∂shapeLaw ε h)-(u*β)^2)/n := by
      simpa only [P,e,signedPilotResidual,one_mul,one_pow,← sub_eq_neg_add,sub_self,zero_pow
        (by decide : (2:ℕ) ≠ 0),zero_add,u,β] using hAffine
    rw [h']
    apply div_le_div_of_nonneg_right _ hnr.le
    linarith only [hh.second he',sq_nonneg (u*β)]
  have hF2 : (∫ z, F z^2 ∂Q) ≤ u^2*((β+y*A)^2+(y^2/((k:ℝ)*ε^2))*V) := by
    have hAffine := signed_average_affine_moment hZ (signed_centered_total_meas a v d p ε h) hk (u*β) (capBiasUnit*y)
    change (∫ z, F z^2 ∂Q) = _ at hAffine
    rw [hAffine]
    let aZ := ∫ z, signedCenteredTotal a v d p ε h z ∂SignedGroupLaw ε h
    have hA : aZ = ε*A := by
      change aZ = ε*(aZ/ε)
      field_simp [he.1.ne']
    have hV' : V-aZ^2 ≤ V := sub_le_self _ (sq_nonneg _)
    change (u*β+capBiasUnit*y*aZ)^2+(capBiasUnit*y)^2*(V-aZ^2)/k ≤ _
    calc
      _ ≤ (u*β+capBiasUnit*y*aZ)^2+(capBiasUnit*y)^2*V/k :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV' (sq_nonneg _)) hkr.le)
      _ = _ := by
        rw [hA]
        unfold u
        field_simp [hkr.ne',he.1.ne']
  have hG2 : (∫ z, G z^2 ∂Q) ≤ (1+0.014*c*y)^2+0.21*c^2*y^2/k := by
    have hAffine := signed_average_affine_moment hΩ (signed_omega_meas a d p) hk 1 (-(c*y))
    let W := ∫ z, signedOmega a d p z ∂SignedGroupLaw ε h
    let Vw := ∫ z, signedOmega a d p z^2 ∂SignedGroupLaw ε h
    have h' : (∫ z, G z^2 ∂Q) = (1-c*y*W)^2+(c*y)^2*(Vw-W^2)/k := by
      simpa only [G,Q,W,Vw,neg_mul,← sub_eq_add_neg,neg_sq] using hAffine
    rw [h']
    have habs : |1-c*y*W| ≤ 1+0.014*c*y := by
      calc
        _ ≤ |(1:ℝ)|+|c*y*W| := abs_sub _ _
        _ = 1+(c*y)*|W| := by rw [abs_one,abs_mul,abs_of_nonneg (mul_nonneg hc hy)]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hW (mul_nonneg hc hy)
          linarith only [h]
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans habs)).mpr habs
    rw [sq_abs] at hsq
    have hvar : Vw-W^2 ≤ 0.21 := (sub_le_self _ (sq_nonneg _)).trans hW2
    refine (add_le_add hsq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) hkr.le)).trans ?_
    exact le_of_eq (by ring)
  have heq (z : SignedInputs n k) : signedCenteredIdeal a v d p y z = F z.2+e z.1*G z.2 :=
    signed_centered_ideal_decomposition a v d p y ε h z
  simp_rw [heq]
  rw [signed_product_noise_moment heLp hFLp hGLp hn0]
  refine (add_le_add hF2 (mul_le_mul he2 hG2 (integral_nonneg (fun z => sq_nonneg (G z)))
    (div_nonneg (by linarith only [he.1]) hnr.le))).trans ?_
  apply le_of_eq
  unfold capSquare u
  field_simp [biasUnit_pos.ne',he.1.ne',hnr.ne']
  ring

end
end V8.RealModel
