import V8Math.BridgeCenterRate

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace V8.RealModel.TailBridge
noncomputable section

variable (b : TailBridge)

private theorem projected_tent_half (j : ℕ) :
    b.B j = 2*b.c*(∫ x in Ioi (0:ℝ), x^j*b.tent x ∂standardG) := by
  let f (x : ℝ) := |x|^j*b.tent x*phi x
  have hf : Integrable f := gaussian_integrable_density (b.tent_int j)
  have he (x : ℝ) : f (-x) = f x := by simp only [f,abs_neg,b.tent_neg,phi_eq,neg_sq]
  have hpos :=
    setIntegral_congr_fun (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
      (f := f) (g := fun y => (y^j*b.tent y)*phi y)
      (fun y hy => by rw [show f y = |y|^j*b.tent y*phi y from rfl,abs_of_pos (mem_Ioi.mp hy)])
  unfold B
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  change b.c*(∫ x, f x) = _
  rw [pair_split hf]
  simp only [he]
  rw [hpos,std_upper]
  ring

theorem projected_B_zero_eq : b.B 0 = 2*b.c*b.J0 0 := by
  rw [b.projected_tent_half 0,J0]
  simp only [pow_zero,one_mul]

theorem projected_B_one_eq : b.B 1 = 2*b.c*b.J1 0 := by
  rw [b.projected_tent_half 1,J1]
  simp only [pow_one]

/-- The first moment divided by mass increases when the positive tent is cut farther to the right. -/
theorem projected_tent_cut_order {x : ℝ} (hx : 0 ≤ x) :
    b.J0 x*b.J1 0 ≤ b.J1 x*b.J0 0 := by
  let μ := standardG
  let f := b.tent
  let g (u : ℝ) := u*b.tent u
  let s := Ioc (0:ℝ) x
  let A := ∫ u in s, f u ∂μ
  let B := ∫ u in s, g u ∂μ
  have hi : Integrable f μ := b.tent_moments.int
  have hj : Integrable g μ := b.tent_x_int
  have hsplit {F : ℝ → ℝ} (hF : Integrable F μ) :
      (∫ u in Ioi (0:ℝ), F u ∂μ) = (∫ u in s, F u ∂μ)+(∫ u in Ioi x, F u ∂μ) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hF.integrableOn
      hF.integrableOn,Ioc_union_Ioi_eq_Ioi hx]
  have h0 : b.J0 0 = A+b.J0 x := hsplit hi
  have h1 : b.J1 0 = B+b.J1 x := hsplit hj
  have hA : 0 ≤ A := integral_nonneg b.tent_ge
  have h₀ : B ≤ x*A := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hj.integrableOn (hi.const_mul x).integrableOn measurableSet_Ioc
      fun u hu => mul_le_mul_of_nonneg_right (mem_Ioc.mp hu).2 (b.tent_ge u)
  have h₁ : x*b.J0 x ≤ b.J1 x := by
    rw [J0,J1,← integral_const_mul]
    exact setIntegral_mono_on (hi.const_mul x).integrableOn hj.integrableOn measurableSet_Ioi
      fun u hu => mul_le_mul_of_nonneg_right (mem_Ioi.mp hu).le (b.tent_ge u)
  have hg := mul_le_mul_of_nonneg_left h₀ (b.J0_bounds x).1
  have hh := mul_le_mul_of_nonneg_right h₁ hA
  rw [h0,h1]
  nlinarith only [hg,hh]

theorem projected_J0_mono : Antitone b.J0 := by
  intro u v huv
  exact setIntegral_mono_set b.tent_moments.int.integrableOn
    (ae_of_all _ b.tent_ge) (ae_of_all _ fun _ hv => lt_of_le_of_lt huv hv)

theorem projected_J1_mono : AntitoneOn b.J1 (Ici 0) := by
  intro u hu v _ huv
  have ho : ∀ᵐ x ∂standardG.restrict (Ioi u), 0 ≤ x*b.tent x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => mul_nonneg ((mem_Ici.mp hu).trans (mem_Ioi.mp hx).le) (b.tent_ge x)
  exact setIntegral_mono_set b.tent_x_int.integrableOn ho
    (ae_of_all _ fun _ hv => lt_of_le_of_lt huv hv)

def projectedCentralFluxBound (u : ℝ) :=
  max (b.D 1 1) (b.c*(b.dMax*b.J0 u+b.kMax*b.J1 u)-b.D 1 (-1))

theorem projected_central_flux_bound {a u x : ℝ} (ha : |a| ≤ 1) (hx : x ∈ Icc u b.t)
    (hu : 0 ≤ u) (hDominance : b.dMax*b.B 0 ≤ b.kMin*b.B 1) :
    |b.flux a x| ≤ b.projectedCentralFluxBound u := by
  have hx₀ : 0 ≤ x := hu.trans hx.1
  have hJ0 := (b.J0_bounds x).1
  have hJ1 := (b.J1_bounds hx₀).1
  have hK := b.kp_bounds ha
  have hd := abs_le.mp (b.dp_bound ha)
  have hD := abs_le.mp ha
  have h0pos : 0 < b.J0 0 := by
    have h := b.B_pos 0
    rw [b.projected_B_zero_eq] at h
    by_contra! hneg
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) b.cp.le) hneg) h
  have hDom : b.dMax*b.J0 0 ≤ b.kMin*b.J1 0 := by
    rw [b.projected_B_zero_eq,b.projected_B_one_eq] at hDominance
    have h : 0 < 2*b.c := mul_pos (by norm_num) b.cp
    apply le_of_mul_le_mul_left _ h
    nlinarith only [hDominance]
  have hRatio : b.dMax*b.J0 x ≤ b.kMin*b.J1 x := by
    apply le_of_mul_le_mul_right _ h0pos
    have hLeft := mul_le_mul_of_nonneg_right hDom hJ0
    have hRight := mul_le_mul_of_nonneg_left (b.projected_tent_cut_order hx₀) b.kMin_nonneg
    nlinarith only [hLeft,hRight]
  have hBracket : b.dp a*b.J0 x-b.kp a*b.J1 x ≤ 0 := by
    have h₀ := mul_le_mul_of_nonneg_right hd.2 hJ0
    have h₁ := mul_le_mul_of_nonneg_right hK.1 hJ1
    linarith only [hRatio,h₀,h₁]
  have hJ0' := b.projected_J0_mono hx.1
  have hJ1' := b.projected_J1_mono (mem_Ici.mpr hu) (mem_Ici.mpr hx₀) hx.1
  have hLower : -(b.dMax*b.J0 u+b.kMax*b.J1 u) ≤ b.dp a*b.J0 x-b.kp a*b.J1 x := by
    have hd0 := mul_le_mul_of_nonneg_right hd.1 hJ0
    have hk1 := mul_le_mul_of_nonneg_right hK.2 hJ1
    have hm0 := mul_le_mul_of_nonneg_left hJ0' b.dMax_nonneg
    have hm1 := mul_le_mul_of_nonneg_left hJ1' b.kMax_nonneg
    linarith only [hd0,hk1,hm0,hm1]
  have hUpper := (add_le_add (b.D_mono 1 hD.2) (mul_nonpos_of_nonneg_of_nonpos b.cp.le hBracket))
  have hLower' := add_le_add (b.D_mono 1 hD.1) (mul_le_mul_of_nonneg_left hLower b.cp.le)
  rw [b.flux_center a ⟨hx₀,hx.2⟩,abs_le]
  unfold projectedCentralFluxBound
  rw [add_zero] at hUpper
  refine ⟨(neg_le_neg (le_max_right (b.D 1 1) _)).trans ?_,hUpper.trans (le_max_left _ _)⟩
  linear_combination hLower'

end
end V8.RealModel.TailBridge

