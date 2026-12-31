import V8Math.ProjectedCentralFlux
import V8Math.BridgeTailRate

open MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.TailBridge
noncomputable section

variable (b : TailBridge)

private theorem projected_central_speed_point {a u x : ℝ} (hs : b.Safe 1) (ha : |a| ≤ 1)
    (hu : 0 ≤ u) (hx : x ∈ Icc u b.t) (hD : b.dMax*b.B 0 ≤ b.kMin*b.B 1) :
    b.speed a x^2*b.pdf a x ≤ (b.projectedCentralFluxBound u)^2/b.c*(phi x)⁻¹ := by
  have hg := b.projected_central_flux_bound ha hx hu hD
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hsq
  have hp := hs.pdf_pos ha x
  have hpx := phi_pos x
  have hFloor := hs.floor a ha x (by simpa only [abs_of_nonneg (hu.trans hx.1)] using hx.2)
  have hpdf : b.c*phi x ≤ b.pdf a x := by
    unfold pdf rel
    exact (le_mul_of_one_le_left (mul_nonneg b.cp.le hpx.le) hFloor).trans_eq (by ring)
  rw [speed,show (b.flux a x/b.pdf a x)^2*b.pdf a x = b.flux a x^2/b.pdf a x by field_simp]
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos b.cp hpx) hpdf).trans
  apply (div_le_div_of_nonneg_right hsq (mul_nonneg b.cp.le hpx.le)).trans_eq
  ring

private theorem projected_right_pdf_le {a x : ℝ} (ha : a ≤ 1) (hx : b.t ≤ x) :
    b.pdf a x ≤ b.pdf 1 x := by
  rw [pdf,pdf,rel,rel,b.weight_right a hx,b.weight_right 1 hx]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  apply mul_le_mul_of_nonneg_left _ b.cp.le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (mul_nonneg b.hp.le (sub_nonneg.mpr hx)))

private theorem projected_tail_cell_mass {u w : ℝ} (huw : u ≤ w) :
    (∫ x in u..w, b.pdf 1 x) = b.rightMass 1 u-b.rightMass 1 w := by
  unfold rightMass
  rw [intervalIntegral.integral_of_le huw]
  have hp : Integrable (b.pdf 1) := b.pdf_int 1
  have h := setIntegral_union (Ioc_disjoint_Ioi le_rfl : Disjoint (Ioc u w) (Ioi w))
    measurableSet_Ioi hp.integrableOn hp.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi huw] at h
  linarith only [h]

def projectedCentralVelocityGrid (i : ℕ) : ℝ :=
  if i < 6 then (i:ℝ)/4 else b.t

def projectedTailVelocityGrid (i : ℕ) : ℝ := b.t+(i:ℝ)/32

def projectedVelocityBound : ℝ :=
  (2/b.c)*(∑ i ∈ Finset.range 6,
    (b.projectedCentralFluxBound (b.projectedCentralVelocityGrid i))^2*
      ∫ x in b.projectedCentralVelocityGrid i..b.projectedCentralVelocityGrid (i+1), (phi x)⁻¹) +
  2*(∑ i ∈ Finset.range 96,
    (b.speed 1 (b.projectedTailVelocityGrid (i+1)))^2 *
      (b.rightMass 1 (b.projectedTailVelocityGrid i)-b.rightMass 1 (b.projectedTailVelocityGrid (i+1)))) +
  2*b.h^2*b.rightMass 1 (b.t+3)

theorem Safe.projected_velocity_bound {b : TailBridge} (hs : b.Safe 1) (ht : b.h ≤ b.t)
    (ht' : (5:ℝ)/4 ≤ b.t) (hD : b.dMax*b.B 0 ≤ b.kMin*b.B 1) {a : ℝ} (ha : |a| ≤ 1) :
    (∫ x, b.speed a x^2 ∂b.law a) ≤ b.projectedVelocityBound := by
  let c := b.projectedCentralVelocityGrid
  let d := b.projectedTailVelocityGrid
  let f (a x : ℝ) := b.speed a x^2*b.pdf a x
  have hi {a : ℝ} (ha : |a| ≤ 1) : Integrable (f a) :=
    hs.real_int ha ((b.speed_meas a).pow_const 2) (hs.speed_lp ha ht).integrable_sq
  have hC (i : ℕ) (hi : i < 6) : 0 ≤ c i ∧ c i ≤ c (i+1) ∧ c (i+1) ≤ b.t := by
    have h₀ : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    by_cases h : i+1 < 6
    · have h₁ : (i:ℝ) + 1 ≤ 5 := by exact_mod_cast (show i+1 ≤ 5 by omega)
      simp only [c,projectedCentralVelocityGrid,ite_eq_left hi,ite_eq_left h,Nat.cast_add,Nat.cast_one]
      have hn : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
      exact ⟨by positivity,by linarith,by linarith⟩
    · simp only [c,projectedCentralVelocityGrid,ite_eq_left hi,ite_eq_right h]
      exact ⟨by positivity,by linarith,le_rfl⟩
  have hT (i : ℕ) : b.t ≤ d i ∧ d i ≤ d (i+1) := by
    unfold d projectedTailVelocityGrid
    have h : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith
  have hCentral {a : ℝ} (ha : |a| ≤ 1) :
      (∫ x in (0:ℝ)..b.t, f a x) ≤ (1/b.c)*(∑ i ∈ Finset.range 6,
        (b.projectedCentralFluxBound (c i))^2 * ∫ x in c i..c (i+1), (phi x)⁻¹) := by
    have hStart : c 0 = 0 := by norm_num [c,projectedCentralVelocityGrid]
    have hEnd : c 6 = b.t := by norm_num [c,projectedCentralVelocityGrid]
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := c) (n := 6)
      (fun _ _ => (hi ha).intervalIntegrable)
    rw [hStart,hEnd] at he
    rw [← he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    obtain ⟨hu,huv,hv⟩ := hC i (Finset.mem_range.mp hi')
    have hCont : Continuous (fun x : ℝ => (b.projectedCentralFluxBound (c i))^2/b.c*(phi x)⁻¹) :=
      continuous_const.mul (phi_cont.inv₀ fun x => (phi_pos x).ne')
    have h := intervalIntegral.integral_mono_on huv ((hi ha).intervalIntegrable)
      (hCont.intervalIntegrable _ _) fun x hx =>
        b.projected_central_speed_point hs ha hu ⟨hx.1,hx.2.trans hv⟩ hD
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans_eq (by ring)
  have hTail {a : ℝ} (ha : |a| ≤ 1) :
      (∫ x in b.t..b.t+3, f a x) ≤ ∑ i ∈ Finset.range 96,
        (b.speed 1 (d (i+1)))^2*(b.rightMass 1 (d i)-b.rightMass 1 (d (i+1))) := by
    have hStart : d 0 = b.t := by norm_num [d,projectedTailVelocityGrid]
    have hEnd : d 96 = b.t+3 := by norm_num [d,projectedTailVelocityGrid]
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := d) (n := 96)
      (fun _ _ => (hi ha).intervalIntegrable)
    rw [hStart,hEnd] at he
    rw [← he]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hu,huv⟩ := hT i
    have h := intervalIntegral.integral_mono_on huv ((hi ha).intervalIntegrable)
      (((b.pdf_int 1).const_mul ((b.speed 1 (d (i+1)))^2)).intervalIntegrable) fun x hx => by
        have hxT := hu.trans hx.1
        have h₀ := b.speed_tail_mono hxT (abs_le.mp ha).2
        have h₁ := b.speed_tail_x (le_refl 1) ht hxT (hxT.trans hx.2) hx.2
        exact mul_le_mul (pow_le_pow_left₀ (b.speed_tail_ge a hxT) (h₀.trans h₁) 2)
          (b.projected_right_pdf_le (abs_le.mp ha).2 hxT) (hs.pdf_pos ha x).le (sq_nonneg _)
    simpa only [intervalIntegral.integral_const_mul,b.projected_tail_cell_mass huv] using h
  have hRest {a : ℝ} (ha : |a| ≤ 1) :
      (∫ x in Ioi (b.t+3), f a x) ≤ b.h^2*b.rightMass 1 (b.t+3) := by
    rw [rightMass,← integral_const_mul]
    apply setIntegral_mono_on (hi ha).integrableOn ((b.pdf_int 1).const_mul _).integrableOn measurableSet_Ioi
    intro x hx
    have hxT : b.t ≤ x := (by linarith : b.t ≤ b.t+3).trans (mem_Ioi.mp hx).le
    exact mul_le_mul
      (pow_le_pow_left₀ (b.speed_tail_ge a hxT) (b.speed_limit_tail ht (abs_le.mp ha).2 hxT) 2)
      (b.projected_right_pdf_le (abs_le.mp ha).2 hxT) (hs.pdf_pos ha _).le (sq_nonneg _)
  have hHalf {a : ℝ} (ha : |a| ≤ 1) :
      (∫ x in Ioi (0:ℝ), f a x) =
        (∫ x in (0:ℝ)..b.t, f a x)+(∫ x in b.t..b.t+3, f a x)+(∫ x in Ioi (b.t+3), f a x) := by
    have hTailSplit := setIntegral_union
      (Ioc_disjoint_Ioi le_rfl : Disjoint (Ioc b.t (b.t+3)) (Ioi (b.t+3)))
      measurableSet_Ioi (hi ha).integrableOn (hi ha).integrableOn
    have ht₃ : b.t ≤ b.t+3 := by linarith
    rw [Ioc_union_Ioi_eq_Ioi ht₃] at hTailSplit
    rw [b.positive_split (hi ha),intervalIntegral.integral_of_le b.tp.le,
      intervalIntegral.integral_of_le ht₃,add_assoc,hTailSplit]
  have hNeg : |(-a)| ≤ 1 := by rwa [abs_neg]
  rw [hs.real_expect ha ((b.speed_meas a).pow_const 2),pair_split (hi ha)]
  simp only [f,b.speed_neg,b.pdf_neg] at hHalf hCentral hTail hRest ⊢
  rw [hHalf ha,hHalf hNeg]
  unfold projectedVelocityBound
  have hCa := hCentral ha
  have hCn := hCentral hNeg
  have hTa := hTail ha
  have hTn := hTail hNeg
  have hRa := hRest ha
  have hRn := hRest hNeg
  change _ ≤ (2/b.c)*(∑ i ∈ Finset.range 6, _) + 2*(∑ i ∈ Finset.range 96, _) + _
  linear_combination hCa+hCn+hTa+hTn+hRa+hRn

end
end V8.RealModel.TailBridge

