import Mathlib.Analysis.Calculus.Deriv.Inverse
import V8Math.Mills

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

def level (t x : ℝ) := Real.log (Q t) - Real.log (Q x)
def quantile (t : ℝ) := Function.invFun (level t)
def R (x : ℝ) := Q x / phi x
def U (x : ℝ) := 1-x*R x
def J (x : ℝ) := R x-x*U x

theorem dlevel (t x : ℝ) : HasDerivAt (level t) (H x) x := by
  unfold level
  simpa [H,neg_div] using ((dQ x).log (Q_pos x).ne').const_sub (Real.log (Q t))

theorem level_mono (t : ℝ) : StrictMono (level t) :=
  strictMono_of_hasDerivAt_pos (dlevel t) H_pos

theorem level_increase (t : ℝ) {x y : ℝ} (h : x ≤ y) :
    (y^2-x^2)/2 ≤ level t y - level t x := by
  have h' := score_secant 0 (neg_le_neg h)
  simp only [score,zero_sub,neg_neg] at h'
  unfold level; linarith

theorem quantile_spec {t w : ℝ} (ht : 4 ≤ t) (hw : -3 ≤ w) :
    level t (quantile t w) = w ∧ t/2 ≤ quantile t w := by
  have hl : level t (t/2) ≤ w := by
    have h := level_increase t (show t/2 ≤ t by linarith)
    rw [show level t t = 0 by simp [level]] at h
    nlinarith
  have hh : w ≤ level t (t+|w|) := by
    have h := level_increase t (show t ≤ t+|w| by simp)
    rw [show level t t = 0 by simp [level]] at h
    nlinarith [le_abs_self w,abs_nonneg w,mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg w)]
  have e : level t (quantile t w) = w := by
    apply Function.invFun_eq
    obtain ⟨x,_,h⟩ := intermediate_value_Icc
      (by linarith [abs_nonneg w] : t/2 ≤ t+|w|) (f:=level t)
      (fun x _ => (dlevel t x).continuousAt.continuousWithinAt)
      (show w ∈ Icc _ _ from ⟨hl,hh⟩)
    exact ⟨x,h⟩
  exact ⟨e,(level_mono t).le_iff_le.mp (hl.trans e.ge)⟩

theorem quantile_tail {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    Q (quantile t w) = Q t * Real.exp (-w) := by
  apply Real.log_injOn_pos (Q_pos _) (mul_pos (Q_pos _) (Real.exp_pos _))
  change Real.log (Q (quantile t w)) = Real.log (Q t * Real.exp (-w))
  rw [Real.log_mul (Q_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h := (quantile_spec ht (by linarith : -3 ≤ w)).1
  unfold level at h; linarith

theorem quantile_zero (t : ℝ) : quantile t 0 = t := by
  have h := Function.leftInverse_invFun (level_mono t).injective t
  rwa [show level t t = 0 by simp [level]] at h

theorem dquantile {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    HasDerivAt (quantile t) (R (quantile t w)) w := by
  have he : ∀ᶠ z in 𝓝 w, level t (quantile t z) = z := by
    filter_upwards [lt_mem_nhds (by linarith : -3 < w)] with z hz
    exact (quantile_spec ht (le_of_lt hz)).1
  have hc : ContinuousAt (quantile t) w := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have h := (level_mono t) ha
      rw [he.self_of_nhds] at h
      filter_upwards [he,lt_mem_nhds h] with z hz hz'
      exact (level_mono t).lt_iff_lt.mp (by rw [hz]; exact hz')
    · intro a ha
      have h := (level_mono t) ha
      rw [he.self_of_nhds] at h
      filter_upwards [he,gt_mem_nhds h] with z hz hz'
      exact (level_mono t).lt_iff_lt.mp (by rw [hz]; exact hz')
  simpa only [H,R,inv_div] using
    HasDerivAt.of_local_left_inverse hc (dlevel t _) (H_pos _).ne' he

/-- The first three derivatives of the inverse tail are controlled without
    differentiating an asymptotic remainder. -/
theorem R_deriv (x : ℝ) : HasDerivAt R (-U x) x := by
  unfold U R
  convert (dQ x).div (dphi x) (phi_pos _).ne' using 1
  have hp := phi_pos x
  field_simp
  ring

theorem U_deriv (x : ℝ) : HasDerivAt U (-J x) x := by
  unfold J
  convert ((hasDerivAt_id' x).mul (R_deriv x)).const_sub 1 using 1
  · rfl
  · ring

theorem ratio_bounds {x : ℝ} (hx : 0 < x) :
    R x ∈ Icc (0:ℝ) (1/x) ∧ U x ∈ Icc (0:ℝ) (1/x^2) ∧ J x ∈ Icc (0:ℝ) (2/x^3) := by
  have hl : x/(x^2+1) ≤ R x := by
    rw [R,le_div_iff₀ (phi_pos _),mul_comm]; exact mills_lower x
  have hu : R x ≤ (x^2+2)/(x*(x^2+3)) := by
    rw [R,div_le_iff₀ (phi_pos _),mul_comm]; exact mills_upper hx
  have hn : 0 ≤ R x := (div_pos (Q_pos _) (phi_pos _)).le
  have h : x * R x ≤ 1 := by
    rw [R,← mul_div_assoc,div_le_iff₀ (phi_pos _),one_mul]; exact mills x
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hu
  have hj : 0 ≤ J x := by unfold J U; linarith
  have b : x * U x ≤ R x := by unfold J at hj; linarith
  refine ⟨⟨hn,(le_div_iff₀ hx).mpr (by linarith)⟩,⟨sub_nonneg.mpr h,?_⟩,hj,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left b hx.le]
  · have hc : J x * (x*(x^2+3)) ≤ 2 := by
      unfold J U
      linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x^2+1)]
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hx.le hj]

def second (x : ℝ) := -U x * R x
def third (x : ℝ) := (J x * R x + U x^2) * R x

theorem at_center {x : ℝ} (hx : 0 < x) :
    |R x - (1/x-1/x^3)| ≤ 3/x^5 ∧ |second x + 1/x^3| ≤ 4/x^5 := by
  obtain ⟨_,⟨hu,hu'⟩,⟨hj,hj'⟩⟩ := ratio_bounds hx
  have hi : 0 ≤ U x + x * J x := by positivity
  have hu2 : x^2 * U x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hu'
  have hj3 : x^3 * J x ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hj'
  have a : R x - (1/x-1/x^3) = (U x+x*J x)/x^3 := by
    unfold J U; field_simp; ring
  have b : second x + 1/x^3 = (U x + x*J x + x^2*U x^2)/x^3 := by
    unfold second J U; field_simp; ring
  have h : x^2*U x ≤ 1 := hu2
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ x^2*U x) h
  rw [a,b,abs_of_nonneg (div_nonneg hi (by positivity)),
    abs_of_nonneg (div_nonneg (add_nonneg hi (by positivity)) (by positivity))]
  constructor <;> field_simp <;> linarith

theorem third_bound {x : ℝ} (hx : 0 < x) : |third x| ≤ 3/x^5 := by
  obtain ⟨⟨hr,hr'⟩,⟨hu,hu'⟩,⟨hj,hj'⟩⟩ := ratio_bounds hx
  unfold third
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2/x^3 * (1/x) + (1/x^2)^2) * (1/x) :=
      mul_le_mul (add_le_add (mul_le_mul hj' hr' hr (by positivity))
        (pow_le_pow_left₀ hu hu' 2)) hr' hr (by positivity)
    _ = _ := by field_simp; ring

theorem quantile_second {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    HasDerivAt (fun z => R (quantile t z)) (second (quantile t w)) w :=
  (R_deriv _).comp w (dquantile ht hw)

theorem quantile_third {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    HasDerivAt (fun z => second (quantile t z)) (third (quantile t w)) w := by
  have h (x : ℝ) : HasDerivAt second (J x * R x + U x^2) x := by
    convert ((U_deriv x).neg.mul (R_deriv x)) using 1
    · rfl
    · simp only [Pi.neg_apply]; ring
  exact (h _).comp w (dquantile ht hw)

private theorem slope_control {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    |second (quantile t w) + 1/t^3| ≤ (4 + 96*|w|)/t^5 := by
  have ht' : 0 < t := by linarith
  have hb (z : ℝ) (hz : z ∈ Ici (-2:ℝ)) : ‖third (quantile t z)‖ ≤ 96/t^5 := by
    have hq := (quantile_spec ht (by linarith [mem_Ici.mp hz] : -3 ≤ z)).2
    rw [Real.norm_eq_abs]
    apply (third_bound (by linarith : 0 < quantile t z)).trans
    calc
      _ ≤ 3/(t/2)^5 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hq _)
      _ = _ := by field_simp; ring
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun z => second (quantile t z)) (f':=fun z => third (quantile t z))
    (fun z hz => (quantile_third ht hz).hasDerivWithinAt) hb (convex_Ici _)
    (show (0:ℝ) ∈ Ici (-2:ℝ) by norm_num) (show w ∈ Ici (-2:ℝ) from hw)
  rw [quantile_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hv
  calc
    _ = |(second (quantile t w)-second t) + (second t+1/t^3)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hv (at_center ht').2).trans (by
      apply le_of_eq; ring))

/-- treeproof.tex, width of the quantile interval. This is a single bound on
    the whole half-line w ≥ -2, allowing w to diverge arbitrarily with t. -/
theorem quantile_expansion {t w : ℝ} (ht : 4 ≤ t) (hw : -2 ≤ w) :
    |deriv (quantile t) w - (1/t - (1+w)/t^3)| ≤ 100*(1+w^2)/t^5 := by
  have ht' : 0 < t := by linarith
  let f := fun z => R (quantile t z) + z/t^3
  let d := fun z => second (quantile t z) + 1/t^3
  let S := Icc (min 0 w) (max 0 w)
  have hs (z : ℝ) (hz : z ∈ S) : -2 ≤ z ∧ |z| ≤ |w| := by
    have a := hz.1
    have b := hz.2
    simp only [min_def,max_def] at a b
    rw [abs_le]
    split_ifs at a b <;> exact ⟨by linarith,by
      constructor <;> linarith [abs_nonneg w,le_abs_self w,neg_le_abs w]⟩
  have hd (z : ℝ) (hz : z ∈ S) : HasDerivAt f (d z) z :=
    (quantile_second ht (hs z hz).1).add ((hasDerivAt_id' z).div_const _)
  have hb (z : ℝ) (hz : z ∈ S) : ‖d z‖ ≤ (4+96*|w|)/t^5 := by
    rw [Real.norm_eq_abs]
    exact (slope_control ht (hs z hz).1).trans (div_le_div_of_nonneg_right
      (by linarith [(hs z hz).2]) (by positivity))
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=d)
    (fun z hz => (hd z hz).hasDerivWithinAt) hb (convex_Icc _ _)
    (show (0:ℝ) ∈ S from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show w ∈ S from ⟨min_le_right _ _,le_max_right _ _⟩)
  unfold f at hv
  rw [quantile_zero,zero_div,add_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hv
  rw [(dquantile ht hw).deriv]
  calc
    _ = |(R (quantile t w)+w/t^3-R t) + (R t-(1/t-1/t^3))| := by ring_nf
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      apply (add_le_add hv (at_center ht').1).trans
      rw [div_mul_eq_mul_div,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (|w|-1),sq_abs w,sq_nonneg w]

/-- Keep the multiplicative half-width A in the error, even as A tends to zero.
    In the manuscript the center c is w_i + β. -/
theorem quantile_width {t c A : ℝ} (ht : 4 ≤ t) (hA : 0 ≤ A) (hc : -2 ≤ c-A) :
    |(quantile t (c+A)-quantile t (c-A))/2 - A*(1/t-(1+c)/t^3)| ≤
      100*A*(1+(|c|+A)^2)/t^5 := by
  let F (w : ℝ) := quantile t w - (w/t-(w+w^2/2)/t^3)
  let d (w : ℝ) := deriv (quantile t) w - (1/t-(1+w)/t^3)
  have ht' : 0 < t := by linarith
  have hd (w : ℝ) (hw : w ∈ Icc (c-A) (c+A)) : HasDerivAt F (d w) w := by
    have h := dquantile ht (hc.trans hw.1)
    unfold d
    rw [h.deriv]
    have i := hasDerivAt_id' w
    convert h.sub ((i.div_const t).sub
      ((i.add ((i.pow 2).div_const 2)).div_const (t^3))) using 1
    norm_num
  have hb (w : ℝ) (hw : w ∈ Icc (c-A) (c+A)) :
      ‖d w‖ ≤ 100*(1+(|c|+A)^2)/t^5 := by
    rw [Real.norm_eq_abs]
    apply (quantile_expansion ht (hc.trans hw.1)).trans
    have h : |w| ≤ |c|+A := by
      rw [abs_le]
      constructor <;> linarith [hw.1,hw.2,le_abs_self c,neg_le_abs c]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs w]
  have hh : c-A ≤ c+A := by linarith
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=F) (f':=d)
    (fun z hz => (hd z hz).hasDerivWithinAt) hb (convex_Icc _ _)
    (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh)] at hv
  have he : (quantile t (c+A)-quantile t (c-A))/2 - A*(1/t-(1+c)/t^3) =
      (F (c+A)-F (c-A))/2 := by unfold F; ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)).trans (by
    apply le_of_eq; ring)

end
end V8.RealModel
