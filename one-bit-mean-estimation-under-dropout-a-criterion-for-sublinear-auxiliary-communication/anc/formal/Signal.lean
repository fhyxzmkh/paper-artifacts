import Scales
import Fluctuation
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1600000

theorem eighth {x V : ℝ} (h : 0 ≤ V) (hs : 64*x^2 ≤ V^2) :
    -V/8 ≤ x ∧ x ≤ V/8 := by constructor <;> nlinarith

theorem shared_charge {v V a J R C w : ℝ}
    (hv : 0 < v) (hV : v ≤ V) (hj : 0 < J)
    (hr : 0 ≤ R) (hc : 0 ≤ C)
    (ha : a ≤ J*v) (hb : 4096*R*C ≤ J*v)
    (hw : (4*J*w)^2 ≤ 4*R*(128*(C*(J*V+a)))) :
    -V/8 ≤ w := by
  have h0 := mul_le_mul_of_nonneg_left hV hj.le
  have h1 : 4096*R*C ≤ J*V := hb.trans h0
  have h2 : J*V+a ≤ 2*(J*V) := by linarith
  have h3 : (4096*R*C)*(J*V+a) ≤ (J*V)*(2*(J*V)) := by
    rw [mul_comm (4096*R*C),mul_comm (J*V) (2*_)]
    exact mul_le_mul h2 h1 (by positivity) (by have := hv.trans_le hV; positivity)
  have h4 : 64*w^2 ≤ V^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
    linarith
  exact (eighth (hv.le.trans hV) h4).1

/-- Numerical design constraints, chosen in the order theta, a=k0,
    J, t, then s. The parameters do not depend on d. -/
structure Design (v R Y a J C K theta t : ℝ) : Prop where
  hv : 0 < v
  hR : 0 ≤ R
  hY : 0 ≤ Y
  hC : 0 ≤ C
  ha : 0 < a
  hj : 0 < J
  h0 : 1024 ≤ a*v
  h1 : 1024*R ≤ a*v
  h2 : 2048*R*theta ≤ v
  h3 : a ≤ J*v
  h4 : 4096*R*C ≤ J*v
  h5 : 128*Y*K^3*t^2 ≤ v^2

theorem signal_budget {v R Y a J C K theta t V loss signed endpt diffuse heavy resid : ℝ}
    (par : Design v R Y a J C K theta t) (hV : v ≤ V)
    (hl : loss^2 ≤ 16*V/a)
    (hs : -v/8 ≤ signed)
    (he : endpt^2 ≤ R*(16*V/a))
    (hd : diffuse^2 ≤ R*(32*theta*V))
    (hh : (4*J*heavy)^2 ≤ 4*R*(128*(C*(J*V+a))))
    (hz : resid^2 ≤ Y*(2*K^3*t^2)) :
    v/4 ≤ (V-loss) + signed + endpt + diffuse + heavy - resid := by
  have hv := par.hv.trans_le hV
  have ha := par.ha
  have hj := par.hj
  have l : 64*loss^2 ≤ V^2 := by
    rw [le_div_iff₀ ha] at hl
    apply le_of_mul_le_mul_right _ ha
    linarith [mul_le_mul_of_nonneg_right
      (par.h0.trans (mul_le_mul_of_nonneg_left hV ha.le)) hv.le]
  have e : 64*endpt^2 ≤ V^2 := by
    rw [← mul_div_assoc,le_div_iff₀ ha] at he
    apply le_of_mul_le_mul_right _ ha
    linarith [mul_le_mul_of_nonneg_right
      (par.h1.trans (mul_le_mul_of_nonneg_left hV ha.le)) hv.le]
  have d : 64*diffuse^2 ≤ V^2 := by
    linarith [mul_le_mul_of_nonneg_right (par.h2.trans hV) hv.le]
  have z : 64*resid^2 ≤ V^2 := by
    linarith [par.h5,pow_le_pow_left₀ par.hv.le hV 2]
  have h := shared_charge par.hv hV hj par.hR par.hC par.h3 par.h4 hh
  linarith [(eighth hv.le l).2,(eighth hv.le e).1,(eighth hv.le d).1,(eighth hv.le z).2]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- An L2 bound together with the hypotheses needed for integration. -/
structure Energy (μ : Measure Ω) (f : Ω → ℝ) (b : ℝ) : Prop where
  hi : Integrable (fun x => (f x)^2) μ
  he : (∫ x, (f x)^2 ∂μ) ≤ b

theorem Energy.cross {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}
    (hf : Energy μ f a) (hg : Energy μ g b) (hc : Integrable (fun x => f x*g x) μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ a*b :=
  error_general μ f g a b hf.hi hg.hi hc hf.he hg.he

theorem shared_moment (ν : Measure Ξ) (err : Ξ → ℝ) (F : ℕ → Ξ → ℝ)
    (q : ℕ → ℝ) (a R C V : ℝ) (J : ℕ)
    (ha : 0 ≤ a)
    (he : Energy ν err (4*R))
    (hi : ∀ i ∈ range J, Integrable (F i) ν)
    (hm : ∀ i x, |F i x| ≤ 16*(a*2^i))
    (hl : ∀ i ∈ range J, (∫ x, |F i x| ∂ν) ≤ 2*q i)
    (hs : Integrable (fun x => (∑ i ∈ range J, F i x)^2) ν)
    (hx : Integrable (fun x => err x*(∑ i ∈ range J, F i x)) ν)
    (htree : (∑ i ∈ range J, (a*2^i)*q i) ≤ C*(J*V+a)) :
    (∫ x, err x*(∑ i ∈ range J, F i x) ∂ν)^2 ≤ 4*R*(128*(C*(J*V+a))) := by
  apply he.cross _ hx
  exact ⟨hs, (energy_general ν F a ha J q hi hm hl hs).trans
    (mul_le_mul_of_nonneg_left htree (by norm_num))⟩


/-- Main assembly. μ includes the uniform coordinate, ν conditions only
    that coordinate on its adjacent-level label. Z is the count-conditional
    mean, left abstract so the moment estimates can be checked separately. -/
theorem aligned_signal (μ : Measure Ω) (ν : Measure Ξ)
    (T y Y e Z signed endpoint diffuse heavy : Ω → ℝ)
    (err : Ξ → ℝ) (F : ℕ → Ξ → ℝ) (q G : ℕ → ℝ)
    (rho R RY a C K theta t V : ℝ) (J : ℕ)
    (par : Design (rho/288) R RY a J C K theta t)
    (hj : 2 ≤ J) (hG : ∀ i, 0 ≤ G i)
    (hpair : ∀ i ∈ range (J-1), rho ≤ 128*G (i+1)+16*G i)
    (havg : V = (∑ i ∈ range J, G i)/J)
    (hT : ∀ x, T x = signed x + endpoint x + diffuse x + heavy x)
    (hY : ∀ x, Y x = y x + e x)
    (he : Energy μ e R) (hy : Energy μ Y RY)
    (hend : Energy μ endpoint (16*V/a))
    (hdif : Energy μ diffuse (32*theta*V))
    (hz : Energy μ Z (2*K^3*t^2))
    (ht : (V-(∫ x, T x*y x ∂μ))^2 ≤ 16*V/a)
    (hsig : -(rho/288)/8 ≤ ∫ x, e x*signed x ∂μ)
    (href : Energy ν err (4*R))
    (hi : ∀ i ∈ range J, Integrable (F i) ν)
    (hm : ∀ i x, |F i x| ≤ 16*(a*2^i))
    (hl : ∀ i ∈ range J, (∫ x, |F i x| ∂ν) ≤ 2*q i)
    (hs : Integrable (fun x => (∑ i ∈ range J, F i x)^2) ν)
    (hx : Integrable (fun x => err x*(∑ i ∈ range J, F i x)) ν)
    (htree : (∑ i ∈ range J, (a*2^i)*q i) ≤ C*(J*V+a))
    (hrep : 4*J*(∫ x, e x*heavy x ∂μ) =
        ∫ x, err x*(∑ i ∈ range J, F i x) ∂ν)
    (i0 : Integrable (fun x => T x*y x) μ)
    (i1 : Integrable (fun x => e x*signed x) μ)
    (i2 : Integrable (fun x => e x*endpoint x) μ)
    (i3 : Integrable (fun x => e x*diffuse x) μ)
    (i4 : Integrable (fun x => e x*heavy x) μ)
    (i5 : Integrable (fun x => Y x*Z x) μ) :
    rho/1152 ≤ ∫ x, (T x-Z x)*Y x ∂μ := by
  have hV : rho/288 ≤ V := by
    rw [havg]
    exact average_energy G rho J hG (by linarith [par.hv]) hj hpair
  have h := shared_moment ν err F q a R C V J par.ha.le href hi hm hl hs hx htree
  rw [← hrep] at h
  have low := signal_budget par hV ht hsig (he.cross hend i2) (he.cross hdif i3)
    h (hy.cross hz i5)
  have eq (x : Ω) : (T x-Z x)*Y x =
      T x*y x + e x*signed x + e x*endpoint x + e x*diffuse x + e x*heavy x - Y x*Z x := by
    rw [hT x,hY x]
    ring
  have j1 : Integrable (fun x => T x*y x + e x*signed x) μ := i0.add i1
  have j2 : Integrable (fun x => T x*y x + e x*signed x + e x*endpoint x) μ := j1.add i2
  have j3 : Integrable (fun x => T x*y x + e x*signed x + e x*endpoint x + e x*diffuse x) μ :=
    j2.add i3
  have j4 : Integrable (fun x => T x*y x + e x*signed x + e x*endpoint x +
      e x*diffuse x + e x*heavy x) μ := j3.add i4
  simp_rw [eq]
  rw [integral_sub j4 i5,integral_add j3 i4,integral_add j2 i3,
    integral_add j1 i2,integral_add i0 i1]
  linarith

end Dropout

#print axioms Dropout.eighth
#print axioms Dropout.shared_charge
#print axioms Dropout.signal_budget
#print axioms Dropout.Energy.cross
#print axioms Dropout.shared_moment
#print axioms Dropout.aligned_signal
