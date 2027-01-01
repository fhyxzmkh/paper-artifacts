import ResidualMean
import PhysicalInput
import PublicInfo
open MeasureTheory Finset
set_option maxHeartbeats 1800000
noncomputable section
namespace Dropout

/-- A sufficient, deliberately nonoptimal budget for the exact v3 mixture.
    Each of the two groups of three penalties costs at most V/8. -/
structure V3Budget (v R Y a A θ H P K C b : ℝ) (J F : ℕ) : Prop where
  hv : 0 < v
  hr : 0 ≤ R
  hy : 0 ≤ Y
  ha : 0 < a
  hA : 0 < A
  hH : 0 ≤ H
  hj : 0 < J
  smooth : 3600 ≤ A^2*v
  endpoint : 2304*R ≤ a*v
  diffuse : 9216*R*θ ≤ v
  sparse : 12*P ≤ v
  rare : 576*R*P ≤ v^2
  size : a ≤ J*v
  tree : 4608*R*H ≤ J*v
  step : 768*Y*stepConstant K C b*K ≤ F*v^2

variable {v V R Y a A θ H P K C b B : ℝ} {J F : ℕ}

theorem v3_budget (p : V3Budget v R Y a A θ H P K C b J F) (hV : v ≤ V)
    (hf : 0 < F) {edge rare diffuse heavy residual : ℝ}
    (ee : edge^2 ≤ R*(4*V/a))
    (er : rare^2 ≤ R*P) (ed : diffuse^2 ≤ R*(16*θ*V))
    (eh : (8*J*heavy)^2 ≤ 2*R*(128*(H*(J*V+a))))
    (ez : residual^2 ≤ Y*(residualBudget K C b F/2)) :
    (5*Real.sqrt V/A)/2-edge-diffuse ≤ V/8 ∧
    P/2-rare-heavy ≤ V/8 ∧ residual ≤ v/16 := by
  have h0 := p.hv.trans_le hV
  have ha := p.ha
  have hA := p.hA
  have hj : 0 < (J:ℝ) := by exact_mod_cast p.hj
  have hF : 0 < (F:ℝ) := by exact_mod_cast hf
  have hs : 5*Real.sqrt V/A/2 ≤ V/24 := by
    have h1 : 3600 ≤ A^2*V := p.smooth.trans (mul_le_mul_of_nonneg_left hV (sq_nonneg A))
    have h2 : (60*Real.sqrt V)^2 ≤ (A*V)^2 := by
      rw [mul_pow,Real.sq_sqrt h0.le]
      nlinarith [mul_le_mul_of_nonneg_right h1 h0.le]
    have h3 : 60*Real.sqrt V ≤ A*V := by nlinarith [mul_pos hA h0]
    field_simp
    linarith
  have he : -edge ≤ V/24 := by
    have h1 : 2304*R ≤ a*V := p.endpoint.trans (mul_le_mul_of_nonneg_left hV ha.le)
    rw [← mul_div_assoc, le_div_iff₀ ha] at ee
    have h2 : 576*edge^2 ≤ V^2 := by
      apply le_of_mul_le_mul_left _ ha
      linarith [mul_le_mul_of_nonneg_right h1 h0.le]
    nlinarith
  have hd : -diffuse ≤ V/24 := by
    have h1 := mul_le_mul_of_nonneg_right (p.diffuse.trans hV) h0.le
    nlinarith
  have hu : -rare ≤ V/24 := by
    nlinarith [p.rare, p.hv]
  have hw : -heavy ≤ V/24 := by
    have h1 : a ≤ J*V := p.size.trans (mul_le_mul_of_nonneg_left hV hj.le)
    have h2 : 4608*R*H ≤ J*V := p.tree.trans (mul_le_mul_of_nonneg_left hV hj.le)
    have h3 := mul_le_mul h2 (show J*V+a ≤ 2*(J*V) by linarith)
      (show 0 ≤ J*V+a by positivity) (show 0 ≤ J*V by positivity)
    have h4 : 576*heavy^2 ≤ V^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
      linarith
    nlinarith
  have hz : residual ≤ v/16 := by
    unfold residualBudget at ez
    field_simp at ez
    have h1 : 256*residual^2 ≤ v^2 := by
      apply le_of_mul_le_mul_left _ hF
      linarith [p.step]
    nlinarith [p.hv]
  exact ⟨by linarith,by linarith [p.sparse],hz⟩

variable {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]

/-- Averages here are normalized per coordinate. Z denotes the count
    projection; e is a physical error, not a fresh copy for each scale. -/
structure V3Experiment (ν : Measure Ω) (μ : Measure Ξ) (η : Measure Γ)
    (v R Y K C b d t : ℝ) (J F : ℕ) where
  V : ℝ
  a : ℝ
  A : ℝ
  θ : ℝ
  H : ℝ
  P : ℝ
  B : ℝ
  budget : V3Budget v R Y a A θ H P K C b J F
  signal : v ≤ V
  stepLaw : WindowBatch μ K C b F
  moving : MovingWindows η B a H V R J
  T : Ω → ℝ
  Z : Ω → ℝ
  y : Ω → ℝ
  out : Ω → ℝ
  e : Ω → ℝ
  signed : Ω → ℝ
  edge : Ω → ℝ
  rare : Ω → ℝ
  diffuse : Ω → ℝ
  heavy : Ω → ℝ
  splitT : ∀ x, T x = signed x + edge x + rare x + diffuse x + heavy x
  splitY : ∀ x, out x = y x + e x
  err : Energy ν e R
  output : Energy ν out Y
  endpoint : Energy ν edge (4*V/a)
  sparse : Energy ν rare P
  light : Energy ν diffuse (16*θ*V)
  iz : Integrable (fun x => (Z x)^2) ν
  project : (∫ x, (Z x)^2 ∂ν) =
    ((∫ x, ∑ j ∈ range F, residualMass (stepLaw.slice x j) ∂μ)/F)/2
  repr : (∫ x, e x * heavy x ∂ν) = heavyTerm moving
  target : (V-P-5*Real.sqrt V/A)/2 ≤ ∫ x, T x * y x ∂ν
  bias : -v/16 ≤ ∫ x, e x*signed x ∂ν
  total : t = d * ∫ x, (T x - Z x)*out x ∂ν
  i0 : Integrable (fun x => T x*y x) ν
  i1 : Integrable (fun x => e x*signed x) ν
  i2 : Integrable (fun x => e x*edge x) ν
  i3 : Integrable (fun x => e x*rare x) ν
  i4 : Integrable (fun x => e x*diffuse x) ν
  i5 : Integrable (fun x => e x*heavy x) ν
  i6 : Integrable (fun x => out x*Z x) ν

theorem local_certificate {ν : Measure Ω} {μ : Measure Ξ} {η : Measure Γ} [SFinite η]
    {d t : ℝ} (hd : 1 ≤ d) (w : V3Experiment ν μ η v R Y K C b d t J F) :
    v/8*d ≤ t := by
  have hz := projected_energy ν w.Z w.stepLaw w.iz w.project
  have hw := physical_shared w.moving w.budget.hj
  rw [← w.repr] at hw
  obtain ⟨h1,h2,h3⟩ := v3_budget w.budget w.signal w.stepLaw.hF
    (w.err.cross w.endpoint w.i2) (w.err.cross w.sparse w.i3)
    (w.err.cross w.light w.i4) hw (w.output.cross hz w.i6)
  have eq (x : Ω) : (w.T x - w.Z x)*w.out x =
      w.T x*w.y x + w.e x*w.signed x + w.e x*w.edge x + w.e x*w.rare x +
      w.e x*w.diffuse x + w.e x*w.heavy x - w.out x*w.Z x := by
    rw [w.splitT x,w.splitY x]
    ring
  have e : (∫ x, (w.T x-w.Z x)*w.out x ∂ν) =
      (∫ x, w.T x*w.y x ∂ν) + (∫ x, w.e x*w.signed x ∂ν) +
      (∫ x, w.e x*w.edge x ∂ν) + (∫ x, w.e x*w.rare x ∂ν) +
      (∫ x, w.e x*w.diffuse x ∂ν) + (∫ x, w.e x*w.heavy x ∂ν) -
      (∫ x, w.out x*w.Z x ∂ν) := by
    simp_rw [eq]
    have i01 := w.i0.add w.i1
    have i02 := i01.add w.i2
    have i03 := i02.add w.i3
    have i04 := i03.add w.i4
    have i05 := i04.add w.i5
    change (∫ x, ((((((fun r => w.T r*w.y r) + (fun r => w.e r*w.signed r)) +
      (fun r => w.e r*w.edge r)) + (fun r => w.e r*w.rare r)) +
      (fun r => w.e r*w.diffuse r)) + (fun r => w.e r*w.heavy r) -
      (fun r => w.out r*w.Z r)) x ∂ν) = _
    rw [integral_sub' i05 w.i6,integral_add' i04 w.i5,integral_add' i03 w.i4,
      integral_add' i02 w.i3,integral_add' i01 w.i2,integral_add' w.i0 w.i1]
  rw [w.total,mul_comm d]
  apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ d)
  linarith [w.target,w.bias,w.signal]

end Dropout

#print axioms Dropout.v3_budget
#print axioms Dropout.local_certificate
