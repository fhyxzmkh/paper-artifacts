import V8Math.CapFiber
import V8Math.CapPostBound

open Real MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace V8.RealModel
noncomputable section

/-- The same scalar multiplier is used on every fiber. -/
def capWeight (x M : ℝ) := 1.13 / (8*x*(capBiasUnit*√M))

theorem capWeight_ge {x E M g : ℝ} {p : ℕ} (h : CapRange p E M g)
    (hx : 0 < x) (he : x ≤ E) : 1 ≤ capWeight x M := by
  have hb := biasUnit_pos
  obtain ⟨_,_,hm,_,_⟩ := capRange_conditions h
  have hM : 0 < M := by linarith
  unfold capWeight
  rw [le_div_iff₀ (by positivity)]
  have h1 : 8*x*(capBiasUnit*√M) ≤ 8*E*(1*√M) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right biasUnit_bounds.2.2.2
      (Real.sqrt_nonneg _)) (by positivity) (by linarith)
  have h2 : 8*E*(1*√M) ≤ 1.13 := by
    cases h with
    | first =>
      have hroot : √100 ≤ (10:ℝ) := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
    | second =>
      have hroot : √250 ≤ (16:ℝ) := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
  linarith

/-- M may be the table floor or the exact augmented sample size times x². -/
structure SamplingPrice (x N M : ℝ) : Prop where
  pos : 0 < M
  enough : M ≤ (N+100)*x^2
  weight : 1 ≤ capWeight x M

theorem range_price {x E M g N : ℝ} {p : ℕ} (h : CapRange p E M g)
    (hx : 0 < x) (he : x ≤ E) (hs : M ≤ N*x^2) : SamplingPrice x N M :=
  ⟨lt_of_lt_of_le (by norm_num) (capRange_conditions h).2.2.1,
    by linarith only [hs,sq_nonneg x],capWeight_ge h hx he⟩

theorem capMeanCost_lower {x : ℝ} (hx : 0 < x) (he : x ≤ 0.01) :
    (1.13*x)^2 ≤ capMeanCost x := by
  have h₁ := mul_le_mul biasUnit_bounds.2.1 (pow_le_pow_left₀ hx.le he 2)
    (sq_nonneg x) (by norm_num)
  have h₂ := mul_le_mul
    (show 128+6.1*capBiasUnit^2 ≤ 131.88339 by linarith only [biasUnit_bounds.2.1])
    (pow_le_pow_left₀ hx.le he 4) (by positivity) (by norm_num)
  unfold capMeanCost capSquare
  linarith only [h₁,h₂,pow_le_pow_left₀ hx.le he 2]

theorem cap_weight_sampling {x M N : ℝ} (hx : 0 < x) (hM : 0 < M)
    (hs : M ≤ (N+100)*x^2) :
    (1.13*x)^2 ≤ capSquare x*(N+100)*(capWeight x M)^2 * (64*x^4) := by
  have hb := biasUnit_pos
  unfold capSquare capWeight
  rw [div_pow,mul_pow (8*x),mul_pow capBiasUnit,Real.sq_sqrt hM.le]
  field_simp
  nlinarith

theorem cap_weight_cost {x M : ℝ} (hx : 0 < x) (hM : 0 < M) :
    128*capWeight x M*x^4 = x^2 * capCrossCost x M := by
  have hb := biasUnit_pos
  unfold capWeight capCrossCost
  field_simp
  ring

theorem cap_keep_sampling {x E M₀ M N g v : ℝ} {p : ℕ} (h : CapRange p E M₀ g)
    (hx : 0 < x) (he : x ≤ E) (hn : 0 ≤ N) (hs : SamplingPrice x N M)
    (hv : 1 ≤ capSquare x * (N+100)*v^2) :
    capMeanCost x/(N+100) ≤ capSquare x *
      (capMeanCost x*v^2-v^2/capWeight x M*(1.13*x)^2+capWeight x M*(64*x^4)) := by
  have ht := hs.weight
  have ht0 : 0 < capWeight x M := by linarith
  obtain ⟨_,hE,_,_⟩ := capRange_conditions h
  have hh := capMeanCost_lower hx (he.trans hE)
  have hg : 0 ≤ capMeanCost x := le_trans (sq_nonneg _) hh
  have hb : 0 ≤ capWeight x M*capMeanCost x-(1.13*x)^2 :=
    sub_nonneg.mpr (hh.trans (le_mul_of_one_le_left hg ht))
  have hmul := mul_le_mul_of_nonneg_right hv hb
  have hk := cap_weight_sampling hx hs.pos hs.enough
  rw [div_le_iff₀ (by positivity : 0 < N+100)]
  apply le_of_mul_le_mul_left _ ht0
  have hc : capWeight x M*(v^2/capWeight x M) = v^2 := mul_div_cancel₀ _ ht0.ne'
  linarith only [hmul,hk,congrArg (fun y => capSquare x*(N+100)*y*(1.13*x)^2) hc]

/-- All posterior costs, the shared pilot term and the prior tail, in
    original MSE units. The inputs are bounds on three Gaussian integrals. -/
theorem cap_loss_algebra {x E M₀ M N g v D R A : ℝ} {p : ℕ} (h : CapRange p E M₀ g)
    (hx : 0 < x) (he : x ≤ E) (hn : 0 ≤ N) (hs : SamplingPrice x N M)
    (hv : 1 ≤ capSquare x * (N+100)*v^2) (hl : 100*capSquare x*v^2 ≤ 1)
    (hD : D ≤ capExcess p x + 0.061*x^2*(100*capSquare x*v^2))
    (hR : R ≤ 64*x^4) (hA : A ≤ 81*x^4) :
    capL p N x M + 1/10^18 ≤ capSquare x *
      (1+(1-capSquare x)*v^2 - predGain x v (capWeight x M) D R A) := by
  obtain ⟨_,hE,_,_,_,hp,_⟩ := capRange_conditions h
  have ht := hs.weight
  have hb := cap_predGain_bound (v := v) hx (he.trans hE) hp hl ht hD hR hA
  have hsam := cap_keep_sampling h hx he hn hs hv
  have hcost := cap_weight_cost hx hs.pos
  have hcore : capL p N x M + 1/10^18 ≤
      capSquare x * (1+(1-capSquare x)*v^2 -
        (capExcess p x + 0.061*x^2*(100*capSquare x*v^2) + 136*x^4 +
        v^2/capWeight x M*(1.13*x)^2 + (2*v^2+capWeight x M-1)*(64*x^4))) := by
    unfold capL capScale
    have hcost' := congrArg (fun z => capSquare x*z) hcost
    unfold capMeanCost capSquare at *
    linarith only [hsam,hcost']
  exact hcore.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (by
    unfold capSquare
    positivity))

end
end V8.RealModel
