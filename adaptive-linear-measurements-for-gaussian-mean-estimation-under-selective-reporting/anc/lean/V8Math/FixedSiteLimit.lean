import V8Math.StarGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge
open scoped Topology
variable {ι : Type*} {F : Filter ι} {ε t : ι → ℝ} {m : ι → ℕ}

theorem FixedSite.lower_index {n : ℕ} {e v : ℝ} (hs : FixedSite n e v)
    (he : e ∈ Ioc (0:ℝ) (1/2)) : n*e^2/4 ≤ tailIndex v := by
  rw [(fixedSite_iff.mp hs).2]
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul (base_unit he).1 (pow_le_pow_left₀
      (by linarith [he.1] : 0 ≤ e/2) (radius_compare he).1 2)
        (sq_nonneg _) (base_positive he).le) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hi]

theorem site_growth (hs : ∀ᶠ i in F, FixedSite (m i) (ε i) (t i))
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2))
    (hm : Tendsto (fun i => m i*ε i^2) F atTop) :
    Tendsto t F atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [hs,he,hm.eventually (eventually_ge_atTop (4*tailIndex (max 0 x)))]
    with i hi hε hn
  by_contra! h
  have hh := tailIndex_mono (mem_Ici.mpr hi.1.le) (mem_Ici.mpr (le_max_left _ _))
    (h.trans_le (le_max_right _ _))
  linarith only [hh,hn,hi.lower_index hε]

theorem fixedThreshold_limit (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2))
    (hm : Tendsto (fun i => m i*ε i^2) F atTop) :
    Tendsto (fun i => fixedThreshold (m i) (ε i)) F atTop := by
  refine site_growth ?_ he hm
  filter_upwards [he,hm.eventually (eventually_gt_atTop 0)] with i hi hp
  apply fixedThreshold_spec hi
  by_contra! hn
  have hz := Nat.eq_zero_of_le_zero hn
  simp [hz] at hp

theorem uniform_fixed_lower {ξ : ℝ} (hx : 0 < ξ) :
    ∀ᶠ z : ℝ in atTop, ∀ (N m : ℕ) (ε t : ℝ), ε ∈ Ioc (0:ℝ) (1/2) →
      FixedSite m ε t → z ≤ m*ε^2 →
      (radius ε)^2*(1/t^2-(2+ξ)/t^4) ≤ fixedMinimax N m ε := by
  let T := max (128:ℝ) (128/ξ)
  have hT : 128 ≤ T := le_max_left _ _
  filter_upwards [eventually_ge_atTop (4*tailIndex T)] with z hz
  intro N n e v he hs hn
  have ht : T ≤ v := by
    by_contra! h
    have hh := tailIndex_mono (mem_Ici.mpr hs.1.le)
      (mem_Ici.mpr (by linarith : 0 ≤ T)) h
    linarith only [hh,hz,hn,hs.lower_index he]
  have hp := hs.1
  have hξ := (div_le_iff₀ hx).mp ((show 128/ξ ≤ T by exact le_max_right _ _).trans ht)
  apply le_trans _ (fixed_sharp_lower he (hT.trans ht) hs N)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h2 : 128 ≤ v^2*ξ := hξ.trans (mul_le_mul_of_nonneg_right (by nlinarith) hx.le)
  field_simp
  linarith

end
end V8.RealModel
