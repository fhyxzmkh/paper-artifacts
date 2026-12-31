import V8Math.BatchComparison

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {v : NNReal}
    {ρ s τ r b : ℝ} {g : ℝ → ℝ}


theorem charge_infinite {D : ENNReal} {P : Measure ℝ} {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hn : 0 < n) (mf : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (h : Integrable f P → D ≤ ENNReal.ofReal (a*(n*∫ x, f x ∂P))) :
    D ≤ ENNReal.ofReal a * (n * ∫⁻ x, ENNReal.ofReal (f x) ∂P) := by
  by_cases hi : Integrable f P
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
    have he := h hi
    rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),
      ENNReal.ofReal_natCast] at he
    exact he
  · have he := mt (lintegral_ofReal_ne_top_iff_integrable mf.aestronglyMeasurable
      (ae_of_all P hf)).mp hi
    rw [not_ne_iff.mp he,ENNReal.mul_top (by exact_mod_cast hn.ne'),ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr ha).ne']
    exact le_top

def adaptiveCost (n N l : ℕ) (v : NNReal) (s : ℝ) (g : ℝ → ℝ) :=
  ENNReal.ofReal (614500/s^2) *
    min (N * ∫⁻ w, ENNReal.ofReal (g w^2) ∂gaussianReal 0 v)
      (n * ∫⁻ w, ENNReal.ofReal (weightedSquare l g w) ∂gaussianReal 0 v)

theorem kl_weight_factor (hs : 0 < s) (hr : ρ^2 ≤ 1) :
    ρ^2/(2*s^2)*1229000 ≤ 614500/s^2 := by
  field_simp
  linarith

namespace LinearPolicy

theorem InBatches.entropy_pos {d : LinearPolicy I n S} (hd : d.InBatches l)
    (P : Measure S) [IsProbabilityMeasure P] (μ : ℝ) (hs : 0 < s) (hr : ρ^2 ≤ 1)
    (hn : 0 < n) (hI : 0 < Fintype.card I)
    (hv : 1/2 ≤ (v:ℝ)) (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0) :
    klDiv (d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s 0))
      (d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s g)) ≤
    adaptiveCost n (Fintype.card I) l v s g := by
  have ha : 0 < 614500/s^2 := by positivity
  have hb := kl_weight_factor hs hr
  unfold adaptiveCost
  rw [mul_min_of_nonneg _ _ (by exact bot_le)]
  apply le_min
  · apply charge_infinite ha hI (mg.pow_const 2) (fun _ => sq_nonneg _)
    intro hi
    have hf := (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr hi
    refine (d.smooth_KL_total P μ ρ hs mg hf).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
      (integral_nonneg fun _ => sq_nonneg _))
    exact (le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 1229000)).trans hb
  · apply charge_infinite ha hn (weightedSquare_meas l mg) (weightedSquare_nonneg _ _)
    intro hi
    refine (d.smooth_kl P μ ρ hs mg (weightedSquare_lp mg hi)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (hd.cost P μ ρ hs hv mg hz hi) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity)
      (integral_nonneg (weightedSquare_nonneg _ _)))

theorem iidLaw_constant (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (h : n = 0 ∨ Fintype.card I = 0) :
    d.iidLaw P Q = P.map (fun a => (a,(0 : Fin n → ℝ))) := by
  have he : d.transcript = (fun a => (a,(0 : Fin n → ℝ))) ∘ Prod.fst := by
    funext z
    refine Prod.ext rfl (funext fun i => ?_)
    change d.record z i = 0
    rw [d.record_eq]
    rcases h with h|h
    · have := i.isLt
      omega
    · let _ := Fintype.card_eq_zero_iff.mp h
      simp [rowRead]
  rw [iidLaw,he,← map_before_preserving measurePreserving_fst
    (measurable_id'.prodMk measurable_const)]

theorem InBatches.entropy {d : LinearPolicy I n S} (hd : d.InBatches l)
    (P : Measure S) [IsProbabilityMeasure P] (μ : ℝ) (hs : 0 < s) (hr : ρ^2 ≤ 1)
    (hv : 1/2 ≤ (v:ℝ)) (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0) :
    klDiv (d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s 0))
      (d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s g)) ≤
    adaptiveCost n (Fintype.card I) l v s g := by
  by_cases h : n = 0 ∨ Fintype.card I = 0
  · let _ := smoothLaw_prob (gaussianReal 0 v) μ ρ s (show Measurable (0 : ℝ → ℝ) from measurable_const)
    let _ := smoothLaw_prob (gaussianReal 0 v) μ ρ s mg
    let _ := d.iidLaw_prob P (smoothLaw (gaussianReal 0 v) μ ρ s 0)
    have he : d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s g) =
        d.iidLaw P (smoothLaw (gaussianReal 0 v) μ ρ s 0) :=
      (d.iidLaw_constant P _ h).trans (d.iidLaw_constant P _ h).symm
    rw [he,klDiv_self]
    exact bot_le
  · exact hd.entropy_pos P μ hs hr (by omega) (by omega) hv mg hz

end LinearPolicy

end
end V8.RealModel
