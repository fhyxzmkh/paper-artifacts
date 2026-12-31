import V8Math.OUOutput
import V8Math.HeatApprox
import V8Math.TiltKL
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {f : ℝ → ℝ}

theorem gaussian_continuous_ae (hf : Integrable f standardG) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧
      ∀ᵐ x ∂standardG, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let e := fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
  have ha (n : ℕ) := (memLp_one_iff_integrable.mpr hf).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num) (show e n ≠ 0 from (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  choose g hg _ using ha
  have hn : Tendsto (fun n => eLpNorm (⇑(g n)-f) 1 standardG) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [eLpNorm_sub_comm]
    exact hg n
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun n => ⇑(g n)) (by norm_num : (1:ENNReal) ≠ 0) hn).exists_seq_tendsto_ae
  exact ⟨fun n => ⇑(g (s n)),fun n => (g (s n)).continuous,hs⟩

theorem bounded_smooth_ae (mf : Measurable f) (bf : UniformBound f) (hf : ∀ x, 0 ≤ f x) :
    ∃ (u : ℕ → HeatDatum) (M : ℝ), 0 < M ∧ (∀ n x, (u n).f x ≤ M) ∧
      ∀ᵐ x ∂standardG, Tendsto (fun n => (u n).f x) atTop (𝓝 (f x)) := by
  obtain ⟨g,hg,he⟩ := gaussian_continuous_ae (bf.integrable mf)
  obtain ⟨L,hL,h⟩ := bf
  let p (n : ℕ) (x : ℝ) := max 0 (min L (g n x))
  have hp (n) : Continuous (p n) := continuous_const.max (continuous_const.min (hg n))
  have hm (n : ℕ) := smooth_heat_datum (hp n) (fun _ => le_max_left _ _)
    (by positivity : (0:ℝ) < 1/((n:ℝ)+1)) (by positivity : (0:ℝ) < (n:ℝ)+1)
  choose u hu hl using hm
  refine ⟨u,L+3,by positivity,fun n x => ?_,?_⟩
  · have hx : p n x ≤ L := max_le hL (min_le_left _ _)
    have hy : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith [hu n x]
  · filter_upwards [he] with x hx
    have ht : Tendsto (fun n => p n x) atTop (𝓝 (f x)) := by
      have hs := (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := L)).min hx)
      rwa [min_eq_right ((le_abs_self _).trans (h x)),max_eq_right (hf x)] at hs
    have hs : Tendsto (fun n : ℕ => p n x + 3*(1/((n:ℝ)+1))) atTop (𝓝 (f x)) := by
      simpa using ht.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hs ?_
      (Eventually.of_forall fun n => hu n x)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    exact hl n x (by linarith)

end
end V8.RealModel
