import V8Math.LinearGaussianLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

def innovationRow (a b : I → ℝ) (c : ℝ) := b-c • a

theorem innovationRow_perp {a b : I → ℝ} {c : ℝ}
    (hc : rowRead b a = c*rowRead a a) :
    rowRead (innovationRow a b c) a = 0 := by
  rw [innovationRow,rowRead_sub,rowRead_scale,hc,sub_self]

theorem innovationRow_norm {a b : I → ℝ} {c : ℝ}
    (hc : rowRead b a = c*rowRead a a) :
    normRow (innovationRow a b c)^2 = rowRead b b - c^2*rowRead a a := by
  rw [normRow_sq,innovationRow,rowRead_sub,rowRead_scale,rowRead_snd_sub,rowRead_snd_scale,
    rowRead_snd_sub,rowRead_snd_scale,rowRead_symm a b,hc]
  ring

theorem regression_law {a b : I → ℝ} {c : ℝ} (ha : 0 < rowRead a a)
    (hc : rowRead b a = c*rowRead a a) (μ : ℝ) :
    (gaussianRows I).map (fun x => (μ+rowRead a x,rowRead b x)) =
      planeG.map (fun p => (μ+normRow a*p.1,c*(normRow a*p.1)+normRow (innovationRow a b c)*p.2)) := by
  have h₀ : a ≠ 0 := by intro h; simp [h,rowRead] at ha
  let F := fun p : ℝ × ℝ => (μ+p.1,c*p.1+p.2)
  have hm : Measurable F := by unfold F;fun_prop
  have h := congrArg (Measure.map F) (orthogonal_pair_law h₀ (innovationRow_perp hc))
  rw [Measure.map_map hm ((rowRead_meas _).prodMk (rowRead_meas _)),
    Measure.map_map hm (by fun_prop)] at h
  simp only [Function.comp_def,F,innovationRow,rowRead_sub,rowRead_scale,
    add_sub_cancel] at h
  exact h

theorem regression_moments {a b : I → ℝ} {d u : ℝ}
    (hd : 0 < d) (ha : rowRead a a = d) (hb : rowRead b b = u)
    (hc : rowRead b a = u) (μ : ℝ) :
    0 ≤ u-u^2/d ∧
    (gaussianRows I).map (fun x => (μ+rowRead a x,rowRead b x)) =
      planeG.map (fun p => (μ+√d*p.1,(u/d)*(√d*p.1)+√(u-u^2/d)*p.2)) := by
  have h : rowRead b a = u/d*rowRead a a := by rw [ha,hc,div_mul_cancel₀ _ hd.ne']
  have hv : normRow (innovationRow a b (u/d))^2 = u-u^2/d := by
    rw [innovationRow_norm h,hb,ha]
    field_simp
  have h₁ : normRow (innovationRow a b (u/d)) = √(u-u^2/d) := by
    rw [← hv,Real.sqrt_sq (show 0 ≤ normRow (innovationRow a b (u/d)) from Real.sqrt_nonneg _)]
  refine ⟨hv ▸ sq_nonneg _,?_⟩
  rw [regression_law (hd.trans_eq ha.symm) h μ]
  simp only [h₁,show normRow a = √d by rw [normRow,ha]]

end
end V8.RealModel
