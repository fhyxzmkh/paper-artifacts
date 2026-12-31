import V8Math.SumExpansion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Graph of the finite Pearson divergence from the standard Gaussian.
    The witness must give the actual input measure and have integrable
    squared deviation. The measure equality fixes the normalization. -/
def GaussianChiSquare (A : Measure ℝ) (d : ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x) ∧
    A = standardG.withDensity (fun x => ENNReal.ofReal (w x)) ∧
    Integrable (fun x => (w x-1)^2) standardG ∧
    d = ∫ x, (w x-1)^2 ∂standardG

def MatchesGaussian (A : Measure ℝ) (k : ℕ) : Prop :=
  ∀ n ≤ k, (∫ x, x^n ∂A) = ∫ x, x^n ∂standardG

def standardizedLaw (A : Measure ℝ) (b : ℕ) :=
  (Measure.pi (fun _ : Fin b => A)).map (standardSum b)

theorem gaussianChiSquare_unique {A : Measure ℝ} {d e : ℝ}
    (hd : GaussianChiSquare A d) (he : GaussianChiSquare A e) : d = e := by
  obtain ⟨w,mw,hw,hwA,_,rfl⟩ := hd
  obtain ⟨v,mv,hv,hvA,_,rfl⟩ := he
  have h1 : ProjectedDensity id A standardG w := ⟨mw,hw,by rw [Measure.map_id,hwA]⟩
  have h2 : ProjectedDensity id A standardG v := ⟨mv,hv,by rw [Measure.map_id,hvA]⟩
  apply integral_congr_ae
  filter_upwards [projectedDensity_unique h1 h2] with x hx
  rw [hx]

theorem standardG_power_lp (n : ℕ) :
    MemLp (fun y : ℝ => y^n) 2 standardG := by
  have h : MemLp (fun y : ℝ => y) ((n*2:ℕ):ENNReal) standardG :=
    memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi := h.integrable_norm_pow'
  have e (x : ℝ) : ‖x‖^(n*2) = (x^n)^2 := by
    rw [Real.norm_eq_abs,pow_mul,← abs_pow,sq_abs]
  simpa only [e] using hi

theorem gaussianChiSquare_excess {A : Measure ℝ} {k : ℕ} {d : ℝ}
    (hd : GaussianChiSquare A d) (hm : MatchesGaussian A k) :
    ∃ (f : ℝ → ℝ) (hf : MemLp f 2 standardG), Measurable f ∧ (∀ y, 0 ≤ addSignal f y) ∧
      A = standardG.withDensity (fun y => ENNReal.ofReal (addSignal f y)) ∧
      (∀ n < k+1, (∫ y, f y*y^n ∂standardG) = 0) ∧ d = ‖hf.toLp f‖^2 := by
  obtain ⟨w,mw,hw,he,hi,rfl⟩ := hd
  let f := fun y => w y-1
  have mf : Measurable f := mw.sub measurable_const
  have hf : MemLp f 2 standardG := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr hi
  have eq (y) : addSignal f y = w y := sub_add_cancel _ _
  refine ⟨f,hf,mf,fun y => (eq y).symm ▸ hw y,?_,?_,realLp_square hf⟩
  · simp_rw [eq]
    exact he
  · intro n hn
    have hg := standardG_power_lp n
    have hm' := hm n (Nat.lt_succ_iff.mp hn)
    rw [he,integral_withDensity_eq_integral_toReal_smul
      mw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hm'
    have he' (y : ℝ) : (ENNReal.ofReal (w y)).toReal = w y := ENNReal.toReal_ofReal (hw y)
    simp_rw [he',smul_eq_mul] at hm'
    have ww : MemLp w 2 standardG := by
      have e : w = addSignal f := (funext eq).symm
      exact e.symm ▸ addSignal_lp hf
    have hp : Integrable (fun y => w y*y^n) standardG := ww.integrable_mul hg
    simp only [f,sub_mul,one_mul]
    rw [integral_sub hp (hg.integrable (by norm_num)),hm',sub_self]

end
end V8.RealModel
