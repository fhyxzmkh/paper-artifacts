import V8Math.LatentTilt
import V8Math.TiltKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {T I : Type} [MeasurableSpace T] [Fintype I] {n : ℕ}
    {P : Measure T} [IsProbabilityMeasure P]
    {B : T × (I → ℝ) → Fin n → I → ℝ} {D : T → I → ℝ}

variable {Y : Type} [MeasurableSpace Y] {F : T × (I → ℝ) → Y}

/-- Reverse relative entropy with a hidden random location and arbitrary observed seed.
    Only the displacement in the measured span is charged, including on paths of deficient rank. -/
theorem latent_kl (mb : Measurable B) (md : Measurable D)
    (hb : ∀ t, AdaptiveRows (fun x => B (t,x))) (hi : Integrable (fun t => vectorEnergy (D t)) P)
    (mf : Measurable F) (hf : ∀ t x y, SameAnswers (B (t,x)) x y → F (t,y) = F (t,x)) :
    klDiv ((P.prod (gaussianRows I)).map F)
      ((P.prod (gaussianRows I)).map (fun p => F (p.1,p.2+D p.1))) ≤
    ENNReal.ofReal ((∫ p, vectorEnergy (effectiveShift B D p) ∂P.prod (gaussianRows I))/2) := by
  obtain ⟨he,hn⟩ := pathLog_one mb md hb P
  obtain ⟨hl,hmean⟩ := pathLog_mean mb md hb hi
  have ms : Measurable (fun p : T × (I → ℝ) => F (p.1,p.2+D p.1)) :=
    mf.comp (measurable_fst.prodMk (measurable_snd.add (md.comp measurable_fst)))
  rw [← hmean]
  apply kl_map_tilt mf ms hl he hn
  intro g mg hg
  have hi₁ := (hg.comp F).mul_integrable (mg.comp mf) he
  have hi₂ : Integrable (fun p : T × (I → ℝ) => g (F (p.1,p.2+D p.1)))
      (P.prod (gaussianRows I)) := (hg.comp _).integrable (mg.comp ms)
  rw [integral_prod _ hi₁,integral_prod _ hi₂]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp_rw [pathLog_exp]
  exact (hb t).pathWeight_test (D t) (F := fun x => g (F (t,x)))
    (mg.comp (mf.comp (measurable_const.prodMk measurable_id))) (hg.comp _)
    (fun x y hxy => congrArg g (hf t x y hxy))

end
end V8.RealModel
