import V8Math.ReplaceGroup
import V8Math.GroupExpansion
import V8Math.DensityMarginal
import V8Math.PairLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω X U V : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace U] [MeasurableSpace V]
  {P : Measure Ω} {Q : Measure X} {M : Measure U} {N : Measure V}
  {f : Ω → U} {g : X → V} {L : U → ℝ} {W : V → ℝ}

theorem ProjectedDensity.prod [SFinite Q] [SFinite N]
    (hf : ProjectedDensity f P M L) (hg : ProjectedDensity g Q N W)
    (mf : Measurable f) (mg : Measurable g) :
    ProjectedDensity (Prod.map f g) (P.prod Q) (M.prod N) (fun p => L p.1*W p.2) := by
  refine ⟨(hf.1.comp measurable_fst).mul (hg.1.comp measurable_snd),
    fun _ => mul_nonneg (hf.2.1 _) (hg.2.1 _),?_⟩
  rw [← Measure.map_prod_map P Q mf mg,hf.2.2,hg.2.2,
    prod_withDensity hf.1.ennreal_ofReal hg.1.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun p => (ENNReal.ofReal_mul (hf.2.1 p.1)).symm)

theorem ProjectedDensity.expect (hf : ProjectedDensity f P M L) (mf : Measurable f)
    {u : U → ℝ} (mu : Measurable u) :
    (∫ x, u (f x) ∂P) = ∫ x, u x*L x ∂M := by
  rw [← integral_map mf.aemeasurable mu.aestronglyMeasurable,hf.2.2,
    integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hf.2.1 _),smul_eq_mul,mul_comm])

def pairTurnEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := planeRotate halfNoise halfNoise
  invFun := planeRotate halfNoise halfNoise
  left_inv := planeRotate_involution halfNoise_rotation
  right_inv := planeRotate_involution halfNoise_rotation
  measurable_toFun := planeRotate_meas _ _
  measurable_invFun := planeRotate_meas _ _

variable {ε : ℝ} {h : ℝ → ℝ}

theorem shape_density (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    ProjectedDensity id (shapeLaw ε h) standardG (shapeWeight ε h) :=
  ⟨hh.weightMeas _,hh.nonneg he,Measure.map_id⟩

theorem shape_pair_density (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    ProjectedDensity id (rawPairLaw (shapeLaw ε h)) standardG (pairMarginal (shapeWeight ε h)) := by
  let _ := hh.prob he
  have hs := shape_density hh he
  have hj := hs.prod hs measurable_id measurable_id
  have hv : MeasurePreserving pairTurnEquiv planeG planeG := planeRotate_preserving halfNoise_rotation
  have hm := projectedDensity_transfer (measurable_id.prodMap measurable_id) hj pairTurnEquiv hv
  have hi : MemLp (shapeWeight ε h) 2 standardG :=
    (FourthLp.of_bound (hh.weightBound ε) (hh.weightMeas ε)).second
  have hp : ProjectedDensity (planeRotate halfNoise halfNoise)
      ((shapeLaw ε h).prod (shapeLaw ε h)) planeG (pairRotated (shapeWeight ε h)) := hm
  have hd := projectedDensity_fst (planeRotate_meas _ _) hp (pairRotated_lp hi)
  have heq : Prod.fst ∘ planeRotate halfNoise halfNoise = rawPair := by
    funext p
    simp only [Function.comp_apply,planeRotate,rawPair,halfNoise_eq_div]
    ring
  rw [heq] at hd
  refine ⟨hd.1,hd.2.1,?_⟩
  rw [Measure.map_id]
  exact hd.2.2

theorem sign_pair_density (he : ε ∈ Icc (0:ℝ) 1) :
    ProjectedDensity id (rawPairLaw (shapeLaw ε signStep)) standardG (pairWeight (-ε)) := by
  have hw : shapeWeight ε signStep = signWeight (-ε) := by
    ext x
    rw [shapeWeight,signWeight]
    ring
  have h := shape_pair_density sign_shape he
  rwa [hw,funext (pairWeight_identity (-ε))] at h

end
end V8.RealModel
