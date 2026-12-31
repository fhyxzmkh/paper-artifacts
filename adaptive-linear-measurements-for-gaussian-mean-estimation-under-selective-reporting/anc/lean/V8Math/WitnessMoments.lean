import V8Math.WitnessBounds
import V8Math.AffineTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

def varianceNN : NNReal := ⟨0.93,by norm_num⟩
theorem var_pos : 0 < varianceNN := show (0:ℝ) < 0.93 by norm_num
abbrev latent := gaussianReal 0.3 1
abbrev refLaw := gaussianReal 0 varianceNN
abbrev leftSet := Iio (-1.2:ℝ)
abbrev rightSet := Ioi (2:ℝ)
abbrev innerSet := Icc (-1.2:ℝ) 2

theorem left_moments :
    1.5 * latent.real leftSet = leftMass ∧
    (∫ x in leftSet, x ∂latent) = 0.3*Q 1.5 - phi 1.5 ∧
    (∫ x in leftSet, x^2 ∂latent) = (1+0.3^2)*Q 1.5 + (1.2-0.3)*phi 1.5 := by
  have hp := affine_standard_law 0.3 (-1) (v := 1) (by norm_num)
  have ht : (fun x => 0.3+(-1)*x) ⁻¹' leftSet = Ioi 1.5 := by
    ext x
    simp only [mem_preimage,leftSet,mem_Iio,mem_Ioi]
    constructor <;> intro <;> linarith
  obtain ⟨h₀,h₁,h₂⟩ := affine_tail_moments hp measurableSet_Iio ht
  exact ⟨congrArg (fun x : ℝ => 1.5*x) h₀,by rw [h₁];ring,by rw [h₂];ring⟩

theorem right_moments :
    0.5 * latent.real rightSet = rightMass ∧
    (∫ x in rightSet, x ∂latent) = 0.3*Q 1.7 + phi 1.7 ∧
    (∫ x in rightSet, x^2 ∂latent) = (1+0.3^2)*Q 1.7 + (2+0.3)*phi 1.7 := by
  have hp := affine_standard_law 0.3 1 (v := 1) (by norm_num)
  have ht : (fun x => 0.3+1*x) ⁻¹' rightSet = Ioi 1.7 := by
    ext x
    simp only [mem_preimage,rightSet,mem_Ioi]
    constructor <;> intro <;> linarith
  obtain ⟨h₀,h₁,h₂⟩ := affine_tail_moments hp measurableSet_Ioi ht
  exact ⟨congrArg (fun x : ℝ => 0.5*x) h₀,by rw [h₁];ring,by rw [h₂];ring⟩

theorem outside_moments :
    1.5*(∫ x in leftSet, x ∂latent)+0.5*(∫ x in rightSet, x ∂latent) = tailFirst ∧
    1.5*(∫ x in leftSet, x^2 ∂latent)+0.5*(∫ x in rightSet, x^2 ∂latent) = tailSecond := by
  rw [left_moments.2.1,left_moments.2.2,right_moments.2.1,right_moments.2.2]
  unfold tailFirst tailSecond outside leftMass rightMass
  constructor <;> ring

theorem complement_center : (leftSet ∪ rightSet)ᶜ = innerSet := by
  ext x
  simp [leftSet,rightSet,innerSet]

theorem disjoint_tails : Disjoint leftSet rightSet := by
  exact disjoint_left.mpr fun _ hx hy => by linarith [mem_Iio.mp hx,mem_Ioi.mp hy]

theorem inside_moments :
    refLaw.real innerSet = inside ∧
    (∫ x in innerSet, x ∂refLaw) = witnessSD*normalDiff := by
  have hl := affine_standard_law 0 (-witnessSD) (v := varianceNN)
    (by rw [neg_sq]; exact witnessSD_sq)
  have hr := affine_standard_law 0 witnessSD (v := varianceNN) witnessSD_sq
  have ht : (fun x => 0+(-witnessSD)*x) ⁻¹' leftSet = Ioi (1.2/witnessSD) := by
    ext x
    simp only [mem_preimage,leftSet,mem_Iio,mem_Ioi,div_lt_iff₀ sd_pos]
    constructor <;> intro <;> linarith
  have hu : (fun x => 0+witnessSD*x) ⁻¹' rightSet = Ioi (2/witnessSD) := by
    ext x
    simp only [mem_preimage,rightSet,mem_Ioi,div_lt_iff₀ sd_pos]
    constructor <;> intro <;> linarith
  obtain ⟨hl₀,hl₁,_⟩ := affine_tail_moments hl measurableSet_Iio ht
  obtain ⟨hr₀,hr₁,_⟩ := affine_tail_moments hr measurableSet_Ioi hu
  have hm : MeasurableSet (leftSet ∪ rightSet) := measurableSet_Iio.union measurableSet_Ioi
  have hi : Integrable (fun x => x) refLaw :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)
  constructor
  · rw [← complement_center,measureReal_compl hm,probReal_univ,
      measureReal_union disjoint_tails measurableSet_Ioi,hl₀,hr₀,inside]
    ring
  · have h := integral_add_compl hm hi
    rw [complement_center,setIntegral_union disjoint_tails measurableSet_Ioi
      hi.integrableOn hi.integrableOn,hl₁,hr₁,integral_id_gaussianReal] at h
    unfold normalDiff
    linarith

end ThreePiece

end
end V8.RealModel
