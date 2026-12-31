import V8Math.EdgeCost
import V8Math.EdgeKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def D (x : ℝ) := p.T x-x
def Δ (x : ℝ) := p.D x-p.β

theorem ref_prob : IsProbabilityMeasure p.ref := by unfold ref;infer_instance

theorem preserving : MeasurePreserving p.T p.ref p.law :=
  (gaussian_full _ p.νp).preserving p.full

theorem T_cont : Continuous p.T := (gaussian_full _ p.νp).continuous_map p.full

theorem Δ_cont : Continuous p.Δ := (p.T_cont.sub continuous_id).sub continuous_const

theorem Δ_map : MeasurePreserving (fun x => x+p.Δ x) p.ref p.X := by
  have h : (fun x => x+p.Δ x) = (fun y => y+ -p.β) ∘ p.T := by
    funext x
    simp only [Function.comp_apply,Δ,D]
    ring
  rw [h]
  exact (show MeasurePreserving (fun y => y+ -p.β) p.law p.X from
    ⟨measurable_id'.add_const _,rfl⟩).comp p.preserving

theorem Δ_integrable : Integrable (fun x => x+p.Δ x) p.ref := by
  let _ := p.X_band.1
  have hi := (p.X_band.second (by linarith [p.eu])).integrable (by norm_num)
  exact p.Δ_map.integrable_comp_of_integrable hi

theorem Δ_centered : (∫ x, x+p.Δ x ∂p.ref) = 0 := by
  have he := integral_map p.Δ_map.aemeasurable
    (show Measurable (fun x : ℝ => x) from measurable_id').aestronglyMeasurable
  rw [p.Δ_map.map_eq,p.X_mean] at he
  exact he.symm

theorem D_lp : MemLp p.D 2 p.ref :=
  p.band.displacement (by linarith [p.eu]) p.νp

theorem Δ_lp : MemLp p.Δ 2 p.ref := by
  let _ := p.ref_prob
  exact p.D_lp.sub (memLp_const _)

theorem D_mean : (∫ x, p.D x ∂p.ref) = p.β := by
  let _ := p.ref_prob
  have hi := p.preserving.integrable_comp_of_integrable p.id_int
  have ht := integral_map p.preserving.aemeasurable measurable_id'.aestronglyMeasurable
  rw [p.preserving.map_eq] at ht
  have hm : MemLp (fun x => x) 2 p.ref := memLp_id_gaussianReal' _ (by norm_num)
  change Integrable p.T p.ref at hi
  unfold D
  rw [integral_sub hi (hm.integrable (by norm_num))]
  change (∫ x, p.T x ∂p.ref) - (∫ x, x ∂gaussianReal 0 p.ν) = _
  rw [integral_id_gaussianReal,sub_zero]
  exact ht.symm

theorem centered_energy :
    p.β^2 + (∫ x, p.Δ x^2 ∂p.ref) = ∫ x, p.D x^2 ∂p.ref := by
  let _ := p.ref_prob
  have hh : Integrable (fun y => 2*p.β*p.D y) p.ref :=
    (p.D_lp.integrable (by norm_num)).const_mul _
  have hi : Integrable (fun x => p.D x^2-2*p.β*p.D x) p.ref := p.D_lp.integrable_sq.sub hh
  have he (x : ℝ) : p.Δ x^2 = p.D x^2-2*p.β*p.D x+p.β^2 := by unfold Δ;ring
  simp_rw [he]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_sub p.D_lp.integrable_sq hh,integral_const_mul,p.D_mean]
  ring

end Edge

end
end V8.RealModel
