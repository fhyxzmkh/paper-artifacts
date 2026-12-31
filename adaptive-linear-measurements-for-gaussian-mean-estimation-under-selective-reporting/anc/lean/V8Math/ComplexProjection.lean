import V8Math.ScoreEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {f : ℝ → ℂ}

def seriesCoeffC (hf : MemLp f 2 standardG) (n : ℕ) : ℂ :=
  ⟨normalCoeff hf.re n,normalCoeff hf.im n⟩

def reportProjectionC {B : κ → Option ι → ℝ} (ho : OrthoRows B) (hf : MemLp f 2 standardG)
    (z : κ → ℝ) : ℂ :=
  ⟨reportProjection ho (hf.re.toLp _) z,reportProjection ho (hf.im.toLp _) z⟩

theorem complex_pair_norm (x y : ℝ) :
    ‖(⟨x,y⟩ : ℂ)‖^2 = x^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem complex_pair_lp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ℝ}
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) : MemLp (fun z => (⟨a z,b z⟩ : ℂ)) 2 P := by
  have e : (fun z => (⟨a z,b z⟩ : ℂ)) = fun z => (a z:ℂ) + (b z:ℂ)*Complex.I := by
    funext z
    exact (Complex.re_add_im (⟨a z,b z⟩ : ℂ)).symm
  rw [e]
  exact (ha.ofReal (K := ℂ)).add ((hb.ofReal (K := ℂ)).mul_const _)

theorem reportProjectionC_lp {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hf : MemLp f 2 standardG) : MemLp (reportProjectionC ho hf) 2 (gaussianRows κ) :=
  complex_pair_lp (Lp.memLp _) (Lp.memLp _)

theorem reportProjectionC_integral {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hf : MemLp f 2 standardG) {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, reportProjectionC ho hf z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, ∑ i, f (r.1 i) ∂signInput ι 0 := by
  have hp := ((reportProjectionC_lp ho hf).integrable (by norm_num)).restrict (s := s)
  have hi (i : ι) : Integrable (fun r => f (r.1 i)) (signInput ι 0) := by
    rw [signInput_zero]
    exact ((hf.comp_measurePreserving (gaussianCoord i)).integrable (by norm_num)).comp_fst standardG
  have hi' := (integrable_finsetSum Finset.univ (fun i _ => hi i)).restrict
    (s := projectRows B ⁻¹' s)
  apply Complex.ext
  · refine (integral_re hp).symm.trans (Eq.trans ?_ (integral_re hi'))
    simp only [map_sum]
    exact reportProjection_integral ho hf.re hs
  · refine (integral_im hp).symm.trans (Eq.trans ?_ (integral_im hi'))
    simp only [map_sum]
    exact reportProjection_integral ho hf.im hs

theorem lp_real_energy {α : Type} [MeasurableSpace α] {P : Measure α} (a : Lp ℝ 2 P) :
    (∫ z, a z ^2 ∂P) = ‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,sq]

theorem reportProjectionC_energy {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hf : MemLp f 2 standardG) :
    (∫ z, ‖reportProjectionC ho hf z‖^2 ∂gaussianRows κ) =
      ‖reportProjection ho (hf.re.toLp _)‖^2 + ‖reportProjection ho (hf.im.toLp _)‖^2 := by
  simp_rw [reportProjectionC,complex_pair_norm]
  rw [integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq,
    lp_real_energy,lp_real_energy]

end
end V8.RealModel
