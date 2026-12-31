import V8Math.CycleEnergy
import V8Math.PairRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure CenteredFactor (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  lp : MemLp f 2 standardG
  zero : (∫ x, f x ∂standardG) = 0

variable {f g h k : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

def pairOuter (f g : ℝ → ℝ) (p : ℝ × ℝ) := f p.1*g p.2
def tripleOuter (f g h : ℝ → ℝ) (p : Group3) := f p.1*pairOuter g h p.2

theorem CenteredFactor.int (hf : CenteredFactor f) : Integrable f standardG :=
  hf.lp.integrable (by norm_num)

theorem CenteredFactor.add (hf : CenteredFactor f) (hg : CenteredFactor g) :
    CenteredFactor (fun x => f x+g x) := by
  refine ⟨hf.meas.add hg.meas,hf.lp.add hg.lp,?_⟩
  rw [integral_add hf.int hg.int,hf.zero,hg.zero,add_zero]

theorem CenteredFactor.scale (hf : CenteredFactor f) (a : ℝ) :
    CenteredFactor (fun x => a*f x) := by
  refine ⟨hf.meas.const_mul _,hf.lp.const_mul _,?_⟩
  rw [integral_const_mul,hf.zero,mul_zero]

theorem CenteredEdge.add (hu : CenteredEdge u) (hv : CenteredEdge v) :
    CenteredEdge (fun p => u p+v p) := by
  refine ⟨hu.meas.add hv.meas,hu.lp.add hv.lp,fun y => (hu.slice y).add (hv.slice y),?_⟩
  intro y
  rw [integral_add (hu.slice y) (hv.slice y),hu.zero,hv.zero,add_zero]

theorem CenteredEdge.scale (hu : CenteredEdge u) (a : ℝ) :
    CenteredEdge (fun p => a*u p) := by
  refine ⟨hu.meas.const_mul _,hu.lp.const_mul _,fun y => (hu.slice y).const_mul _,?_⟩
  intro y
  rw [integral_const_mul,hu.zero,mul_zero]

theorem CenteredFactor.left (hf : CenteredFactor f) : CenteredEdge (fun p => f p.1) :=
  ⟨hf.meas.comp measurable_fst,hf.lp.comp_measurePreserving measurePreserving_fst,
    fun _ => hf.int,fun _ => hf.zero⟩

theorem CenteredFactor.outer (hf : CenteredFactor f) (hg : CenteredFactor g) :
    CenteredEdge (pairOuter f g) := by
  refine ⟨(hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd),
    external_lp hf.lp hg.lp,fun y => hf.int.mul_const (g y),?_⟩
  intro y
  simp only [pairOuter]
  rw [integral_mul_const,hf.zero,zero_mul]

theorem pairOuter_dot (f g h k : ℝ → ℝ) :
    (∫ p, pairOuter f g p*pairOuter h k p ∂planeG) =
      (∫ x, f x*h x ∂standardG)*(∫ y, g y*k y ∂standardG) := by
  rw [← integral_prod_mul (fun x => f x*h x) (fun y => g y*k y)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

theorem pairOuter_sq (f g : ℝ → ℝ) :
    (∫ p, pairOuter f g p^2 ∂planeG) =
      (∫ x, f x^2 ∂standardG)*(∫ y, g y^2 ∂standardG) := by
  simpa only [← sq] using pairOuter_dot f g f g

theorem pairOuter_rms (f g : ℝ → ℝ) :
    rms planeG (pairOuter f g) = rms standardG f*rms standardG g :=
  rms_external f g

theorem tripleOuter_rms (f g h : ℝ → ℝ) :
    rms groupG (tripleOuter f g h) = rms standardG f*rms standardG g*rms standardG h := by
  unfold tripleOuter
  rw [rms_external f (pairOuter g h),pairOuter_rms,mul_assoc]

theorem tripleOuter_lp (hf : CenteredFactor f) (hg : CenteredFactor g) (hh : CenteredFactor h) :
    MemLp (tripleOuter f g h) 2 groupG := external_lp hf.lp (hg.outer hh).lp

theorem tripleOuter_mean (hf : CenteredFactor f) (g h : ℝ → ℝ) :
    (∫ p, tripleOuter f g h p ∂groupG) = 0 := by
  unfold tripleOuter
  rw [integral_prod_mul f (pairOuter g h),hf.zero,zero_mul]

theorem factor_A (a : ℝ) : CenteredFactor (pairA a) :=
  ⟨(moments_pairA _).meas,(moments_pairA _).lp,pairA_mean _⟩

theorem factor_B (a : ℝ) : CenteredFactor (pairB a) :=
  ⟨(moments_pairB _).meas,(moments_pairB _).lp,pairB_mean _⟩

theorem factor_E {a ε : ℝ} (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    CenteredFactor (pairE a ε) :=
  ⟨pairE_meas _ _,(pairE_control ha he).1,pairE_mean ha he⟩

end
end V8.RealModel
