import V8Math.RootMean
import V8Math.PairQuadratics

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def groupCycle (p : Group3) : Group3 := (p.2.1,p.2.2,p.1)

theorem groupCycle_preserves : MeasurePreserving groupCycle groupG groupG :=
  (measurePreserving_prodAssoc standardG standardG standardG).comp Measure.measurePreserving_swap

def edge (g : ℝ × ℝ → ℝ) (p : Group3) := g (p.1,p.2.1)
def cycleSum (g : ℝ × ℝ → ℝ) (p : Group3) :=
  edge g p+edge g (groupCycle p)+edge g (groupCycle (groupCycle p))

structure CenteredEdge (g : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable g
  lp : MemLp g 2 planeG
  slice : ∀ y, Integrable (fun x => g (x,y)) standardG
  zero : ∀ y, (∫ x, g (x,y) ∂standardG) = 0

variable {g : ℝ × ℝ → ℝ}

theorem CenteredEdge.mean (hg : CenteredEdge g) : (∫ p, g p ∂planeG) = 0 := by
  rw [integral_prod_symm _ (hg.lp.integrable (by norm_num))]
  simp_rw [hg.zero,integral_zero]

theorem CenteredEdge.edgeLp (hg : CenteredEdge g) : MemLp (edge g) 2 groupG :=
  hg.lp.comp_measurePreserving groupLeft_preserving

theorem CenteredEdge.cycleLp (hg : CenteredEdge g) : MemLp (cycleSum g) 2 groupG := by
  have hi := hg.edgeLp.comp_measurePreserving groupCycle_preserves
  exact (hg.edgeLp.add hi).add (hi.comp_measurePreserving groupCycle_preserves)

theorem edge_meas (hg : Measurable g) : Measurable (edge g) :=
  hg.comp groupLeft_preserving.measurable

theorem cycleSum_meas (hg : Measurable g) : Measurable (cycleSum g) := by
  have h := edge_meas hg
  have hi := h.comp groupCycle_preserves.measurable
  exact (h.add hi).add (hi.comp groupCycle_preserves.measurable)

theorem CenteredEdge.cycleMean (hg : CenteredEdge g) : (∫ p, cycleSum g p ∂groupG) = 0 := by
  have hi : Integrable (edge g) groupG := hg.edgeLp.integrable (by norm_num)
  have hj : Integrable (fun p => edge g (groupCycle p)) groupG :=
    groupCycle_preserves.integrable_comp_of_integrable hi
  have hk : Integrable (fun p => edge g p+edge g (groupCycle p)) groupG := hi.add hj
  have hl : Integrable (fun p => edge g (groupCycle (groupCycle p))) groupG :=
    groupCycle_preserves.integrable_comp_of_integrable hj
  have h1 : (∫ p, edge g p ∂groupG) = 0 :=
    (preserved_integral groupLeft_preserving hg.meas).symm.trans hg.mean
  have h2 := preserved_integral groupCycle_preserves (edge_meas hg.meas)
  have h3 := preserved_integral (f := fun p => edge g (groupCycle p)) groupCycle_preserves
    ((edge_meas hg.meas).comp groupCycle_preserves.measurable)
  unfold cycleSum
  rw [integral_add hk hl,integral_add hi hj,← h3,← h2,h1,add_zero,add_zero]

theorem CenteredEdge.orthogonal (hg : CenteredEdge g) :
    (∫ p, edge g p*edge g (groupCycle p) ∂groupG) = 0 := by
  have hi : Integrable (fun p => edge g p*edge g (groupCycle p)) groupG :=
    hg.edgeLp.integrable_mul (hg.edgeLp.comp_measurePreserving groupCycle_preserves)
  have he (p : ℝ × ℝ) :
      (∫ x, edge g (x,p)*edge g (groupCycle (x,p)) ∂standardG) = 0 := by
    change (∫ x, g (x,p.1)*g p ∂standardG) = 0
    rw [integral_mul_const,hg.zero,zero_mul]
  rw [integral_prod_symm _ hi]
  simp_rw [he,integral_zero]

theorem CenteredEdge.cycleEnergy (hg : CenteredEdge g) :
    (∫ p, cycleSum g p^2 ∂groupG) = 3*∫ p, g p^2 ∂planeG := by
  let a := edge g
  let b := fun p => a (groupCycle p)
  let c := fun p => b (groupCycle p)
  have ma : Measurable a := edge_meas hg.meas
  have mb : Measurable b := ma.comp groupCycle_preserves.measurable
  have mc : Measurable c := mb.comp groupCycle_preserves.measurable
  have hb : MemLp b 2 groupG := hg.edgeLp.comp_measurePreserving groupCycle_preserves
  have hc : MemLp c 2 groupG := hb.comp_measurePreserving groupCycle_preserves
  have e1 : (∫ p, a p^2 ∂groupG) = ∫ p, g p^2 ∂planeG :=
    (preserved_integral (f := fun p => g p^2) groupLeft_preserving (hg.meas.pow_const _)).symm
  have e2 : (∫ p, b p^2 ∂groupG) = ∫ p, a p^2 ∂groupG :=
    (preserved_integral (f := fun p => a p^2) groupCycle_preserves (ma.pow_const _)).symm
  have e3 : (∫ p, c p^2 ∂groupG) = ∫ p, b p^2 ∂groupG :=
    (preserved_integral (f := fun p => b p^2) groupCycle_preserves (mb.pow_const _)).symm
  have h1 : (∫ p, a p*b p ∂groupG) = 0 := hg.orthogonal
  have h2 : (∫ p, b p*c p ∂groupG) = 0 :=
    (preserved_integral (f := fun p => a p*b p) groupCycle_preserves (ma.mul mb)).symm.trans h1
  have h3 : (∫ p, a p*c p ∂groupG) = 0 := by
    simp_rw [mul_comm (a _) (c _)]
    exact (preserved_integral (f := fun p => b p*c p) groupCycle_preserves (mb.mul mc)).symm.trans h2
  have h := gram_three (f := a) hg.edgeLp hb hc 1 1 1
  simp only [one_mul,e3,e2,e1,h1,h2,h3] at h
  change (∫ p, (a p+b p+c p)^2 ∂groupG) = _
  rw [h]
  ring

end
end V8.RealModel
