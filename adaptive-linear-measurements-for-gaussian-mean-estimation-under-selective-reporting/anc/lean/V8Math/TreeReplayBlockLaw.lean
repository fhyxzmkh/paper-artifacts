import V8Math.TreeReplayIndep

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

theorem restrict_coordinate_law {I J : Type} [Fintype I] [Fintype J]
    (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (e : J ↪ I) :
    MeasurePreserving (fun (x : I → ℝ) j => x (e j)) (Measure.pi μ)
      (Measure.pi fun j => μ (e j)) := by
  let f := fun j (x : I → ℝ) => x (e j)
  have hf (j : J) : Measurable (f j) := measurable_pi_apply _
  have hi : iIndepFun (fun i (x : I → ℝ) => x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hd : iIndepFun f (Measure.pi μ) := hi.precomp e.injective
  refine ⟨Measurable.of_eval hf,?_⟩
  change (Measure.pi μ).map (fun x j => f j x) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hf j).aemeasurable)).mp hd]
  congr 1
  funext j
  exact (measurePreserving_eval (μ := μ) (e j)).map_eq

private theorem group_coordinate_law {I J : Type} [Fintype I] [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun (x : I × J → ℝ) i j => x (i,j))
      (Measure.pi fun a : I × J => μ a.2) (Measure.pi fun _ : I => Measure.pi μ) := by
  let flatten : (I → J → ℝ) → I × J → ℝ := fun x i => x i.1 i.2
  let group : (I × J → ℝ) → I → J → ℝ := fun x i j => x (i,j)
  have hf : Measurable flatten := Measurable.of_eval fun t =>
    (measurable_pi_apply t.2).comp (measurable_pi_apply t.1)
  have hg : Measurable group := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => measurable_pi_apply (i,j)
  have hm : (Measure.pi fun _ : I => Measure.pi μ).map flatten =
      Measure.pi fun a : I × J => μ a.2 := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
    have he : flatten ⁻¹' univ.pi s = univ.pi (fun i : I => univ.pi (fun j : J => s (i,j))) := by
      ext x
      simp only [mem_preimage,mem_pi,mem_univ,true_implies]
      exact ⟨fun h i j => h (i,j),fun h i => h i.1 i.2⟩
    rw [he,Measure.pi_pi,Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
  refine ⟨hg,?_⟩
  have he : group ∘ flatten = id := rfl
  have h := congrArg (fun m : Measure (I × J → ℝ) => m.map group) hm
  change ((Measure.pi fun _ : I => Measure.pi μ).map flatten).map group =
    (Measure.pi fun a : I × J => μ a.2).map group at h
  rw [Measure.map_map hg hf,he,Measure.map_id] at h
  exact h.symm

theorem iIndepFun_pullback {I A B C : Type} [Fintype I]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {m : Measure A} {ν : Measure B}
    [IsProbabilityMeasure m] [IsProbabilityMeasure ν] {g : A → B}
    (hg : MeasurePreserving g m ν) {f : I → B → C}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun f ν) :
    iIndepFun (fun i => f i ∘ g) m := by
  have hX : Measurable (fun x i => f i x) := Measurable.of_eval hf
  have hi := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).mp h
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hf i).comp hg.measurable).aemeasurable)).mpr
  change m.map ((fun x i => f i x) ∘ g) = _
  rw [← Measure.map_map hX hg.measurable,hg.map_eq,hi]
  congr 1
  funext i
  rw [← Measure.map_map (hf i) hg.measurable,hg.map_eq]

variable (c : TreeSearchParameters)

abbrev seedWithinBlock := (j : Fin (c.feedback+1)) × Fin (treeLevelNodes c.t gamma c.blockPower j.val)

def completeSeedIndex : Fin c.blocks × c.seedWithinBlock ≃ Fin c.labelCount :=
  (Equiv.mk (fun x => ⟨x.2.1,(x.1,x.2.2)⟩) (fun u => (u.2.1,⟨u.1,u.2.2⟩))
    (by rintro ⟨b,⟨j,i⟩⟩; rfl) (by rintro ⟨j,b,i⟩; rfl)).trans c.labelIndex

def blockCoordinateEmbedding :
    Fin c.blocks × c.blockCoord ↪ Fin c.labelCount ⊕ Fin c.searchCount :=
  ⟨fun x => match x.2 with
    | Sum.inl u => Sum.inl (c.completeSeedIndex (x.1,u))
    | Sum.inr i => Sum.inr (treeCompleteBlockEmbedding c.searchCount c.blockPower (x.1,i)),
    by
      rintro ⟨b,u|i⟩ ⟨b',u'|i'⟩ h
      · exact congrArg (fun a : Fin c.blocks × c.seedWithinBlock => (a.1,Sum.inl a.2))
          (c.completeSeedIndex.injective (Sum.inl.inj h))
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact congrArg (fun a : TreeForestLeaf c.blockPower c.blocks => (a.1,Sum.inr a.2))
          ((treeCompleteBlockEmbedding c.searchCount c.blockPower).injective (Sum.inr.inj h))⟩

def searchCoordinateLaw (p : Measure ℝ) : Fin c.labelCount ⊕ Fin c.searchCount → Measure ℝ :=
  Sum.elim (fun _ => uniformCoin) (fun _ => p)

instance searchCoordinateLaw_prob (p : Measure ℝ) [IsProbabilityMeasure p]
    (i : Fin c.labelCount ⊕ Fin c.searchCount) : IsProbabilityMeasure (c.searchCoordinateLaw p i) := by
  cases i
  · change IsProbabilityMeasure uniformCoin
    infer_instance
  · change IsProbabilityMeasure p
    infer_instance

def readBlocks (w : c.seedPoint × Reports c.searchCount) (b : Fin c.blocks) : c.blockData :=
  fun i => Sum.elim w.1 w.2 (c.blockCoordinateEmbedding (b,i))

theorem readBlocks_law (p : Measure ℝ) [IsProbabilityMeasure p] :
    MeasurePreserving c.readBlocks ((uniformSample c.labelCount).prod (Measure.pi fun _ : Fin c.searchCount => p))
      (Measure.pi fun _ : Fin c.blocks => Measure.pi (c.blockCoordinateLaw p)) := by
  have hs : MeasurePreserving (fun w : c.seedPoint × Reports c.searchCount => Sum.elim w.1 w.2)
      ((uniformSample c.labelCount).prod (Measure.pi fun _ : Fin c.searchCount => p))
      (Measure.pi (c.searchCoordinateLaw p)) :=
    measurePreserving_sumPiEquivProdPi_symm (c.searchCoordinateLaw p)
  have hr := restrict_coordinate_law (c.searchCoordinateLaw p) c.blockCoordinateEmbedding
  have he (x : Fin c.blocks × c.blockCoord) :
      c.searchCoordinateLaw p (c.blockCoordinateEmbedding x) = c.blockCoordinateLaw p x.2 := by
    rcases x with ⟨b,u|i⟩ <;> rfl
  simp only [he] at hr
  exact (group_coordinate_law (I := Fin c.blocks) (c.blockCoordinateLaw p)).comp (hr.comp hs)

def appendPilot (pilot : Reports c.pilotCount) (w : c.seedPoint × Reports c.searchCount) :
    c.actualInput :=
  (w.1,Fin.addCases w.2 pilot)

theorem appendPilot_blockCost (pilot : Reports c.pilotCount)
    (w : c.seedPoint × Reports c.searchCount) (b : Fin c.blocks) :
    c.blockCost (c.appendPilot pilot w) b = c.blockCost (c.assembleBlocks pilot 0 (c.readBlocks w)) b := by
  apply c.blockCost_congr _ _ b
  · intro i hi
    let u := c.labelIndex.symm i
    change w.1 i = w.1 (c.completeSeedIndex (u.2.1,⟨u.1,u.2.2⟩))
    unfold completeSeedIndex
    change w.1 i = w.1 (c.labelIndex (c.labelIndex.symm i))
    rw [Equiv.apply_symm_apply]
  · intro i
    rw [c.assembleBlocks_report]
    change Fin.addCases (motive := fun _ => ℝ) w.2 pilot
      (Fin.castAdd c.pilotCount (treeCompleteBlockEmbedding c.searchCount c.blockPower (b,i))) =
        w.2 (treeCompleteBlockEmbedding c.searchCount c.blockPower (b,i))
    rw [Fin.addCases_left]
  · apply Finset.sum_congr rfl
    intro i _
    rw [c.assembleBlocks_pilot]
    simp only [appendPilot,Fin.addCases_right]

/-- For a fixed pilot, the actual global seed and IID report law produces
independent costs in the complete blocks. -/
theorem fixedPilot_blockCost_iIndep (p : Measure ℝ) [IsProbabilityMeasure p]
    (pilot : Reports c.pilotCount) :
    iIndepFun (fun b w => c.blockCost (c.appendPilot pilot w) b)
      ((uniformSample c.labelCount).prod (Measure.pi fun _ : Fin c.searchCount => p)) := by
  simp only [c.appendPilot_blockCost]
  exact iIndepFun_pullback (c.readBlocks_law p)
    (fun b => (c.blockCost_meas b).comp (c.assembleBlocks_meas pilot 0)) (c.blockCost_iIndep p pilot 0)

end TreeSearchParameters
end
end V8.RealModel

