import V8Math.TreeReplayPilotCost
import V8Math.TreeBlockSmall

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

def blockReportEmbedding (b : Fin c.blocks) : Fin c.blockSize ↪ Fin c.searchCount :=
  ⟨fun i => treeCompleteBlockEmbedding c.searchCount c.blockPower (b,i),fun _ _ h =>
    congrArg Prod.snd ((treeCompleteBlockEmbedding c.searchCount c.blockPower).injective h)⟩

def locatedNode (b : Fin c.blocks) (j : ℕ) (hj : j ≤ c.feedback) (u : c.blockNode j) : c.labelType :=
  ⟨⟨j,Nat.lt_succ_of_le hj⟩,(b,u)⟩

def blockCoinLabel (b : Fin c.blocks) (i : c.blockLabel) : c.labelType :=
  c.locatedNode b i.1.val (i.1.isLt.le.trans c.depth_le) i.2

theorem blockCoinLabel_injective (b : Fin c.blocks) : Function.Injective (c.blockCoinLabel b) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ h
  have hjk : j = k := Fin.ext (congrArg (fun q : c.labelType => q.1.val) h)
  subst k
  have huv : u = v := by
    cases h
    rfl
  subst v
  rfl

def blockCoinEmbedding (b : Fin c.blocks) : Fin c.blockCoinCount ↪ Fin c.labelCount :=
  c.blockLabelIndex.symm.toEmbedding.trans
    ((⟨c.blockCoinLabel b,c.blockCoinLabel_injective b⟩ : c.blockLabel ↪ c.labelType).trans
      c.labelIndex.toEmbedding)

def localReports (b : Fin c.blocks) (y : Reports c.searchCount) : Reports c.blockSize :=
  y ∘ c.blockReportEmbedding b

def localCoins (b : Fin c.blocks) (s : c.seedPoint) : Reports c.blockCoinCount :=
  s ∘ c.blockCoinEmbedding b

theorem searchNodeMembers_located (b : Fin c.blocks) {j : ℕ} (hj : j ≤ c.feedback)
    (u : c.blockNode j) :
    c.searchNodeMembers (c.locatedNode b j hj u) = (c.blockMembers j u).map (c.blockReportEmbedding b) := by
  unfold searchNodeMembers blockMembers treeForestMembers
  rw [Finset.map_map]
  congr 1

theorem fixedPilot_local_deviation (pilot : Reports c.pilotCount) (y : Reports c.searchCount)
    (b : Fin c.blocks) {j : ℕ} (hj : j ≤ c.feedback) (u : c.blockNode j) :
    c.fullDeviation (c.fixedPilotReports pilot y) (c.labelIndex (c.locatedNode b j hj u)) =
      |Search.centeredNode (c.blockMembers j u) (c.pilotAverage pilot) (c.localReports b y)| := by
  rw [c.fixedPilot_deviation,c.searchNodeMembers_located b hj u,Search.centeredNode,Finset.sum_map]
  rfl

theorem fixedPilot_local_probability (pilot : Reports c.pilotCount) (y : Reports c.searchCount)
    (b : Fin c.blocks) (i : Fin c.blockCoinCount) :
    c.fullProbability (c.fixedPilotReports pilot y) (c.blockCoinEmbedding b i) =
      c.blockProb (c.pilotAverage pilot) (c.localReports b y) i := by
  let u := c.blockLabelIndex.symm i
  change c.fullProbability (c.fixedPilotReports pilot y) (c.labelIndex (c.blockCoinLabel b u)) =
    c.blockProbAt (c.pilotAverage pilot) (c.localReports b y) u
  unfold fullProbability blockCoinLabel
  rw [c.fixedPilot_local_deviation,Equiv.symm_apply_apply]
  unfold blockProbAt Search.branchProbability blockNodePass blockFailed
  simp only [decide_eq_true_eq,Set.mem_ofPred_eq,not_le]
  congr 1
  unfold smallProbability branchCount locatedNode
  rw [Nat.cast_pow,Nat.cast_ofNat]

def locatedAncestor (b : Fin c.blocks) (i : Fin c.blockSize) (j : ℕ)
    (hj : j ≤ c.feedback) : c.labelType :=
  c.locatedNode b j hj (c.blockAncestor j i)

theorem locatedAncestor_parent (b : Fin c.blocks) (i : Fin c.blockSize) (j : ℕ)
    (hj : j+1 ≤ c.feedback) :
    c.parentLabel (c.locatedAncestor b i (j+1) hj) (Nat.succ_pos _) =
      c.locatedAncestor b i j (Nat.le_of_succ_le hj) := by
  have he := treeForestParent_nodeOf (t:=c.t) (γ:=gamma) (j:=j) (b,i)
  change treeForestParent c.t gamma c.blockPower c.blocks j (b,c.blockAncestor (j+1) i) =
    (b,c.blockAncestor j i) at he
  change (⟨⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩,
      treeForestParent c.t gamma c.blockPower c.blocks j (b,c.blockAncestor (j+1) i)⟩ : c.labelType) =
    ⟨⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩,(b,c.blockAncestor j i)⟩
  rw [he]

theorem fullPath_locatedAncestor (b : Fin c.blocks) (leaf : Fin c.blockSize)
    (j : ℕ) (hj : j ≤ c.depth) (i : Fin c.labelCount) :
    i ∈ c.fullPath (c.locatedAncestor b leaf j (hj.trans c.depth_le)) ↔
      ∃ d : Fin c.depth, d.val < j ∧ i = c.blockCoinEmbedding b (c.blockPathEmbedding leaf d) := by
  induction j with
  | zero =>
    rw [c.fullPath_root _ rfl]
    simp
  | succ j ih =>
    have hpos : 0 < (c.locatedAncestor b leaf (j+1) (hj.trans c.depth_le)).1.val := Nat.succ_pos j
    rw [c.fullPath_child _ hpos,c.locatedAncestor_parent,Finset.mem_insert,ih (Nat.le_of_succ_le hj)]
    let d : Fin c.depth := ⟨j,Nat.lt_of_succ_le hj⟩
    have he : c.labelIndex (c.locatedAncestor b leaf j ((Nat.le_of_succ_le hj).trans c.depth_le)) =
        c.blockCoinEmbedding b (c.blockPathEmbedding leaf d) := by
      change c.labelIndex (c.locatedAncestor b leaf j _) = c.labelIndex
        (c.blockCoinLabel b (c.blockLabelIndex.symm
          (c.blockLabelIndex ⟨d,c.blockAncestor d.val leaf⟩)))
      rw [Equiv.symm_apply_apply]
      rfl
    rw [he]
    constructor
    · rintro (rfl|⟨k,hk,hi⟩)
      · exact ⟨d,Nat.lt_succ_self j,rfl⟩
      · exact ⟨k,hk.trans (Nat.lt_succ_self j),hi⟩
    · rintro ⟨k,hk,hi⟩
      by_cases hk' : k.val < j
      · exact Or.inr ⟨k,hk',hi⟩
      · have hd : k = d := Fin.ext (by change k.val = j; omega)
        exact Or.inl (by rw [← hd]; exact hi)

theorem fullPath_leaf_eq (b : Fin c.blocks) (leaf : Fin c.blockSize) :
    c.fullPath (c.finalLabel (b,leaf)) = (c.blockPath leaf).map (c.blockCoinEmbedding b) := by
  ext i
  change i ∈ c.fullPath (c.locatedAncestor b leaf c.depth c.depth_le) ↔ _
  rw [c.fullPath_locatedAncestor b leaf c.depth le_rfl i,Finset.mem_map]
  constructor
  · rintro ⟨d,_,hi⟩
    exact ⟨c.blockPathEmbedding leaf d,Finset.mem_map.mpr ⟨d,Finset.mem_univ _,rfl⟩,hi.symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp hu
    exact ⟨d,d.isLt,rfl⟩

private theorem visitWeight_map {m n : ℕ} (e : Fin m ↪ Fin n)
    (s : Finset (Fin m)) (q : Fin n → ℝ) (p : Fin m → ℝ) (z : Reports n)
    (hq : ∀ i, q (e i) = p i) :
    Search.visitWeight (s.map e) q z = Search.visitWeight s p (z ∘ e) := by
  have hm {a : ℕ} (u : Reports a) (r : Fin a → ℝ) (path : Finset (Fin a)) :
      u ∈ Search.visitEvent path r ↔ ∀ i ∈ path, u i < r i := by
    simp only [Search.visitEvent,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i hi
      simpa only [ite_eq_left hi,Set.mem_Iio] using h i
    · intro h i
      by_cases hi : i ∈ path
      · simpa only [ite_eq_left hi,Set.mem_Iio] using h i hi
      · simp only [ite_eq_right hi,Set.mem_univ]
  have he : z ∈ Search.visitEvent (s.map e) q ↔ (z ∘ e) ∈ Search.visitEvent s p := by
    rw [hm,hm]
    constructor
    · intro h i hi
      rw [← hq i]
      exact h (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      rw [hq j]
      exact h j hj
  by_cases h : z ∈ Search.visitEvent (s.map e) q
  · rw [Search.visitWeight,Set.indicator_of_mem h,Search.visitWeight,Set.indicator_of_mem (he.mp h)]
    unfold Search.visitProbability
    rw [Finset.prod_map]
    exact congrArg Inv.inv (Finset.prod_congr rfl (fun i _ => hq i))
  · rw [Search.visitWeight,Set.indicator_of_notMem h,Search.visitWeight,Set.indicator_of_notMem
      (fun h' => h (he.mpr h'))]

theorem fixedPilot_local_weight (pilot : Reports c.pilotCount)
    (w : c.seedPoint × Reports c.searchCount) (b : Fin c.blocks) (i : Fin c.blockSize) :
    c.fullWeight (c.appendPilot pilot w) (c.finalLabel (b,i)) =
      Search.visitWeight (c.blockPath i) (c.blockProb (c.pilotAverage pilot) (c.localReports b w.2))
        (c.localCoins b w.1) := by
  unfold fullWeight
  rw [c.fullPath_leaf_eq]
  exact visitWeight_map (c.blockCoinEmbedding b) (c.blockPath i) _ _ w.1
    (c.fixedPilot_local_probability pilot w.2 b)

end TreeSearchParameters
end
end V8.RealModel

