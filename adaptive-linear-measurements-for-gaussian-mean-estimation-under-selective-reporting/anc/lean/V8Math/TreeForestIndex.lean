import V8Math.TreeDepthSchedule
import V8Math.CapGeometry
import Mathlib.Logic.Equiv.Fin.Basic

open Real Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section

abbrev TreeForestLeaf (a blocks : ℕ) := Fin blocks × Fin (2^a)

abbrev TreeForestNode (t γ : ℝ) (a blocks j : ℕ) :=
  Fin blocks × Fin (treeLevelNodes t γ a j)

def treeBlockPartition (t γ : ℝ) (a j : ℕ) :
    Fin (treeLevelNodes t γ a j) × Fin (2^treePowerAt t γ a j) ≃ Fin (2^a) :=
  finProdFinEquiv.trans (finCongr (treeLevelNodes_mul_size t γ a j))

def treeBlockChildren (t γ : ℝ) (a j : ℕ) :
    Fin (treeLevelNodes t γ a j) × Fin (2^treeSplitPower t γ (treePowerAt t γ a j)) ≃
      Fin (treeLevelNodes t γ a (j+1)) :=
  finProdFinEquiv.trans (finCongr (treeLevelNodes_next t γ a j).symm)

def treeForestPartition (t γ : ℝ) (a blocks j : ℕ) :
    TreeForestNode t γ a blocks j × Fin (2^treePowerAt t γ a j) ≃ TreeForestLeaf a blocks :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (treeBlockPartition t γ a j))

def treeForestChildren (t γ : ℝ) (a blocks j : ℕ) :
    TreeForestNode t γ a blocks j × Fin (2^treeSplitPower t γ (treePowerAt t γ a j)) ≃
      TreeForestNode t γ a blocks (j+1) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (treeBlockChildren t γ a j))

def treeForestNodeOf (t γ : ℝ) (a blocks j : ℕ) (i : TreeForestLeaf a blocks) :
    TreeForestNode t γ a blocks j :=
  ((treeForestPartition t γ a blocks j).symm i).1

def treeForestParent (t γ : ℝ) (a blocks j : ℕ) (i : TreeForestNode t γ a blocks (j+1)) :
    TreeForestNode t γ a blocks j :=
  ((treeForestChildren t γ a blocks j).symm i).1

variable {t γ : ℝ} {a blocks j N : ℕ}

theorem treeForestNodeOf_leaf (node : TreeForestNode t γ a blocks j)
    (offset : Fin (2^treePowerAt t γ a j)) :
    treeForestNodeOf t γ a blocks j (treeForestPartition t γ a blocks j (node,offset)) = node :=
  congrArg Prod.fst ((treeForestPartition t γ a blocks j).symm_apply_apply _)

theorem treeForestParent_child (node : TreeForestNode t γ a blocks j)
    (offset : Fin (2^treeSplitPower t γ (treePowerAt t γ a j))) :
    treeForestParent t γ a blocks j (treeForestChildren t γ a blocks j (node,offset)) = node :=
  congrArg Prod.fst ((treeForestChildren t γ a blocks j).symm_apply_apply _)

private theorem treeBlockPartition_node_val (i : Fin (2^a)) :
    (((treeBlockPartition t γ a j).symm i).1:ℕ) = i.val/(2^treePowerAt t γ a j) := by
  simp [treeBlockPartition,Fin.divNat]

private theorem treeBlockChildren_parent_val (i : Fin (treeLevelNodes t γ a (j+1))) :
    (((treeBlockChildren t γ a j).symm i).1:ℕ) =
      i.val/(2^treeSplitPower t γ (treePowerAt t γ a j)) := by
  simp [treeBlockChildren,Fin.divNat]

theorem treeForestParent_nodeOf (leaf : TreeForestLeaf a blocks) :
    treeForestParent t γ a blocks j (treeForestNodeOf t γ a blocks (j+1) leaf) =
      treeForestNodeOf t γ a blocks j leaf := by
  have hs : (2:ℕ)^treePowerAt t γ a (j+1) * (2:ℕ)^treeSplitPower t γ (treePowerAt t γ a j) =
      (2:ℕ)^treePowerAt t γ a j := by
    rw [show treePowerAt t γ a (j+1) = treeNextPower t γ (treePowerAt t γ a j) from
      Function.iterate_succ_apply' _ _ _]
    exact treeChild_sizes t γ _
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change (((treeBlockChildren t γ a j).symm ((treeBlockPartition t γ a (j+1)).symm leaf.2).1).1:ℕ) =
      (((treeBlockPartition t γ a j).symm leaf.2).1:ℕ)
    rw [treeBlockChildren_parent_val,treeBlockPartition_node_val,treeBlockPartition_node_val,
      Nat.div_div_eq_div_mul,hs]

def treeForestAncestor (t γ : ℝ) (a blocks j : ℕ) :
    (d : ℕ) → TreeForestNode t γ a blocks (j+d) → TreeForestNode t γ a blocks j
  | 0 => id
  | d+1 => treeForestAncestor t γ a blocks j d ∘ treeForestParent t γ a blocks (j+d)

theorem treeForestAncestor_nodeOf (d : ℕ) (leaf : TreeForestLeaf a blocks) :
    treeForestAncestor t γ a blocks j d (treeForestNodeOf t γ a blocks (j+d) leaf) =
      treeForestNodeOf t γ a blocks j leaf := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [treeForestAncestor,Function.comp_apply]
    change treeForestAncestor t γ a blocks j d
      (treeForestParent t γ a blocks (j+d) (treeForestNodeOf t γ a blocks ((j+d)+1) leaf)) = _
    rw [treeForestParent_nodeOf]
    exact ih

/-- Complete blocks occupy the prefix. Each remaining report has its own index. -/
def treeReportsSplit (N a : ℕ) :
    TreeForestLeaf a (N/2^a) ⊕ Fin (N%2^a) ≃ Fin N :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by
      calc
        N/2^a*2^a + N%2^a = N%2^a + 2^a*(N/2^a) := by ac_rfl
        _ = N := Nat.mod_add_div _ _)))

def treeCompleteBlockEmbedding (N a : ℕ) : TreeForestLeaf a (N/2^a) ↪ Fin N :=
  ⟨fun i => treeReportsSplit N a (Sum.inl i),
    fun _ _ h => Sum.inl.inj ((treeReportsSplit N a).injective h)⟩

def treeRemainderEmbedding (N a : ℕ) : Fin (N%2^a) ↪ Fin N :=
  ⟨fun i => treeReportsSplit N a (Sum.inr i),
    fun _ _ h => Sum.inr.inj ((treeReportsSplit N a).injective h)⟩

theorem treeComplete_remainder_disjoint (N a : ℕ) :
    Disjoint (range (treeCompleteBlockEmbedding N a)) (range (treeRemainderEmbedding N a)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i,rfl⟩ ⟨u,hu⟩
  exact Sum.inr_ne_inl ((treeReportsSplit N a).injective hu)

theorem treeComplete_remainder_cover (N a : ℕ) :
    range (treeCompleteBlockEmbedding N a) ∪ range (treeRemainderEmbedding N a) = univ := by
  apply eq_univ_of_forall
  intro x
  rcases h : (treeReportsSplit N a).symm x with i|u
  · left
    refine ⟨i,?_⟩
    change treeReportsSplit N a (Sum.inl i) = x
    rw [← h,Equiv.apply_symm_apply]
  · right
    refine ⟨u,?_⟩
    change treeReportsSplit N a (Sum.inr u) = x
    rw [← h,Equiv.apply_symm_apply]

def treeForestNodeEmbedding (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) : Fin (2^treePowerAt t γ a j) ↪ Fin N :=
  ⟨fun u => e (treeForestPartition t γ a blocks j (node,u)),
    fun _ _ h => congrArg Prod.snd ((treeForestPartition t γ a blocks j).injective (e.injective h))⟩

def treeForestMembers (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) : Finset (Fin N) :=
  Finset.univ.map (treeForestNodeEmbedding e node)

theorem treeForestMembers_card (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) :
    (treeForestMembers e node).card = 2^treePowerAt t γ a j := by
  simp [treeForestMembers]

theorem treeForestMembers_iff (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (leaf : TreeForestLeaf a blocks) :
    e leaf ∈ treeForestMembers e node ↔ treeForestNodeOf t γ a blocks j leaf = node := by
  rw [treeForestMembers,Finset.mem_map]
  constructor
  · rintro ⟨offset,_,he⟩
    have h : treeForestPartition t γ a blocks j (node,offset) = leaf := e.injective he
    rw [← h,treeForestNodeOf_leaf]
  · intro h
    let u := (treeForestPartition t γ a blocks j).symm leaf
    have hp : u.1 = node := h
    refine ⟨u.2,Finset.mem_univ _,?_⟩
    change e (treeForestPartition t γ a blocks j (node,u.2)) = e leaf
    rw [← hp,Prod.eta]
    exact congrArg e ((treeForestPartition t γ a blocks j).apply_symm_apply leaf)

theorem treeForestMembers_disjoint (e : TreeForestLeaf a blocks ↪ Fin N)
    {s u : TreeForestNode t γ a blocks j} (hsu : s ≠ u) :
    Disjoint (treeForestMembers e s) (treeForestMembers e u) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hu
  obtain ⟨offset,_,rfl⟩ := Finset.mem_map.mp hi
  have h := (treeForestMembers_iff e u (treeForestPartition t γ a blocks j (s,offset))).mp hu
  exact hsu ((treeForestNodeOf_leaf s offset).symm.trans h)

theorem treeForestMembers_parent_subset (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks (j+1)) :
    treeForestMembers e node ⊆ treeForestMembers e (treeForestParent t γ a blocks j node) := by
  intro i hi
  obtain ⟨offset,_,rfl⟩ := Finset.mem_map.mp hi
  apply (treeForestMembers_iff e _ (treeForestPartition t γ a blocks (j+1) (node,offset))).mpr
  rw [← treeForestParent_nodeOf (j := j),treeForestNodeOf_leaf]

theorem treeForestMembers_children (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (i : Fin N) :
    i ∈ treeForestMembers e node ↔
      ∃ child : TreeForestNode t γ a blocks (j+1),
        treeForestParent t γ a blocks j child = node ∧ i ∈ treeForestMembers e child := by
  constructor
  · intro hi
    obtain ⟨offset,_,rfl⟩ := Finset.mem_map.mp hi
    let leaf := treeForestPartition t γ a blocks j (node,offset)
    refine ⟨treeForestNodeOf t γ a blocks (j+1) leaf,?_,?_⟩
    · rw [treeForestParent_nodeOf,treeForestNodeOf_leaf]
    · exact (treeForestMembers_iff e _ leaf).mpr rfl
  · rintro ⟨child,rfl,h⟩
    exact treeForestMembers_parent_subset e child h

def treeForestRow (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (i : Fin N) : ℝ :=
  if i ∈ treeForestMembers e node then 1 else 0

theorem treeForestRow_legal (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (i : Fin N) :
    treeForestRow e node i = 0 ∨ treeForestRow e node i = 1 := by
  unfold treeForestRow
  split <;> simp

theorem treeForestRow_read (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (y : Fin N → ℝ) :
    rowRead (treeForestRow e node) y =
      ∑ u : Fin (2^treePowerAt t γ a j), y (treeForestNodeEmbedding e node u) := by
  unfold rowRead treeForestRow
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i => i ∈ treeForestMembers e node) = treeForestMembers e node := by
    ext i
    simp
  rw [he,treeForestMembers,Finset.sum_map]

theorem treeForestRow_eq_children (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (i : Fin N) :
    treeForestRow e node i =
      ∑ u : Fin (2^treeSplitPower t γ (treePowerAt t γ a j)),
        treeForestRow e (treeForestChildren t γ a blocks j (node,u)) i := by
  by_cases hi : i ∈ treeForestMembers e node
  · obtain ⟨child,hparent,hm⟩ := (treeForestMembers_children e node i).mp hi
    let f := treeForestChildren t γ a blocks j
    let off := (f.symm child).2
    have hp : f.symm child = (node,off) := Prod.ext hparent rfl
    have he : f (node,off) = child := (congrArg f hp.symm).trans (f.apply_symm_apply _)
    rw [treeForestRow,ite_eq_left hi,Finset.sum_eq_single off]
    · change 1 = treeForestRow e (f (node,off)) i
      rw [he,treeForestRow,ite_eq_left hm]
    · intro u _ hu
      have hnc : f (node,u) ≠ child := by
        intro hc
        exact hu (congrArg Prod.snd (f.injective (hc.trans he.symm)))
      exact ite_eq_right (fun hmu => (Finset.disjoint_left.mp (treeForestMembers_disjoint e hnc)) hmu hm)
    · simp
  · rw [treeForestRow,ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro u _
    apply ite_eq_right
    intro hu
    apply hi
    rw [← treeForestParent_child node u]
    exact treeForestMembers_parent_subset e _ hu

theorem treeForestRowRead_eq_children (e : TreeForestLeaf a blocks ↪ Fin N)
    (node : TreeForestNode t γ a blocks j) (y : Fin N → ℝ) :
    rowRead (treeForestRow e node) y =
      ∑ u : Fin (2^treeSplitPower t γ (treePowerAt t γ a j)),
        rowRead (treeForestRow e (treeForestChildren t γ a blocks j (node,u))) y := by
  unfold rowRead
  calc
    _ = ∑ i : Fin N, (∑ u : Fin (2^treeSplitPower t γ (treePowerAt t γ a j)),
        treeForestRow e (treeForestChildren t γ a blocks j (node,u)) i)*y i :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun w : ℝ => w*y i) (treeForestRow_eq_children e node i))
    _ = _ := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm

theorem treeForestMembers_last_card {D : ℝ} (ht : 1 ≤ t) (hD : 16384 ≤ D) (l : ℕ)
    (e : TreeForestLeaf (treeInitialPower l t D) blocks ↪ Fin N)
    (node : TreeForestNode t (1/4096) (treeInitialPower l t D) blocks l) :
    (treeForestMembers e node).card = 1 := by
  rw [treeForestMembers_card,treeExample_finishes l ht hD,pow_zero]

end
end V8.RealModel
