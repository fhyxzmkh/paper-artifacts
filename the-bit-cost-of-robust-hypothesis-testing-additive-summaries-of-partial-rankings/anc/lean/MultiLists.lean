import FillApprox
open Finset Module Filter Topology
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {J I K : Type} [Fintype J] [Fintype I] {D : Instance I E K}


/-- Strict directional feasibility on a real common matrix suffices
for h exact rational cancellations, with no rationality assumptions. -/
theorem multi_real [Nonempty I] {V : Type} (l r : E → V) (o : V)
    (hw : D.W = (incidence l r o).ker)
    (A : J → Vec E)
    (h : ∀ (i : I) (v : Vec J), v ≠ 0 → ∃ x : Vec E, fillable D.y D.W i x ∧
      0 < pairing v (probes A (x - col D.R i))) :
    rationalRank D.M D.y + Fintype.card J ≤ finrank ℝ D.W := by
  apply multi_save (A := A)
  intro i v hv
  obtain ⟨x,hx,hp⟩ := h i v hv
  have hc : Continuous (fun y => pairing v (probes A (y - col D.R i))) :=
    (pairing v).continuous_of_finiteDimensional.comp
      ((probes A).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  exact fill_approx l r o hw hx (isOpen_lt (continuous_const (y := (0:ℝ))) hc) hp

def listGap {d h : ℕ} (hk : d ≤ k) (p : Fin k → ℝ) (A : Fin h → Vec (Pair k)) :=
  ∀ (i : ListD k d) (v : Vec (Fin h)), v ≠ 0 →
    ∃ x : Vec (Pair k),
    (∀ o : Fin k, x ∈ (incidence left right o).ker) ∧
    (∀ e, |x e| ≤ 1) ∧
    (∀ e, (listRanks hk i (left e)).val < d ∨ (listRanks hk i (right e)).val < d → x e = 0) ∧
    0 < pairing v (probes A (x - col (residual (listRanks hk) p) i))

theorem multi_lists {d h : ℕ} (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u)
    {S : Type} [Fintype S] (group : ListD k d → S)
    {A : Fin h → Vec (Pair k)} (gap : listGap hk p A) :
    let M := countsBy (listRanks hk) d group
    let y := differences (laws (listRanks hk) p)
    rankCost M y ≤ rationalRank M y ∧ rationalRank M y + h ≤ (k-1).choose 2 := by
  let : Nonempty (ListD k d) := ⟨Fin.castLEEmb hk⟩
  have hn := separated hk hd hp hs
  obtain ⟨root,hstar⟩ := pair_star (show 0 < k by omega)
  let P := problem (listRanks hk) group hp root hn
  have hw : finrank ℝ P.W = (k-1).choose 2 := by
    rw [show P.W = (incidence left right root).ker from rfl,
      cycle_dimension left right root hstar (by rw [Fintype.card_fin];exact pair_card k),Fintype.card_fin]
  refine ⟨(rank_chain P.baseline.1 (residual_mem P)).1,?_⟩
  rw [← hw,← Fintype.card_fin h]
  apply multi_real (D := P) left right root rfl A
  intro i v hv
  obtain ⟨x,hx,hb,hz,hg⟩ := gap i v hv
  refine ⟨x,⟨hx root,fun e => ⟨hb e,fun he => hz e ?_⟩⟩,hg⟩
  by_contra! hnone
  apply he
  change p (listRanks hk i (left e)) - p (listRanks hk i (right e)) = 0
  rw [hp _ hnone.1,hp _ hnone.2,sub_self]

#print axioms multi_real
#print axioms multi_lists
end Wd
end Certificate