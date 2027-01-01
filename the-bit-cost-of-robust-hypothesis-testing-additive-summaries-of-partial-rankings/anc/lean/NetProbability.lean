import MultiNet
import Mathlib.MeasureTheory.Measure.Real
open Finset Module MeasureTheory
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k d h : ℕ} {S Ω : Type} [Fintype S] [MeasurableSpace Ω]

theorem joint_draw {B : Type} [Fintype B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Prop) (C : B → Ω → Prop) {τ β : ℝ}
    (ht : μ.real {w | ¬T w} ≤ τ) (hc : ∀ i, μ.real {w | ¬C i w} ≤ β)
    (h : τ + Fintype.card B * β < 1) :
    ∃ w, T w ∧ ∀ i, C i w := by
  by_contra! he
  let F := fun i => {w | ¬ C i w}
  have hu : Set.univ ⊆ {w | ¬T w} ∪ ⋃ i, F i := by
    intro w _
    by_cases hw : T w
    · obtain ⟨i,hi⟩ := he w hw
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩)
    · exact Or.inl hw
  have hh : μ.real (⋃ i, F i) ≤ Fintype.card B * β := by
    refine (measureReal_iUnion_fintype_le F).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => hc i)
  have hl := (measureReal_mono (μ := μ) hu).trans
    ((measureReal_union_le _ _).trans (add_le_add ht hh))
  rw [probReal_univ] at hl
  exact h.not_ge hl

/-- The target event is charged once. Each omitted set is charged once
per net direction, irrespective of the number of displayed orders. -/
theorem random_net (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u) (group : ListD k d → S)
    {N : Finset (Vec (Fin h))} {η a b t τ β : ℝ} (hn : cover N η)
    (hη : η < 1) (he : 0 ≤ η) (hb : 0 ≤ b) (gap : t < a - η * (b / (1-η)))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Fin h → Vec (Pair k))
    (ht : μ.real {w | ¬targets (A w) t} ≤ τ)
    (hc : ∀ U : Finset (Fin k), U.card = k-d → ∀ v ∈ N,
      μ.real {w | ¬tests U v (A w) a b} ≤ β)
    (budget : τ + ((k.choose (k-d):ℝ)*N.card)*β < 1) :
    rationalRank (countsBy (listRanks hk) d group) (differences (laws (listRanks hk) p))
      + h ≤ (k-1).choose 2 := by
  let B := SetD k (k-d) × ↥N
  have hb' : (Fintype.card B:ℝ) = (k.choose (k-d):ℝ)*N.card := by
    unfold B SetD Supports
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,card_powersetCard,card_fin,Nat.cast_mul]
  rw [← hb'] at budget
  obtain ⟨w,hw,hs'⟩ := joint_draw μ (fun w => targets (A w) t)
    (fun i : B => fun w => tests i.1.val i.2.val (A w) a b)
    ht (fun i => hc _ (mem_powersetCard.mp i.1.property).2 _ i.2.property) budget
  exact save_from_net hd hk p u hp hs group hn hη he hb gap (A w) hw
    (fun U hu v hv => hs' (⟨U,mem_powersetCard.mpr ⟨subset_univ _,hu⟩⟩,⟨v,hv⟩))

theorem explicit_gap {s : ℝ} (hs : 0 < s) :
    (34/100)*s^2 < (348/1000)*s^2 - (1/64)*((45/100)*s^2/(1-1/64)) := by
  norm_num
  linarith only [sq_pos_of_pos hs]

#print axioms joint_draw
#print axioms random_net
#print axioms explicit_gap
end Wd
end Certificate