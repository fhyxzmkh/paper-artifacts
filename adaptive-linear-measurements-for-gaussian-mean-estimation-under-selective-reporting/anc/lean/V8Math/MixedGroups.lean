import V8Math.MovingSecond
import V8Math.CycleEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev groupLaw (P Q R : Measure ℝ) := P.prod (Q.prod R)

def groupMoment (P Q R : Measure ℝ) (t : ℝ) (k : ℕ) :=
  ∫ p, shiftedGroup t p ^ k ∂groupLaw P Q R

def placedMoment (P Q R : Measure ℝ) (last : Bool) (t : ℝ) (k : ℕ) :=
  if last then groupMoment Q R P t k else groupMoment P Q R t k

def packOther (p : ℝ × OtherPairs) : Group3 :=
  (rawPair (p.1,p.2.1.1),p.2.1.2,p.2.2)

def placeMove (last : Bool) (p : ℝ × OtherPairs) : Group3 :=
  placePair last (rawPair (p.1,p.2.1.1)) p.2.1.2 p.2.2

variable {P Q R S : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure S]

theorem groupLaw_lp (hp : DensityCeiling P standardG (1.01^2))
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (t : ℝ) : MemLp (shiftedGroup t) 2 (groupLaw P Q R) := by
  refine shiftedGroup_lp (p := id) measurable_id ?_ ?_ ?_ t
  · exact (hp.lp standardG_memLp).comp_measurePreserving measurePreserving_fst
  · exact ((hq.lp standardG_memLp).comp_measurePreserving
      (measurePreserving_fst (ν := R))).comp_measurePreserving measurePreserving_snd
  · exact ((hr.lp standardG_memLp).comp_measurePreserving
      (measurePreserving_snd (μ := Q))).comp_measurePreserving measurePreserving_snd

theorem packOther_preserving :
    MeasurePreserving packOther (S.prod (otherLaw P Q R)) (groupLaw (mixPairLaw S P) Q R) := by
  have h1 := (MeasurePreserving.id S).prod (measurePreserving_prodAssoc P Q R)
  have h2 := (measurePreserving_prodAssoc S P (Q.prod R)).symm
  have h3 : MeasurePreserving rawPair (S.prod P) (mixPairLaw S P) := ⟨rawPair_meas,rfl⟩
  exact (h3.prod (MeasurePreserving.id (Q.prod R))).comp (h2.comp h1)

theorem groupCycle_mixed :
    MeasurePreserving groupCycle (groupLaw P Q R) (groupLaw Q R P) :=
  (measurePreserving_prodAssoc Q R P).comp Measure.measurePreserving_swap

theorem shiftedGroup_swap (p : Group3) (t : ℝ) :
    shiftedGroup t (p.2.1,p.1,p.2.2) = shiftedGroup t p := by
  simp only [shiftedGroup,groupT,groupU,add_comm]

theorem groupMoment_swap (P Q R : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (t : ℝ) (k : ℕ) : groupMoment P Q R t k = groupMoment Q P R t k := by
  have h1 := (measurePreserving_prodAssoc P Q R).symm
  have h2 := (Measure.measurePreserving_swap (μ := P) (ν := Q)).prod (MeasurePreserving.id R)
  have hp : MeasurePreserving (fun p : Group3 => (p.2.1,p.1,p.2.2))
      (groupLaw P Q R) (groupLaw Q P R) :=
    (measurePreserving_prodAssoc Q P R).comp (h2.comp h1)
  unfold groupMoment
  rw [preserved_integral (f := fun p => shiftedGroup t p^k) hp
    ((shiftedGroup_meas t).pow_const k)]
  simp_rw [fun p => shiftedGroup_swap p t]

theorem placedMoment_int (hs : DensityCeiling S standardG 1.01)
    (hp : DensityCeiling P standardG 1.01) (hq : DensityCeiling Q standardG (1.01^2))
    (hr : DensityCeiling R standardG (1.01^2)) (last : Bool) (t : ℝ) {k : ℕ}
    (hk : k=1 ∨ k=2) :
    placedMoment (mixPairLaw S P) Q R last t k =
      ∫ x, ∫ p, moveT last t x p^k ∂otherLaw P Q R ∂S := by
  have aux (M : Measure Group3) (hm : MeasurePreserving (placeMove last)
      (S.prod (otherLaw P Q R)) M) (hl : MemLp (shiftedGroup t) 2 M) :
      (∫ p, shiftedGroup t p^k ∂M) =
        ∫ x, ∫ p, moveT last t x p^k ∂otherLaw P Q R ∂S := by
    have hi : MemLp (fun p : ℝ × OtherPairs => moveT last t p.1 p.2) 2
        (S.prod (otherLaw P Q R)) := hl.comp_measurePreserving hm
    have hj : Integrable (fun p : ℝ × OtherPairs => moveT last t p.1 p.2 ^ k)
        (S.prod (otherLaw P Q R)) := by
      rcases hk with rfl|rfl
      · simp only [pow_one]; exact hi.integrable (by norm_num)
      · exact hi.integrable_sq
    rw [preserved_integral (f := fun p => shiftedGroup t p^k) hm
      ((shiftedGroup_meas t).pow_const _)]
    exact integral_prod _ hj
  cases last
  · exact aux _ packOther_preserving (groupLaw_lp (hs.raw hp) hq hr t)
  · exact aux _ (groupCycle_mixed.comp packOther_preserving) (groupLaw_lp hq hr (hs.raw hp) t)

end
end V8.RealModel
