import V8Math.PairPartition

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem even_mate {n : ℕ} (he : Even n) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ ∀ i, f i ≠ i := by
  obtain ⟨k,hk⟩ := he
  let e : Fin n ≃ Fin k × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hk];omega)
  let f := fun i => e.symm ((e i).1,!(e i).2)
  refine ⟨f,?_,?_⟩
  · intro i
    simp [f]
  · intro i h
    have hb := congrArg (fun j => (e j).2) h
    simp [f] at hb

theorem prescribed_pair {n N : ℕ} (hc : N = n+48) {f : Fin N → Fin N}
    (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i) :
    ∃ (g : Fin n → Fin n) (e : Fin N ≃ CapSite n),
      Function.Involutive g ∧ (∀ i, g i ≠ i) ∧ ∀ i, e (f i) = groupMate g (e i) := by
  have he : Even n := by
    have h₁ := (pairIndex_card hi hf).trans (Fintype.card_fin N)
    exact ⟨Fintype.card (PairIndex f)-24,by omega⟩
  obtain ⟨g,hg,hg'⟩ := even_mate he
  obtain ⟨e,he'⟩ := pair_conjugate hi hf (groupMate_involutive hg) (groupMate_free hg')
    (by rw [Fintype.card_fin,cap_card_site,hc])
  exact ⟨g,e,hg,hg',he'⟩

theorem read_pair_totals {I K : Type} [Fintype I] {f : I → I}
    (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i)
    {a : K → I → ℝ} (ha : WithinPairs f a) (k : K) (x : I → ℝ) :
    rowRead (a k) x = ∑ p : PairIndex f, a k p.val*(x p.val+x (f p.val)) := by
  unfold rowRead
  rw [← (pairSplit hi hf).sum_comp (fun i => a k i*x i),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_bool]
  change a k (f p.val)*x (f p.val) + a k p.val*x p.val = _
  rw [ha k p.val]
  ring

end
end V8.RealModel
