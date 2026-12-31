import V8Math.CapProtocol

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

abbrev PairIndex (f : I → I) := {i : I // Fintype.equivFin I i < Fintype.equivFin I (f i)}

def pairAt (f : I → I) (p : PairIndex f × Bool) : I := if p.2 then f p.1.val else p.1.val

theorem pairAt_bijective {f : I → I} (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i) :
    Function.Bijective (pairAt f) := by
  have hn (a b : PairIndex f) : a.val ≠ f b.val := by
    intro h
    have hv := a.property
    rw [h,hi b.val] at hv
    exact (lt_asymm hv b.property)
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    cases b <;> cases d
    · exact Prod.ext (Subtype.ext he) rfl
    · exact (hn a c he).elim
    · exact (hn c a (Eq.symm he)).elim
    · exact Prod.ext (Subtype.ext (hi.injective he)) rfl
  · intro i
    rcases lt_or_gt_of_ne (show Fintype.equivFin I i ≠ Fintype.equivFin I (f i)
      from fun h => hf i ((Fintype.equivFin I).injective h).symm) with h|h
    · exact ⟨(⟨i,h⟩,false),rfl⟩
    · exact ⟨(⟨f i,by rwa [hi i]⟩,true),hi i⟩

def pairSplit {f : I → I} (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i) :
    PairIndex f × Bool ≃ I := Equiv.ofBijective _ (pairAt_bijective hi hf)

theorem pairSplit_swap {f : I → I} (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i)
    (a : PairIndex f) (b : Bool) :
    pairSplit hi hf (a,!b) = f (pairSplit hi hf (a,b)) := by
  cases b
  · rfl
  · exact (hi _).symm

theorem pairIndex_card {f : I → I} (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i) :
    Fintype.card (PairIndex f)*2 = Fintype.card I := by
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_congr (pairSplit hi hf)

theorem pair_conjugate {f : I → I} {g : J → J}
    (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i)
    (hj : Function.Involutive g) (hg : ∀ i, g i ≠ i) (hc : Fintype.card I = Fintype.card J) :
    ∃ e : I ≃ J, ∀ i, e (f i) = g (e i) := by
  have hn : Fintype.card (PairIndex f) = Fintype.card (PairIndex g) := by
    have h₁ := pairIndex_card hi hf
    have h₂ := pairIndex_card hj hg
    omega
  let u := Fintype.equivOfCardEq hn
  let e := (pairSplit hi hf).symm.trans ((u.prodCongr (Equiv.refl Bool)).trans (pairSplit hj hg))
  refine ⟨e,?_⟩
  intro i
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairSplit hi hf).surjective i
  rw [← pairSplit_swap hi hf]
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
  exact pairSplit_swap hj hg _ _

end
end V8.RealModel
