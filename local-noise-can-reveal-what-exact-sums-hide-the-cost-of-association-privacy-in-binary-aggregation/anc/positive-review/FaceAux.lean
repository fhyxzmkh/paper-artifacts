import Thinning
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Paper Sprint
namespace Positive
variable {T : ℕ}

def face (S : Finset (Fin T)) (z : Row T) : ResidualRow T :=
  fun t => if t ∈ S then none else some (z t)

lemma complete_face (S : Finset (Fin T)) (z x : Row T) :
    completionRowMass (face S z) x = faceMass S z x := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [face,h,completionBitMass]

theorem face_aux {Q : Channel T} (q : MaskLaw T) {γ β : ℝ}
    (hg : 0 < γ) (hb : 0 < β) (h : Faces Q γ)
    (hq : ∀ y, β * uniformAverage Q y ≤ q.weight y) :
    Nonempty (FairAuxOf q (β * γ)) := by
  obtain ⟨I,inst,π,S,z,hn,hm,hr,hf⟩ := h
  let w : I ⊕ Row T → ℝ := Sum.elim (fun i => β * π i)
    (fun y => q.weight y - β * uniformAverage Q y)
  let r : I ⊕ Row T → ResidualRow T :=
    Sum.elim (fun i => face (S i) (z i)) (fun y => face ∅ y)
  refine auxiliary q w r ?_ ?_ (mul_pos hb hg) ?_ ?_
  · rintro (i|x)
    · exact mul_nonneg hb.le (hn i)
    · exact sub_nonneg.mpr (hq x)
  · have g : ∑ y, uniformAverage Q y = 1 := by
      unfold uniformAverage; rw [← Finset.sum_div,Finset.sum_comm];simp [Channel.mass]
    simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,Finset.sum_sub_distrib,
      ← Finset.mul_sum,g,hm,q.mass];ring
  · intro t
    have e (i : I) : (if r (.inl i) t = none then w (.inl i) else 0) =
        β * (if t ∈ S i then π i else 0) := by
      by_cases h : t ∈ S i <;> simp [r,w,face,h]
    have g (x : Row T) : (if r (.inr x) t = none then w (.inr x) else 0) = 0 := by
      simp [r,face]
    rw [Fintype.sum_sum_type]
    simp only [e,g,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf t) hb.le
  · intro x
    simp only [Fintype.sum_sum_type,r,w,Sum.elim_inl,Sum.elim_inr,complete_face,face_empty,
      mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    rw [hr x,Finset.mul_sum]
    simp only [mul_assoc]
    ring

#print axioms face_aux
end Positive
