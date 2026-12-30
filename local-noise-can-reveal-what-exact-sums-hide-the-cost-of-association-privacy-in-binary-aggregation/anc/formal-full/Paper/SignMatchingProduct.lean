import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

open Set Filter
open scoped BigOperators

def signConstantAwayFrom (f : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → (∀ c ∈ S, c < x ∨ y < c) → (0 < f x ↔ 0 < f y)

private lemma mul_pos_transfer {f g p : ℝ} (hf : f ≠ 0) (hg : 0 < g*p)
    (hs : 0 < f ↔ 0 < g) : 0 < f*p := by
  rcases mul_pos_iff.mp hg with hp|hn
  · exact mul_pos (hs.mpr hp.1) hp.2
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (fun h => hn.1.not_gt (hs.mp h))) hf) hn.2

private lemma mul_pos_transfer_flip {f g p q : ℝ} (hf : f ≠ 0) (hg : 0 < g*p)
    (hs : 0 < f ↔ ¬ 0 < g) (hq : q < 0) : 0 < f*(q*p) := by
  rcases mul_pos_iff.mp hg with hp|hn
  · exact mul_pos_of_neg_of_neg
      (lt_of_le_of_ne (le_of_not_gt (fun h => hs.mp h hp.1)) hf) (mul_neg_of_neg_of_pos hq hp.2)
  · exact mul_pos (hs.mpr hn.1.not_gt) (mul_pos_of_neg_of_neg hq hn.2)

/-- Of the finitely many candidate cuts, retain exactly the cuts needed
to multiply by a linear factor and obtain the sign of the original function. -/
theorem exists_sign_matching_product (f : ℝ → ℝ) (S : Finset ℝ)
    (hn : ∀ x ∉ S, f x ≠ 0) (hs : signConstantAwayFrom f S) :
    ∃ J : Finset ℝ, J ⊆ S ∧ ∃ a : ℝ, (a = -1 ∨ a = 1) ∧
      ∀ x ∉ S, 0 < f x*(a*∏ c ∈ J, (c-x)) := by
  classical
  induction S using Finset.strongInduction generalizing f with
  | H S ih =>
    by_cases hS : S.Nonempty
    · let c := S.max' hS
      let C := S.erase c
      have hc : c ∈ S := Finset.max'_mem S hS
      have hsub : C ⊆ S := Finset.erase_subset _ _
      have hlt (z : ℝ) (hz : z ∈ C) : z < c :=
        lt_of_le_of_ne (Finset.le_max' S z (hsub hz)) (Finset.mem_erase.mp hz).1
      obtain ⟨u,huc,hCu⟩ : ∃ u : ℝ, u < c ∧ ∀ z ∈ C, z < u := by
        by_cases hC : C.Nonempty
        · let m := C.max' hC
          have hm : m < c := hlt m (Finset.max'_mem C hC)
          refine ⟨(m+c)/2, by linarith, fun z hz => ?_⟩
          linarith [Finset.le_max' C z hz]
        · exact ⟨c-1, by linarith, fun z hz => (hC ⟨z,hz⟩).elim⟩
      have huS : u ∉ S := by
        intro hu
        exact (lt_irrefl u) (hCu u (Finset.mem_erase.mpr ⟨huc.ne,hu⟩))
      let g (x : ℝ) := if x<c then f x else f u
      have hg (x : ℝ) (hx : x ∉ C) : g x ≠ 0 := by
        unfold g
        by_cases hx' : x<c
        · rw [ite_eq_left hx']
          exact hn x (fun h => hx (Finset.mem_erase.mpr ⟨hx'.ne,h⟩))
        · rw [ite_eq_right hx']
          exact hn u huS
      have hs' : signConstantAwayFrom g C := by
        intro x y hxy hcut
        unfold g
        by_cases hy : y<c
        · rw [ite_eq_left (hxy.trans_lt hy),ite_eq_left hy]
          apply hs x y hxy
          intro z hz
          by_cases hzc : z=c
          · exact Or.inr (hzc ▸ hy)
          · exact hcut z (Finset.mem_erase.mpr ⟨hzc,hz⟩)
        · rw [ite_eq_right hy]
          by_cases hx : x<c
          · rw [ite_eq_left hx]
            by_cases hxu : x≤u
            · apply hs x u hxu
              intro z hz
              by_cases hzc : z=c
              · exact Or.inr (hzc ▸ huc)
              · exact (hcut z (Finset.mem_erase.mpr ⟨hzc,hz⟩)).imp id
                  (fun h => (huc.trans_le (le_of_not_gt hy)).trans h)
            · symm
              apply hs u x (le_of_not_ge hxu)
              intro z hz
              by_cases hzc : z=c
              · exact Or.inr (hzc ▸ hx)
              · exact Or.inl (hCu z (Finset.mem_erase.mpr ⟨hzc,hz⟩))
          · rw [ite_eq_right hx]
      have hCproper : C ⊂ S := Finset.erase_ssubset hc
      obtain ⟨J,hJ,a,ha,hp⟩ := ih C hCproper g hg hs'
      have htail (x : ℝ) (hx : c<x) : 0 < f x ↔ 0 < f (c+1) := by
        by_cases hxr : x≤c+1
        · exact hs x (c+1) hxr (fun z hz => Or.inl ((Finset.le_max' S z hz).trans_lt hx))
        · exact (hs (c+1) x (le_of_not_ge hxr)
            (fun z hz => Or.inl ((Finset.le_max' S z hz).trans_lt (by linarith)))).symm
      by_cases hflip : (0 < f (c+1) ↔ 0 < f u)
      · refine ⟨J,hJ.trans hsub,a,ha,fun x hx => ?_⟩
        have hp' := hp x (fun hx' => hx (hsub hx'))
        apply mul_pos_transfer (hn x hx) hp'
        unfold g
        by_cases hxc : x<c
        · rw [ite_eq_left hxc]
        · rw [ite_eq_right hxc]
          exact (htail x (lt_of_le_of_ne (le_of_not_gt hxc) (fun he => hx (he ▸ hc)))).trans hflip
      · have hcJ : c ∉ J := fun h => (Finset.mem_erase.mp (hJ h)).1 rfl
        refine ⟨insert c J,Finset.insert_subset hc (hJ.trans hsub),a,ha,fun x hx => ?_⟩
        have hp' := hp x (fun hx' => hx (hsub hx'))
        rw [Finset.prod_insert hcJ,show a*((c-x)*∏ z ∈ J, (z-x)) =
          (c-x)*(a*∏ z ∈ J, (z-x)) by ring]
        by_cases hxc : x<c
        · have hg' : g x = f x := ite_eq_left hxc
          rw [hg'] at hp'
          rw [← mul_left_comm]
          exact mul_pos (sub_pos.mpr hxc) hp'
        · have hcx : c<x := lt_of_le_of_ne (le_of_not_gt hxc) (fun he => hx (he ▸ hc))
          refine mul_pos_transfer_flip (hn x hx) hp' ?_ (sub_neg.mpr hcx)
          unfold g
          rw [ite_eq_right hxc,htail x hcx]
          tauto
    · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      have hn₀ := hn 0 (by simp)
      have hpos (x : ℝ) : 0 < f x ↔ 0 < f 0 := by
        by_cases h : x≤0
        · exact hs x 0 h (by simp)
        · exact (hs 0 x (le_of_not_ge h) (by simp)).symm
      by_cases hp₀ : 0 < f 0
      · refine ⟨∅,Finset.empty_subset _,1,Or.inr rfl,fun x _ => ?_⟩
        simpa using (hpos x).mpr hp₀
      · refine ⟨∅,Finset.empty_subset _,-1,Or.inl rfl,fun x hx => ?_⟩
        have hx' : f x < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hp₀ ((hpos x).mp h))) (hn x hx)
        simpa using neg_pos.mpr hx'

end Paper

