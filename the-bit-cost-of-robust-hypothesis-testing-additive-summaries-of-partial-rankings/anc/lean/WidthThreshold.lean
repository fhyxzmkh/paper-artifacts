import WidthSupport
import WidthOmitted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I E K S : Type} [Fintype I] [Fintype E] [Fintype S] {s k n : ℕ}
variable {D : Instance I E K} {l r : E → Fin k}

def Missing (D : Instance I E K) (l r : E → Fin k) (s : ℕ) :=
  ∀ i, ∃ t : Finset (Fin k), t.card = s ∧ ∀ e, l e ∈ t → r e ∈ t → D.y e i = 0

def Ready (D : Instance I E K) (k s : ℕ) (b u η : ℝ) : Prop :=
  ∃ (T : Finset (Finset (Fin k))) (o : I → ↥T) (n : ℕ) (idx : E ≃ Fin n),
    Nonempty (MeanBounds D o idx k s b u η)


theorem support_count (T : Finset (Finset (Fin k))) :
    (Fintype.card ↥T:ℝ) ≤ Real.exp k := by
  have he : Fintype.card ↥T ≤ 2^k := by
    rw [Fintype.card_coe]
    simpa using card_le_univ T
  calc
    _ ≤ (2:ℝ)^k := by exact_mod_cast he
    _ ≤ (Real.exp 1)^k := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_natCast_mul];simp

theorem edge_count (G : GraphModel D l r) (idx : E ≃ Fin n) : (n:ℝ) ≤ (k:ℝ)^2 := by
  have he := G.edges
  rw [Fintype.card_congr idx,Fintype.card_fin,Fintype.card_fin,Nat.choose_two_right] at he
  have h : n ≤ k^2 := by
    rw [he,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast h

theorem ready_eventually {b u η : ℝ} (hu : u+η < 1) (hb : widthConst < b-η) :
    ∃ N : ℕ, ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      {D : Instance I E K} {l r : E → Fin k} {s : ℕ}, N ≤ s →
      GraphModel D l r → Simple l r → Ranked D l r → Missing D l r s → Ready D k s b u η := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (finite_support hu)
  refine ⟨N+1,?_⟩
  filter_upwards [projected_order_expectation hb] with k h
  intro I E K _ _ D l r s hs G hsimple hr hm
  choose t ht htie using hm
  let T := univ.image t
  let o : I → ↥T := fun i => ⟨t i,mem_image_of_mem _ (mem_univ _)⟩
  have ho : Function.Surjective o := by
    rintro ⟨j,hj⟩
    obtain ⟨i,_,hij⟩ := mem_image.mp hj
    exact ⟨i,Subtype.ext hij⟩
  have hj (j : ↥T) : j.val.card = s := by
    obtain ⟨i,rfl⟩ := ho j; exact ht i
  let idx := Fintype.equivFin E
  have tie (j : ↥T) (i) (hij : o i = j) (e) (hl : l e ∈ j.val) (hr : r e ∈ j.val) :
      D.y e i = 0 := by subst j; exact htie i e hl hr
  let U (j : ↥T) := omitted G hsimple j.val (hj j) (by omega) (tie j) idx
  have H (j : ↥T) := hN s (by omega) (U j) ho
  choose F hF hmean using H
  let w := fun (j : ↥T) i => if idx.symm i ∈ (U j).edges then (1:ℝ) else 0
  refine ⟨T,o,_,idx,⟨⟨support_count T,edge_count G idx,maxOrder idx l r,
    max_target G hsimple hr idx,max_order_tight idx l r,h idx hsimple,w,?_,F,?_,hmean⟩⟩⟩
  · intro j
    let g := fun e => if e ∈ (U j).edges then (1:ℝ) else 0
    change ∑ i, (g (idx.symm i))^2 ≤ _
    rw [idx.symm.sum_comp (fun e => (g e)^2),← (U j).count]
    simp [g,ite_pow]
  · intro j x
    obtain ⟨z,hz,hx,hy⟩ := hF j x
    refine ⟨z,hz.1,?_,hx,hy⟩
    intro e
    obtain ⟨i,hi⟩ := ho j
    simp only [w,idx.symm_apply_apply]
    split
    · exact ((hz.1 i hi).2 e).1
    · next he => simp [ratVec,hz.2 e he]


/-- The upper side with only deterministic data about a ranking instance.
No width estimate, local LP oracle or concentration result is assumed. -/
theorem upper_rank_from_rankings {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Nonempty I] [Fintype E]
      {d : ℕ} {D : Instance I E K} {l r : E → Fin k},
      d ≤ k → a * boundary k ≤ (k:ℝ)-d →
      GraphModel D l r → Simple l r → Ranked D l r → Missing D l r (k-d) →
      rankCost D.M D.y ≤ rationalRank D.M D.y ∧ rationalRank D.M D.y < (k-1).choose 2 := by
  obtain ⟨b,u,hb,_,hu,hg⟩ := first_saving_of_means ha ha'
  change widthConst < b at hb
  obtain ⟨η,hη,hη'⟩ := exists_between
    (show (0:ℝ) < min (1-u) (b-widthConst) by rw [lt_min_iff];constructor <;> linarith)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hη'
  obtain ⟨N,hN⟩ := ready_eventually (u := u) (η := η) (b := b) (by linarith) (by linarith)
  have ht : Tendsto (fun k : ℝ => a * boundary k) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).const_mul_atTop ha
  have cast := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cast.eventually (hg η hη),cast.eventually (ht.eventually
    (eventually_ge_atTop (N:ℝ))),hN] with k h h' hready
  intro I E K _ _ _ d D l r hd hh G hs hr hm
  have hn : N ≤ k-d := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sub hd]
    exact le_trans h' hh
  obtain ⟨T,o,n,idx,⟨H⟩⟩ := hready hn G hs hr hm
  have result := h (s := ((k-d:ℕ):ℝ)) (by exact_mod_cast Nat.sub_le k d) (by rwa [Nat.cast_sub hd]) H
  unfold Saved at result
  rwa [G.cycles,cycle_dimension l r G.root G.star G.edges,Fintype.card_fin] at result

#print axioms upper_rank_from_rankings

end Wd
end Certificate