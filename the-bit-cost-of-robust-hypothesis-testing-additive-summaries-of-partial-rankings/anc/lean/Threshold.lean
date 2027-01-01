import Availability
import UniformSupport
import Mathlib.Data.Finset.Powerset
open Module Finset
open scoped Classical
noncomputable section
namespace Certificate
variable {V E : Type} [Fintype V] [Fintype E]

def incidence (l r : E → V) (root : V) :
    Vec E →ₗ[ℝ] Vec {v : V // v ≠ root} :=
  LinearMap.pi fun v => pairing (fun e =>
    (if l e = v.val then 1 else 0) - (if r e = v.val then 1 else 0))

/-- It suffices to orient the star toward a chosen root. -/
theorem incidence_onto (l r : E → V) (root : V)
    (h : ∀ v, v ≠ root → ∃ e, l e = v ∧ r e = root) :
    Function.Surjective (incidence l r root) := by
  have he (v : {v : V // v ≠ root}) := h v.val v.property
  choose e hl hr using he
  have hc (v : {v : V // v ≠ root}) (a : ℝ) :
      incidence l r root (Pi.single (e v) a) = Pi.single v a := by
    ext w
    have hn := Ne.symm w.property
    simp [incidence,pair_eq,Pi.single_apply,hl,hr,hn,Subtype.val_inj,eq_comm]
  intro z
  refine ⟨∑ v, Pi.single (e v) (z v),?_⟩
  rw [map_sum]
  simp only [hc,univ_sum_single]

theorem cycle_dimension (l r : E → V) (root : V)
    (h : ∀ v, v ≠ root → ∃ e, l e = v ∧ r e = root)
    (hc : Fintype.card E = (Fintype.card V).choose 2) :
    finrank ℝ (incidence l r root).ker = (Fintype.card V - 1).choose 2 := by
  have hr := (incidence l r root).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (incidence_onto l r root h),finrank_top] at hr
  simp only [Vec,finrank_pi,hc] at hr
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have hd := Nat.choose_succ_succ (Fintype.card V - 1) 1
  have ht : Fintype.card {v : V // v ≠ root} = Fintype.card V - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun v => v = root)
  rw [ht] at hr
  rw [show (Fintype.card V - 1).succ = Fintype.card V by omega,Nat.choose_one_right] at hd
  change (Fintype.card V).choose 2 = Fintype.card V - 1 + (Fintype.card V - 1).choose 2 at hd
  exact Nat.add_left_cancel (hr.trans hd)

theorem annihilate (l r : E → V) (root : V) (x : Vec E)
    (hx : x ∈ (incidence l r root).ker) (g : Vec V) :
    pairing x (fun e => g (l e) - g (r e)) = 0 := by
  let p (v : V) := fun e => (if l e = v then (1:ℝ) else 0) - (if r e = v then 1 else 0)
  have h (v : V) : (g v - g root) * pairing (p v) x = 0 := by
    by_cases hv : v = root
    · simp [hv]
    · exact mul_eq_zero_of_right _ (congrFun (LinearMap.mem_ker.mp hx) ⟨v,hv⟩)
  have hh := Finset.sum_eq_zero (s := univ) (fun v _ => h v)
  simp only [pair_eq,Finset.mul_sum] at hh
  rw [Finset.sum_comm] at hh
  rw [pair_eq]
  apply Eq.trans _ hh
  apply Finset.sum_congr rfl
  intro e _
  simp [p,sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring


open Filter

/-- Card and orientation of a rooted complete graph, and identification
of the residual space with the reduced incidence kernel. -/
structure GraphModel {I K : Type} [Fintype I] (D : Instance I E K) (l r : E → V) where
  root : V
  star : ∀ v, v ≠ root → ∃ e, l e = v ∧ r e = root
  edges : Fintype.card E = (Fintype.card V).choose 2
  cycles : D.W = (incidence l r root).ker

theorem lower_rank_threshold {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∃ b : ℝ, a^2 < b ∧ b < Real.sqrt (2/Real.pi) ∧
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      {D : Instance I E K} {l r : E → Fin k} {d : ℕ} (hd : 3 ≤ d) (hk : d ≤ k),
      (k:ℝ) - d ≤ a * boundary k → GraphModel D l r →
      Ballots D l r (uniformDesign (Fin k) d hd (by simpa using hk)) →
      WeightedOrders D l r k b →
      rankCost D.M D.y = (k-1).choose 2 ∧ rationalRank D.M D.y = (k-1).choose 2 := by
  obtain ⟨b,hb,hb',hg⟩ := uniform_obstruction ha
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hg] with k h
  intro I E K _ _ D l r d hd hk hs G C hw
  have hr := h hd hk hs C hw
  unfold ExactRank at hr
  rwa [G.cycles,cycle_dimension l r G.root G.star G.edges,Fintype.card_fin] at hr

theorem upper_rank_threshold {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∃ b : ℝ, Real.sqrt (Real.pi/2) < b ∧
    ∀ᶠ k : ℕ in atTop, ∀ {I E K S : Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype S]
      {n d : ℕ} {D : Instance I E K} {o : I → S} {idx : E ≃ Fin n} {l r : E → Fin k},
      d ≤ k → a * boundary k ≤ (k:ℝ) - d → GraphModel D l r →
      WidthModel D o idx (k-d) k b →
      rankCost D.M D.y ≤ rationalRank D.M D.y ∧ rationalRank D.M D.y < (k-1).choose 2 := by
  obtain ⟨b,hb,hg⟩ := first_saving_of_width ha ha'
  refine ⟨b,hb,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hg] with k h
  intro I E K S _ _ _ _ n d D o idx l r hd hs G H
  have hr := h (s := k-d) (by exact_mod_cast Nat.sub_le k d) (by rwa [Nat.cast_sub hd]) H
  unfold Saved at hr
  rwa [G.cycles,cycle_dimension l r G.root G.star G.edges,Fintype.card_fin] at hr

#print axioms capacity_mean
#print axioms first_saving_of_width
#print axioms cycle_dimension
#print axioms lower_rank_threshold
#print axioms upper_rank_threshold

end Certificate