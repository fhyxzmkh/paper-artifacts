import RankOrbit
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

def kept (U : Finset (Fin k)) (o : Fin k) (e : Pair k) :=
  left e ≠ o ∧ right e ≠ o ∧ (left e ∈ U ∨ right e ∈ U)

theorem paired_count (U : Finset (Fin k)) :
    (∑ e : Pair k, if left e ∈ U ∧ right e ∈ U then (1:ℝ) else 0) =
      (U.card.choose 2:ℝ) := by
  let f (v w : Fin k) : ℝ := if v ∈ U ∧ w ∈ U ∧ v ≠ w then 1 else 0
  have hh := full_edges (simple_pairs k) (pair_card k) f (by intro v; simp [f])
  have he (e : Pair k) : f (left e) (right e) + f (right e) (left e) =
      2 * (if left e ∈ U ∧ right e ∈ U then (1:ℝ) else 0) := by
    have h : left e ≠ right e := (simple_pairs k).distinct e
    by_cases h1 : left e ∈ U <;> by_cases h2 : right e ∈ U <;> norm_num [f,h,h.symm,h1,h2]
  have h1 (v : Fin k) : ∑ w, f v w = if v ∈ U then (U.card:ℝ)-1 else 0 := by
    by_cases hv : v ∈ U
    · rw [ite_eq_left hv]
      have ha (w) : f v w = (if w ∈ U then (1:ℝ) else 0) - (if v = w then 1 else 0) := by
        by_cases h : v = w
        · subst w;simp [f,hv]
        · simp [f,hv,h]
      simp [ha,sum_sub_distrib]
    · simp [f,hv]
  have h2 : ∑ v, ∑ w, f v w = (U.card:ℝ)*(U.card-1:ℝ) := by
    simp_rw [h1]
    rw [← sum_filter]
    simp [mul_sub]
  change (∑ v, ∑ w, f v w) = ∑ e : Pair k, (f (left e) (right e) + f (right e) (left e)) at hh
  simp_rw [he] at hh
  rw [← mul_sum,h2] at hh
  rw [choose_pair_real]
  linarith

theorem kept_card {U : Finset (Fin k)} {o : Fin k} (ho : o ∈ U) :
    Fintype.card {e : Pair k // kept U o e} + (k-U.card).choose 2 = (k-1).choose 2 := by
  let f (T : Finset (Fin k)) (e : Pair k) := if left e ∈ T ∧ right e ∈ T then (1:ℝ) else 0
  have he (e : Pair k) : (if kept U o e then (1:ℝ) else 0) + f Uᶜ e =
      f ({o}ᶜ) e := by
    by_cases h : left e = o
    · simp [f,kept,h,ho]
    by_cases h' : right e = o
    · simp [f,kept,h',ho]
    by_cases h1 : left e ∈ U <;> by_cases h2 : right e ∈ U <;> simp [f,kept,h,h',h1,h2]
  have h := sum_congr (s₁ := univ) rfl (fun e _ => he e)
  rw [sum_add_distrib,← sum_filter,sum_const,card_filter,nsmul_eq_mul,mul_one] at h
  unfold f at h
  rw [paired_count,paired_count,card_compl,card_compl,card_singleton,Fintype.card_fin] at h
  rw [Fintype.card_subtype,card_filter]
  exact_mod_cast h

#print axioms kept_card
end Wd
end Certificate