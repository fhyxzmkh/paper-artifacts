import V8Math.OrderBinomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped Classical

def mark (s : Set ℕ) (f : ℝ → ℝ) (z : ℝ × Reports n) :=
  if below z.2 z.1 ∈ s then f z.1 else 0

def chosen (s : Set ℕ) (f : ℝ → ℝ) (y : Reports n) :=
  ∑ i, if i.val ∈ s then f (order i y) else 0

theorem mark_meas (n : ℕ) (s : Set ℕ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (mark (n := n) s f) := by
  apply Measurable.ite _ (mf.comp measurable_fst) measurable_const
  exact below_meas measurable_snd measurable_fst (Set.to_countable s).measurableSet

theorem mark_int (n : ℕ) (s : Set ℕ) {f : ℝ → ℝ} (hf : Integrable f uniformCoin) :
    Integrable (mark s f) (uniformCoin.prod (uniformSample n)) :=
  (hf.comp_fst (uniformSample n)).indicator
    (below_meas measurable_snd measurable_fst (Set.to_countable s).measurableSet)

theorem chosen_eq {y : Reports (n+1)} (hy : Function.Injective y) (s : Set ℕ) (f : ℝ → ℝ) :
    chosen s f y = ∑ j : Fin (n+1), mark s f (y j,fun i => y (j.succAbove i)) := by
  rw [← Equiv.sum_comp (Tuple.sort y)
    (fun j : Fin (n+1) => mark s f (y j,fun i => y (j.succAbove i)))]
  unfold chosen
  apply Finset.sum_congr rfl
  intro i _
  simp only [mark,← split_rank,preceding_order hy,order]

theorem chosen_stats (n : ℕ) (s : Set ℕ) {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable f uniformCoin) :
    Integrable (chosen s f) (uniformSample (n+1)) ∧
    (∫ y, chosen s f y ∂uniformSample (n+1)) =
      ((n:ℝ)+1) * ∫ x, f x*chance n s x ∂uniformCoin := by
  let g (j : Fin (n+1)) (y : Reports (n+1)) := mark s f (y j,fun i => y (j.succAbove i))
  have hi (j) : Integrable (g j) (uniformSample (n+1)) :=
    ((split j).integrable_comp (mark_meas n s mf).aestronglyMeasurable).mpr (mark_int _ _ hf)
  have hr (j) : (∫ y, g j y ∂uniformSample (n+1)) = ∫ x, f x*chance n s x ∂uniformCoin := by
    have hh := preserved_integral (split j) (mark_meas n s mf)
    rw [integral_prod _ (mark_int n s hf)] at hh
    refine hh.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact chance_integral n s x (f x)
  have he : chosen s f =ᵐ[uniformSample (n+1)] (fun y => ∑ i, g i y) :=
    (distinct _).mono fun y hy => chosen_eq hy s f
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i)]
  simp [hr]

end Ranks

end
end V8.RealModel
