import V8Math.OrderRank
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

theorem coordinate (i : Fin n) : MeasurePreserving (fun y => y i) (uniformSample n) uniformCoin :=
  measurePreserving_eval (fun _ => uniformCoin) i

theorem split (i : Fin (n+1)) :
    MeasurePreserving (fun y : Reports (n+1) => (y i,fun j => y (i.succAbove j)))
      (uniformSample (n+1)) (uniformCoin.prod (uniformSample n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => uniformCoin) i

theorem no_tie (i j : Fin (n+1)) (h : i ≠ j) :
    ∀ᵐ y ∂uniformSample (n+1), y i ≠ y j := by
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
  apply (split j).quasiMeasurePreserving.ae (p := fun z => z.2 a ≠ z.1)
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_fst).compl).mpr
  apply ae_of_all
  intro x
  apply (coordinate a).quasiMeasurePreserving.ae (p := fun v => v ≠ x)
  rw [ae_iff]
  simp [uniformCoin]

theorem distinct (n : ℕ) : ∀ᵐ y ∂uniformSample n, Function.Injective y := by
  cases n with
  | zero => exact ae_of_all _ fun _ => Function.injective_of_subsingleton _
  | succ n =>
    have h : ∀ᵐ y ∂uniformSample (n+1), ∀ i j, y i = y j → i = j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases h : i = j
      · exact ae_of_all _ fun _ _ => h
      exact (no_tie i j h).mono fun _ hh he => (hh he).elim
    exact h.mono fun _ hh _ _ => hh _ _

theorem coin_interior : ∀ᵐ x ∂uniformCoin, x ∈ Ioo (0:ℝ) 1 := by
  have ha : ∀ᵐ x ∂uniformCoin, x ∈ Ioc (0:ℝ) 1 := by
    rw [uniform_interval]
    exact ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ x ∂uniformCoin, x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [ha,hb] with x h g
  exact ⟨h.1,g.2⟩

theorem sample_interior (n : ℕ) : ∀ᵐ y ∂uniformSample n, ∀ i, y i ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.mpr fun i => (coordinate i).quasiMeasurePreserving.ae coin_interior

theorem order_interior (n : ℕ) : ∀ᵐ y ∂uniformSample n, ∀ i, order i y ∈ Ioo (0:ℝ) 1 :=
  (sample_interior n).mono fun y hy i => hy (Tuple.sort y i)

theorem split_rank (y : Reports (n+1)) (j : Fin (n+1)) :
    preceding y j = below (fun i => y (j.succAbove i)) (y j) := by
  rw [preceding,below,Fin.sum_univ_succAbove _ j]
  simp [below]

end Ranks

end
end V8.RealModel
