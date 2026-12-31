import V8Math.DesignSeed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

def spreadEntry (c p : ℝ) := p/(1+c*(1-p))
def spreadCut (u η p : ℝ) := if η/u^2 ≤ 1-p then p else 0
def spreadCharge (z : ℝ) := z/(1+z)

variable {w p u η κ : ℝ}

theorem spread_interval (hp : p ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    spreadEntry c p ∈ Icc (0:ℝ) p := by
  have hh := mul_nonneg hc (sub_nonneg.mpr hp.2)
  exact ⟨div_nonneg hp.1 (by linarith),div_le_self hp.1 (by linarith)⟩

theorem spread_compare (hw : 0 < w) (hp : p ∈ Icc (0:ℝ) 1) {c : ℝ}
    (hc : 0 ≤ c) (hh : c ≤ w⁻¹-1) : proxyCost w p ≤ spreadEntry c p := by
  rw [proxy_expr hw,spreadEntry]
  exact div_le_div_of_nonneg_left hp.1 (by linarith [mul_nonneg hc (sub_nonneg.mpr hp.2)])
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hp.2)))

theorem spread_cut_range (hp : p ∈ Icc (0:ℝ) 1) (u η : ℝ) :
    spreadCut u η p ∈ Icc (0:ℝ) p := by
  rw [spreadCut];split
  · exact ⟨hp.1,le_rfl⟩
  exact ⟨le_rfl,hp.1⟩

theorem spread_charged (hp : p ∈ Icc (0:ℝ) 1) (hκ : 0 < κ) (hu : 0 < u) (he : 0 < η) :
    spreadEntry (κ*u^2) p + spreadCharge (κ*η)*spreadCut u η p ≤ p := by
  rw [spreadCut];split
  next h =>
    have hh : 1+κ*η ≤ 1+κ*u^2*(1-p) := by
      have h' := (div_le_iff₀ (sq_pos_of_pos hu)).mp h
      linarith only [mul_le_mul_of_nonneg_left h' hκ.le]
    apply (add_le_add (div_le_div_of_nonneg_left hp.1 (by positivity) hh) le_rfl).trans
    unfold spreadCharge
    exact le_of_eq (by field_simp)
  rw [mul_zero,add_zero]
  exact (spread_interval hp (by positivity)).2

variable {I : Type} [Fintype I] {m : ℕ}

def spreadTotal (A : Fin m → I → ℝ) (c : ℝ) := ∑ i, spreadEntry c (designLeverage A i)
def spreadOutside (A : Fin m → I → ℝ) (u η : ℝ) := ∑ i, spreadCut u η (designLeverage A i)

theorem spread_total (A : Fin m → I → ℝ) (hκ : 0 < κ) (hu : 0 < u) (he : 0 < η) :
    spreadTotal A (κ*u^2)+spreadCharge (κ*η)*spreadOutside A u η ≤ m := by
  rw [spreadTotal,spreadOutside,Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _ => spread_charged
    (design_leverage_range A i) hκ hu he)).trans (design_trace A)

end
end V8.RealModel
