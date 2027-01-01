import SpinPath
open Matrix Finset
noncomputable section
namespace NNM

variable {ι I : Type} [Fintype I]

lemma gain_center (H : Finset ι) (T : ι → Sq I) (A : Sq I) :
    gain (center H T) A = (H.card:ℝ)⁻¹ * ∑ i ∈ H, gain (T i) A := by
  simp only [gain,center,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,mul_assoc,
    sum_mul,←mul_sum]
  congr 1
  rw [sum_comm (s := H) (t := univ)]
  exact sum_congr rfl fun i _ => sum_comm

theorem spin_average (H : Finset ι) (h : 0 < (H.card:ℝ)) (r : ι → ℝ) :
    nuclear (center H (spinAt ∘ r)) ≤ 51/100 := by
  obtain ⟨A,hA,e⟩ := (best_exists (center H (spinAt ∘ r))).choose_spec.2.1
  change gain _ _ = nuclear _ at e
  rw [←e,gain_center]
  have l := sum_le_sum (s:=H) (fun i _ => spin_gain _ _ A hA (circle_eq (r i)))
  rw [sum_const,nsmul_eq_mul] at l
  exact (mul_le_mul_of_nonneg_left l (inv_pos.mpr h).le).trans_eq (inv_mul_cancel_left₀ h.ne' _)

variable [DecidableEq ι]
theorem spin_value (P : ℕ) (hp : 0 < P) (U H : Finset ι)
    (dis : ∀ i ∈ H, i ∉ U) (h : 0 < (H.card:ℝ)) (r : ι → ℝ)
    (a : ℝ) (ha : 0 < a) (ub : 2*a ≤ 42/100) :
    let X := doubleX P U (spinAt ∘ r) a (42/100)
    ∃ v L, pair_loss (center H (X 1)) (center H (X (-1))) v L ∧
      a*Real.sqrt P/((42/100)*Real.sqrt P+51/100) ≤ L := by
  intro X
  have e := twin_action P hp (center H (spinAt ∘ r)) a (42/100) ha (by linarith)
  unfold X
  rw [double_mean _ _ _ _ _ _ _ dis h,double_mean _ _ _ _ _ _ _ dis h,one_mul,neg_one_mul]
  refine ⟨_,_,e,?_⟩
  exact div_le_div_of_nonneg_left (by positivity) e.2.2.1 (add_le_add_right (spin_average H h r) _)
end NNM
