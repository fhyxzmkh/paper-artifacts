import V8Math.TreeWeightedDecoder
import V8Math.TreeCapScale

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ}

theorem weightedTailIntegral_sub_eq (k : ℕ) (l : ℝ) (w y : Reports n) :
    weightedTailIntegral k l w y-weightedTailIntegral k l (fun _ => 1) y =
      ∫ v in Ici l, min (weightedUpperCount w y v) k-min (weightedUpperCount (fun _ => 1) y v) k := by
  rw [weightedTailIntegral_eq _ _ _ _ (Nat.cast_nonneg k),
    weightedTailIntegral_eq _ _ _ _ (Nat.cast_nonneg k)]
  rw [← integral_Ici_eq_integral_Ioi]
  rw [← integral_Ici_eq_integral_Ioi]
  simp_rw [min_comm (k:ℝ)]
  have hW : IntegrableOn (fun v => min (weightedUpperCount w y v) (k:ℝ)) (Ici l) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (by simpa only [min_comm] using weightedCap_integrableOn k l w y (Nat.cast_nonneg k))
  have hY : IntegrableOn (fun v => min (weightedUpperCount (fun _ => 1) y v) (k:ℝ)) (Ici l) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (by simpa only [min_comm] using weightedCap_integrableOn k l (fun _ => 1) y (Nat.cast_nonneg k))
  exact (integral_sub hW hY).symm

theorem weightedTailMidpoint_sub_eq (k : ℕ) (l : ℝ) (w y : Reports n) :
    weightedTailMidpoint k l w y-weightedTailMidpoint k l (fun _ => 1) y =
      ((∫ v in Ici l, min (weightedUpperCount w y v) k-min (weightedUpperCount (fun _ => 1) y v) k)/(k:ℝ) -
      (∫ v in Ici l, min (weightedUpperCount w (fun i => -y i) v) k-
        min (weightedUpperCount (fun _ => 1) (fun i => -y i) v) k)/(k:ℝ))/2 := by
  rw [← weightedTailIntegral_sub_eq,← weightedTailIntegral_sub_eq]
  unfold weightedTailMidpoint
  ring

end Ranks

namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem divide_correction_moments {E : Ω → ℝ} [IsFiniteMeasure P] {k t β ρ : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hE : MemLp E 2 P)
    (hb : |∫ ω, E ω ∂P| ≤ β/t) (hs : √(∫ ω, E ω^2 ∂P) ≤ ρ*√k/t) :
    let D := fun ω => E ω/k
    MemLp D 2 P ∧ |∫ ω, D ω ∂P| ≤ β/(k*t) ∧
      √(∫ ω, D ω^2 ∂P) ≤ ρ/(√k*t) := by
  intro D
  have hD : MemLp D 2 P := by
    convert hE.const_smul k⁻¹ using 1
    funext ω
    change E ω/k = k⁻¹*E ω
    ring
  refine ⟨hD,?_,?_⟩
  · change |∫ ω, E ω/k ∂P| ≤ _
    rw [integral_div,abs_div,abs_of_pos hk]
    exact (div_le_div_of_nonneg_right hb hk.le).trans_eq (by ring)
  change √(∫ ω, (E ω/k)^2 ∂P) ≤ _
  simp_rw [div_pow]
  rw [integral_div,sqrt_div (integral_nonneg fun _ => sq_nonneg _),sqrt_sq hk.le]
  refine (div_le_div_of_nonneg_right hs hk.le).trans_eq ?_
  have hsq := sq_sqrt hk.le
  have hs0 := sqrt_pos.mpr hk
  field_simp
  rw [hsq]

end Search
end
end V8.RealModel
