import V8Math.ScreenGridBinomial
import V8Math.BandPanelTable

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
namespace V8.RealModel
namespace ScreenGrid

def shortBlockNumerator (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2*k), (2*k+28).choose i * 23^i * 2^(2*k+28-i)

theorem shortBlock_exact (k : ℕ) :
    (∑ i ∈ Finset.range (2*k), Ranks.binWeight (2*k+28) i (23/25)) =
      (shortBlockNumerator k:ℝ)/25^(2*k+28) := by
  rw [shortBlockNumerator,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 2*k+28 := by have := Finset.mem_range.mp hi; omega
  rw [Ranks.binWeight,show (1:ℝ)-23/25=2/25 by norm_num,div_pow,div_pow]
  push_cast
  have he : (25:ℝ)^i*25^(2*k+28-i)=25^(2*k+28) := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  rw [← he]
  field_simp

theorem shortBlock_probability {k : ℕ} (hk : k ≤ 28) :
    (∑ i ∈ Finset.range (2*k), Ranks.binWeight (2*k+28) i (23/25)) < (1:ℝ)/10^10 := by
  have hCheck : ∀ v : Fin 29, shortBlockNumerator v.val * 10^10 < 25^(2*v.val+28) := by
    decide +kernel
  have h := hCheck ⟨k,Nat.lt_succ_of_le hk⟩
  rw [shortBlock_exact]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast (by simpa only [one_mul] using h :
    shortBlockNumerator k * 10^10 < 1*25^(2*k+28))

def quotaOpenPower (n P j : ℕ) : IntRange := powerRange (10^9+P*j) (10^9) n
def quotaThresholdPower (r j : ℕ) : IntRange := powerRange (10000+j) 10000 (r-1)
def quotaBudgetPower (n m j : ℕ) : IntRange := powerRange (10000+j) 10000 (m-n)

def quotaGateDen (r j : ℕ) := 25*precision-2*(quotaThresholdPower r j).upper
def quotaGatePower (k r j : ℕ) : IntRange :=
  powerRange (23*precision) (quotaGateDen r j) (2*k)

def quotaCheck (n m k r P j : ℕ) : Prop :=
  2*(quotaThresholdPower r j).upper < 25*precision ∧
  0 < (quotaBudgetPower n m j).lower ∧
  50000000*(quotaOpenPower n P j).upper*(quotaGatePower k r j).upper <
    (quotaBudgetPower n m j).lower*precision

instance quotaDecidable (n m k r P j : ℕ) : Decidable (quotaCheck n m k r P j) := by
  unfold quotaCheck
  infer_instance

noncomputable def quotaExpression (n m k r P j : ℕ) : ℝ :=
  let t := 1+(j:ℝ)/10000
  let p := (P:ℝ)/100000
  (1-p+p*t)^n/t^(m-n)*((23:ℝ)/(25-2*t^(r-1)))^(2*k)

theorem quotaCheck_sound {n m k r P j : ℕ} (h : quotaCheck n m k r P j) :
    let t := 1+(j:ℝ)/10000
    0 < (25:ℝ)-2*t^(r-1) ∧ quotaExpression n m k r P j < (1:ℝ)/50000000 := by
  let t := 1+(j:ℝ)/10000
  let p := (P:ℝ)/100000
  let A := quotaOpenPower n P j
  let B := quotaBudgetPower n m j
  let C := quotaThresholdPower r j
  let G := quotaGatePower k r j
  let D := quotaGateDen r j
  have hs : 0 < (precision:ℝ) := by exact_mod_cast (show 0 < precision by decide)
  have ht : 0 < t := by dsimp [t]; positivity
  have hT : ((10000+j:ℕ):ℝ)/10000=t := by dsimp only [t]; push_cast; ring
  have hP : ((10^9+P*j:ℕ):ℝ)/↑(10^9:ℕ)=1-p+p*t := by
    dsimp only [p,t]
    push_cast
    ring
  have hA : A.Holds ((1-p+p*t)^n) := by
    rw [← hP]
    exact powerRange_sound (by decide) n
  have hB : B.Holds (t^(m-n)) := by
    rw [← hT]
    exact powerRange_sound (by decide) _
  have hC : C.Holds (t^(r-1)) := by
    rw [← hT]
    exact powerRange_sound (by decide) _
  have hCB : C.upper*2 ≤ 25*precision := by simpa only [mul_comm C.upper] using h.1.le
  have hD₀ : 0 < D := Nat.sub_pos_of_lt h.1
  have hDcast : (D:ℝ) = 25*precision-2*C.upper := by
    unfold D quotaGateDen
    rw [Nat.cast_sub (by simpa only [mul_comm C.upper] using hCB)]
    push_cast
    rfl
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD₀
  have hD : (D:ℝ)/precision ≤ 25-2*t^(r-1) := by
    rw [div_le_iff₀ hs,hDcast,sub_mul,mul_assoc]
    linarith only [hC.2]
  have hDt : 0 < 25-2*t^(r-1) := (div_pos hDr hs).trans_le hD
  have hG : G.Holds (((23:ℝ)*precision/D)^(2*k)) := by
    rw [← show ((23:ℕ):ℝ)=23 by norm_num,← Nat.cast_mul]
    exact powerRange_sound hD₀ _
  refine ⟨hDt,?_⟩
  have h₁ : (1-p+p*t)^n ≤ (A.upper:ℝ)/precision := (le_div_iff₀ hs).2 hA.2
  have h₂ : (B.lower:ℝ)/precision ≤ t^(m-n) := (div_le_iff₀ hs).2 hB.1
  have h₃ : ((23:ℝ)/(25-2*t^(r-1)))^(2*k) ≤ (G.upper:ℝ)/precision := by
    apply _root_.le_trans ?_ ((le_div_iff₀ hs).2 hG.2)
    apply pow_le_pow_left₀ (div_nonneg (by norm_num) hDt.le) _ _
    have hDenom := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤23) (div_pos hDr hs) hD
    simpa only [div_div_eq_mul_div] using hDenom
  have h₀ : 0 ≤ (1-p+p*t)^n := by
    rw [← hP]
    positivity
  have hB₀ : 0 < (B.lower:ℝ) := by exact_mod_cast h.2.1
  have hUpper : ((A.upper:ℝ)/precision)/((B.lower:ℝ)/precision)*((G.upper:ℝ)/precision) <
      (1:ℝ)/50000000 := by
    rw [div_div_div_cancel_right₀ hs.ne',div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos hB₀ hs) (by norm_num),one_mul]
    have hh : (50000000:ℝ)*(A.upper:ℝ)*(G.upper:ℝ) < (B.lower:ℝ)*precision := by
      exact_mod_cast h.2.2
    linarith only [hh]
  have hQuot := div_le_div_of_nonneg_left h₀ (div_pos hB₀ hs) h₂
  exact (mul_le_mul
    (hQuot.trans (div_le_div_of_nonneg_right h₁ (div_nonneg hB₀.le hs.le))) h₃ (by positivity)
    (by positivity)).trans_lt hUpper

theorem quota_panel_A_checks :
    ∀ row ∈ bandPanelA, quotaCheck (row.pairThousands*1000) row.queries row.retained
      row.correctionSize row.openingHundredThousandths row.profileStep := by
  have h : bandPanelA.all (fun row => decide
      (quotaCheck (row.pairThousands*1000) row.queries row.retained
        row.correctionSize row.openingHundredThousandths row.profileStep)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem quota_panel_B_checks :
    ∀ row ∈ bandPanelB, quotaCheck (row.pairThousands*1000) row.queries row.retained
      row.correctionSize row.openingHundredThousandths row.profileStep := by
  have h : bandPanelB.all (fun row => decide
      (quotaCheck (row.pairThousands*1000) row.queries row.retained
        row.correctionSize row.openingHundredThousandths row.profileStep)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

end ScreenGrid
end V8.RealModel
