import V8Math.ScreenFiniteRows

open Real Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 7500000

namespace V8.RealModel.FiniteScreenRow
noncomputable section

open ScreenGrid

private def shortNumerator (r : FiniteScreenRow) : ℕ :=
  ∑ i ∈ Finset.range (2*r.retained),
    (2*r.retained+28).choose i*r.immediateThousandths^i*
      (1000-r.immediateThousandths)^(2*r.retained+28-i)

private theorem shortExact (r : FiniteScreenRow) (ha : r.immediateThousandths ≤ 1000) :
    (∑ i ∈ Finset.range (2*r.retained), Ranks.binWeight (2*r.retained+28) i r.alpha) =
      (shortNumerator r:ℝ)/1000^(2*r.retained+28) := by
  have hc : ((1000-r.immediateThousandths:ℕ):ℝ) = 1000-r.immediateThousandths := by
    rw [Nat.cast_sub ha]
    norm_num
  have hcomp : 1-r.alpha = ((1000-r.immediateThousandths:ℕ):ℝ)/1000 := by
    rw [hc, alpha]
    ring
  rw [shortNumerator,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 2*r.retained+28 := by have := Finset.mem_range.mp hi; omega
  rw [Ranks.binWeight,hcomp,alpha,div_pow,div_pow]
  push_cast
  have he : (1000:ℝ)^i*1000^(2*r.retained+28-i)=1000^(2*r.retained+28) := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  rw [← he]
  field_simp

theorem short_probability {r : FiniteScreenRow} (hr : r ∈ finiteScreenRows) :
    (∑ i ∈ Finset.range (2*r.retained), Ranks.binWeight (2*r.retained+28) i r.alpha) <
      (1:ℝ)/10^10 := by
  have hCheck : finiteScreenRows.all (fun r => decide
    (shortNumerator r * 10^10 < 1000^(2*r.retained+28))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp hCheck r hr)
  rw [shortExact r (geometry hr).2.2.2.1]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast (by simpa only [one_mul] using h :
    shortNumerator r * 10^10 < 1*1000^(2*r.retained+28))

private def quotaGateDenAt (r : FiniteScreenRow) : ℕ :=
  1000*precision-(1000-r.immediateThousandths)*(quotaThresholdPower r.correctionSize r.tiltTenThousandths).upper

private def quotaGatePowerAt (r : FiniteScreenRow) : IntRange :=
  powerRange (r.immediateThousandths*precision) (quotaGateDenAt r) (2*r.retained)

private def finiteQuotaCheck (r : FiniteScreenRow) : Prop :=
  (1000-r.immediateThousandths)*(quotaThresholdPower r.correctionSize r.tiltTenThousandths).upper <
      1000*precision ∧
  0 < (quotaBudgetPower r.pairs r.queries r.tiltTenThousandths).lower ∧
  50000000*(quotaOpenPower r.pairs r.openingHundredThousandths r.tiltTenThousandths).upper*
      (quotaGatePowerAt r).upper <
    (quotaBudgetPower r.pairs r.queries r.tiltTenThousandths).lower*precision

private instance finiteQuotaCheckDec (r : FiniteScreenRow) : Decidable (finiteQuotaCheck r) := by
  unfold finiteQuotaCheck
  infer_instance

private theorem finiteQuotaCheck_sound (r : FiniteScreenRow) (ha : r.immediateThousandths ≤ 1000)
    (h : finiteQuotaCheck r) :
    0 < 1-(1-r.alpha)*r.tilt^(r.correctionSize-1) ∧
      (1-r.pStar+r.pStar*r.tilt)^r.pairs/r.tilt^(r.queries-r.pairs)*
        (r.alpha/(1-(1-r.alpha)*r.tilt^(r.correctionSize-1)))^(2*r.retained) <
        (1:ℝ)/50000000 := by
  let t := r.tilt
  let p := r.pStar
  let a := r.immediateThousandths
  let A := quotaOpenPower r.pairs r.openingHundredThousandths r.tiltTenThousandths
  let B := quotaBudgetPower r.pairs r.queries r.tiltTenThousandths
  let C := quotaThresholdPower r.correctionSize r.tiltTenThousandths
  let G := quotaGatePowerAt r
  let D := quotaGateDenAt r
  have hs : 0 < (precision:ℝ) := by exact_mod_cast (show 0 < precision by decide)
  have ht : 0 < t := by dsimp [t,tilt]; positivity
  have hT : ((10000+r.tiltTenThousandths:ℕ):ℝ)/10000=t := by
    dsimp only [t,tilt]
    push_cast
    ring
  have hP : ((10^9+r.openingHundredThousandths*r.tiltTenThousandths:ℕ):ℝ)/
      ↑(10^9:ℕ)=1-p+p*t := by
    dsimp only [p,pStar,t,tilt]
    push_cast
    ring
  have hA : A.Holds ((1-p+p*t)^r.pairs) := by
    rw [← hP]
    exact powerRange_sound (by decide) _
  have hB : B.Holds (t^(r.queries-r.pairs)) := by
    rw [← hT]
    exact powerRange_sound (by decide) _
  have hC : C.Holds (t^(r.correctionSize-1)) := by
    rw [← hT]
    exact powerRange_sound (by decide) _
  have hD₀ : 0 < D := Nat.sub_pos_of_lt h.1
  have hDcast : (D:ℝ) = 1000*precision-((1000-a:ℕ):ℝ)*C.upper := by
    unfold D quotaGateDenAt
    rw [Nat.cast_sub h.1.le]
    push_cast
    rfl
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD₀
  have hD : (D:ℝ)/precision ≤ 1000-((1000-a:ℕ):ℝ)*t^(r.correctionSize-1) := by
    rw [div_le_iff₀ hs,hDcast,sub_mul,mul_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hC.2 (Nat.cast_nonneg _)) _
  have hDt : 0 < 1000-((1000-a:ℕ):ℝ)*t^(r.correctionSize-1) :=
    (div_pos hDr hs).trans_le hD
  have hG : G.Holds (((a:ℝ)*precision/D)^(2*r.retained)) := by
    rw [← Nat.cast_mul]
    exact powerRange_sound hD₀ _
  have hNorm : 1-(1-r.alpha)*t^(r.correctionSize-1) =
      (1000-((1000-a:ℕ):ℝ)*t^(r.correctionSize-1))/1000 := by
    rw [Nat.cast_sub ha]
    dsimp only [alpha,a]
    push_cast
    ring
  have hDen : 0 < 1-(1-r.alpha)*t^(r.correctionSize-1) := by
    rw [hNorm]
    exact div_pos hDt (by norm_num)
  refine ⟨hDen,?_⟩
  have hRatio : r.alpha/(1-(1-r.alpha)*t^(r.correctionSize-1)) =
      (a:ℝ)/(1000-((1000-a:ℕ):ℝ)*t^(r.correctionSize-1)) := by
    rw [hNorm]
    dsimp only [alpha,a]
    rw [div_div_div_cancel_right₀ (by norm_num : (1000:ℝ) ≠ 0)]
  change (1-p+p*t)^r.pairs/t^(r.queries-r.pairs)*
    (r.alpha/(1-(1-r.alpha)*t^(r.correctionSize-1)))^(2*r.retained) < (1:ℝ)/50000000
  rw [hRatio]
  have h₁ : (1-p+p*t)^r.pairs ≤ (A.upper:ℝ)/precision := (le_div_iff₀ hs).2 hA.2
  have h₂ : (B.lower:ℝ)/precision ≤ t^(r.queries-r.pairs) := (div_le_iff₀ hs).2 hB.1
  have h₃ : ((a:ℝ)/(1000-((1000-a:ℕ):ℝ)*t^(r.correctionSize-1)))^(2*r.retained) ≤
      (G.upper:ℝ)/precision := by
    apply _root_.le_trans ?_ ((le_div_iff₀ hs).2 hG.2)
    apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) hDt.le) _ _
    have ha₀ : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
    have hDenom := div_le_div_of_nonneg_left ha₀ (div_pos hDr hs) hD
    simpa only [div_div_eq_mul_div] using hDenom
  have h₀ : 0 ≤ (1-p+p*t)^r.pairs := by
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

theorem quota_denominator_and_bound {r : FiniteScreenRow} (hr : r ∈ finiteScreenRows) :
    0 < 1-(1-r.alpha)*r.tilt^(r.correctionSize-1) ∧
      (1-r.pStar+r.pStar*r.tilt)^r.pairs/r.tilt^(r.queries-r.pairs)*
        (r.alpha/(1-(1-r.alpha)*r.tilt^(r.correctionSize-1)))^(2*r.retained) <
        (1:ℝ)/50000000 := by
  have hCheck : finiteScreenRows.all (fun r => decide (finiteQuotaCheck r)) = true := by decide +kernel
  exact finiteQuotaCheck_sound r (geometry hr).2.2.2.1 (of_decide_eq_true (List.all_eq_true.mp hCheck r hr))

end
end V8.RealModel.FiniteScreenRow
