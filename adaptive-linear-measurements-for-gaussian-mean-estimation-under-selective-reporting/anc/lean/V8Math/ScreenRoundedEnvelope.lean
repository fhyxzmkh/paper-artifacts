import V8Math.ScreenGridMomentAggregation

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel.ScreenGrid
noncomputable section

theorem rounded_raised_exact {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (a : MomentAccumulator) (origin : ℤ) :
    let ρ := (k:ℝ)/(n+1-k)
    let base := (origin:ℝ)/roundedMeanDenominator k
    (1+ρ)*(roundedSecond k a-(roundedMean k a)^2)+(roundedMean k a-base)^2 =
      (raisedVarianceNumerator n k a origin:ℝ)/roundedEnvelopeDenominator n k := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hN : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hG : 0 < (gridDenominator:ℝ) := by exact_mod_cast (show 0 < gridDenominator by decide)
  have hM : 0 < (momentScale:ℝ) := by norm_num [momentScale]
  have hH : 0 < (n:ℝ)+1-k := by linarith only [hN]
  dsimp only
  rw [show (1+(k:ℝ)/((n:ℝ)+1-k))*(roundedSecond k a-(roundedMean k a)^2) =
      (centeredVarianceNumerator n a:ℝ)/roundedEnvelopeDenominator n k from rounded_variance_exact hk hkn a]
  unfold roundedMean raisedVarianceNumerator roundedEnvelopeDenominator roundedMeanDenominator
  push_cast [Nat.cast_sub (hkn.trans n.le_succ)]
  field_simp [hK.ne',hG.ne',hM.ne',hH.ne']

theorem rounded_modified_exact {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (a : MomentAccumulator) (origin : ℤ) :
    let ρ := (k:ℝ)/(n+1-k)
    let base := (origin:ℝ)/roundedMeanDenominator k
    5*((1+ρ)*(roundedSecond k a-(roundedMean k a)^2)+(roundedMean k a-base)^2-
      (2/5)*(roundedMean k a-base)) =
      (modifiedRaisedNumerator n k a origin:ℝ)/roundedEnvelopeDenominator n k := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hN : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hG : 0 < (gridDenominator:ℝ) := by exact_mod_cast (show 0 < gridDenominator by decide)
  have hM : 0 < (momentScale:ℝ) := by norm_num [momentScale]
  have hH : 0 < (n:ℝ)+1-k := by linarith only [hN]
  dsimp only
  rw [rounded_raised_exact hk hkn a origin]
  unfold roundedMean modifiedRaisedNumerator roundedEnvelopeDenominator roundedMeanDenominator
  push_cast [Nat.cast_sub (hkn.trans n.le_succ)]
  field_simp [hK.ne',hG.ne',hM.ne',hH.ne']

def integerUpper (f : MomentAccumulator → ℤ) (data : List MomentAccumulator) : ℤ :=
  data.foldr (fun a u => max (f a) u) 0

theorem integerUpper_ge {f : MomentAccumulator → ℤ} {data : List MomentAccumulator}
    {a : MomentAccumulator} (ha : a ∈ data) : f a ≤ integerUpper f data := by
  induction data with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b data ih =>
    rw [integerUpper,List.foldr_cons]
    rcases List.mem_cons.mp ha with h|h
    · rw [h]
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def gridEnvelopeNumerator (n k : ℕ) (base : ℤ) (cuts : List MomentAccumulator) : ℤ :=
  let V := integerUpper (centeredVarianceNumerator n) cuts
  let F := integerUpper (raisedVarianceNumerator n k · base) cuts
  let G := integerUpper (modifiedRaisedNumerator n k · base) cuts
  max (50*V+roundedEnvelopeDenominator n k) (25*F+5*G)

theorem gridEnvelopeNumerator_sound {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {base : ℤ} {cuts : List MomentAccumulator} (hBase : ∀ a ∈ cuts, base ≤ a.mean)
    {a b : MomentAccumulator} (ha : a ∈ cuts) (hb : b ∈ cuts) :
    let ρ := (k:ℝ)/(n+1-k)
    ((1+ρ)*(roundedSecond k a+roundedSecond k b)-
      ρ*((roundedMean k a)^2+(roundedMean k b)^2)-2*roundedMean k a*roundedMean k b)/4 ≤
      (gridEnvelopeNumerator n k base cuts:ℝ)/(100*roundedEnvelopeDenominator n k) := by
  let D : ℝ := roundedEnvelopeDenominator n k
  have hD : 0 < D := by
    apply Nat.cast_pos.mpr
    unfold roundedEnvelopeDenominator roundedMeanDenominator
    have hN : 0 < n+1-k := by omega
    have hG : 0 < gridDenominator := by decide
    have hM : 0 < momentScale := by decide
    positivity
  let V := integerUpper (centeredVarianceNumerator n) cuts
  let F := integerUpper (raisedVarianceNumerator n k · base) cuts
  let G := integerUpper (modifiedRaisedNumerator n k · base) cuts
  let ρ := (k:ℝ)/(n+1-k)
  let d := (base:ℝ)/roundedMeanDenominator k
  let f := fun ab : {x // x ∈ cuts} => roundedMean k ab.1
  let g := fun ab : {x // x ∈ cuts} => roundedSecond k ab.1
  have hBase' (ab : {x // x ∈ cuts}) : d ≤ f ab :=
    div_le_div_of_nonneg_right (by exact_mod_cast hBase ab.1 ab.2) (Nat.cast_nonneg _)
  have hV (ab : {x // x ∈ cuts}) : (1+ρ)*(g ab-(f ab)^2) ≤ V/D := by
    rw [show (1+ρ)*(g ab-(f ab)^2) = (centeredVarianceNumerator n ab.1:ℝ)/D from
      rounded_variance_exact hk hkn _]
    apply div_le_div_of_nonneg_right _ hD.le
    exact_mod_cast (integerUpper_ge ab.2 : centeredVarianceNumerator n ab.1 ≤ V)
  have hF (ab : {x // x ∈ cuts}) : (1+ρ)*(g ab-(f ab)^2)+(f ab-d)^2 ≤ F/D := by
    rw [show (1+ρ)*(g ab-(f ab)^2)+(f ab-d)^2 = (raisedVarianceNumerator n k ab.1 base:ℝ)/D from
      rounded_raised_exact hk hkn _ _]
    apply div_le_div_of_nonneg_right _ hD.le
    exact_mod_cast (integerUpper_ge ab.2 : raisedVarianceNumerator n k ab.1 base ≤ F)
  have hG (ab : {x // x ∈ cuts}) : (1+ρ)*(g ab-(f ab)^2)+(f ab-d)^2-(2/5)*(f ab-d) ≤ G/(5*D) := by
    have h := rounded_modified_exact hk hkn ab.1 base
    have hL : (modifiedRaisedNumerator n k ab.1 base:ℝ)/D ≤ G/D :=
      div_le_div_of_nonneg_right (by exact_mod_cast
        (integerUpper_ge ab.2 : modifiedRaisedNumerator n k ab.1 base ≤ G)) hD.le
    change 5*((1+ρ)*(g ab-(f ab)^2)+(f ab-d)^2-(2/5)*(f ab-d)) = _ at h
    rw [← h] at hL
    rw [mul_comm (5:ℝ) D,← div_div]
    exact (le_div_iff₀ (by norm_num)).2 (by linarith only [hL])
  have h := pair_envelope_bound hBase' hV hF hG ⟨a,ha⟩ ⟨b,hb⟩
  refine h.trans_eq ?_
  have hDen : 0 ≤ 100*D := by positivity
  unfold gridEnvelopeNumerator
  push_cast
  rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 4),← max_div_div_right hDen]
  congr 1 <;> field_simp [hD.ne'] <;> ring

end
end V8.RealModel.ScreenGrid