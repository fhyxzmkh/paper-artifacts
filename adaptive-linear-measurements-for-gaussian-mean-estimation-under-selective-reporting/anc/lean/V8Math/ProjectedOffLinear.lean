import V8Math.ProjectedLayerReplace
import V8Math.ProjectedActiveCommon

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 410000

namespace V8.RealModel
noncomputable section

/-- The exact F.1 linear drift estimate from conditional integration and active columns. -/
theorem projected_off_linear {n : ℕ} {J : Type} [Fintype J]
    {P : Measure ℝ} [IsProbabilityMeasure P] {B : J → Fin (n+1) → ℝ} (ho : OrthoRows B)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) {s ρ v : ℝ → ℝ}
    (hs : CenterTerm P s) (hρ : CenterTerm P ρ) (hv : CenterTerm P v)
    (hA₂ : Integrable (fun u => |ρ u| * s u^2) P) (y : ℝ) :
    let V := ∫ x, v x^2 ∂P
    let II := ∫ x, s x^2 ∂P
    let T := ∑ i, leverage B i*(1-leverage B i)
    let b₀ := (64/27)*|∫ x, ρ x*s x ∂P|+10*(∫ x, |ρ x| * s x^2 ∂P)
    let b₁ := 10*|∫ x, ρ x*s x ∂P|+46*(∫ x, |ρ x| * s x^2 ∂P)
    |∫ x, proxyOff (gramEntry B) ρ v x*
      projectedKernelSlope θ ψ (proxyDiagonal (gramEntry B) s x+y) ∂repetitions (Fin (n+1)) P| ≤
      b₀*√((Fintype.card J:ℝ)*V)+b₁*√((Fintype.card J:ℝ)*V*II*T) := by
  dsimp only
  let I := Fin (n+1)
  let μ := repetitions I P
  let p := leverage B
  let U := projectedOffVelocity B v
  let z (x : I → ℝ) := proxyDiagonal (gramEntry B) s x+y
  let K := projectedKernelSlope θ ψ
  let S (i : I) (x : I → ℝ) := s (x i)
  let L (i : I) (x : I → ℝ) := U i x*ρ (x i)*K (z x)
  let A (i : I) := projectedOffLayer B P θ ψ y s ρ v i
  let C (i : I) := projectedResponseLayer P θ ψ ρ s (p i) (U i) z
  let a (i : I) := ∫ t in (0:ℝ)..1, ∫ x, A i t x ∂μ
  let c (i : I) := ∫ t in (0:ℝ)..1, ∫ x, C i t x ∂μ
  let d (i : I) (x : I → ℝ) := |U i x| * |S i x|
  let V := ∫ x, v x^2 ∂P
  let II := ∫ x, s x^2 ∂P
  let T := ∑ i, p i*(1-p i)
  let b₀ := (64/27)*|∫ x, ρ x*s x ∂P|+10*(∫ x, |ρ x| * s x^2 ∂P)
  let b₁ := 10*|∫ x, ρ x*s x ∂P|+46*(∫ x, |ρ x| * s x^2 ∂P)
  have hb : 0 ≤ b₁ :=
    add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have mz : Measurable z :=
    (Finset.measurable_sum _ fun j _ =>
      (hs.meas.comp (measurable_pi_apply j)).const_mul (gramEntry B j j)).add_const y
  have mU (i : I) : Measurable (U i) :=
    Finset.measurable_sum _ fun j _ => (hv.meas.comp (measurable_pi_apply j)).const_mul _
  have mS (i : I) : Measurable (S i) := hs.meas.comp (measurable_pi_apply i)
  have hU (i : I) : MemLp (U i) 2 μ := projected_off_velocity_lp hv i
  have hS (i : I) : MemLp (S i) 2 μ := proxy_lp hs.lp i
  have hD (i : I) : Integrable (d i) μ := by
    change Integrable ((fun x : I → ℝ => |U i x|) * (fun x => |S i x|)) μ
    simpa only [Real.norm_eq_abs] using (hU i).norm.integrable_mul (hS i).norm
  have hz : MemLp z 2 μ := (proxy_diag_lp (gramEntry B) hs).add (memLp_const y)
  have hL (i : I) : Integrable (L i) μ :=
    (projected_off_column_score_lp B hρ hv i).integrable_mul (projected_kernel_slope_lp hθ hψ hz)
  have hH (x : I → ℝ) : proxyOff (gramEntry B) ρ v x*K (z x) = ∑ i, L i x := by
    rw [proxyOff,off_comm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold L U projectedOffVelocity
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hEq (i : I) : (∫ x, L i x ∂μ) = a i := projected_off_conditional_layer ho hθ hψ hs hρ hv y i
  have hReplace (i : I) : |a i-c i| ≤ b₁*(p i)^2*(∫ x, d i x ∂μ) :=
    projected_response_layer_replace hθ hψ hs hρ hA₂ (leverage_range ho i) (mU i) mz
      (mS i) (hU i) (hS i)
  have hCommon : |∑ i, c i| ≤ b₀*√((Fintype.card J:ℝ)*V) :=
    projected_active_common_bound ho hθ hψ hs hρ hv hA₂ mz
  have hSum (i : I) : (∫ x, p i^2*d i x ∂μ) = p i^2*∫ x, d i x ∂μ := integral_const_mul _ _
  have hCorr : |∑ i, (a i-c i)| ≤ b₁*√((Fintype.card J:ℝ)*V*II*T) := by
    calc
      _ ≤ ∑ i, |a i-c i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, b₁*p i^2*(∫ x, d i x ∂μ) := Finset.sum_le_sum fun i _ => hReplace i
      _ = b₁*(∫ x, ∑ i, p i^2*d i x ∂μ) := by
        rw [integral_finsetSum _ fun i _ => (hD i).const_mul _]
        simp_rw [hSum,Finset.mul_sum,mul_assoc]
        exact Finset.sum_congr rfl fun _ _ => rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (projected_off_weighted_abs ho hv hs) hb
  change |∫ x, proxyOff (gramEntry B) ρ v x*K (z x) ∂μ| ≤ _
  simp_rw [hH]
  rw [integral_finsetSum _ fun i _ => hL i]
  simp_rw [hEq]
  rw [show (∑ i,a i) = (∑ i,c i)+(∑ i,(a i-c i)) by rw [Finset.sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add hCommon hCorr)

end
end V8.RealModel
