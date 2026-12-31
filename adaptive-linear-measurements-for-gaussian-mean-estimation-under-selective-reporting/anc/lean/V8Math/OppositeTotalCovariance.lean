import V8Math.RankCovarianceTransfer
import V8Math.OrderLp
import V8Math.RankTotalsFactor

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 130000

namespace V8.RealModel.Ranks
noncomputable section

private theorem total_profile_meas {n : ℕ} (k : ℕ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (total (n := n) k f) :=
  Finset.measurable_sum _ fun i _ => (mf.comp (order_meas i)).const_mul (entry k i)

private theorem total_profile_bound {n : ℕ} (k : ℕ) {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (u : Reports n) : |total k f u| ≤ (n:ℝ)*C := by
  have hC0 := (abs_nonneg _).trans (hC 0)
  unfold total
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => by
      by_cases h : i.val < k
      · simpa only [entry,ite_eq_left h,one_mul] using hC (order i u)
      · simpa only [entry,ite_eq_right h,zero_mul,abs_zero] using hC0
    _ = _ := by simp

private theorem total_one_at_rank {n : ℕ} (r : Fin (n+2)) (u : Reports (n+2)) :
    total (r.val+1) (fun _ => 1) u = (r.val:ℝ)+1 := by
  let N := n+2
  let k := r.val+1
  have hk : 0 < k := by dsimp [k]; omega
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hCut : Cut N k ((k:ℝ)/(N:ℝ)) := ⟨hk,by dsimp [N,k]; omega,by
    rw [mul_div_cancel₀ _ hN.ne']⟩
  change total k (fun _ => 1) u = _
  simpa [total,k] using hCut.entries

private theorem rankConditionalTotal_one {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    rankConditionalTotal k (fun _=>1) x = (k:ℝ)+1 := by
  rw [rankConditionalTotal,ite_eq_left hx,lowerConditionalMean,setIntegral_const,
    smul_eq_mul,coin_prob (Ioo_subset_Icc_self hx),mul_one,div_self hx.1.ne',mul_one,add_comm]

private theorem rank_total_one_tail_test {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    {f w : ℝ → ℝ} (mf : Measurable f) (mw : Measurable w) {C D : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hw : ∀ x, |w x| ≤ D) :
    (∫ u, w (order r u)*total (r.val+1) f u ∂uniformSample (n+2)) =
      ∫ u, w (order r u)*rankConditionalTotal r.val f (order r u) ∂uniformSample (n+2) := by
  let K := (r.val:ℝ)+1
  have hK : 0 < K := by unfold K; positivity
  have hf' : ∀ x, |f x| ≤ max C 1 := fun x => (hf x).trans (le_max_left _ _)
  have hg : ∀ _ : ℝ, |(1:ℝ)| ≤ max C 1 := by simp
  have hh := rank_totals_conditional_product r hrs mf (measurable_const (a := (1:ℝ))) hf' hg
    (W := fun x _ => w x) (mw.comp measurable_fst) (fun x _ => hw x)
  have he₁ :
      (∫ u, w (order r u)*(total (r.val+1) f u*total (r.val+1) (fun _ => 1) (mirror u)) ∂uniformSample (n+2)) =
      (∫ u, w (order r u)*total (r.val+1) f u ∂uniformSample (n+2))*K := by
    simp_rw [total_one_at_rank,← mul_assoc,integral_mul_const]
    rfl
  have he₂ :
      (∫ u, w (order r u)*(rankConditionalTotal r.val f (order r u)*
        rankConditionalTotal r.val (fun _ => 1) (order r (mirror u))) ∂uniformSample (n+2)) =
      (∫ u, w (order r u)*rankConditionalTotal r.val f (order r u) ∂uniformSample (n+2))*K := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [(mirror_law (n+2)).quasiMeasurePreserving.ae (order_interior (n+2))] with u hu
    have hI : order r (mirror u) ∈ Ioo (0:ℝ) 1 := hu r
    rw [rankConditionalTotal_one hI]
    exact (mul_assoc ..).symm
  rw [he₁,he₂] at hh
  exact mul_right_cancel₀ hK.ne' hh

theorem opposite_total_covariance_bound {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    let F : Reports (n+2) → ℝ := total (r.val+1) f
    let G : Reports (n+2) → ℝ := total (r.val+1) g ∘ mirror
    |covariance F G (uniformSample (n+2))| ≤
      (((r.val:ℝ)+1)/(((n-r.val:ℕ):ℝ)+2))*
        sqrt (variance F (uniformSample (n+2)))*sqrt (variance G (uniformSample (n+2))) := by
  let F : Reports (n+2) → ℝ := total (r.val+1) f
  let G : Reports (n+2) → ℝ := total (r.val+1) g ∘ mirror
  let a (t : PivotInterval) := rankConditionalTotal r.val f t
  let b (t : PivotInterval) := rankConditionalTotal r.val g t
  let A (u : Reports (n+2)) := rankConditionalTotal r.val f (order r u)
  let B (u : Reports (n+2)) := rankConditionalTotal r.val g (order r u)
  let P := uniformSample (n+2)
  have mF : Measurable F := total_profile_meas _ mf
  have mG : Measurable G := (total_profile_meas _ mg).comp (mirror_law (n+2)).measurable
  have hF : MemLp F 2 P := MemLp.of_bound mF.aestronglyMeasurable ((n+2:ℝ)*C)
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs,F,Nat.cast_add,Nat.cast_ofNat] using total_profile_bound (r.val+1) hf z)
  have hG : MemLp G 2 P := MemLp.of_bound mG.aestronglyMeasurable ((n+2:ℝ)*C)
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs,G,Nat.cast_add,Nat.cast_ofNat] using total_profile_bound (r.val+1) hg (mirror z))
  have ma : Measurable a := (rankConditionalTotal_meas _ mf).comp measurable_subtypeVal
  have mb : Measurable b := (rankConditionalTotal_meas _ mg).comp measurable_subtypeVal
  have ha : MemLp a 2 (unitRankLaw r) := MemLp.of_bound ma.aestronglyMeasurable ((1+r.val:ℝ)*C)
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs,a] using rankConditionalTotal_bound _ mf hf t)
  have hb : MemLp b 2 (unitRankLaw r) := MemLp.of_bound mb.aestronglyMeasurable ((1+r.val:ℝ)*C)
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs,b] using rankConditionalTotal_bound _ mg hg t)
  have heA : A =ᵐ[P] fun u => a (unitRank r u) := by
    filter_upwards [order_interior (n+2)] with u hu
    simp only [A,a,unitRank,unitValue_eq (Ioo_subset_Icc_self (hu r))]
  have heB : B =ᵐ[P] fun u => b (unitRank r u) := by
    filter_upwards [order_interior (n+2)] with u hu
    simp only [B,b,unitRank,unitValue_eq (Ioo_subset_Icc_self (hu r))]
  have heM : (fun u => B (mirror u)) =ᵐ[P] fun u => b (unitRank r (mirror u)) :=
    (mirror_law (n+2)).quasiMeasurePreserving.ae heB
  have hF₁ : (∫ u, F u ∂P) = ∫ u, A u ∂P := by
    simpa only [one_mul,F,A] using rank_total_one_tail_test r hrs mf
      (measurable_const (a := (1:ℝ))) hf (fun _ => abs_one.le)
  have hF₂ : (∫ u, A u*F u ∂P) = ∫ u, (A u)^2 ∂P := by
    simpa only [F,A,pow_two] using rank_total_one_tail_test r hrs mf
      (rankConditionalTotal_meas _ mf) hf (rankConditionalTotal_bound _ mf hf)
  let J : Reports (n+2) → ℝ := total (r.val+1) g
  have mJ : Measurable J := total_profile_meas _ mg
  have mB : Measurable B := (rankConditionalTotal_meas _ mg).comp (order_meas r)
  have hG₁ : (∫ u, G u ∂P) = ∫ u, B (mirror u) ∂P := by
    calc
      _ = ∫ u, J u ∂P := (preserved_integral (mirror_law (n+2)) mJ).symm
      _ = ∫ u, B u ∂P := by
        simpa only [one_mul,B,J] using rank_total_one_tail_test r hrs mg
          (measurable_const (a := (1:ℝ))) hg (fun _ => abs_one.le)
      _ = _ := preserved_integral (mirror_law (n+2)) mB
  have hG₂ : (∫ u, B (mirror u)*G u ∂P) = ∫ u, (B (mirror u))^2 ∂P := by
    calc
      _ = ∫ u, B u*J u ∂P := (preserved_integral (mirror_law (n+2)) (mB.mul mJ)).symm
      _ = ∫ u, (B u)^2 ∂P := by
        simpa only [B,J,pow_two] using rank_total_one_tail_test r hrs mg
          (rankConditionalTotal_meas _ mg) hg (rankConditionalTotal_bound _ mg hg)
      _ = _ := preserved_integral (mirror_law (n+2)) (mB.pow_const 2)
  have hFG : (∫ u, F u * G u ∂P) = ∫ u, A u*B (mirror u) ∂P := by
    simpa only [one_mul,F,G,A,B,Function.comp_apply] using rank_totals_conditional_product r hrs mf mg hf hg
      (W := fun _ _ => 1) (measurable_const (a := (1:ℝ))) (fun _ _ => abs_one.le)
  have eF₂ : (fun u => A u*F u) =ᵐ[P] fun u => a (unitRank r u)*F u := by
    filter_upwards [heA] with u h
    rw [h]
  have eG₂ : (fun u => B (mirror u)*G u) =ᵐ[P] fun u => b (unitRank r (mirror u))*G u := by
    filter_upwards [heM] with u h
    rw [h]
  have tF₁ : (∫ u, F u ∂P) = ∫ u, a (unitRank r u) ∂P :=
    hF₁.trans (integral_congr_ae heA)
  have tG₁ : (∫ u, G u ∂P) = ∫ u, b (unitRank r (mirror u)) ∂P :=
    hG₁.trans (integral_congr_ae heM)
  have eAA : (fun u => (A u)^2) =ᵐ[P] fun u => (a (unitRank r u))^2 := by
    filter_upwards [heA] with u hu
    exact congrArg (fun x : ℝ => x^2) hu
  have eBB : (fun u => (B (mirror u))^2) =ᵐ[P] fun u => (b (unitRank r (mirror u)))^2 := by
    filter_upwards [heM] with u hu
    exact congrArg (fun x : ℝ => x^2) hu
  have eAB : (fun u => A u*B (mirror u)) =ᵐ[P] fun u =>
      a (unitRank r u)*b (unitRank r (mirror u)) := by
    filter_upwards [heA,heM] with u hA hB
    exact congrArg₂ (·*·) hA hB
  have tF₂ : (∫ u, a (unitRank r u)*F u ∂P) = ∫ u, (a (unitRank r u))^2 ∂P :=
    (integral_congr_ae eF₂).symm.trans (hF₂.trans (integral_congr_ae eAA))
  have tG₂ : (∫ u, b (unitRank r (mirror u))*G u ∂P) = ∫ u, (b (unitRank r (mirror u)))^2 ∂P :=
    (integral_congr_ae eG₂).symm.trans (hG₂.trans (integral_congr_ae eBB))
  have tFG : (∫ u, F u * G u ∂P) = ∫ u, a (unitRank r u)*b (unitRank r (mirror u)) ∂P :=
    hFG.trans (integral_congr_ae eAB)
  exact covariance_le_of_rank_conditional_means r hrs hF hG ma mb ha hb tF₁ tG₁ tF₂ tG₂ tFG

end
end V8.RealModel.Ranks
