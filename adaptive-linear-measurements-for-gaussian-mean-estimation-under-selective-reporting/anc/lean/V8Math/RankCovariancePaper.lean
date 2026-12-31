import V8Math.OppositeTotalCovariance

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 150000

namespace V8.RealModel.Ranks
noncomputable section

theorem opposite_rank_covariance_bound {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    let F : Reports (n+2) → ℝ := average (r.val+1) f
    let G : Reports (n+2) → ℝ := average (r.val+1) g ∘ mirror
    |covariance F G (uniformSample (n+2))| ≤
      (((r.val:ℝ)+1)/(((n-r.val:ℕ):ℝ)+2))*
        sqrt (variance F (uniformSample (n+2)))*sqrt (variance G (uniformSample (n+2))) := by
  let c := ((r.val+1:ℕ):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have he (h : ℝ → ℝ) (u : Reports (n+2)) :
      average (r.val+1) h u = total (r.val+1) h u*c := by
    unfold average c
    rw [div_eq_mul_inv]
  let F : Reports (n+2) → ℝ := total (r.val+1) f
  let G : Reports (n+2) → ℝ := total (r.val+1) g ∘ mirror
  let μ := uniformSample (n+2)
  have hF : average (n := n+2) (r.val+1) f = fun u => F u*c := funext (he f)
  have hG : average (n := n+2) (r.val+1) g ∘ mirror = fun u => G u*c :=
    funext (fun u => he g (mirror u))
  change |covariance (average (r.val+1) f) (average (r.val+1) g ∘ mirror) μ| ≤ _
  simp only [hF,hG,covariance_mul_const_left,covariance_mul_const_right,
    variance_mul_const,abs_mul,abs_of_nonneg hc,sqrt_mul (variance_nonneg _ _),sqrt_sq hc]
  have hh := opposite_total_covariance_bound r hrs mf mg hf hg
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc) hc).trans_eq (by ring)


theorem opposite_rank_covariance_k {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n+2)
    {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    let F : Reports (n+2) → ℝ := average k f
    let G : Reports (n+2) → ℝ := average k g ∘ mirror
    |covariance F G (uniformSample (n+2))| ≤
      ((k:ℝ)/((n:ℝ)+3-k))*
        sqrt (variance F (uniformSample (n+2)))*sqrt (variance G (uniformSample (n+2))) := by
  let r : Fin (n+2) := ⟨k-1,by omega⟩
  have hrs : r < r.rev := by
    change r.val < r.rev.val
    simp [r,Fin.val_rev]
    omega
  have hr : r.val+1 = k := by change k-1+1 = k; omega
  have hn' : r.val ≤ n := by change k-1 ≤ n; omega
  have hfraction : (((r.val:ℝ)+1)/(((n-r.val:ℕ):ℝ)+2)) = (k:ℝ)/((n:ℝ)+3-k) := by
    have hReal : (r.val:ℝ)+1 = (k:ℝ) := by exact_mod_cast hr
    rw [hReal,Nat.cast_sub hn']
    congr 1
    linarith only [hReal]
  have h := opposite_rank_covariance_bound r hrs mf mg hf hg
  simpa only [hr,hfraction] using h

end
end V8.RealModel.Ranks
