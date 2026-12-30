import Paper.RateTestingSplit
import Paper.ScoreIdentity

set_option autoImplicit false

open MeasureTheory

namespace Paper

variable {n T : ℕ}

theorem finite_bounded_loss_TV_le {α : Type*} [Fintype α]
    (p q f : α → ℝ) {L : ℝ} (_hL : 0 ≤ L) (hf : ∀ s, |f s| ≤ L) :
    (∑ s, p s*f s) ≤ (∑ s, q s*f s) + 2*L*TV p q := by
  have hterm (s : α) : (p s-q s)*f s ≤ |p s-q s| *L := by
    calc
      _ ≤ |(p s-q s)*f s| := le_abs_self _
      _ = |p s-q s| *|f s| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf s) (abs_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => hterm s
  rw [← Finset.sum_mul] at h
  simp only [sub_mul,Finset.sum_sub_distrib] at h
  unfold TV
  linarith only [h]

noncomputable def localizedSignClip (a s : ℝ) := max (-a) (min a s)

theorem localizedSignClip_mem {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    localizedSignClip a s ∈ Set.Icc (-a) a := by
  unfold localizedSignClip
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem localizedSignClip_squared {a θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) (s : ℝ) :
    (localizedSignClip a s - θ)^2 ≤ (s-θ)^2 := by
  unfold localizedSignClip
  rcases le_or_gt s (-a) with hs | hs
  · rw [min_eq_right (by linarith [hθ.1,hθ.2]), max_eq_left hs]
    apply sq_le_sq.mpr
    rw [abs_of_nonpos (by linarith [hθ.1] : -a-θ ≤ 0),abs_of_nonpos (by linarith [hθ.1] : s-θ ≤ 0)]
    linarith
  · rcases le_or_gt s a with hs' | hs'
    · rw [min_eq_right hs', max_eq_right hs.le]
    · rw [min_eq_left hs'.le, max_eq_right (by linarith [hθ.1,hθ.2])]
      apply (sq_le_sq₀ (by linarith [hθ.2] : 0 ≤ a-θ) (by linarith [hθ.2] : 0 ≤ s-θ)).mpr
      linarith

theorem localizedSignClip_squared_le {a θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Set.Icc (-a) a) (s : ℝ) :
    (localizedSignClip a s-θ)^2 ≤ 4*a^2 := by
  have hs := localizedSignClip_mem ha s
  have hl : |localizedSignClip a s-θ| ≤ 2*a := abs_le.mpr ⟨by linarith [hs.1,hθ.2],
    by linarith [hs.2,hθ.1]⟩
  have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)).mpr hl
  rw [sq_abs, mul_pow] at h
  norm_num at h
  exact h

private noncomputable def restSamplingMass (Q : Channel T) (t : Fin T) :
    (Remaining t → Fin (n+1)) → ℝ :=
  pushMass restCounts (fun z : Fin n → Remaining t → Bool =>
    ∏ j, restReportMass Q t (z j))

private theorem restSamplingMass_nonneg (Q : Channel T) (t : Fin T) :
    ∀ v, 0 ≤ @restSamplingMass n T Q t v :=
  pushMass_nonneg_of_nonneg _ _ (fun _z =>
    Finset.prod_nonneg (fun _j _ => Finset.sum_nonneg (fun _ _ => uniformAverage_nonneg Q _)))

private theorem restSamplingMass_sum (Q : Channel T) (t : Fin T) :
    ∑ v, @restSamplingMass n T Q t v = 1 := by
  simpa only [restSamplingMass,mul_one, ← Fintype.prod_sum, restReportMass_sum, Finset.prod_const_one] using
      sum_pushMass_expectation (@restCounts n T t)
        (fun z : Fin n → Remaining t → Bool => ∏ j, restReportMass Q t (z j)) (fun _ => 1)

private theorem square_of_weightedMean_le {α : Type*} [Fintype α] (p v : α → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (hM : ∑ i, p i = 1) :
    ((∑ i, p i*v i)-a)^2 ≤ ∑ i, p i*(v i-a)^2 := by
  let m := ∑ i, p i * v i
  have h : 0 ≤ ∑ i, p i*(v i-m)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have hf (b : ℝ) :
      ∑ i, p i*(v i-b)^2 = (∑ i, p i*(v i)^2) - 2*b*m + b^2 := by
    have he (i : α) : p i*(v i-b)^2 = p i*(v i)^2 - 2*b*(p i*v i) + p i*b^2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hM, one_mul, m]
  rw [hf m] at h
  rw [hf a]
  change (m-a)^2 ≤ _
  nlinarith only [h]

private theorem idealHardCoordinate_weighted_loss_lower (Q : Channel T) (t : Fin T)
    (m θ : ℝ) (e : Counts n T → ℝ) (hp : ∀ k, 0 ≤ Score.observedMass n m θ k) :
    ∑ k, Score.observedMass n m θ k *
      ((∑ v, restSamplingMass Q t v * e ((splitHardCoordinateCounts t).symm (k,v)))-θ)^2 ≤
      ∑ k : Counts n T, idealHardCoordinateMass Q t (θ*m) k * (e k-θ)^2 := by
  let r := @restSamplingMass n T Q t
  let f (k : Fin (n+1)) (v : Remaining t → Fin (n+1)) :=
    e ((splitHardCoordinateCounts t).symm (k,v))
  have he : (∑ k : Counts n T, idealHardCoordinateMass Q t (θ*m) k * (e k-θ)^2) =
      ∑ z : Fin (n+1) × (Remaining t → Fin (n+1)),
        Score.observedMass n m θ z.1 * r z.2 * (f z.1 z.2-θ)^2 := by
    refine Fintype.sum_equiv (splitHardCoordinateCounts t) _ _ (fun k => ?_)
    simp only [f, Prod.eta, Equiv.symm_apply_apply]
    unfold idealHardCoordinateMass
    rw [Score.observedMass_eq_countMass, mul_comm m θ]
    rfl
  rw [he, Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun k _ => by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (square_of_weightedMean_le r (f k) θ
      (restSamplingMass_nonneg Q t) (restSamplingMass_sum Q t)) (hp k))

/-- Localized information bound in the original release experiment. The TV
error is charged at the loss scale of the prior interval. -/
theorem localized_jointRisk_lower (Q : Channel T) (t : Fin T) (hn : 0 < n)
    {a ρ m e : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hρ : 0 < ρ)
    (hm : 0 ≤ m) (hma : m*a < 1) (_he : 0 ≤ e)
    (hcomp : ∀ θ ∈ Set.Icc (-a) a, TV (tiltedRelease Q n t θ)
      (idealHardCoordinateMass Q t (θ*m)) ≤ e) :
    ((n*m^2/(1-m^2*a^2)+Real.pi^2/a^2)⁻¹ - ((1+ρ⁻¹)/(n : ℝ)+8*a^2*e)) /
      (4*(1+ρ)) ≤ jointRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  let f (k : Counts n T) := localizedSignClip a (2*d t k-1)
  let r := @restSamplingMass n T Q t
  let kdec (k : Fin (n+1)) := ∑ v, r v * f ((splitHardCoordinateCounts t).symm (k,v))
  let U := 4*(1+ρ)*worstLoss Q d+(1+ρ⁻¹)/(n : ℝ)+8*a^2*e
  have hθ (θ : ℝ) (ht : θ ∈ Set.Icc (-a) a) : θ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hpop (θ : ℝ) (ht : θ ∈ Set.Icc (-a) a) :
      ∑ k : Counts n T, tiltedRelease Q n t θ k * (f k-θ)^2 ≤
        4*(1+ρ)*worstLoss Q d+(1+ρ⁻¹)/(n : ℝ) := by
    have hg (k : Counts n T) : 0 ≤ tiltedRelease Q n t θ k :=
      pushMass_nonneg_of_nonneg counts _
        (fun y => Finset.prod_nonneg fun j _ => tiltedOutputMass_nonneg Q t (hθ θ ht) (y j)) k
    refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (localizedSignClip_squared ht (2*d t k-1)) (hg k))).trans ?_
    rw [tiltedRelease, sum_pushMass_expectation]
    exact reportTarget_loss_bound Q t (hθ θ ht) hρ hn d
  have hBound (θ : ℝ) (ht : θ ∈ Set.Icc (-a) a) :
      ∑ k, Score.observedMass n m θ k * (kdec k-θ)^2 ≤ U := by
    have hmθ : |m*θ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hm).trans hma.le
    have hp (k : Fin (n+1)) : 0 ≤ Score.observedMass n m θ k := Score.observedMass_nonneg hmθ k
    refine (idealHardCoordinate_weighted_loss_lower Q t m θ f hp).trans ?_
    have hTV := finite_bounded_loss_TV_le (idealHardCoordinateMass Q t (θ*m))
      (tiltedRelease Q n t θ) (fun k => (f k-θ)^2) (show 0 ≤ 4*a^2 from by positivity)
      (fun k => by simpa only [abs_of_nonneg (sq_nonneg (f k-θ))] using
        localizedSignClip_squared_le ha.le ht (2*d t k-1))
    rw [TV_symm] at hTV
    have hE := mul_le_mul_of_nonneg_left (hcomp θ ht) (show 0 ≤ 2*(4*a^2) from by positivity)
    dsimp only [U]
    linarith only [hTV,hE,hpop θ ht]
  have hBayes : Score.localizedBayesRisk n a m kdec ≤ U := by
    have hA : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2) volume (-a) a :=
      ((Score.continuous_priorAmplitude a).pow 2).intervalIntegrable _ _
    have hg : Continuous (fun θ => ∑ k, Score.observedMass n m θ k * (kdec k-θ)^2) := by
      apply continuous_finsetSum Finset.univ
      intro k _
      unfold Score.observedMass ScalarRisk.binomialCountMass
      fun_prop
    have hInt : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2 *
        (∑ k, Score.observedMass n m θ k * (kdec k-θ)^2)) volume (-a) a :=
      (((Score.continuous_priorAmplitude a).pow 2).mul hg).intervalIntegrable _ _
    rw [Score.localizedBayesRisk_eq_weighted]
    calc
      _ ≤ ∫ θ in -a..a, Score.priorAmplitude a θ^2 * U :=
        intervalIntegral.integral_mono_on (by linarith) hInt (hA.mul_const U)
          (fun θ hθ' => mul_le_mul_of_nonneg_left (hBound θ hθ') (sq_nonneg _))
      _ = U := by
        rw [intervalIntegral.integral_mul_const, Score.integral_priorAmplitude_sq ha, one_mul]
  have hInfo := (Score.localizedBayesRisk_lower n ha hm hma kdec).trans hBayes
  refine (div_le_iff₀ (by positivity : 0 < 4*(1+ρ))).mpr ?_
  change _ ≤ worstLoss Q d * (4*(1+ρ))
  rw [mul_comm (worstLoss Q d)]
  dsimp only [U] at hInfo
  linarith only [hInfo]

theorem idealHardCoordinate_count_decision (Q : Channel T) (t : Fin T)
    (f : Counts n T → ℝ) (hf : ∀ y, f y ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ d : Fin (n+1) → ℝ, (∀ k, d k ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ m θ : ℝ, |m*θ| ≤ 1 →
        ∑ k, Score.observedMass n m θ k * (d k-θ)^2 ≤
          ∑ k : Counts n T, idealHardCoordinateMass Q t (θ*m) k * (f k-θ)^2 := by
  let r := @restSamplingMass n T Q t
  let d (k : Fin (n+1)) := ∑ v, r v * f ((splitHardCoordinateCounts t).symm (k,v))
  have hM : ∑ v, r v = 1 := restSamplingMass_sum Q t
  have hR : ∀ v, 0 ≤ r v := restSamplingMass_nonneg Q t
  refine ⟨d, ?_, fun m θ hm => idealHardCoordinate_weighted_loss_lower Q t m θ f
    (Score.observedMass_nonneg hm)⟩
  intro k
  constructor
  · have h : (∑ v, r v * -1) ≤ d k := Finset.sum_le_sum
      (fun v _ => mul_le_mul_of_nonneg_left (hf ((splitHardCoordinateCounts t).symm (k,v))).1 (hR v))
    simpa only [← Finset.sum_mul,hM,one_mul] using h
  · have h : d k ≤ ∑ v, r v * 1 := Finset.sum_le_sum
      (fun v _ => mul_le_mul_of_nonneg_left (hf ((splitHardCoordinateCounts t).symm (k,v))).2 (hR v))
    simpa only [← Finset.sum_mul,hM,one_mul] using h

end Paper
