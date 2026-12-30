import Paper.PairWalsh

set_option autoImplicit false

namespace Paper

variable {T k : ℕ}

theorem normalizedSignSum_reindex (e : Equiv.Perm (Fin T)) (y : Row T) :
    normalizedSignSum (reindexMaskRow e y) = normalizedSignSum y := by
  unfold normalizedSignSum
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem normalizedSignSum_pow_walshCoeff_eq_of_card_eq {I J : Finset (Fin T)}
    (hIJ : I.card = J.card) :
    walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I =
      walshCoeff (fun y : Row T => (normalizedSignSum y)^k) J := by
  classical
  let f (t : Fin T) := decide (t ∈ J)
  let g (t : Fin T) := decide (t ∈ I)
  have hcard : (Finset.univ.filter (fun t => f t = true)).card =
      (Finset.univ.filter (fun t => g t = true)).card := by
    simpa [f,g] using hIJ.symm
  obtain ⟨e,he⟩ := exists_perm_of_count_true_eq f g hcard
  have he' (t : Fin T) : e t ∈ I ↔ t ∈ J := by
    simpa only [f,g,decide_eq_decide] using he t
  have hmap : J.map e.toEmbedding = I := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi,hi'⟩ := Finset.mem_map.mp ht
      rw [← hi']
      exact (he' i).2 hi
    · intro ht
      exact Finset.mem_map.mpr ⟨e.symm t, (he' (e.symm t)).1 (by simpa using ht), e.apply_symm_apply t⟩
  have hχ (y : Row T) : walshChar J (reindexMaskRow e y) = walshChar I y := by
    rw [← hmap, walshChar, walshChar, Finset.prod_map]
    rfl
  unfold walshCoeff rawWalsh
  congr 1
  exact Fintype.sum_equiv (reindexMaskRow e) _ _ (fun y => by simp only [hχ, normalizedSignSum_reindex])

noncomputable def maskPairGain (μ : Fin T → ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard 2, ∏ t ∈ I, μ t

noncomputable def maskPairContribution (μ : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard 2,
    walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I * ∏ t ∈ I, μ t

theorem maskPairContribution_eq (hT : 2 ≤ T) (μ : Fin T → ℝ) (k : ℕ) :
    maskPairContribution μ k = maskPairGain μ / (T.choose 2 : ℝ) *
      ((T : ℝ) / 2 * (fairSignMoment T (k+2) - fairSignMoment T k)) := by
  let P := (Finset.univ : Finset (Fin T)).powersetCard 2
  have hP : P.Nonempty :=
    Finset.powersetCard_nonempty.2 (by simpa using hT)
  obtain ⟨J,hJ⟩ := hP
  let c := walshCoeff (fun y : Row T => (normalizedSignSum y)^k) J
  have he (I : Finset (Fin T)) (hI : I ∈ P) :
      walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I = c :=
    normalizedSignSum_pow_walshCoeff_eq_of_card_eq
      ((Finset.mem_powersetCard.mp hI).2.trans (Finset.mem_powersetCard.mp hJ).2.symm)
  have hPc : P.card = T.choose 2 := by simp [P, Finset.card_powersetCard]
  have hp : (T.choose 2 : ℝ) ≠ 0 := by
    rw [← hPc]
    exact_mod_cast (Finset.card_pos.mpr ⟨J,hJ⟩).ne'
  have hweighted : maskPairContribution μ k = c * maskPairGain μ := by
    unfold maskPairContribution maskPairGain
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun I hI => by rw [he I hI])
  have hunweighted : ∑ I ∈ P, walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I =
      (T.choose 2 : ℝ) * c := by
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, hPc]
  have hsum := normalizedSignSum_pairWalshCoeff_sum (by omega : 0 < T) k
  change ∑ I ∈ P, _ = _ at hsum
  rw [hweighted, ← hsum, hunweighted]
  field_simp

theorem productMask_normalizedSignSum_pow (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (k : ℕ) :
    ∑ y, (productMask μ hμ).weight y * (normalizedSignSum y)^k =
      ∑ I : Finset (Fin T), walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I *
        ∏ t ∈ I, μ t := by
  let f (y : Row T) := (normalizedSignSum y)^k
  let q := productMask μ hμ
  have he (y : Row T) : q.weight y * f y =
      ∑ I, walshCoeff f I * (q.weight y * walshChar I y) := by
    conv_lhs => rw [← walsh_inversion f y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun I _ => by ring)
  change ∑ y, q.weight y * f y = _
  simp only [he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  exact Finset.sum_congr rfl (fun I _ => by
    rw [show (∑ y, q.weight y * walshChar I y) = q.moment I from rfl, productMask_moment])

theorem uniform_and_pair_le_productMoment (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (k : ℕ) :
    fairSignMoment T k + maskPairContribution μ k ≤
      ∑ y, (productMask μ hμ).weight y * (normalizedSignSum y)^k := by
  classical
  let P := (Finset.univ : Finset (Fin T)).powersetCard 2
  let f (I : Finset (Fin T)) := walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I *
    ∏ t ∈ I, μ t
  have h0 : (∅ : Finset (Fin T)) ∉ P := by simp [P, Finset.mem_powersetCard]
  have hF : f ∅ = fairSignMoment T k := by
    simp [f, walshCoeff, rawWalsh, walshChar, fairSignMoment, uniformMean]
  rw [productMask_normalizedSignSum_pow]
  change _ + ∑ I ∈ P, f I ≤ ∑ I, f I
  rw [← hF, ← Finset.sum_insert h0]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun I _ _ =>
    mul_nonneg (normalizedSignSum_pow_walshCoeff_nonneg k I) (Finset.prod_nonneg (fun t _ => (hμ t).1)))

end Paper
