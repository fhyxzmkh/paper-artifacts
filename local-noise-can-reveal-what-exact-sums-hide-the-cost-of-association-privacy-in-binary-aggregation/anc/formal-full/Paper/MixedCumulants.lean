import Paper.CumulantPartitionBounds
import Paper.WalshLinearPower

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {j : ℕ}

theorem hasWalshDegree_linear_signs (a : Fin j → ℝ) :
    HasWalshDegree (fun b : Row j => ∑ t, a t*sign (b t)) 1 := by
  intro I hI
  rw [walshCoeff_finset_sum]
  apply Finset.sum_eq_zero
  intro t _
  have hn : ({t} : Finset (Fin j)) ≠ I := by
    intro he
    rw [← he, Finset.card_singleton] at hI
    omega
  rw [walshCoeff_const_mul, show (fun b : Row j => sign (b t)) = walshChar {t} from
    funext (fun b => (walshChar_singleton t b).symm), walshCoeff_char, ite_eq_right hn, mul_zero]

theorem walshCoeff_affine_partition_sum_full (u : ℕ → Row j → ℝ)
    (hu : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → HasWalshDegree (u ℓ) 1) :
    walshCoeff (fun b => partitionWeightedSum (Finset.univ : Finset (Fin j)) (fun ℓ => u ℓ b))
        Finset.univ =
      walshCoeff (fun b => (u 1 b)^j) Finset.univ := by
  classical
  let s := (Finset.univ : Finset (Fin j))
  have hzero (P : Finpartition s) (hP : P ≠ ⊥) :
      walshCoeff (fun b => ∏ B ∈ P.parts, u B.card b) s = 0 := by
    have hh (B : Finset (Fin j)) (hB : B ∈ P.parts) : HasWalshDegree (u B.card) 1 :=
      hu _ (Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)) (by simpa using Finset.card_le_univ B)
    exact hasWalshDegree_prod_affine P.parts (fun B => u B.card) hh s
      (by simpa [s] using finpartition_card_parts_lt_of_ne_bot P hP)
  unfold partitionWeightedSum
  rw [walshCoeff_finset_sum, Finset.sum_eq_single (⊥ : Finpartition s)]
  · congr 1
    funext b
    rw [Finpartition.parts_bot, Finset.prod_map]
    simp [Finset.prod_const]
  · exact fun P _ hP => hzero P hP
  · simp

theorem walshCoeff_sub_fun (f g : Row j → ℝ) (I : Finset (Fin j)) :
    walshCoeff (fun b => f b-g b) I = walshCoeff f I-walshCoeff g I := by
  simp only [walshCoeff, rawWalsh, sub_mul, Finset.sum_sub_distrib, sub_div]

/-- Once swap gaps control the higher Walsh coefficients, the full mixed
moment is the factorial times the product of the first-moment coefficients,
within the explicit total cost of replacing all non-affine cumulants. -/
theorem full_projectionMoment_walsh_bound {A : Type*} [Fintype A] (p : Row j → A → ℝ)
    (z : A → ℝ) (a : Fin j → ℝ) (hm : ∀ b, ∑ y, p b y = 1)
    (hfirst : ∀ b, projectionMoment (p b) z 1 = ∑ t, a t*sign (b t))
    {C e : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e)
    (hsize : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → ∀ b,
      |projectionCumulant (p b) z ℓ| ≤ (ℓ.factorial : ℝ)*C^ℓ)
    (hswap : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → ∀ I : Finset (Fin j), 2 ≤ I.card →
      |walshCoeff (fun b => projectionCumulant (p b) z ℓ) I| ≤ e) :
    |walshCoeff (fun b => projectionMoment (p b) z j) Finset.univ -
      (j.factorial : ℝ)*∏ t, a t| ≤
      (j : ℝ)^j * j * ((2 : ℝ)^j*e) * ((j : ℝ)+1)^j * (j.factorial : ℝ) * C^j := by
  let κ (ℓ : ℕ) (b : Row j) := projectionCumulant (p b) z ℓ
  let u (ℓ : ℕ) := walshAffine (κ ℓ)
  let P (b : Row j) :=
    partitionWeightedSum (Finset.univ : Finset (Fin j)) (fun ℓ => u ℓ b)
  let D : ℝ := (j : ℝ)+1
  have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hC₀ : 0 ≤ C := by linarith
  have hpert (b : Row j) :
      |projectionMoment (p b) z j-P b| ≤
        (j : ℝ)^j*j*((2 : ℝ)^j*e)*D^j*(j.factorial : ℝ)*C^j := by
    rw [projectionMoment_eq_partition_sum (p b) z (hm b)]
    change |partitionWeightedSum (Finset.univ : Finset (Fin j)) (fun ℓ => κ ℓ b) -
      partitionWeightedSum (Finset.univ : Finset (Fin j)) (fun ℓ => u ℓ b)| ≤ _
    apply partitionWeightedSum_abs_sub_le hD hC (by positivity)
    · intro ℓ hℓ hj
      exact (hsize ℓ hℓ hj b).trans (le_mul_of_one_le_left (by positivity : 0 ≤ (ℓ.factorial : ℝ)*C^ℓ) hD
        |>.trans_eq (by ring))
    · intro ℓ hℓ hj
      exact (walshAffine_abs_le (κ ℓ) (hsize ℓ hℓ hj) b).trans_eq (by unfold D; ring)
    · intro ℓ hℓ hj
      exact walshAffine_sub_bound (κ ℓ) he (hswap ℓ hℓ hj) b
  have hcoeff := abs_walshCoeff_le_of_abs_le (fun b => projectionMoment (p b) z j-P b)
    hpert Finset.univ
  have hCumulantFirst (b : Row j) : κ 1 b = ∑ t, a t*sign (b t) := by
    unfold κ projectionCumulant
    rw [realCumulant.eq_2]
    simpa using hfirst b
  have hu₁ : u 1 = fun b => ∑ t, a t*sign (b t) := by
    have hdeg : HasWalshDegree (κ 1) 1 := by
      rw [funext hCumulantFirst]
      exact hasWalshDegree_linear_signs a
    exact (walshAffine_eq_of_degree (κ 1) hdeg).trans (funext hCumulantFirst)
  have hP : walshCoeff P Finset.univ = (j.factorial : ℝ)*∏ t, a t := by
    unfold P
    rw [walshCoeff_affine_partition_sum_full u (fun ℓ _ _ => walshAffine_hasWalshDegree (κ ℓ)),
      hu₁, walshCoeff_linear_pow_full]
  rwa [walshCoeff_sub_fun, hP] at hcoeff

end Paper

