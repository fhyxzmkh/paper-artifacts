import Paper.Cube
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T : ℕ}

def HasWalshDegree (f : Row T → ℝ) (h : ℕ) : Prop :=
  ∀ I : Finset (Fin T), h < I.card → walshCoeff f I = 0

private def cubeCons (T : ℕ) : Bool × Row T ≃ Row (T + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := Fin.cons_self_tail x

private theorem mean_cons (f : Row (T + 1) → ℝ) :
    uniformMean f =
      (uniformMean (fun y => f (Fin.cons true y)) + uniformMean (fun y => f (Fin.cons false y))) / 2 := by
  unfold uniformMean
  rw [← Fintype.sum_equiv (cubeCons T) (fun p => f (Fin.cons p.1 p.2)) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cube_card, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Nat.cast_mul]
  field_simp

theorem uniformMean_add (f g : Row T → ℝ) :
    uniformMean (fun y => f y + g y) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib, add_div]

theorem uniformMean_const_mul (c : ℝ) (f : Row T → ℝ) :
    uniformMean (fun y => c * f y) = c * uniformMean f := by
  simp only [uniformMean, Finset.mul_sum, ← mul_div_assoc]

private theorem mean_half_add (f g : Row T → ℝ) :
    (uniformMean f + uniformMean g) / 2 = uniformMean (fun y => (f y + g y) / 2) := by
  simp only [uniformMean, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

theorem uniformMean_nonneg {f : Row T → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ uniformMean f :=
  div_nonneg (Finset.sum_nonneg (fun y _ => hf y)) (Nat.cast_nonneg _)

theorem uniformMean_cs {f g r : Row T → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (hr : ∀ y, (r y)^2 ≤ f y * g y) :
    (uniformMean r)^2 ≤ uniformMean f * uniformMean g := by
  simp only [uniformMean, div_pow, div_mul_div_comm, pow_two ((Fintype.card (Row T) : ℝ))]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hf y)
    (fun y _ => hg y) (fun y _ => hr y)

private noncomputable def cubeEven (f : Row (T + 1) → ℝ) (y : Row T) : ℝ :=
  (f (Fin.cons true y) + f (Fin.cons false y)) / 2

private noncomputable def cubeOdd (f : Row (T + 1) → ℝ) (y : Row T) : ℝ :=
  (f (Fin.cons true y) - f (Fin.cons false y)) / 2

private theorem walshChar_mapped (I : Finset (Fin T)) (b : Bool) (y : Row T) :
    walshChar (I.map (Fin.succEmb T)) (Fin.cons b y) = walshChar I y := by
  simp [walshChar, Finset.prod_map]

private theorem zero_notMem_succMap (I : Finset (Fin T)) :
    (0 : Fin (T + 1)) ∉ I.map (Fin.succEmb T) := by
  rintro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero i hi

private theorem walshChar_insert_zero_mapped (I : Finset (Fin T)) (b : Bool) (y : Row T) :
    walshChar (insert 0 (I.map (Fin.succEmb T))) (Fin.cons b y) =
      sign b * walshChar I y := by
  unfold walshChar
  rw [Finset.prod_insert (zero_notMem_succMap I)]
  simp [Finset.prod_map]

private theorem walshCoeff_even (f : Row (T + 1) → ℝ) (I : Finset (Fin T)) :
    walshCoeff (cubeEven f) I = walshCoeff f (I.map (Fin.succEmb T)) := by
  change uniformMean (fun y => cubeEven f y * walshChar I y) =
    uniformMean (fun y => f y * walshChar (I.map (Fin.succEmb T)) y)
  rw [mean_cons (fun y => f y * walshChar (I.map (Fin.succEmb T)) y), mean_half_add]
  apply congrArg uniformMean
  funext y
  simp only [cubeEven, walshChar_mapped]
  ring

private theorem walshCoeff_odd (f : Row (T + 1) → ℝ) (I : Finset (Fin T)) :
    walshCoeff (cubeOdd f) I = walshCoeff f (insert 0 (I.map (Fin.succEmb T))) := by
  change uniformMean (fun y => cubeOdd f y * walshChar I y) =
    uniformMean (fun y => f y * walshChar (insert 0 (I.map (Fin.succEmb T))) y)
  rw [mean_cons (fun y => f y * walshChar (insert 0 (I.map (Fin.succEmb T))) y), mean_half_add]
  apply congrArg uniformMean
  funext y
  simp [cubeOdd, walshChar_insert_zero_mapped, sign]
  ring

private theorem even_degree {f : Row (T + 1) → ℝ} {h : ℕ} (hf : HasWalshDegree f h) :
    HasWalshDegree (cubeEven f) h := by
  intro I hI
  rw [walshCoeff_even]
  exact hf _ (by simpa only [Finset.card_map] using hI)

private theorem odd_degree {f : Row (T + 1) → ℝ} {h : ℕ} (hf : HasWalshDegree f (h + 1)) :
    HasWalshDegree (cubeOdd f) h := by
  intro I hI
  rw [walshCoeff_odd]
  apply hf
  rwa [Finset.card_insert_of_notMem (zero_notMem_succMap I), Finset.card_map, Nat.add_lt_add_iff_right]

private theorem odd_of_degree_zero {f : Row (T + 1) → ℝ} (hf : HasWalshDegree f 0) (y : Row T) :
    cubeOdd f y = 0 := by
  rw [← walsh_inversion (cubeOdd f) y]
  apply Finset.sum_eq_zero
  intro I _
  rw [walshCoeff_odd, hf, zero_mul]
  rw [Finset.card_insert_of_notMem (zero_notMem_succMap I)]
  omega

private theorem second_moment_split (f : Row (T + 1) → ℝ) :
    uniformMean (fun y => (f y)^2) =
      uniformMean (fun y => (cubeEven f y)^2) + uniformMean (fun y => (cubeOdd f y)^2) := by
  rw [mean_cons (fun y => (f y)^2), mean_half_add, ← uniformMean_add]
  apply congrArg uniformMean
  funext y
  unfold cubeEven cubeOdd
  ring

private theorem fourth_moment_split (f : Row (T + 1) → ℝ) :
    uniformMean (fun y => (f y)^4) =
      uniformMean (fun y => (cubeEven f y)^4) +
        6 * uniformMean (fun y => (cubeEven f y)^2 * (cubeOdd f y)^2) +
        uniformMean (fun y => (cubeOdd f y)^4) := by
  calc
    _ = uniformMean (fun y => (cubeEven f y)^4 + 6 * ((cubeEven f y)^2 * (cubeOdd f y)^2) +
          (cubeOdd f y)^4) := by
      rw [mean_cons (fun y => (f y)^4), mean_half_add]
      apply congrArg uniformMean
      funext y
      unfold cubeEven cubeOdd
      ring
    _ = _ := by rw [uniformMean_add, uniformMean_add, uniformMean_const_mul]

private theorem fourth_moment_split_le (f : Row (T + 1) → ℝ) {A B : ℝ}
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : uniformMean (fun y => (cubeEven f y)^4) ≤ A^2)
    (hB : uniformMean (fun y => (cubeOdd f y)^4) ≤ B^2) :
    uniformMean (fun y => (f y)^4) ≤ (A + 3 * B)^2 := by
  have hA₁ : 0 ≤ uniformMean (fun y => (cubeEven f y)^4) := uniformMean_nonneg fun _ => by positivity
  have hB₁ : 0 ≤ uniformMean (fun y => (cubeOdd f y)^4) := uniformMean_nonneg fun _ => by positivity
  have hcross₀ : 0 ≤ uniformMean (fun y => (cubeEven f y)^2 * (cubeOdd f y)^2) :=
    uniformMean_nonneg fun _ => by positivity
  have hcs := uniformMean_cs (f := fun y => (cubeEven f y)^4) (g := fun y => (cubeOdd f y)^4)
    (r := fun y => (cubeEven f y)^2 * (cubeOdd f y)^2)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => le_of_eq (by ring))
  have hcross : uniformMean (fun y => (cubeEven f y)^2 * (cubeOdd f y)^2) ≤ A * B := by
    apply (sq_le_sq₀ hcross₀ (mul_nonneg hA₀ hB₀)).mp
    exact hcs.trans ((mul_le_mul hA hB hB₁ (sq_nonneg A)).trans_eq (by ring))
  rw [fourth_moment_split]
  nlinarith [sq_nonneg B]

/-- The fourth moment bound for every function supported on Walsh orders at most h. -/
theorem walsh_fourth_moment_le (f : Row T → ℝ) (h : ℕ) (hf : HasWalshDegree f h) :
    uniformMean (fun y => (f y)^4) ≤ ((3 : ℝ)^h * uniformMean (fun y => (f y)^2))^2 := by
  induction T generalizing h with
  | zero =>
    let y₀ : Row 0 := fun _ => false
    have hm (g : Row 0 → ℝ) : uniformMean g = g y₀ := by
      have hg (y : Row 0) : g y = g y₀ := congrArg g (Subsingleton.elim _ _)
      simp only [uniformMean, hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cube_card,
        pow_zero, Nat.cast_one, one_mul, div_one]
    rw [hm, hm]
    calc
      _ = ((f y₀)^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _)
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))) _
  | succ T ih =>
    let A := (3 : ℝ)^h * uniformMean (fun y => (cubeEven f y)^2)
    let B := (3 : ℝ)^(h - 1) * uniformMean (fun y => (cubeOdd f y)^2)
    have ha : 0 ≤ A := mul_nonneg (by positivity) (uniformMean_nonneg (fun _ => sq_nonneg _))
    have hb : 0 ≤ B := mul_nonneg (by positivity) (uniformMean_nonneg (fun _ => sq_nonneg _))
    have h₁ : uniformMean (fun y => (cubeEven f y)^4) ≤ A^2 :=
      ih (cubeEven f) h (even_degree hf)
    have h₂ : uniformMean (fun y => (cubeOdd f y)^4) ≤ B^2 := by
      cases h with
      | zero => simp [B, odd_of_degree_zero hf, uniformMean]
      | succ h => exact ih (cubeOdd f) h (odd_degree hf)
    have hsum : A + 3 * B = (3 : ℝ)^h * uniformMean (fun y => (f y)^2) := by
      rw [second_moment_split]
      dsimp only [A, B]
      cases h with
      | zero => simp [odd_of_degree_zero hf, uniformMean]
      | succ h => rw [Nat.succ_sub_one, pow_succ]; ring
    exact (fourth_moment_split_le f ha hb h₁ h₂).trans_eq (congrArg (·^2) hsum)

/-- The degree predicate is equivalent to an expansion in square-free sign monomials. -/
theorem hasWalshDegree_iff_polynomial (f : Row T → ℝ) (h : ℕ) :
    HasWalshDegree f h ↔ ∃ c : Finset (Fin T) → ℝ,
      (∀ I, h < I.card → c I = 0) ∧ (∀ y, f y = ∑ I, c I * walshChar I y) := by
  classical
  constructor
  · intro hd
    exact ⟨walshCoeff f, hd, fun y => (walsh_inversion f y).symm⟩
  · rintro ⟨c, hc, hexp⟩ I hI
    have hn : (Fintype.card (Row T) : ℝ) ≠ 0 := by rw [cube_card]; positivity
    unfold walshCoeff rawWalsh
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, walshChar_orthogonal, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_div_cancel_right₀ _ hn, hc I hI]

/-- Hypercontractivity in L4/L2 norm form. -/
theorem walsh_l4_le_l2 (f : Row T → ℝ) (h : ℕ) (hf : HasWalshDegree f h) :
    Real.sqrt (Real.sqrt (uniformMean (fun y => (f y)^4))) ≤
      (3 : ℝ)^((h : ℝ) / 2) * Real.sqrt (uniformMean (fun y => (f y)^2)) := by
  have hq : 0 ≤ (3 : ℝ)^h * uniformMean (fun y => (f y)^2) :=
    mul_nonneg (by positivity) (uniformMean_nonneg (fun _ => sq_nonneg _))
  apply (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (walsh_fourth_moment_le f h hf))).trans_eq
  rw [Real.sqrt_sq hq, Real.sqrt_mul (by positivity : 0 ≤ (3 : ℝ)^h),
    Real.sqrt_eq_rpow ((3 : ℝ)^h), ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (3 : ℝ))]
  congr 2
  ring

/-- Interpolation gives the same paper's L2/L1 bound for low Walsh degree. -/
theorem walsh_l2_le_l1 (f : Row T → ℝ) (h : ℕ) (hf : HasWalshDegree f h) :
    Real.sqrt (uniformMean (fun y => (f y)^2)) ≤ (3 : ℝ)^h * uniformMean (fun y => |f y|) := by
  let A := uniformMean (fun y => (f y)^2)
  let B := uniformMean (fun y => |f y|)
  let C := uniformMean (fun y => |f y|^3)
  let D := uniformMean (fun y => (f y)^4)
  have hA : 0 ≤ A := uniformMean_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := uniformMean_nonneg (fun _ => abs_nonneg _)
  have hab : A^2 ≤ B * C := by
    apply uniformMean_cs (fun _ => abs_nonneg _) (fun _ => by positivity)
    intro y
    apply le_of_eq
    calc
      ((f y)^2)^2 = (|f y|^2)^2 := by rw [sq_abs]
      _ = _ := by ring
  have hcd : C^2 ≤ A * D := by
    apply uniformMean_cs (fun _ => sq_nonneg _) (fun _ => by positivity)
    intro y
    apply le_of_eq
    calc
      (|f y|^3)^2 = (|f y|^2)^3 := by ring
      _ = _ := by rw [sq_abs]; ring
  have hD : D ≤ ((3 : ℝ)^h * A)^2 := walsh_fourth_moment_le f h hf
  have hfinal : A ≤ ((3 : ℝ)^h * B)^2 := by
    by_cases hz : A = 0
    · rw [hz]
      positivity
    have hA₀ : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_left (pow_pos hA₀ 3)).mp
    calc
      A^3 * A = (A^2)^2 := by ring
      _ ≤ (B * C)^2 := pow_le_pow_left₀ (sq_nonneg _) hab _
      _ = B^2 * C^2 := by ring
      _ ≤ B^2 * (A * D) := mul_le_mul_of_nonneg_left hcd (sq_nonneg _)
      _ ≤ B^2 * (A * (((3 : ℝ)^h * A)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hA) (sq_nonneg _)
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt hfinal).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) hB))

end Paper
