import Paper.HalfCube
import Paper.ScalarRisk.Count
import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Topology
open Paper.ScalarRisk Real

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem cubeSignSum_eq_bitCount (y : Row T) :
    cubeSignSum y = 2 * ((bitCount y).val : ℝ) - (T : ℝ) := by
  have hterm (t : Fin T) : sign (y t) = 2 * (if y t = true then (1 : ℝ) else 0) - 1 := by
    by_cases ht : y t = true <;> norm_num [ht, sign]
  unfold cubeSignSum
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter]
  simp [bitCount]

private theorem bitCount_fiber_card (T k : ℕ) :
    Fintype.card {y : Row T // (bitCount y).val = k} = Nat.choose T k := by
  classical
  let e : {y : Row T // (bitCount y).val = k} ≃ ↑((Finset.univ : Finset (Fin T)).powersetCard k) :=
    { toFun y := ⟨Finset.univ.filter (fun t => y.1 t = true),
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, y.2⟩⟩
      invFun s := ⟨fun t => decide (t ∈ s.1), by
        have hfilter : Finset.univ.filter (fun t => decide (t ∈ s.1) = true) = s.1 := by ext t; simp
        change (Finset.univ.filter (fun t => decide (t ∈ s.1) = true)).card = k
        rw [hfilter]
        exact (Finset.mem_powersetCard.1 s.2).2⟩
      left_inv y := by
        apply Subtype.ext
        funext t
        change decide (t ∈ Finset.univ.filter fun j => y.1 j = true) = y.1 t
        by_cases ht : y.1 t = true <;> simp [ht]
      right_inv s := by
        apply Subtype.ext
        ext t
        simp }
  simpa only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    Fintype.card_congr e

private theorem sum_balanced_cube_rows (m : ℕ) :
    (∑ y : Row (2 * m), if cubeSignSum y = 0 then (1 : ℝ) else 0) = (Nat.choose (2 * m) m : ℝ) := by
  classical
  have hi (y : Row (2 * m)) : cubeSignSum y = 0 ↔ (bitCount y).val = m := by
    rw [cubeSignSum_eq_bitCount]
    push_cast
    constructor
    · intro h
      have he : ((bitCount y).val : ℝ) = (m : ℝ) := by linarith
      exact_mod_cast he
    · intro h
      rw [h]
      ring
  simp only [hi]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast ((Fintype.card_subtype (fun y : Row (2 * m) => (bitCount y).val = m)).symm.trans
    (bitCount_fiber_card (2 * m) m))

private def rowConsEquiv (T : ℕ) : Bool × Row T ≃ Row (T + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv p := by simp
  right_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private noncomputable def oddHalfSign (y : Row T) : ℝ :=
  open scoped Classical in if 0 < cubeSignSum y then 1 else -1

private theorem sum_half_sign_cons (m : ℕ) (y : Row (2 * m)) :
    (∑ b : Bool, oddHalfSign (rowConsEquiv (2 * m) (b, y)) * sign b) =
      2 * (if cubeSignSum y = 0 then 1 else 0) := by
  have hcons (b : Bool) : cubeSignSum (rowConsEquiv (2 * m) (b, y)) = sign b + cubeSignSum y := by
    simp only [cubeSignSum, Fin.sum_univ_succ, rowConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
      Fin.cons_succ]
  rw [Fintype.sum_bool]
  simp only [oddHalfSign, hcons, sign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
  by_cases hzero : cubeSignSum y = 0
  · norm_num [hzero]
  obtain hneg | hpos := lt_or_gt_of_ne hzero
  · have hlt : (bitCount y).val < m := by
      have he := hneg
      rw [cubeSignSum_eq_bitCount] at he
      push_cast at he
      have hh : ((bitCount y).val : ℝ) < m := by linarith
      exact_mod_cast hh
    have hcast : ((bitCount y).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
    have ht : cubeSignSum y ≤ -2 := by
      rw [cubeSignSum_eq_bitCount]
      push_cast
      linarith
    have hleft : ¬ 0 < 1 + cubeSignSum y := by linarith
    have hright : ¬ 0 < -1 + cubeSignSum y := by linarith
    norm_num [hleft, hright, hzero]
  · have hlt : m < (bitCount y).val := by
      have he := hpos
      rw [cubeSignSum_eq_bitCount] at he
      push_cast at he
      have hh : (m : ℝ) < (bitCount y).val := by linarith
      exact_mod_cast hh
    have hcast : (m : ℝ) + 1 ≤ (bitCount y).val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have ht : 2 ≤ cubeSignSum y := by
      rw [cubeSignSum_eq_bitCount]
      push_cast
      linarith
    have hleft : 0 < 1 + cubeSignSum y := by linarith
    have hright : 0 < -1 + cubeSignSum y := by linarith
    norm_num [hleft, hright, hzero]

theorem halfCubeMask_gain_central_binomial {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ)
    (hT : Odd (2 * m + 1)) (t : Fin (2 * m + 1)) :
    (halfCubeMask hε hT).gain t =
      halfCubeKappa ε * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  rw [halfCubeMask_gain_eq hε hT t 0]
  change (∑ y : Row (2 * m + 1), ((1 + halfCubeKappa ε * oddHalfSign y) /
    (Fintype.card (Row (2 * m + 1)) : ℝ)) * sign (y 0)) = _
  have hs : ∑ y : Row (2 * m + 1), sign (y 0) = 0 := by
    simpa only [walshChar_singleton, walshChar_empty, mul_one,
      ite_eq_right (Finset.singleton_nonempty (0 : Fin (2 * m + 1))).ne_empty] using
      walshChar_orthogonal {0} (∅ : Finset (Fin (2 * m + 1)))
  have hr : ∑ y : Row (2 * m + 1), oddHalfSign y * sign (y 0) =
      2 * (Nat.choose (2 * m) m : ℝ) := by
    have he := (Fintype.sum_equiv (rowConsEquiv (2 * m))
      (fun p => oddHalfSign (rowConsEquiv (2 * m) p) * sign p.1)
      (fun y => oddHalfSign y * sign (y 0)) (fun p => rfl)).symm
    rw [he, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_half_sign_cons, ← Finset.mul_sum, sum_balanced_cube_rows]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, one_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, hs, zero_add, hr, cube_card, pow_add, pow_one]
  field_simp
  push_cast
  ring

private noncomputable def scaledCentralCoin (m : ℕ) : ℝ :=
  Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m))

private theorem scaledCentralCoin_nonneg (m : ℕ) : 0 ≤ scaledCentralCoin m := by
  unfold scaledCentralCoin
  positivity

private theorem scaledCentralCoin_sq_mul_W (m : ℕ) : scaledCentralCoin m ^ 2 * Wallis.W m = 1 := by
  have hcl : m ≤ 2 * m := by omega
  have hs : 2 * m - m = m := by omega
  have hf : (Nat.factorial (2 * m) : ℝ) = (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) ^ 2 := by
    have he := Nat.choose_mul_factorial_mul_factorial hcl
    rw [hs] at he
    exact_mod_cast (by simpa only [pow_two, Nat.mul_assoc] using he.symm :
      Nat.factorial (2 * m) = Nat.choose (2 * m) m * (Nat.factorial m) ^ 2)
  have hp : (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m)) ^ 2 := by
    rw [← pow_mul, show 2 * m * 2 = 4 * m by omega]
  have hchoose : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hcl).ne'
  have hmfac : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hn' : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [scaledCentralCoin, Wallis.W_eq_factorial_ratio, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    div_pow, hf, hp]
  push_cast at hn' ⊢
  field_simp

private theorem scaledCentralCoin_eq_sqrt_inv_W (m : ℕ) :
    scaledCentralCoin m = Real.sqrt ((Wallis.W m)⁻¹) := by
  have h : scaledCentralCoin m ^ 2 = (Wallis.W m)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (Wallis.W_pos m).ne').2 (scaledCentralCoin_sq_mul_W m)
  rw [← h, Real.sqrt_sq (scaledCentralCoin_nonneg m)]

theorem tendsto_halfCubeMask_normalizedGain {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun m : ℕ =>
      Real.sqrt ((2 * m + 1 : ℕ) : ℝ) *
        (halfCubeMask hε (show Odd (2 * m + 1) from ⟨m, rfl⟩)).gain (0 : Fin (2 * m + 1)))
      atTop (𝓝 (halfCubeKappa ε * Real.sqrt (2 / Real.pi))) := by
  have hInv : Tendsto (fun m => (Wallis.W m)⁻¹) atTop (𝓝 ((Real.pi / 2)⁻¹)) :=
    Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  have hs : Tendsto (Real.sqrt ∘ fun m => (Wallis.W m)⁻¹) atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
    simpa only [inv_div] using (Real.continuous_sqrt.tendsto ((Real.pi / 2)⁻¹)).comp hInv
  refine ((tendsto_const_nhds (x := halfCubeKappa ε)).mul hs).congr fun m => ?_
  change halfCubeKappa ε * Real.sqrt ((Wallis.W m)⁻¹) =
    Real.sqrt ((2 * m + 1 : ℕ) : ℝ) *
      (halfCubeMask hε (show Odd (2 * m + 1) from ⟨m, rfl⟩)).gain (0 : Fin (2 * m + 1))
  rw [← scaledCentralCoin_eq_sqrt_inv_W, halfCubeMask_gain_central_binomial]
  unfold scaledCentralCoin
  ring

private theorem halfCubeMask_scaledGain_eq {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (t : Fin T) :
    Real.sqrt (T : ℝ) * (halfCubeMask hε hT).gain t =
      halfCubeKappa ε * scaledCentralCoin (T / 2) := by
  have he : ∃ m : ℕ, T = 2 * m + 1 := hT
  obtain ⟨m, hm⟩ := he
  subst T
  rw [halfCubeMask_gain_central_binomial hε m hT t, show (2 * m + 1) / 2 = m by omega]
  unfold scaledCentralCoin
  ring

theorem tendsto_halfCubeMask_normalizedGain_odd {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
    (hOdd : ∀ j, Odd (T j)) (t : ∀ j, Fin (T j)) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun j => Real.sqrt (T j : ℝ) * (halfCubeMask hε (hOdd j)).gain (t j))
      atTop (𝓝 (halfCubeKappa ε * Real.sqrt (2 / Real.pi))) := by
  have hhalf : Tendsto (fun j => T j / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (hT.eventually (eventually_ge_atTop (2 * b))).mono fun j hj => by omega
  refine ((tendsto_halfCubeMask_normalizedGain hε).comp hhalf).congr fun j => ?_
  change Real.sqrt ((2 * (T j / 2) + 1 : ℕ) : ℝ) *
      (halfCubeMask hε (show Odd (2 * (T j / 2) + 1) from ⟨T j / 2, rfl⟩)).gain 0 =
    Real.sqrt (T j : ℝ) * (halfCubeMask hε (hOdd j)).gain (t j)
  rw [halfCubeMask_scaledGain_eq, halfCubeMask_scaledGain_eq, show (2 * (T j / 2) + 1) / 2 = T j / 2 by omega]

theorem cubeSignSum_sum_by_count (f : ℝ → ℝ) :
    ∑ y : Row T, f (cubeSignSum y) =
      ∑ k : Fin (T + 1), (Nat.choose T k.val : ℝ) * f (2 * (k.val : ℝ) - (T : ℝ)) := by
  classical
  simp_rw [cubeSignSum_eq_bitCount]
  calc
    _ = ∑ k : Fin (T + 1), ∑ y : Row T,
        if bitCount y = k then f (2 * (k.val : ℝ) - (T : ℝ)) else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.ext_iff]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hk : (Finset.univ.filter (fun y : Row T => (bitCount y).val = k.val)).card = Nat.choose T k.val :=
        (Fintype.card_subtype (fun y : Row T => (bitCount y).val = k.val)).symm.trans
          (bitCount_fiber_card T k.val)
      rw [hk]

end Paper
