import Paper.ScalarRisk.Channel

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {n T : ℕ}

abbrev OtherColumns (n T : ℕ) (t : Fin T) := Fin n → {j : Fin T // j ≠ t} → Bool

private def fillColumn (t : Fin T) (c : Bits n) (v : OtherColumns n T t) : Matrix n T :=
  fun i j => if h : j = t then c i else v i ⟨j, h⟩

@[simp] private theorem fillColumn_self (t : Fin T) (c : Bits n) (v : OtherColumns n T t) (i : Fin n) :
    fillColumn t c v i t = c i := by simp [fillColumn]

@[simp] private theorem fillColumn_other (t : Fin T) (c : Bits n) (v : OtherColumns n T t)
    (i : Fin n) (j : Fin T) (h : j ≠ t) : fillColumn t c v i j = v i ⟨j,h⟩ := by
  simp [fillColumn, h]

private def splitColumn (t : Fin T) : Bits n × OtherColumns n T t ≃ Matrix n T where
  toFun p := fillColumn t p.1 p.2
  invFun y := ⟨fun i => y i t, fun i j => y i j.val⟩
  left_inv p := by
    rcases p with ⟨c, v⟩
    apply Prod.ext
    · funext i
      exact fillColumn_self t c v i
    · funext i j
      exact fillColumn_other t c v i j.val j.property
  right_inv y := by
    funext i j
    by_cases h : j = t
    · subst j
      simp
    · simp [h]

private theorem counts_fillColumn_congr (t : Fin T) (c c' : Bits n)
    (v : OtherColumns n T t) (h : bitCount c = bitCount c') :
    counts (fillColumn t c v) = counts (fillColumn t c' v) := by
  funext j
  by_cases hj : j = t
  · subst j
    apply Fin.ext
    simpa only [counts_val, countPos, fillColumn_self, bitCount] using congrArg Fin.val h
  · apply Fin.ext
    simp [countPos, fillColumn_other _ _ _ _ _ hj]

private def xorOther (t : Fin T) (y : Matrix n T) : Equiv.Perm (OtherColumns n T t) where
  toFun v := fun i j => Bool.xor (v i j) (y i j.val)
  invFun v := fun i j => Bool.xor (v i j) (y i j.val)
  left_inv v := by
    funext i j
    change Bool.xor (Bool.xor (v i j) (y i j.val)) (y i j.val) = v i j
    cases v i j <;> cases y i j.val <;> rfl
  right_inv v := by
    funext i j
    change Bool.xor (Bool.xor (v i j) (y i j.val)) (y i j.val) = v i j
    cases v i j <;> cases y i j.val <;> rfl

/-- Averaging the other input signs makes the other report signs independent uniform noise. -/
private theorem mask_other_column_sum {q : MaskLaw T} {μ : Fin T → ℝ}
    (h : Calibrated q.channel μ) (t : Fin T) (c : Bits n) (y : Matrix n T) :
    ∑ v : OtherColumns n T t, outputWeight q.channel (fillColumn t c v) y =
      bitWeight (μ t) c (fun i => y i t) := by
  classical
  let x₀ := fillColumn t c (fun _ _ => false)
  calc
    _ = ∑ v : OtherColumns n T t, outputWeight q.channel x₀ (fillColumn t (fun i => y i t) v) := by
      refine Fintype.sum_equiv (xorOther t y) _ _ ?_
      intro v
      unfold outputWeight
      apply Finset.prod_congr rfl
      intro i _
      apply congrArg q.weight
      funext j
      by_cases hj : j = t
      · subst j
        simp [maskWith, x₀]
      · simp [maskWith, x₀, hj, xorOther]
    _ = ∑ y' : Matrix n T,
        if (fun i => y' i t) = (fun i => y i t) then outputWeight q.channel x₀ y' else 0 := by
      rw [← Fintype.sum_equiv (splitColumn t)
        (fun p => if p.1 = (fun i => y i t) then outputWeight q.channel x₀ (fillColumn t p.1 p.2) else 0)
        _ (fun p => by
          change (if p.1 = (fun i => y i t) then _ else _) =
            (if (fun i => fillColumn t p.1 p.2 i t) = (fun i => y i t) then _ else _)
          simp only [fillColumn_self]
          rfl)]
      rw [Fintype.sum_prod_type_right]
      simp
    _ = _ := by
      rw [outputWeight_column_mass h x₀ t (fun i => y i t)]
      simp [x₀]

private noncomputable def otherUniform (t : Fin T) (_ : OtherColumns n T t) : ℝ :=
  (Fintype.card (OtherColumns n T t) : ℝ)⁻¹

private theorem otherUniform_nonneg (t : Fin T) (v : OtherColumns n T t) :
    0 ≤ otherUniform t v :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

@[simp] private theorem otherUniform_sum (t : Fin T) :
    ∑ v : OtherColumns n T t, otherUniform t v = 1 := by
  simp [otherUniform]

private noncomputable def averagedDecision (t : Fin T) (d : Counts n T → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  ∑ v : OtherColumns n T t, otherUniform t v * d (counts (fillColumn t (representative k) v))

theorem mask_one_coordinate_lower {q : MaskLaw T} {μ : Fin T → ℝ}
    (h : Calibrated q.channel μ) (t : Fin T) (d : Counts n T → ℝ) :
    Rn n (μ t) ≤ ⨆ x : Matrix n T, loss q.channel x t d := by
  classical
  apply (minimax_le _ _ (fun r k => countMass_nonneg (calibrated_gain_mem_Icc h t)
    (representative r) k) (averagedDecision t d)).trans
  apply worstError_le
  intro r
  let c := representative r
  let a := scalarTarget n r
  have hfrac (v : OtherColumns n T t) : fractionPos (fillColumn t c v) t = a := by
    have ht : counts (fillColumn t c v) t = r := by
      apply Fin.ext
      simpa only [counts_val, countPos, fillColumn_self, c, bitCount] using
        congrArg Fin.val (bitCount_representative r)
    exact congrArg (scalarTarget n) ht
  have hpoint (b : Bits n) (v : OtherColumns n T t) :
      counts (fillColumn t (representative (bitCount b)) v) = counts (fillColumn t b v) :=
    counts_fillColumn_congr t _ _ v (bitCount_representative _)
  calc
    squaredError (scalarMass n (μ t)) (scalarTarget n) (averagedDecision t d) r =
        ∑ b : Bits n, bitWeight (μ t) c b * (averagedDecision t d (bitCount b) - a)^2 := by
      unfold squaredError scalarMass
      rw [sum_countMass_mul]
    _ ≤ ∑ b : Bits n, bitWeight (μ t) c b *
        (∑ v : OtherColumns n T t, otherUniform t v * (d (counts (fillColumn t b v)) - a)^2) := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (bitWeight_nonneg (calibrated_gain_mem_Icc h t) c b)
      unfold averagedDecision
      simp only [hpoint]
      exact average_squared_error_le (otherUniform_nonneg t) (otherUniform_sum t) a
    _ = ∑ y : Matrix n T,
        ((Fintype.card (OtherColumns n T t) : ℝ)⁻¹ *
          bitWeight (μ t) c (fun i => y i t)) * (d (counts y) - a)^2 := by
      rw [← Fintype.sum_equiv (splitColumn t)
        (fun p => ((Fintype.card (OtherColumns n T t) : ℝ)⁻¹ * bitWeight (μ t) c p.1) *
          (d (counts (fillColumn t p.1 p.2)) - a)^2) _
        (fun p => by simp [splitColumn])]
      rw [Fintype.sum_prod_type]
      simp only [otherUniform, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ v : OtherColumns n T t, otherUniform t v * loss q.channel (fillColumn t c v) t d := by
      simp only [loss, hfrac, expect_eq_sum_outputWeight, otherUniform, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, mask_other_column_sum h]
    _ ≤ ⨆ x : Matrix n T, loss q.channel x t d := by
      calc
        _ ≤ ∑ v : OtherColumns n T t, otherUniform t v * (⨆ x : Matrix n T, loss q.channel x t d) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (le_ciSup (Set.finite_range _).bddAbove (fillColumn t c v)) (otherUniform_nonneg t v)
        _ = _ := by rw [← Finset.sum_mul, otherUniform_sum, one_mul]

end Paper.ScalarRisk
