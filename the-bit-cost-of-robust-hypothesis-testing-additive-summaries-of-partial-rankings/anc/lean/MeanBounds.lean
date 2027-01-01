import SignTails
import CubeTails
noncomputable section
open scoped Classical BigOperators
open Filter Topology Finset
namespace Certificate

variable {I E K S : Type} [Fintype I] [Fintype E] [Fintype S] {n : ℕ}

def signs (idx : E ≃ Fin n) (x : Cube n) : E → ℚ :=
  fun e => if x (idx e) then 1 else -1

theorem one_change (idx : E ≃ Fin n) (z : Vec E) (i : Fin n) (x y : Cube n)
    (h : ∀ j, j ≠ i → x j = y j) :
    |pairing (ratVec (signs idx x)) z - pairing (ratVec (signs idx y)) z| ≤
      2 * |z (idx.symm i)| := by
  rw [pair_eq,pair_eq,← sum_sub_distrib,sum_eq_single (idx.symm i)]
  · rw [← sub_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simp only [ratVec,signs,idx.apply_symm_apply]
    split_ifs <;> norm_num
  · intro e _ he
    have hn : idx e ≠ i := fun hi => he (idx.eq_symm_apply.mpr hi)
    simp [ratVec,signs,h _ hn]
  · simp

/-- A touching linear functional at each cube point implies the
coordinate oscillation bound for the envelope. -/
theorem envelope_osc (idx : E ≃ Fin n) (f : Cube n → ℝ) (w : Fin n → ℝ)
    (h : ∀ x, ∃ z : Vec E, (∀ e, |z e| ≤ w (idx e)) ∧
      f x = pairing (ratVec (signs idx x)) z ∧ ∀ y, pairing (ratVec (signs idx y)) z ≤ f y) :
    Osc f w := by
  have he (i : Fin n) (x y : Cube n) (hxy : ∀ j, j ≠ i → x j = y j) : f x - f y ≤ 2 * w i := by
    obtain ⟨z,hz,hx,hy⟩ := h x
    have ht := hz (idx.symm i)
    rw [idx.apply_symm_apply] at ht
    rw [hx]
    exact (sub_le_sub_left (hy y) _).trans ((le_abs_self _).trans
      ((one_change idx z i x y hxy).trans (by linarith)))
  intro i x y hxy
  exact abs_le.mpr ⟨by linarith [he i y x (fun j hj => (hxy j hj).symm)],he i x y hxy⟩

structure MeanBounds (D : Instance I E K) (o : I → S) (idx : E ≃ Fin n)
    (k s b u η : ℝ) where
  count : (Fintype.card S:ℝ) ≤ Real.exp k
  size : (n:ℝ) ≤ k^2
  Z : Cube n → ℝ
  bound : ∀ x, targetOK D (signs idx x) (Z x)
  tight : ∀ x, ∃ z : Vec E, (∀ e, |z e| ≤ 1) ∧
    Z x = pairing (ratVec (signs idx x)) z ∧ ∀ y, pairing (ratVec (signs idx y)) z ≤ Z y
  width : (𝔼 x, Z x) ≤ (b-η)*(k*Real.sqrt k)
  mask : S → Fin n → ℝ
  maskSize : ∀ j, ∑ i, (mask j i)^2 ≤ s*(s-1)/2
  support : S → Cube n → ℝ
  extremal : ∀ j x, ∃ z : E → ℚ, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) ∧
    (∀ e, |ratVec z e| ≤ mask j (idx e)) ∧
    support j x = pairing (ratVec (signs idx x)) (ratVec z) ∧
    ∀ y, pairing (ratVec (signs idx y)) (ratVec z) ≤ support j y
  availability : ∀ j, (u+η)*(s*(s-1)/2) ≤ (𝔼 x, support j x)


theorem mean_to_tails {D : Instance I E K} {o : I → S} {idx : E ≃ Fin n}
    {k s b u η : ℝ} (h : MeanBounds D o idx k s b u η)
    (hη : 0 < η) (hk : 0 < k) (hbig : Real.log 2 ≤ η^2/2*k) :
    SignEstimates D o (signs idx) k s b u (η^2/2) := by
  refine ⟨h.count,?_,?_⟩
  · have hz := envelope_osc idx h.Z (fun _ => 1) h.tight
    have hw : ∑ _i : Fin n, (1:ℝ)^2 ≤ k^2 := by simpa using h.size
    have hq := Real.sqrt_pos_of_pos hk
    have he := cube_tail (fun x => ¬ targetOK D (signs idx x) (b*(k*Real.sqrt k))) hz
      (div_pos hη hq) hw (by
        intro x hx
        have hx' : b*(k*Real.sqrt k) < h.Z x := by
          by_contra! h'
          exact hx (fun i => (h.bound x i).trans h')
        have h2 : η / Real.sqrt k * k^2 = η*(k*Real.sqrt k) := by
          field_simp
          nlinarith [Real.sq_sqrt hk.le]
        rw [h2]
        linarith [h.width])
    have hd : -((η / Real.sqrt k)^2/2)*k^2 = -(η^2/2*k) := by
      rw [div_pow,Real.sq_sqrt hk.le]
      field_simp
    rw [hd] at he
    have ht := Real.exp_le_exp.mpr (neg_le_neg hbig)
    rw [Real.exp_neg (Real.log 2),Real.exp_log (by norm_num)] at ht
    apply he.trans
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ Fintype.card (Cube n))]
  · intro j
    have ho : Osc (h.support j) (h.mask j) := by
      apply envelope_osc idx
      intro x
      obtain ⟨z,_,hz,hx,hy⟩ := h.extremal j x
      exact ⟨ratVec z,hz,hx,hy⟩
    have hn : Osc (fun x => -h.support j x) (h.mask j) := by
      intro i x y hxy
      rw [neg_sub_neg,abs_sub_comm]
      exact ho i x y hxy
    have he := cube_tail (fun x => ¬ capacityOK D o (signs idx x) j (u*(s*(s-1)/2))) hn
      hη (h.maskSize j) (by
        intro x hx
        obtain ⟨z,hz,_,he,_⟩ := h.extremal j x
        have hx' : h.support j x < u*(s*(s-1)/2) :=
          lt_of_not_ge (fun ht => hx ⟨z,hz,by rwa [← he]⟩)
        rw [expect_neg_distrib]
        linarith [h.availability j])
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-(η^2/2)*(s*(s-1)/2))])
      (by positivity))

theorem first_saving_of_means {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∃ b u : ℝ, Real.sqrt (Real.pi/2) < b ∧ 0 < u ∧ u < 1 ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℝ in atTop, ∀ {I E K S : Type} [Fintype I] [Nonempty I]
      [Fintype E] [Fintype S] {n : ℕ} {D : Instance I E K} {o : I → S}
      {idx : E ≃ Fin n} {s : ℝ},
      s ≤ k → a * boundary k ≤ s → MeanBounds D o idx k s b u η → Saved D := by
  obtain ⟨b,u,hb,hu,hu',hg⟩ := first_saving_of_tails ha ha'
  refine ⟨b,u,hb,hu,hu',fun η hη => ?_⟩
  have hc : 0 < η^2/2 := by positivity
  filter_upwards [hg _ hc,eventually_ge_atTop (Real.log 2 / (η^2/2)),
    eventually_gt_atTop (0:ℝ)] with k h h' hk
  intro I E K S _ _ _ _ n D o idx s hs hsk hp
  exact h hs hsk (mean_to_tails hp hη hk (by rw [mul_comm];exact (div_le_iff₀ hc).mp h'))

#print axioms first_saving_of_means

end Certificate