import Sharp
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Paper Filter Topology
namespace Comparison

/-- Pick the SAME column for vanishing error and bounded cost. -/
lemma two_budgets {ι : Type} [Fintype ι] [Nonempty ι] {x y : ι → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h1 : ∑ i, x i ≤ Fintype.card ι * u)
    (h2 : ∑ i, y i ≤ Fintype.card ι * v) :
    ∃ i, x i ≤ 2*u ∧ y i ≤ 2*v := by
  have he : ∑ i, (v*x i + u*y i) ≤ ∑ _ : ι, (2*u*v) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h1 hv.le,mul_le_mul_of_nonneg_left h2 hu.le]
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  refine ⟨i,le_of_mul_le_mul_left ?_ hv,le_of_mul_le_mul_left ?_ hu⟩
  · linarith only [hi,mul_nonneg hu.le (hy i)]
  · linarith only [hi,mul_nonneg hv.le (hx i)]

theorem simultaneous {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
    (x y : ∀ j, ι j → ℝ) {u : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : 0 < v)
    (hx : ∀ j i, 0 ≤ x j i) (hy : ∀ j i, 0 ≤ y j i)
    (h1 : ∀ᶠ j in atTop, ∑ i, x j i ≤ Fintype.card (ι j) * u j)
    (h2 : ∀ᶠ j in atTop, ∑ i, y j i ≤ Fintype.card (ι j) * v) :
    ∃ t : ∀ j, ι j, Tendsto (fun j => x j (t j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, y j (t j) ≤ 2*v := by
  let w := fun j : ℕ => |u j| + 1/((j:ℝ)+1)
  have hw : Tendsto w atTop (𝓝 0) := by
    have he : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop.2 fun a => (tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (a:ℝ))).mono fun j hj => by change a ≤ (j:ℝ)+1; linarith
    simpa [w] using hu.abs.add (he.const_div_atTop (1:ℝ))
  have H : ∀ᶠ j in atTop, ∃ i, x j i ≤ 2*w j ∧ y j i ≤ 2*v := by
    filter_upwards [h1,h2] with j hj hk
    refine two_budgets (by unfold w; positivity) hv (hx j) (hy j) (hj.trans ?_) hk
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  classical
  let t : ∀ j, ι j := fun j =>
    if h : ∃ i, x j i ≤ 2*w j ∧ y j i ≤ 2*v then h.choose else Classical.arbitrary _
  have ht : ∀ᶠ j in atTop, x j (t j) ≤ 2*w j ∧ y j (t j) ≤ 2*v := by
    filter_upwards [H] with j hj
    simp only [t,dite_eq_left hj]
    exact hj.choose_spec
  refine ⟨t,?_,ht.mono fun _ h => h.2⟩
  have hw' := hw.const_mul 2
  rw [mul_zero] at hw'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw'
    (Eventually.of_forall fun j => hx j (t j)) (ht.mono fun _ h => h.1)

variable {T n : ℕ → ℕ} {Q : ∀ j, Channel (T j)} {s : ℕ → ℝ}
    {ε γ A B : ℝ}

/-- For each fixed slack, a further subsequence with strict margins suffices.
No choice of cutoff, gain band or column needs to work at all slacks. -/
theorem by_subsequence
    (H : ∀ δ : ℝ, 0 < δ → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∃ (b : ℕ → ℕ) (r : ℕ → ℝ) (D : ∀ j, Model (Q (a (b j))) (r j)) (L U e : ℝ),
        Tendsto b atTop atTop ∧ A-δ < L ∧ U < (B+δ)^2 ∧ e < δ ∧
        (∀ᶠ j in atTop, L ≤ s (a (b j))*r j^2) ∧
        Tendsto (fun j => (n (a (b j)):ℝ)*(D j).g.moment 2) atTop (𝓝 U) ∧
        Tendsto (fun j => (n (a (b j)):ℝ)*(D j).g.moment 4) atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, (D j).delta (n (a (b j))) ((Real.exp ε)⁻¹/2*γ) ≤ e)) :
    attainable n Q s ε γ A B := by
  intro δ hd
  by_contra hf
  obtain ⟨a,ha,hbad⟩ := exists_seq_forall_of_frequently
    (not_eventually.mp hf)
  obtain ⟨b,r,D,L,U,e,_,hl,hu,he,hr,h2,h4,hgap⟩ := H δ hd a ha
  have h3 := (h2.mul h4).sqrt
  rw [mul_zero,Real.sqrt_zero] at h3
  have hc := h2.add (h3.const_mul 2)
  rw [mul_zero,add_zero] at hc
  obtain ⟨j,hj,hdj,hc'⟩ := (hr.and (hgap.and (hc.eventually (gt_mem_nhds hu)))).exists
  apply hbad (b j)
  refine ⟨r j,D j,hl.le.trans hj,?_,hdj.trans he.le⟩
  let N : ℝ := n (a (b j))
  have h : N * (D j).g.moment 3 ≤
      Real.sqrt ((N * (D j).g.moment 2) * (N * (D j).g.moment 4)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (D j).g.third (sq_nonneg N)).trans_eq (by ring)
  unfold LinearRow.energy
  dsimp [N] at h
  linarith only [h,hc']

#print axioms simultaneous
#print axioms by_subsequence
end Comparison
