import OrderMoments
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
variable {V : Type} [Fintype V]

def responses (z : Mat V) (x : Finset V) (i : V) := soft (rowRead z x i)

structure Smooth (z : Mat V) (F : Finset V → V → ℝ) : Prop where
  unit : ∀ x i, |F x i| ≤ 1
  center : ∀ i, (𝔼 x, F x i) = 0
  grad : ∀ x, ∃ b : V → ℝ, (∀ i, |b i| ≤ 1) ∧ ∀ i j,
    |F x i - F (tog j x) i - 2 * spin x j * b i * z i j|
      ≤ 12*z i j ^ 2 + if i = j then 2 else 0

omit [Fintype V] in
theorem spin_tog (x : Finset V) (i : V) : spin (tog i x) i = -spin x i := by
  by_cases hi : i ∈ x <;> simp [spin,mem_tog,hi]

theorem row_toggle (z : Mat V) (x : Finset V) (i j : V) :
    rowRead z x i - rowRead z (tog j x) i = 2 * spin x j * z i j := by
  unfold rowRead
  rw [← sum_sub_distrib,sum_eq_single j]
  · rw [spin_tog];ring
  · intro k _ hk; simp [spin,mem_tog,hk]
  · simp

theorem center_comp (F : Finset V → ℝ) (h : ∀ x, F xᶜ = -F x) :
    (𝔼 x, F x) = 0 := by
  let e : Finset V ≃ Finset V := ⟨compl,compl,compl_compl,compl_compl⟩
  have he := Fintype.expect_equiv e (fun x => -F x) F (fun x => (h x).symm)
  rw [expect_neg_distrib] at he
  linarith

theorem spin_smooth (z : Mat V) : Smooth z spin := by
  refine ⟨fun x i => (spin_abs x i).le,fun i => center_comp _ (fun x => ?_),
    fun x => ⟨0,by simp,fun i j => ?_⟩⟩
  · by_cases hi : i ∈ x <;> simp [spin,hi]
  · by_cases he : i = j
    · subst j; rw [spin_tog]
      simp only [Pi.zero_apply,mul_zero,zero_mul,sub_zero,ite_true,sub_neg_eq_add,
        ← two_mul,abs_mul,spin_abs]
      norm_num; positivity
    · simp [spin,mem_tog,he];positivity

theorem soft_smooth (z : Mat V) : Smooth z (responses z) := by
  refine ⟨fun x i => soft_abs _,fun i => center_comp _ (fun x => ?_),
    fun x => ⟨fun i => slope (rowRead z x i),fun _ => slope_abs _,fun i j => ?_⟩⟩
  · have he : rowRead z xᶜ i = -rowRead z x i := by
      rw [rowRead,rowRead,← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ x <;> simp [spin,hj]
    simp [responses,he,soft,neg_div]
  · have h := soft_taylor (rowRead z x i) (rowRead z (tog j x) i)
    have hs : (spin x j)^2 = 1 := by rw [← sq_abs,spin_abs,one_pow]
    rw [row_toggle,mul_pow,mul_pow,hs] at h
    rw [show 2*spin x j*slope (rowRead z x i)*z i j =
      slope (rowRead z x i)*(2*spin x j*z i j) by ring]
    unfold responses
    split <;> linarith

def mixed (z : Mat V) (x : Finset V) (i : V) := spin x i * responses z x i

theorem mixed_smooth {z : Mat V} (hz : Anti z) : Smooth z (mixed z) := by
  constructor
  · intro x i
    rw [mixed,abs_mul,spin_abs,one_mul]; exact soft_abs _
  · intro i
    let e : Finset V ≃ Finset V := ⟨tog i,tog i,by
      intro x;ext j;by_cases hj : j = i <;> simp [mem_tog,hj],by
      intro x;ext j;by_cases hj : j = i <;> simp [mem_tog,hj]⟩
    have he : (𝔼 x, -mixed z x i) = 𝔼 x, mixed z x i := by
      apply Fintype.expect_equiv e
      intro x
      have h := row_toggle z x i i
      rw [hz.diag i,mul_zero,sub_eq_zero] at h
      change _ = mixed z (tog i x) i
      simp [mixed,responses,spin_tog,h]
    rw [expect_neg_distrib] at he
    linarith
  · intro x
    obtain ⟨b,hb,he⟩ := (soft_smooth z).grad x
    refine ⟨fun i => spin x i*b i,fun i => by rw [abs_mul,spin_abs,one_mul];exact hb i,?_⟩
    intro i j
    by_cases h : i = j
    · subst j
      rw [hz.diag i,mul_zero,sub_zero,ite_eq_left rfl]
      apply (abs_sub _ _).trans
      simp only [mixed,abs_mul,spin_abs,one_mul]
      linarith [(soft_smooth z).unit x i,(soft_smooth z).unit (tog i x) i]
    · unfold mixed
      rw [show spin (tog j x) i = spin x i by simp [spin,mem_tog,h],
        show spin x i * responses z x i - spin x i * responses z (tog j x) i -
          2 * spin x j * (spin x i * b i) * z i j =
          spin x i * (responses z x i - responses z (tog j x) i - 2 * spin x j * b i * z i j)
          by ring,abs_mul,spin_abs,one_mul]
      exact he i j


abbrev num (V : Type) [Fintype V] : ℝ := (Fintype.card V:ℝ)

def Regular (z : Mat V) (R : ℝ) := ∀ i, ∑ j, z i j ^ 2 ≤ R^2

theorem abs_lin {z : Mat V} {R : ℝ} (hr : Regular z R) (hp : 0 < R)
    (a : V → ℝ) (ha : ∀ i, |a i| ≤ 1) (i : V) :
    |lin z a i| ≤ Real.sqrt (num V) * R := by
  have hq : ∑ j, a j ^ 2 ≤ num V := by
    apply le_trans (b := ∑ _ : V, (1:ℝ))
    · apply sum_le_sum
      intro j _
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha j)
    simp [num]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),mul_comm (num V)]
  exact (sum_mul_sq_le_sq_mul_sq univ (z i) a).trans
    (mul_le_mul (hr i) hq (by positivity) (by positivity))

theorem gradient_step {z : Mat V} {F : Finset V → V → ℝ} {R : ℝ}
    (hz : Anti z) (hr : Regular z R) (hf : Smooth z F)
    {a : V → ℝ} (ha : ∀ i, |a i| ≤ 1) (x : Finset V) :
    ∃ c : V → ℝ, (∀ i, |c i| ≤ 1) ∧ ∀ j,
    ((∑ i, a i * F x i) - ∑ i, a i * F (tog j x) i)^2 ≤
      8 * (lin z c j)^2 + 2 * (12*R^2+2)^2 := by
  obtain ⟨b,hb,ht⟩ := hf.grad x
  let c := fun i => a i * b i
  refine ⟨c,fun i => ?_,fun j => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (hb i)
  let d := (∑ i, a i * F x i) - ∑ i, a i * F (tog j x) i
  let t := 2*spin x j * lin z c j
  have he : |d+t| ≤ 12*R^2+2 := by
    unfold d t lin
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ i, (12*z j i ^ 2 + if i = j then (2:ℝ) else 0))
    · apply sum_le_sum
      intro i _
      rw [show a i * F x i - a i * F (tog j x) i + 2 * spin x j * (z j i * c i) =
        a i * (F x i - F (tog j x) i - 2 * spin x j * b i * z i j) by
          unfold c;rw [hz j i]; ring, abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans
      have hi := ht i j
      rw [show z j i ^ 2 = z i j ^ 2 by rw [hz j i,neg_sq]]; exact hi
    rw [sum_add_distrib,← mul_sum]
    simp only [sum_ite_eq',mem_univ,ite_true]
    linarith [hr j]
  have hs : t^2 = 4 * (lin z c j)^2 := by
    unfold t
    rw [mul_pow,mul_pow,← sq_abs (spin x j),spin_abs];ring
  change d^2 ≤ _
  nlinarith only [hs,sq_nonneg (d+2*t),sq_abs (d+t),pow_le_pow_left₀ (abs_nonneg _) he 2]


def loss (B R n : ℝ) := 8 * (Real.sqrt n * R * (3*B)) + n*(2 * (12*R^2+2)^2)

theorem energy {z : Mat V} {F : Finset V → V → ℝ} {R B : ℝ}
    (hz : Anti z) (hc : Cap z B) (hr : Regular z R) (hp : 0 < R) (hf : Smooth z F)
    {a : V → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    (𝔼 x, (∑ i, a i * F x i)^2) ≤ loss B R (num V) := by
  let g := fun x => ∑ i, a i * F x i
  have h := cube_variance univ g
  rw [show (univ : Finset V).powerset = univ by ext; simp,
    show (𝔼 x, g x) = 0 by simp [g,expect_sum_comm,← mul_expect,hf.center],
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← expect_sum_comm] at h
  apply h.trans
  apply le_trans _ (Fintype.expect_const (ι := Finset V) (loss B R (num V))).le
  apply expect_le_expect
  intro x _
  obtain ⟨c,hc',he⟩ := gradient_step hz hr hf ha x
  apply (sum_le_sum (fun j _ => he j)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cap_box hz hc c hc') (by positivity :
    0 ≤ Real.sqrt (num V)*R))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (abs_lin hr hp c hc' j) (abs_nonneg _)


def cor (F : Finset V → V → ℝ) (i j : V) := 𝔼 x, (F x i * F x j)

theorem small_cor {z : Mat V} {F : Finset V → V → ℝ} {R B q : ℝ}
    (hz : Anti z) (hc : Cap z B) (hr : Regular z R) (hp : 0 < R) (hf : Smooth z F)
    (he : loss B R (num V) ≤ (q^2 * num V)^2) (i : V) :
    ∑ j, (cor F i j)^2 ≤ q^2 * num V := by
  let a := fun j => cor F i j
  have ha (j) : |a j| ≤ 1 := by
    have hs (x) : |F x i * F x j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf.unit _ _)).trans (hf.unit _ _)
    unfold a cor
    apply abs_le.mpr
    constructor
    · simpa using (expect_le_expect (s := univ) fun x _ => (abs_le.mp (hs x)).1)
    · simpa using (expect_le_expect (s := univ) fun x _ => (abs_le.mp (hs x)).2)
  let g := fun x => ∑ j, a j * F x j
  have ht : ∑ j, (cor F i j)^2 = 𝔼 x, (F x i * g x) := by
    unfold g
    simp only [mul_sum,expect_sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sq]
    change a j * (𝔼 x, (F x i * F x j)) = _
    rw [mul_expect]
    apply expect_congr rfl;intros;ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [ht]
  apply (mean_sq_le _ univ_nonempty _).trans
  apply le_trans _ ((energy hz hc hr hp hf ha).trans he)
  apply expect_le_expect
  intro x _
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    rw [← sq_abs];exact pow_le_one₀ (abs_nonneg _) (hf.unit _ _))

theorem internal_cor {z : Mat V} {F : Finset V → V → ℝ} {R B q : ℝ}
    (hz : Anti z) (hc : Cap z B) (hr : Regular z R) (hp : 0 < R) (hf : Smooth z F)
    (hq : 0 < q) (he : loss B R (num V) ≤ (q^2 * num V)^2) :
    -(num V * (R*q*Real.sqrt (num V))) ≤
    ∑ i, ∑ j, |z i j| * cor F i j := by
  have hh (i : V) : -(R*q*Real.sqrt (num V)) ≤ ∑ j, |z i j| * cor F i j := by
    refine (abs_le.mp ?_).1
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
    apply (sum_mul_sq_le_sq_mul_sq univ (fun j => |z i j|) (cor F i)).trans
    simp only [sq_abs]
    exact mul_le_mul (hr i) (small_cor hz hc hr hp hf he i) (by positivity) (by positivity)
  simpa [num] using sum_le_sum (s := univ) (fun i _ => hh i)

end Certificate