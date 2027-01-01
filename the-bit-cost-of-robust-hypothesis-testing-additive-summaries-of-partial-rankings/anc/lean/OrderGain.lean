import OrderMixing
open Filter Finset
open scoped Classical BigOperators
noncomputable section
namespace Certificate
variable {V : Type} [Fintype V]

def cross4 (z : Mat V) (a b : V → ℝ) :=
  ∑ i, ∑ j, z i j * (2*(b i - b j)+(b i + b j)*(a j - a i))

def ins4 (z : Mat V) (a b : V → ℝ) :=
  ∑ i, ∑ j, |z i j| * ((1 + a i * a j)*(1 + b i * b j))

def bias (a b : V → ℝ) :=
  (∑ i, a i)^2 + (∑ i, b i)^2 + (∑ i, a i*b i)^2

def gain (z : Mat V) (g p : ℝ) (a b : V → ℝ) :=
  cross4 z a b + g * ins4 z a b - p * bias a b

def proxy (z : Mat V) (g p : ℝ) (a b : V → ℝ) :=
  ∑ i, ∑ j, (z i j * (2*(b i - b j)+(b i + b j)*(a j - a i)) +
    g * (|z i j| * ((1 + a i * a j)*(1 + b i * b j))) -
    p * (a i*a j + (if i=j then 2 else b i*b j*(1+a i*a j))))

theorem bias_eq (a b : V → ℝ) :
    bias a b = ∑ i, ∑ j, (a i*a j + b i*b j*(1+a i*a j)) := by
  unfold bias
  simp only [sq,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros; ring

theorem proxy_diff (z : Mat V) (g p : ℝ) (a b : V → ℝ) :
    gain z g p a b - proxy z g p a b =
    ∑ i, p*(2-b i*b i*(1+a i*a i)) := by
  unfold gain cross4 ins4 proxy
  rw [bias_eq]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp only [ite_true];ring
  · intro j _ h; rw [ite_eq_right (Ne.symm h)];ring
  · simp

def AffCoord (P : (V → ℝ) → ℝ) : Prop :=
  ∀ (i : V) (b : V → ℝ), 2*P b =
    (1+b i)*P (Function.update b i 1) + (1-b i)*P (Function.update b i (-1))

theorem proxy_affine {z : Mat V} (hz : Anti z) (g p : ℝ) (a : V → ℝ) :
    AffCoord (proxy z g p a) := by
  intro k b
  unfold proxy
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j; simp only [hz.diag,abs_zero,zero_mul,mul_zero,ite_true];ring
    · simp only [Function.update_self,Function.update_of_ne hj,ite_eq_right (Ne.symm hj)];ring
  · by_cases hj : j = k
    · subst j; simp only [Function.update_self,Function.update_of_ne hi,ite_eq_right hi];ring
    · simp only [Function.update_of_ne hi,Function.update_of_ne hj];ring

omit [Fintype V] in
theorem round_some {P : (V → ℝ) → ℝ} (h : AffCoord P) (b : V → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (s : Finset V) : ∃ c, (∀ i ∈ s, signed (c i)) ∧ (∀ i ∉ s, c i = b i) ∧ P b ≤ P c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,he,hp⟩ := ih
    have hh := abs_le.mp (show |c i| ≤ 1 by rw [he i hi]; exact hb i)
    have ht : ∃ x, signed x ∧ P c ≤ P (Function.update c i x) := by
      rcases le_total (P (Function.update c i 1)) (P (Function.update c i (-1))) with h1|h1
      · exact ⟨-1,Or.inr rfl,by nlinarith [h i c,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+c i by linarith)]⟩
      · exact ⟨1,Or.inl rfl,by nlinarith [h i c,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-c i by linarith)]⟩
    obtain ⟨x,hx,hx'⟩ := ht
    refine ⟨_,?_,?_,hp.trans hx'⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · simpa using hx
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem h' hi)]
        exact hc j h'
    · intro j hj
      rw [Function.update_of_ne (show j ≠ i by intro e;subst j;simp at hj)]
      exact he j (fun h' => hj (mem_insert_of_mem h'))

theorem round_gain {z : Mat V} (hz : Anti z) {g p : ℝ} (hp : 0 ≤ p)
    {a b : V → ℝ} (ha : ∀ i, signed (a i)) (hb : ∀ i, |b i| ≤ 1) :
    ∃ c, (∀ i, signed (c i)) ∧ gain z g p a b ≤ gain z g p a c + num V * (2*p) := by
  have hsq (i) : a i * a i = 1 := by rcases ha i with h|h <;> rw [h] <;> norm_num
  obtain ⟨c,hc,_,ht⟩ := round_some (proxy_affine hz g p a) b hb univ
  have hc' (i) := hc i (mem_univ _)
  refine ⟨c,hc',?_⟩
  have he := proxy_diff z g p a c
  have he' (i) : c i * c i = 1 := by rcases hc' i with h|h <;> rw [h] <;> norm_num
  norm_num [hsq,he'] at he
  have hh : gain z g p a b - proxy z g p a b ≤ ∑ _i : V, 2*p := by
    rw [proxy_diff]
    apply sum_le_sum
    intro i _
    rw [hsq]
    nlinarith only [mul_nonneg hp (sq_nonneg (b i))]
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  unfold num
  linarith only [hh,he,ht]


theorem cross_expand {z : Mat V} (hz : Anti z) (x : Finset V) (b : V → ℝ) :
    cross4 z (spin x) b = 2 * ∑ i,
      (b i * rowRead z x i + (2*b i-spin x i*b i) * ∑ j, z i j) := by
  let u := fun i j => b i * (spin x j * z i j) + (2*b i-spin x i*b i)*z i j
  have he : (∑ i, (b i * rowRead z x i + (2*b i-spin x i*b i) * ∑ j, z i j)) =
      ∑ i, ∑ j, u i j := by simp only [u,rowRead,mul_sum,sum_add_distrib]
  rw [he,two_mul]
  conv_rhs => rhs;rw [sum_comm]
  simp only [cross4,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold u; rw [hz j i];ring

def lam := Real.sqrt (2/Real.pi)

theorem cross_mean {z : Mat V} (hz : Anti z) (hn : 0 < num V) :
    2*(lam*total z / Real.sqrt (num V) - num V) ≤
      𝔼 x, cross4 z (spin x) (responses z x) := by
  simp_rw [cross_expand hz]
  rw [← mul_expect,expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold total
  rw [mul_sum,sum_div]
  conv_lhs =>
    rhs
    rw [show num V = ∑ _ : V,(1:ℝ) by simp [num]]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [expect_add_distrib,← expect_mul,expect_sub_distrib,← mul_expect,
    (soft_smooth z).center i,show (𝔼 x, (spin x i * responses z x i)) = 0 from
    (mixed_smooth hz).center i,mul_zero,sub_self,zero_mul,add_zero]
  have h : lam * (∑ j, |z i j|) / Real.sqrt (num V) ≤ 𝔼 x, |rowRead z x i| := by
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos hn),mul_comm _ (Real.sqrt _)]
    exact row_bound _ i (hz.diag i)
  apply (sub_le_sub h (le_refl (1:ℝ))).trans
  rw [← Fintype.expect_const (ι := Finset V) (1:ℝ),← expect_sub_distrib]
  exact expect_le_expect (fun x _ => soft_gain (rowRead z x i))

def corrSum (z : Mat V) (F : Finset V → V → ℝ) := ∑ i, ∑ j, |z i j| * cor F i j

theorem inside_mean (z : Mat V) :
    (𝔼 x, ins4 z (spin x) (responses z x)) = total z + corrSum z spin +
      corrSum z (responses z) + corrSum z (mixed z) := by
  simp only [total,corrSum,ins4,expect_sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Fintype.expect_const (ι := Finset V) |z i j|]
  simp only [cor,mixed,mul_expect,← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  ring


theorem gain_floor {z : Mat V} {B R q g p : ℝ}
    (hz : Anti z) (hc : Cap z B) (hr : Regular z R) (hp : 0 < R) (hq : 0 < q)
    (hn : 0 < num V) (hg : 0 ≤ g) (ht : 0 ≤ p)
    (he : loss B R (num V) ≤ (q^2 * num V)^2)
    (hu : ∀ a b, (∀ i, signed (a i)) → (∀ i, signed (b i)) → gain z g p a b ≤ 4*B) :
    2*(lam*total z / Real.sqrt (num V) - num V) +
      g*(total z-3*(num V*(R*q*Real.sqrt (num V)))) - p*(3*(q^2*num V)^2) ≤
        4*B + num V * (2*p) := by
  have hh (x : Finset V) : gain z g p (spin x) (responses z x) ≤ 4*B + num V*(2*p) := by
    have ha (i) : signed (spin x i) := by unfold signed spin;split <;> simp
    obtain ⟨c,hc',ht'⟩ := round_gain hz (g := g) ht ha ((soft_smooth z).unit x)
    exact ht'.trans (add_le_add (hu _ _ ha hc') le_rfl)
  have hm := expect_le_expect (s := univ) (fun x _ => hh x)
  simp only [gain,expect_sub_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const] at hm
  apply le_trans _ hm
  refine sub_le_sub (add_le_add (cross_mean hz hn) (mul_le_mul_of_nonneg_left ?_ hg))
    (mul_le_mul_of_nonneg_left ?_ ht)
  · rw [inside_mean]
    unfold corrSum
    linarith only [internal_cor hz hc hr hp (spin_smooth z) hq he,
      internal_cor hz hc hr hp (soft_smooth z) hq he, internal_cor hz hc hr hp (mixed_smooth hz) hq he]
  · have h (F) (hF : Smooth z F) : (𝔼 x, (∑ i, F x i)^2) ≤ (q^2*num V)^2 := by
      simpa using (energy hz hc hr hp hF (a := fun _ => 1) (by simp)).trans he
    simp only [bias,expect_add_distrib]
    have hx := h _ (mixed_smooth hz)
    unfold mixed at hx
    linarith only [h _ (spin_smooth z),h _ (soft_smooth z),hx]

end Certificate