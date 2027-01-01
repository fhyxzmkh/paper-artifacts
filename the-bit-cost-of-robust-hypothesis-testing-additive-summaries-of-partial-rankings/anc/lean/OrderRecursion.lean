import OrderGain
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
variable {V : Type} [Fintype V]

def Win (b n : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V], n ≤ num V → ∀ z : Mat V, Anti z →
    ∃ f : V → ℝ, b * total z ≤ Real.sqrt (num V) * pay z f

def grp (u : V → ℝ) (t : ℝ) := univ.filter (fun i => u i = t)

def rest (s : Finset V) (z : Mat V) : Mat s := fun i j => z i.val j.val

theorem group_identity {a b c d : ℝ} (ha : signed a) (hb : signed b)
    (hc : signed c) (hd : signed d) :
    (1+a*c)*(1+b*d) = if block a b = block c d then (4:ℝ) else 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num [block]

theorem cross_is_pay (z : Mat V) {a b : V → ℝ} (ha : ∀ i, signed (a i))
    (hb : ∀ i, signed (b i)) : cross4 z a b = 4*pay z (byBlock a b) := by
  simp only [cross4,pay,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  have he : cmp (byBlock a b) i j = (b i-b j)/2+(b i+b j)*(a j-a i)/4 :=
    block_identity (ha i) (hb i) (ha j) (hb j)
  rw [he];ring

theorem group_size {a b : V → ℝ} (ha : ∀ i, signed (a i))
    (hb : ∀ i, signed (b i)) (i : V) :
    (4*((grp (byBlock a b) (byBlock a b i)).card:ℝ) - num V)^2 ≤ 3 * bias a b := by
  have eq : 4*((grp (byBlock a b) (byBlock a b i)).card:ℝ) = num V +
      a i * (∑ j, a j) + b i * (∑ j, b j) + (a i * b i) * (∑ j, a j*b j) := by
    rw [show num V = ∑ _ : V,(1:ℝ) by simp [num],mul_comm (4:ℝ),← nsmul_eq_mul,← sum_const,grp,sum_filter]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro j _
    change (if block (a j) (b j) = block (a i) (b i) then (4:ℝ) else 0) = _
    rw [← group_identity (ha j) (hb j) (ha i) (hb i)];ring
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  rw [eq]
  have h := aux (a i * ∑ j, a j) (b i * ∑ j, b j) (a i * b i * ∑ j, a j*b j)
  have hs {x : ℝ} (hx : signed x) : x^2=1 := by rw [← sq_abs,signed_abs hx,one_pow]
  simp only [mul_pow,hs (ha i),hs (hb i),one_mul] at h
  unfold bias
  linarith only [h]

theorem group_sum (u : V → ℝ) (w : Mat V) :
    (∑ t ∈ univ.image u, ∑ i ∈ grp u t, ∑ j ∈ grp u t, w i j) =
      ∑ i, ∑ j, if u i = u j then w i j else 0 := by
  simp only [grp,sum_filter]
  conv_lhs =>
    rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_ite_eq_of_mem _ _ _ (mem_image_of_mem u (mem_univ i))]
  simp only [eq_comm]

omit [Fintype V] in
theorem rest_sum (s : Finset V) (w : Mat V) :
    (∑ i : s, ∑ j : s, w i.val j.val) = ∑ i ∈ s, ∑ j ∈ s, w i j := by
  rw [← sum_coe_sort s (fun i => ∑ j ∈ s, w i j)]
  apply sum_congr rfl
  intro i _
  exact sum_coe_sort s (w i.val)

theorem inside_is_sum (z : Mat V) {a b : V → ℝ} (ha : ∀ i, signed (a i))
    (hb : ∀ i, signed (b i)) :
    ins4 z a b = 4*∑ t ∈ univ.image (byBlock a b), total (rest (grp (byBlock a b) t) z) := by
  have h (s : Finset V) : total (rest s z) = ∑ i ∈ s, ∑ j ∈ s, |z i j| := by
    exact rest_sum s (fun i j => |z i j|)
  simp_rw [h]
  rw [group_sum _ (fun i j => |z i j|)]
  simp only [ins4,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [group_identity (ha i) (hb i) (ha j) (hb j)]
  unfold byBlock
  split <;> ring


theorem join_groups {z : Mat V} {B : ℝ} (hc : Cap z B) (u : V → ℝ)
    (hsep : ∀ i j, u i < u j → u i + 1 ≤ u j)
    (f : ∀ t, ↥(grp u t) → ℝ) :
    pay z u + ∑ t ∈ univ.image u, pay (rest (grp u t) z) (f t) ≤ B := by
  let g (i : V) := f (u i) ⟨i,by simp [grp]⟩
  have hg (t : ℝ) (i : ↥(grp u t)) : g i.val = f t i := by
    obtain ⟨i,hi⟩ := i
    obtain ⟨_,rfl⟩ := mem_filter.mp hi
    rfl
  let L := 1+2*∑ i, |g i|
  have hl (i j) (h : u i < u j) : L*u i + g i < L*u j + g j := by
    have h0 : 0 < L := by unfold L; positivity
    have hh := mul_le_mul_of_nonneg_left (hsep i j h) h0.le
    have h1 (v) : |g v| ≤ ∑ t, |g t| := single_le_sum (f := fun t => |g t|)
      (fun _ _ => abs_nonneg _) (mem_univ v)
    unfold L at *
    linarith [h1 i,h1 j,le_abs_self (g i),neg_le_abs (g j)]
  let F := fun i => L*u i + g i
  have hp (t : ℝ) : pay (rest (grp u t) z) (f t) =
      ∑ i ∈ grp u t, ∑ j ∈ grp u t, z i j * cmp g i j := by
    rw [← rest_sum _ (fun i j => z i j * cmp g i j)]
    simp only [pay,rest,cmp,hg]
  apply le_trans _ (hc F)
  simp_rw [hp]
  rw [group_sum _ (fun i j => z i j * cmp g i j),pay,pay,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy (u i) (u j) with h|h|h
  · simp [cmp,h,h.ne,F,hl i j h]
  · simp [cmp,h,F]
  · simp [cmp,h,h.ne',h.not_gt,F,hl j i h,(hl j i h).not_gt]

theorem group_cap {z : Mat V} {B b n : ℝ} (hz : Anti z) (hc : Cap z B) (hw : Win b n)
    {a d : V → ℝ} (ha : ∀ i, signed (a i)) (hd : ∀ i, signed (d i))
    {g : ℝ} (_hg : 0 < g)
    (hsize : ∀ i, let m := ((grp (byBlock a d) (byBlock a d i)).card:ℝ)
                  n ≤ m ∧ 0 < m ∧ g*Real.sqrt m ≤ b) :
    cross4 z a d + g*ins4 z a d ≤ 4*B := by
  let u := byBlock a d
  have he (t : ℝ) : ∃ f : ↥(grp u t) → ℝ,
      g * total (rest (grp u t) z) ≤ pay (rest (grp u t) z) f := by
    by_cases ht : t ∈ univ.image u
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      obtain ⟨h1,h2,h3⟩ := hsize i
      let w := rest (grp u (u i)) z
      have hn : num ↥(grp u (u i)) = ((grp u (u i)).card:ℝ) := by simp [num]
      obtain ⟨f,hf⟩ := hw (le_trans h1 hn.ge) w (fun j k => hz j.val k.val)
      refine ⟨f,?_⟩
      rw [hn] at hf
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos h2)
      have ht : 0 ≤ total w := by unfold total;positivity
      have hx := mul_le_mul_of_nonneg_right h3 ht
      change Real.sqrt ((grp u (u i)).card:ℝ) * (g * total w) ≤ Real.sqrt ((grp u (u i)).card:ℝ) * pay w f
      nlinarith only [hf,hx]
    · have h0 : grp u t = ∅ := by
        ext i
        simp only [grp,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        exact fun h => ht (mem_image.mpr ⟨i,mem_univ _,h⟩)
      refine ⟨fun _ => 0,?_⟩
      have hi : IsEmpty ↥(grp u t) := ⟨fun x => (notMem_empty x.val) (h0 ▸ x.property)⟩
      simp only [total,pay,Fintype.sum_empty,mul_zero,le_refl]
  choose f hf using he
  have hsep (i j : V) : u i < u j → u i + 1 ≤ u j := by
    unfold u byBlock
    rcases ha i with hi|hi <;> rcases ha j with hj|hj <;>
      rcases hd i with di|di <;> rcases hd j with dj|dj <;> norm_num [block,hi,hj,di,dj]
  have hs := join_groups hc u hsep f
  have hle := sum_le_sum (s := univ.image u) (fun t _ => hf t)
  rw [← mul_sum] at hle
  rw [cross_is_pay _ ha hd,inside_is_sum _ ha hd]
  unfold u at *
  linarith only [hs,hle]


theorem group_numbers {m N n g b δ : ℝ}
    (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hN : 8*N ≤ n)
    (hb : 0 < b) (_hg : 0 < g) (h : g^2*(1+δ) ≤ 4*b^2)
    (hm : (4*m - n)^2 ≤ δ^2*n^2) :
    N ≤ m ∧ 0 < m ∧ g/Real.sqrt n*Real.sqrt m ≤ b := by
  have ht : |4*m-n| ≤ δ*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs,mul_pow]
  have hh := abs_le.mp ht
  have hm' : n/8 ≤ m := by nlinarith
  have hm0 : 0 < m := by linarith
  refine ⟨by linarith,hm0,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hm0.le,Real.sq_sqrt hn.le]
  nlinarith only [mul_le_mul_of_nonneg_left hh.2 (sq_nonneg g),mul_le_mul_of_nonneg_right h hn.le]

theorem gain_cap {z : Mat V} {B b N δ g T p : ℝ}
    (hz : Anti z) (hc : Cap z B) (hw : Win b N) (hn : 0 < num V)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hN : 8*N ≤ num V)
    (hb : 0 < b) (hg : 0 < g) (h : g^2*(1+δ) ≤ 4*b^2)
    (hm : total z ≤ T * num V * Real.sqrt (num V)) (hp : 0 < p) (hp' : 12*g*T ≤ δ^2*p)
    (a d : V → ℝ) (ha : ∀ i, signed (a i)) (hu : ∀ i, signed (d i)) :
    gain z (g/Real.sqrt (num V)) (p/num V) a d ≤ 4*B := by
  have hsq := Real.sqrt_pos_of_pos hn
  unfold gain
  by_cases hf : 3 * bias a d ≤ δ^2*(num V)^2
  · apply (sub_le_self _ (by unfold bias; positivity)).trans
    exact group_cap hz hc hw ha hu (by positivity) (fun i =>
      group_numbers hn hd hd' hN hb hg h ((group_size ha hu i).trans hf))
  have hl : ins4 z a d ≤ 4 * total z := by
    simp only [ins4,total,mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [group_identity (ha i) (hu i) (ha j) (hu j)]
    split <;> nlinarith [abs_nonneg (z i j)]
  have hi : g/Real.sqrt (num V) * ins4 z a d ≤ 4*g*T*num V := by
    apply (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0:ℝ)≤4))) (by positivity : 0 ≤ g/Real.sqrt (num V))).trans
    exact le_of_eq (by field_simp)
  have hj : 4*g*T*num V ≤ p/num V*bias a d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right hp' (sq_nonneg (num V)),
      mul_le_mul_of_nonneg_left (not_le.mp hf).le hp.le]
  rw [cross_is_pay _ ha hu]
  linarith only [hi,hj,hc (byBlock a d)]

end Certificate