import OrderBlocks
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate

variable {V : Type}

def tog (i : V) (s : Finset V) := if i ∈ s then s.erase i else insert i s

theorem mem_tog (i j : V) (s : Finset V) :
    j ∈ tog i s ↔ if j = i then j ∉ s else j ∈ s := by
  unfold tog
  by_cases he : j = i
  · subst j;split <;> simp_all
  · split <;> simp [he]

theorem tog_insert {i j : V} (he : j ≠ i) (s : Finset V) :
    tog j (insert i s) = insert i (tog j s) := by
  ext k
  by_cases hk : k = j
  · simp [hk,mem_tog,he]
  · simp [mem_tog,hk]

theorem avg_split {s : Finset V} {i : V} (hi : i ∉ s) (F : Finset V → ℝ) :
    (𝔼 t ∈ (insert i s).powerset, F t) =
      ((𝔼 t ∈ s.powerset, F t) + (𝔼 t ∈ s.powerset, F (insert i t))) / 2 := by
  simp only [expect_eq_sum_div_card,card_powerset,card_insert_of_notMem hi,sum_powerset_insert hi]
  push_cast
  rw [pow_succ];ring

theorem mean_sq_le (s : Finset V) (hn : s.Nonempty) (f : V → ℝ) :
    (𝔼 x ∈ s, f x)^2 ≤ 𝔼 x ∈ s, f x ^ 2 := by
  let a := 𝔼 x ∈ s, f x
  have h : (𝔼 x ∈ s, (2*a*f x - a^2)) ≤ 𝔼 x ∈ s, f x ^ 2 :=
    by apply expect_le_expect;intro x _; nlinarith [sq_nonneg (f x-a)]
  rw [expect_sub_distrib,← mul_expect,expect_const hn] at h
  unfold a at h
  linarith

theorem cube_variance (s : Finset V) (F : Finset V → ℝ) :
    (𝔼 t ∈ s.powerset, F t ^ 2) ≤ (𝔼 t ∈ s.powerset, F t)^2 +
      ∑ j ∈ s, 𝔼 t ∈ s.powerset, (F t - F (tog j t))^2 := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i s hi ih =>
    let G := fun t => F (insert i t)
    have h1 := ih F
    have h2 := ih G
    have h3 := mean_sq_le s.powerset (by simp) (fun t => F t - G t)
    rw [expect_sub_distrib] at h3
    have h4 : (𝔼 t ∈ (insert i s).powerset, (F t - F (tog i t))^2) =
        𝔼 t ∈ s.powerset, (F t - G t)^2 := by
      rw [avg_split hi]
      have e1 (t : Finset V) (ht : t ∈ s.powerset) :
          (F t - F (tog i t))^2 = (F t - G t)^2 := by
        have he : i ∉ t := fun h => hi (mem_powerset.mp ht h)
        simp [tog,he,G]
      have e2 (t : Finset V) (ht : t ∈ s.powerset) :
          (F (insert i t) - F (tog i (insert i t)))^2 = (F t - G t)^2 := by
        have he : i ∉ t := fun h => hi (mem_powerset.mp ht h)
        simp [tog,erase_insert he,G,sub_sq_comm]
      rw [expect_congr rfl e1,expect_congr rfl e2];ring
    have h5 : (∑ j ∈ s, 𝔼 t ∈ (insert i s).powerset, (F t - F (tog j t))^2) =
        ((∑ j ∈ s, 𝔼 t ∈ s.powerset, (F t - F (tog j t))^2) +
        ∑ j ∈ s, 𝔼 t ∈ s.powerset, (G t - G (tog j t))^2) / 2 := by
      rw [← sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro j hj
      rw [avg_split hi]
      simp only [tog_insert (ne_of_mem_of_not_mem hj hi),G]
    rw [sum_insert hi,h4,h5,avg_split hi,avg_split hi F]
    unfold G at *
    nlinarith only [h1,h2,h3,sq_nonneg ((𝔼 t ∈ s.powerset, F t)-(𝔼 t ∈ s.powerset, F (insert i t)))]


def soft (x : ℝ) := x / (1 + |x|)
def slope (x : ℝ) := 1 / (1 + |x|)^2

theorem soft_abs (x : ℝ) : |soft x| ≤ 1 := by
  unfold soft
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+|x|)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem slope_abs (x : ℝ) : |slope x| ≤ 1 := by
  unfold slope
  rw [abs_of_pos (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [abs_nonneg x])

theorem soft_gain (x : ℝ) : |x| - 1 ≤ soft x * x := by
  rw [soft,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [sq_abs x]

theorem soft_taylor (x y : ℝ) :
    |soft x - soft y - slope x * (x-y)| ≤ 3*(x-y)^2 := by
  have hu : |x*|y| - y*(|x|)| ≤ 2*(x-y)^2 := by
    rw [abs_le]
    rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
    · rw [abs_of_nonpos hx,abs_of_nonpos hy]; constructor <;> nlinarith [sq_nonneg (x-y)]
    · rw [abs_of_nonpos hx,abs_of_nonneg hy]; constructor <;> nlinarith
    · rw [abs_of_nonneg hx,abs_of_nonpos hy]; constructor <;> nlinarith
    · rw [abs_of_nonneg hx,abs_of_nonneg hy]; constructor <;> nlinarith [sq_nonneg (x-y)]
  let d := 1+|x|
  let e := 1+|y|
  have hd : 1 ≤ d := by unfold d; simp
  have he : 1 ≤ e := by unfold e; simp
  have heq : soft x - soft y - slope x * (x-y) =
      ((x*|y|-y*|x|)/(d*e)) + ((x-y)*(|x|-|y|))/(d^2*e) := by
    unfold soft slope d e
    field_simp; ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (by unfold d e;positivity : 0<d*e),
    abs_of_pos (by unfold d e;positivity : 0<d^2*e),abs_mul (x-y)]
  have h1 := div_le_self (abs_nonneg (x*|y|-y*|x|)) (one_le_mul_of_one_le_of_one_le hd he)
  have h2 := div_le_self (show 0 ≤ |x-y| * |(|x|)-(|y|)| by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd (n := 2)) he)
  have h3 := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg (x-y))
  nlinarith only [hu,h1,h2,h3,sq_abs (x-y)]

end Certificate