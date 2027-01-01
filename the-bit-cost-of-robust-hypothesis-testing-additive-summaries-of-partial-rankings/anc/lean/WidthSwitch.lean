import WidthBridge
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {J Ω A B : Type} [Fintype J] [Nonempty J] [Fintype Ω] [Fintype A] [Fintype B]
def part (u : J → ℝ) := ∑ j, Real.exp (u j)
def prob (u : J → ℝ) (j : J) := Real.exp (u j) / part u

theorem part_pos (u : J → ℝ) : 0 < part u :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
theorem prob_pos (u : J → ℝ) (j : J) : 0 < prob u j :=
  div_pos (Real.exp_pos _) (part_pos _)
theorem prob_sum (u : J → ℝ) : ∑ j, prob u j = 1 := by
  unfold prob;rw [← sum_div];exact div_self (part_pos u).ne'

theorem prob_compare {u v : J → ℝ} {L : ℝ} (h : ∀ i, |u i-v i| ≤ L) (i : J) :
    prob v i ≤ Real.exp (2*L) * prob u i := by
  have hv : Real.exp (v i) ≤ Real.exp L * Real.exp (u i) := by
    rw [← Real.exp_add,Real.exp_le_exp];linarith [(abs_le.mp (h i)).1]
  have hu : part u ≤ Real.exp L * part v := by
    unfold part
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← Real.exp_add,Real.exp_le_exp];linarith [(abs_le.mp (h j)).2]
  rw [prob,prob,← mul_div_assoc,div_le_div_iff₀ (part_pos _) (part_pos _),two_mul,Real.exp_add]
  apply (mul_le_mul hv hu (part_pos u).le (by positivity)).trans
  exact le_of_eq (by ring)

theorem cmp_pair {u v d : J → ℝ} {c L : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, u i-v i = c*d i) (hs : ∀ i, |u i-v i| ≤ L) (i j : J) :
    c * (prob u i*prob u j*(d i-d j)^2) ≤
      Real.exp (2*L) * ((prob u i*prob v j-prob u j*prob v i)*(d i-d j)) ∧
    (prob u i*prob v j-prob u j*prob v i)*(d i-d j) ≤
      Real.exp (2*L) * c * (prob u i*prob u j*(d i-d j)^2) := by
  have h1 (a b : J) : prob u b*prob v a*(1+c*(d a-d b)) ≤ prob u a*prob v b := by
    have he : prob u b*prob v a * Real.exp (c*(d a-d b)) = prob u a*prob v b := by
      rw [show c*(d a-d b) = (u a+v b)-(u b+v a) by linarith [h a,h b],
        Real.exp_sub,Real.exp_add,Real.exp_add]
      unfold prob
      have hp := part_pos u
      have hq := part_pos v
      field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by rw [add_comm];exact Real.add_one_le_exp _)
      (mul_pos (prob_pos _ _) (prob_pos _ _)).le
  have aux (a b : J) (hab : d b ≤ d a) :
      c*(prob u a*prob u b*(d a-d b)^2) ≤
        Real.exp (2*L)*((prob u a*prob v b-prob u b*prob v a)*(d a-d b)) ∧
      (prob u a*prob v b-prob u b*prob v a)*(d a-d b) ≤
        Real.exp (2*L)*c*(prob u a*prob u b*(d a-d b)^2) := by
    have hd := sub_nonneg.mpr hab
    have hl := prob_compare (u:=v) (v:=u) (L:=L) (fun i => by rw [abs_sub_comm];exact hs i) a
    have hh := prob_compare hs b
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hl
        (mul_nonneg (mul_nonneg hc (prob_pos u b).le) (sq_nonneg (d a-d b))),
        mul_le_mul_of_nonneg_right (h1 a b) (mul_nonneg (Real.exp_pos (2*L)).le hd)]
    · linarith only [mul_le_mul_of_nonneg_right hh
        (mul_nonneg (mul_nonneg hc (prob_pos u a).le) (sq_nonneg (d a-d b))),
        mul_le_mul_of_nonneg_right (h1 b a) hd]
  rcases le_total (d j) (d i) with hle|hle
  · exact aux i j hle
  obtain ⟨ha,hb⟩ := aux j i hle
  constructor <;> linarith only [ha,hb]

def energy (p : J → ℝ) (d : J → ℝ) := ∑ i, ∑ j, p i*p j*(d i-d j)^2

theorem cmp_avg {u v d : J → ℝ} {c L : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, u i-v i = c*d i) (hs : ∀ i, |u i-v i| ≤ L) :
    c * energy (prob u) d ≤ Real.exp (2*L) * (2*∑ i, (prob u i-prob v i)*d i) ∧
    2*(∑ i, (prob u i-prob v i)*d i) ≤ Real.exp (2*L)*c*energy (prob u) d := by
  have he : 2*(∑ i, (prob u i-prob v i)*d i) =
      ∑ i, ∑ j, (prob u i*prob v j-prob u j*prob v i)*(d i-d j) := by
    let f := fun i j => (prob u i*prob v j-prob u j*prob v i)*d i
    have ha : ∑ i, ∑ j, f i j = ∑ i, (prob u i-prob v i)*d i := by
      apply sum_congr rfl;intro i _
      simp only [f,← sum_mul,sum_sub_distrib,← mul_sum,prob_sum,mul_one,one_mul]
    rw [two_mul,← ha]
    conv_lhs => rhs;rw [sum_comm]
    simp only [← sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    unfold f;ring
  rw [he]
  simp only [energy,mul_sum]
  constructor
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => (cmp_pair hc h hs i j).1
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => (cmp_pair hc h hs i j).2


structure Moves (X : Ω → J → ℝ) (A : Type) [Fintype A] (D : ℝ) where
  step : A → Ω → Ω
  inv : ∀ a, Function.Involutive (step a)
  drift : ∀ x i, (∑ a, (X x i-X (step a x) i)) = D*X x i

variable {X Y U : Ω → J → ℝ} {D : ℝ}

def Moves.jump (M : Moves X A D) (x : Ω) (a : A) (i : J) := X x i-X (M.step a x) i
def score (U X : Ω → J → ℝ) := ∑ x, ∑ i, prob (U x) i * X x i
def Moves.power (M : Moves X A D) (U : Ω → J → ℝ) :=
  ∑ x, ∑ a, energy (prob (U x)) (M.jump x a)

omit [Nonempty J] in
theorem by_parts (M : Moves X A D) (U : Ω → J → ℝ) :
    (∑ x, ∑ a, 2 * ∑ i, (prob (U x) i - prob (U (M.step a x)) i) * M.jump x a i)
      = 4*D*score U X := by
  let f := fun x a => ∑ i, prob (U x) i * M.jump x a i
  have he : ∑ x, ∑ a, f x a = D * score U X := by
    unfold score
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold f
    rw [sum_comm,mul_sum]
    apply sum_congr rfl;intro i _
    unfold Moves.jump
    rw [← mul_sum,M.drift];ring
  have hi : ∑ x, ∑ a, f (M.step a x) a = ∑ x, ∑ a, f x a := by
    rw [sum_comm,sum_comm (f := f)]
    apply sum_congr rfl
    intro a _
    exact Equiv.sum_comp (M.inv a).toPerm (fun x => f x a)
  rw [mul_assoc,← he,show (4:ℝ)=2*(1+1) by norm_num,mul_assoc,add_mul,one_mul]
  conv_rhs => arg 2;rhs;rw [← hi]
  simp only [← sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro a _
  unfold f Moves.jump
  simp only [← sum_add_distrib,mul_sum,M.inv a x]
  apply sum_congr rfl; intro i _
  ring

theorem switch_bounds (M : Moves X A D) (U : Ω → J → ℝ) {c L : ℝ} (hc : 0 ≤ c)
    (h : ∀ x a i, U x i - U (M.step a x) i = c*M.jump x a i)
    (hs : ∀ x a i, |U x i - U (M.step a x) i| ≤ L) :
    c * M.power U ≤ Real.exp (2*L)*(4*D*score U X) ∧
    4*D*score U X ≤ Real.exp (2*L)*c*M.power U := by
  rw [← by_parts M]
  unfold Moves.power
  constructor
  · rw [mul_sum,mul_sum]
    apply sum_le_sum; intro x _
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun a _ => (cmp_avg hc (h x a) (hs x a)).1
  · rw [mul_sum]
    apply sum_le_sum; intro x _
    rw [mul_sum]
    exact sum_le_sum fun a _ => (cmp_avg hc (h x a) (hs x a)).2

def Moves.dist2 (M : Moves X A D) (x : Ω) (i j : J) :=
  ∑ a, (M.jump x a i - M.jump x a j)^2

omit [Nonempty J] in
theorem power_metric (M : Moves X A D) (U : Ω → J → ℝ) :
    M.power U = ∑ x, ∑ i, ∑ j, prob (U x) i * prob (U x) j * M.dist2 x i j := by
  apply sum_congr rfl; intro x _
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  simp only [Moves.dist2,mul_sum]

end Wd
end Certificate