import OrderVariance
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
variable {V : Type} [Fintype V]
abbrev Mat (V : Type) := V → V → ℝ
def Anti (z : Mat V) := ∀ i j, z i j = -z j i
def total (z : Mat V) := ∑ i, ∑ j, |z i j|
def pay (z : Mat V) (f : V → ℝ) := ∑ i, ∑ j, z i j * cmp f i j
def Cap (z : Mat V) (B : ℝ) := ∀ f : V → ℝ, pay z f ≤ B
def lin (z : Mat V) (a : V → ℝ) (i : V) := ∑ j, z i j * a j
def pol (a : ℝ) : ℝ := if a < 0 then -1 else 1

theorem pol_sign (x : ℝ) : signed (pol x) := by unfold pol signed; split <;> simp
theorem pol_mul (x : ℝ) : pol x * x = |x| := by
  unfold pol
  split
  · next h => simp [abs_of_neg h]
  · next h => simp [abs_of_nonneg (le_of_not_gt h)]
theorem signed_abs {x : ℝ} (hx : signed x) : |x| = 1 := by
  rcases hx with rfl|rfl <;> norm_num

omit [Fintype V] in
theorem Anti.diag {z : Mat V} (h : Anti z) (i) : z i i = 0 := by linarith [h i i]

theorem potential_bound {z : Mat V} {B : ℝ} (h : Cap z B) (p : V → ℝ) (hp : ∀ i, signed (p i)) :
    ∑ i, ∑ j, z i j * (p i - p j) ≤ 2 * B := by
  have hh (i j) : p i - p j = 2 * cmp (-p) i j := by
    have hi := hp i
    have hj := hp j
    simp only [cmp,Pi.neg_apply]
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> norm_num [hi,hj]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h (-p)) (by norm_num : (0:ℝ)≤2))
  simp only [hh,pay,mul_sum,mul_left_comm (2:ℝ),le_refl]

omit [Fintype V] in
theorem spin_abs (x : Finset V) (i : V) : |spin x i| = 1 := by
  unfold spin;split <;> norm_num

theorem cap_sign {z : Mat V} {B : ℝ} (hz : Anti z) (h : Cap z B)
    (a b : V → ℝ) (ha : ∀ i, signed (a i)) (hb : ∀ i, signed (b i)) :
    ∑ i, b i * lin z a i ≤ 3 * B := by
  have hs {u v} (hu : signed u) (hv : signed v) : signed (u*v) := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [signed]
  have hn {u} (hu : signed u) : signed (-u) := by rcases hu with rfl|rfl <;> simp [signed]
  have hh : 2 * (pay z (byBlock a b) + pay z (byBlock (-a) (-b))) +
      (∑ i, ∑ j, z i j * (a i*b i - a j*b j)) =
      2 * ∑ i, b i * lin z a i := by
    have h1 : ∀ i j, cmp (byBlock a b) i j = (b i - b j)/2 + (b i + b j)*(a j - a i)/4 :=
      fun i j => block_identity (ha i) (hb i) (ha j) (hb j)
    have h2 : ∀ i j, cmp (byBlock (-a) (-b)) i j =
        (-b i - -b j)/2 + (-b i + -b j)*(-a j - -a i)/4 :=
      fun i j => block_identity (hn (ha i)) (hn (hb i)) (hn (ha j)) (hn (hb j))
    conv_rhs => rw [two_mul]; rhs; unfold lin; simp only [mul_sum]; rw [sum_comm]
    simp only [pay,lin,h1,h2,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hz j i];ring
  have ht := potential_bound h (fun i => a i*b i) (fun i => hs (ha i) (hb i))
  linarith [h (byBlock a b),h (byBlock (-a) (-b))]

theorem cap_box {z : Mat V} {B : ℝ} (hz : Anti z) (h : Cap z B)
    (a : V → ℝ) (ha : ∀ i, |a i| ≤ 1) : ∑ i, |lin z a i| ≤ 3 * B := by
  let b := fun i => pol (lin z a i)
  let c := fun j => pol (∑ i, b i * z i j)
  apply le_trans _ (cap_sign hz h c b (fun _ => pol_sign _) (fun _ => pol_sign _))
  have h1 : ∑ i, |lin z a i| = ∑ i, b i * lin z a i := by simp [b,pol_mul]
  rw [h1]
  simp only [lin,mul_sum,← mul_assoc]
  rw [sum_comm,sum_comm (f := fun i j => b i * z i j * c j)]
  apply sum_le_sum
  intro j _
  rw [← sum_mul,← sum_mul,mul_comm _ (c j)]
  change _ ≤ pol _ * _
  rw [pol_mul]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (ha j))


def rs (w : V → ℝ) (s x : Finset V) := ∑ i ∈ s, spin x i * w i

omit [Fintype V] in
theorem walk_moments (s : Finset V) (w : V → ℝ) :
    (𝔼 x ∈ s.powerset, (rs w s x)^2) = ∑ i ∈ s, w i ^ 2 ∧
    (𝔼 x ∈ s.powerset, (rs w s x)^4) ≤ 3*(∑ i ∈ s, w i ^ 2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [rs]
  | @insert i s hi ih =>
    have hh (x : Finset V) (hx : x ∈ s.powerset) :
        rs w (insert i s) x = rs w s x - w i ∧
        rs w (insert i s) (insert i x) = rs w s x + w i := by
      have hn : i ∉ x := fun h => hi (mem_powerset.mp hx h)
      have hf : rs w s (insert i x) = rs w s x :=
        sum_congr rfl fun j hj => by simp [spin,ne_of_mem_of_not_mem hj hi]
      unfold rs at *
      rw [sum_insert hi,sum_insert hi,hf,show spin x i = -1 by simp [spin,hn],
        show spin (insert i x) i = 1 by simp [spin]]
      constructor <;> ring
    have hp : s.powerset.Nonempty := by simp
    rw [sum_insert hi]
    constructor
    · rw [avg_split hi,← expect_add_distrib]
      have he : (𝔼 x ∈ s.powerset,
          ((rs w (insert i s) x)^2 + (rs w (insert i s) (insert i x))^2)) =
          𝔼 x ∈ s.powerset, (2 * (rs w s x)^2 + 2 * (w i)^2) := by
        apply expect_congr rfl
        intro x hx; rw [(hh x hx).1,(hh x hx).2];ring
      rw [he,expect_add_distrib,← mul_expect,expect_const hp,ih.1]
      ring
    · rw [avg_split hi,← expect_add_distrib]
      have he : (𝔼 x ∈ s.powerset,
          ((rs w (insert i s) x)^4 + (rs w (insert i s) (insert i x))^4)) =
          𝔼 x ∈ s.powerset, (2 * (rs w s x)^4 + 12*(w i)^2 * (rs w s x)^2 + 2 * (w i)^4) := by
        apply expect_congr rfl
        intro x hx; rw [(hh x hx).1,(hh x hx).2];ring
      rw [he,expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,expect_const hp,ih.1]
      nlinarith only [ih.2,show 0 ≤ (w i)^4 by positivity]


theorem walk_rms (w : V → ℝ) :
    Real.sqrt (∑ i, w i ^ 2) ≤ 3 * (𝔼 x, |∑ i, spin x i * w i|) := by
  obtain ⟨h2,h4⟩ := walk_moments univ w
  have hp : (univ : Finset V).powerset = univ := by ext; simp
  rw [hp] at h2 h4
  let d := Real.sqrt (∑ i, w i ^ 2)
  have hd : d^2 = ∑ i, w i ^ 2 := Real.sq_sqrt (by positivity)
  have hh (a : ℝ) : 5*d^2*a^2 ≤ 6*d^3*|a| + a^4 := by
    have hu : 0 ≤ |a| * (|a|-d)^2*(|a|+2*d) := by unfold d;positivity
    have he : |a|^4 = a^4 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs]
    have hv : 0 ≤ |a| * (|a|-2*d)^2*(|a|+4*d) := by unfold d;positivity
    nlinarith only [hu,hv,he,congrArg (fun x => d^2*x) (sq_abs a),
      show 0 ≤ d^3 * |a| by unfold d; positivity]

  have h := expect_le_expect (s := univ) (fun x _ => hh (rs w univ x))
  rw [expect_add_distrib,← mul_expect,← mul_expect,h2] at h
  rw [← hd] at h4 h
  change d ≤ 3 * (𝔼 x, |rs w univ x|)
  rcases (Real.sqrt_nonneg (∑ i, w i ^ 2)).eq_or_lt with hz|hz
  · change 0 = d at hz
    rw [← hz]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => abs_nonneg _)
  have hd' : 0 < d := hz
  apply le_of_mul_le_mul_left _ (show 0 < d^3 by positivity)
  linarith only [h4,h]

theorem cap_rms {z : Mat V} {B : ℝ} (hz : Anti z) (h : Cap z B) :
    ∑ i, Real.sqrt (∑ j, z i j ^ 2) ≤ 9 * B := by
  have ha := sum_le_sum (s := univ) (fun i _ => walk_rms (z i))
  rw [← mul_sum,← expect_sum_comm] at ha
  have hb (x : Finset V) : ∑ i, |∑ j, spin x j * z i j| ≤ 3 * B := by
    simp only [mul_comm (spin x _)]
    exact cap_box hz h (spin x) (fun i => (spin_abs x i).le)
  have he := expect_le_expect (s := univ) (fun x _ => hb x)
  rw [Fintype.expect_const] at he
  linarith only [ha,he]

end Certificate