import Basic
open Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- A, D are the two honest clusters, U is corrupt. The complement
-- of each of A,D has size at most h. No ordering among ties is needed.
def Closest (d : ι → ι → ℝ) (i : ι) (S : Finset ι) :=
   ∀ j ∈ S, ∀ k, k ∉ S → d i j ≤ d i k

omit [Fintype ι] in
theorem force_set {d : ι → ι → ℝ} {i k : ι} {S T : Finset ι}
    (rule : Closest d i S) (size : T.card ≤ S.card) (mem : k ∈ T)
    (sep : ∀ j, j ∉ T → d i k < d i j) : k ∈ S := by
  by_contra miss
  have sub : S ⊆ T := fun j hj => by
    by_contra hj'
    exact (sep j hj').not_ge (rule j hj k miss)
  have eq := eq_of_subset_of_card_le sub size
  exact miss (eq.symm ▸ mem)

theorem include_U (A D U : Finset ι) (d : ι → ι → ℝ) (S : ι → Finset ι)
    (cover : ∀ i, i ∈ A ∨ i ∈ D ∨ i ∈ U)
    (disj : ∀ k ∈ U, k ∉ D ∧ k ∉ A)
    (sa : ∀ i, Aᶜ.card ≤ (S i).card) (sd : ∀ i, Dᶜ.card ≤ (S i).card)
    (su : ∀ i, U.card ≤ (S i).card)
    (ad : ∀ i ∈ A, ∀ k ∈ U, ∀ j ∈ D, d i k < d i j)
    (da : ∀ i ∈ D, ∀ k ∈ U, ∀ j ∈ A, d i k < d i j)
    (uu : ∀ i ∈ U, ∀ k ∈ U, ∀ j, j ∉ U → d i k < d i j)
    (nearest : ∀ i, Closest d i (S i)) : ∀ i, U ⊆ S i := by
  intro i k hk
  rcases cover i with hi|hi|hi
  · exact force_set (nearest i) (sd i) (mem_compl.mpr (disj k hk).1)
      (fun j hj => ad i hi k hk j (by simpa using hj))
  · exact force_set (nearest i) (sa i) (mem_compl.mpr (disj k hk).2)
      (fun j hj => da i hi k hk j (by simpa using hj))
  · exact force_set (nearest i) (su i) hk (uu i hi k hk)

def sig (U : Finset ι) (a b : ℝ) (i : ι) := a - if i ∈ U then b else 0
omit [Fintype ι] in
theorem cancel (U S : Finset ι) (a b : ℝ) (hu : U ⊆ S)
    (balance : (S.card : ℝ)*a = U.card*b) :
    ∑ i ∈ S, sig U a b i = 0 := by
  have filt : S.filter (fun i => i ∈ U) = U := by ext i; simp only [mem_filter];exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
  simp only [sig,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,filt,balance,sub_self]

-- Arbitrary matrix directions represented by elements of a normed vector space.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def sample (u : ι → ℝ) (B : E) (T : ι → E) (i : ι) := u i • B + T i
omit [Fintype ι] in
theorem mixed_same (U S : Finset ι) (a b : ℝ) (hu : U ⊆ S)
    (balance : (S.card : ℝ)*a = U.card*b) (B : E) (T : ι → E) :
    avg S (sample (sig U a b) B T) = avg S (sample (sig U a b) (-B) T) := by
  simp only [avg,sample,sum_add_distrib,← Finset.sum_smul,cancel U S a b hu balance,zero_smul]

omit [Fintype ι] in
theorem honest_mean (H U : Finset ι) (a b : ℝ) (p : 0 < (H.card : ℝ))
    (dis : ∀ i ∈ H, i ∉ U) (B : E) (T : ι → E) :
    avg H (sample (sig U a b) B T) = a • B + avg H T := by
  have total : ∑ i ∈ H, sig U a b i = (H.card : ℝ)*a := by
    calc
      _ = ∑ _i ∈ H, a := sum_congr rfl (fun i hi => by simp [sig, dis i hi])
      _ = _ := by simp
  simp only [avg,sample,sum_add_distrib,← Finset.sum_smul,total,smul_add,smul_smul]
  rw [←mul_assoc,inv_mul_cancel₀ p.ne',one_mul]

-- Pointwise inequalities add over any finite distribution on decoder outputs.
theorem pair_losses (B C Z : E) (a : ℝ) (ha : 0 ≤ a) :
    2*(a*‖B‖) ≤ ‖Z - (a • B + C)‖ + ‖Z - (a • (-B) + C)‖ ∧
    2*(a*‖B‖)^2 ≤ ‖Z - (a • B + C)‖^2 + ‖Z - (a • (-B) + C)‖^2 := by
  have t := norm_sub_le (Z-(a • B+C)) (Z-(a • (-B)+C))
  have eq : Z-(a • B+C)-(Z-(a • (-B)+C)) = -(2*a) • B := by module
  rw [eq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*a),
      mul_assoc] at t
  exact ⟨t,by nlinarith only [pow_le_pow_left₀ (by positivity) t 2, sq_nonneg (‖Z-(a • B+C)‖ - ‖Z-(a • (-B)+C)‖)]⟩

theorem finite_risk {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (pos : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (l r : Ω → ℝ) (a : ℝ)
    (pair : ∀ i, 2*a ≤ l i + r i) :
    a ≤ max (∑ i, w i * l i) (∑ i, w i * r i) := by
  have e := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (pair i) (pos i))
  simp only [←sum_mul,total,one_mul,mul_add,sum_add_distrib] at e
  linarith [le_max_left (∑ i, w i * l i) (∑ i, w i * r i),
    le_max_right (∑ i, w i * l i) (∑ i, w i * r i)]
end NNM

