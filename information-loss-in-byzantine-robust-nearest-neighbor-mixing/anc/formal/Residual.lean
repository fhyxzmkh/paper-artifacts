import Basic
open Finset
noncomputable section
namespace NNM
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def mix (S : ι → Finset ι) (s : ℝ) (x : ι → E) (i : ι) :=
  s • x i + (1-s) • avg (S i) x

theorem contract (A B : Finset ι) (x : ι → E) (K : ℝ)
    (diam : ∀ i j, ‖x i-x j‖ ≤ K) (eq : A.card = B.card)
    (p : 0 < (A.card : ℝ)) (f : 0 < (Aᶜ.card : ℝ)) :
    (A.card : ℝ)*‖avg A x - avg B x‖ ≤ Aᶜ.card*K := by
  have ec : Aᶜ.card = Bᶜ.card := by rw [card_compl,card_compl,eq]
  have bound (i : ι) : ‖x i - avg Aᶜ x‖ ≤ K := by
    rw [norm_sub_rev]
    apply le_of_mul_le_mul_left _ f
    exact (avg_bound Aᶜ x _ f).trans (by
      simpa using sum_le_card_nsmul Aᶜ (fun j => ‖x j-x i‖) K (fun j _ => diam j i))
  have b := (norm_sum_le Bᶜ (fun i => x i - avg Aᶜ x)).trans
    (sum_le_card_nsmul Bᶜ _ K (fun i _ => bound i))
  rw [sum_sub_distrib,sum_const,←ec,←Nat.cast_smul_eq_nsmul ℝ,scaled_avg _ _ f,nsmul_eq_mul] at b
  have diff : (∑ i ∈ A, x i) - ∑ i ∈ B, x i = (∑ i ∈ Bᶜ, x i) - ∑ i ∈ Aᶜ, x i := by
    rw [sub_eq_sub_iff_add_eq_add, sum_add_sum_compl, add_comm, sum_add_sum_compl]
  rw [←abs_of_pos p,←Real.norm_eq_abs,←norm_smul,smul_sub,scaled_avg A x p,
      eq,scaled_avg B x (eq ▸ p),diff]
  exact b

theorem inverse_bound (S : ι → Finset ι) (x : ι → E) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i j : ι) (diam : ∀ k l, ‖x k-x l‖ ≤ ‖x i-x j‖) (eq : (S i).card = (S j).card)
    (p : 0 < ((S i).card : ℝ)) (f : 0 < ((S i)ᶜ.card : ℝ)) :
    (((S i).card : ℝ)*s - (S i)ᶜ.card*(1-s))*‖x i-x j‖ ≤
    (S i).card * ‖mix S s x i - mix S s x j‖ := by
  have b := contract _ _ x _ diam eq p f
  have u := norm_sub_le (mix S s x i - mix S s x j) ((1-s) • (avg (S i) x-avg (S j) x))
  have e : mix S s x i - mix S s x j - (1-s) • (avg (S i) x-avg (S j) x) =
      s • (x i-x j) := by unfold mix; module
  rw [e,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,
      abs_of_nonneg (sub_nonneg.mpr hs')] at u
  linarith only [mul_le_mul_of_nonneg_left u p.le,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hs')]

theorem injective (S : ι → Finset ι) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (eq : ∀ i j, (S i).card = (S j).card)
    (p : ∀ i, 0 < ((S i).card : ℝ)) (f : ∀ i, 0 < ((S i)ᶜ.card : ℝ))
    (above : ∀ i, ((S i)ᶜ.card : ℝ) < Fintype.card ι * s) :
    Function.Injective (mix S s (E:=E)) := by
  intro x y same
  let z := fun i => x i - y i
  have zero (i : ι) : mix S s z i = 0 := by
    have e : mix S s z i = mix S s x i - mix S s y i := by
      simp only [mix,avg,z,sum_sub_distrib,smul_sub]
      abel
    rw [e,same,sub_self]
  funext k
  obtain ⟨⟨i,j⟩,_,best⟩ := (univ : Finset (ι × ι)).exists_max_image
    (fun u => ‖z u.1-z u.2‖) ⟨(k,k),mem_univ _⟩
  have d := inverse_bound S z s hs hs' i j (fun a b => best (a,b) (mem_univ _)) (eq i j) (p i) (f i)
  rw [zero,zero,sub_self,norm_zero,mul_zero] at d
  have c : ((S i)ᶜ.card : ℝ) + (S i).card = Fintype.card ι := by exact_mod_cast card_compl_add_card (S i)
  have cp : 0 < ((S i).card : ℝ)*s - (S i)ᶜ.card*(1-s) := by
    linarith only [above i,congrArg (fun a : ℝ => a*s) c]
  have constant (l : ι) : z l = z k := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact (show ‖z l-z k‖ ≤ ‖z i-z j‖ from best (l,k) (mem_univ _)).trans
      (nonpos_of_mul_nonpos_right d cp)
  have v : avg (S k) z = z k := by
    unfold avg
    rw [sum_congr rfl (fun l _ => constant l),sum_const,←Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,inv_mul_cancel₀ (p k).ne',one_smul]
  have a := zero k
  rw [mix,v,← add_smul,add_sub_cancel,one_smul] at a
  exact sub_eq_zero.mp a

theorem critical (S : ι → Finset ι) (z : ι → ℝ) (center : ∑ i, z i = 0)
    (i : ι) (omitted : ∀ j ∈ (S i)ᶜ, z j = z i) (p : 0 < ((S i).card : ℝ))
    (s : ℝ) (crit : Fintype.card ι * s = (S i)ᶜ.card) : mix S s z i = 0 := by
  have c : ((S i)ᶜ.card : ℝ) + (S i).card = Fintype.card ι := by exact_mod_cast card_compl_add_card (S i)
  have a := sum_add_sum_compl (S i) z
  rw [sum_congr (s₁:=(S i)ᶜ) rfl omitted,sum_const,nsmul_eq_mul,center] at a
  rw [←c] at crit
  simp only [mix,avg,smul_eq_mul]
  apply mul_left_cancel₀ p.ne'
  rw [mul_zero,mul_add,←mul_assoc _ (1-s),mul_comm _ (1-s),mul_assoc (1-s),mul_inv_cancel_left₀ p.ne']
  linear_combination (1-s)*a + z i*crit

theorem vertex_budget (n f : ℕ) (p : 4 ≤ n) (hf : 3*f ≤ n) :
    f + (n/2+3)/4 ≤ n/2 ∧ f + ((n+1)/2+2)/3 ≤ (n+1)/2 := by omega
end NNM
