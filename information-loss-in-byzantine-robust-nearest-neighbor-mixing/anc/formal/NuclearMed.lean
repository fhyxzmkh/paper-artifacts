import IsoExact
open Matrix Finset
noncomputable section
namespace NNM

variable {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι]
lemma nuc_zero : nuclear (0 : Sq I) = 0 :=
  best_unique ⟨⟨0,zero_sq,by simp [gain]⟩,by intros; simp [gain]⟩

lemma nuc_pos (X : Sq I) (ne : X ≠ 0) : 0 < nuclear X := by
  classical
  by_contra! bad
  apply ne
  ext i j
  let A : Sq I := Matrix.of fun k l => if k=i ∧ l=j then 1 else 0
  have ok : A ∈ ballSq I := by
    intro v
    have eq (k : I) : (A *ᵥ v) k = if k=i then v j else 0 := by
      by_cases e : k=i <;> simp [A,mulVec,dotProduct,e]
    simp only [eq,ite_pow,zero_pow (by norm_num : 2 ≠ 0),sum_ite_eq',mem_univ,ite_true]
    exact single_le_sum (f:=fun l => v l ^ 2) (fun l _ => sq_nonneg _) (mem_univ j)
  have neg : -A ∈ ballSq I := fun v => by simpa [neg_mulVec] using ok v
  have eq : gain X A = X i j := by
    unfold gain
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [A]
    · intro k _ h; simp [A,h]
  have a := nuclear_gain X A ok
  have b := nuclear_gain X _ neg
  rw [gain_flip] at b
  rw [Matrix.zero_apply]
  linarith

lemma nuc_reverse (X Y Z : Sq I) : nuclear (X-Y) - nuclear (Z-Y) ≤ nuclear (X-Z) := by
  obtain ⟨A,h,e⟩ := (best_exists (X-Y)).choose_spec.2.1
  change gain _ _ = nuclear (X-Y) at e
  have a := nuclear_gain (X-Z) A h
  have b := nuclear_gain (Z-Y) A h
  rw [gain_diff] at a b e
  linarith

theorem majority_medoid (H : Finset ι) (Y : ι → Sq I) (M Z : Sq I)
    (maj : Hᶜ.card < H.card) (same : ∀ i ∈ H, Y i = M)
    (opt : ∀ j, ∑ i, nuclear (Y i-Z) ≤ ∑ i, nuclear (Y i-Y j)) : Z=M := by
  by_contra ne
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt maj)
  have eq (i : ι) (hi : i ∈ H) : nuclear (Y i-Z)-nuclear (Y i-M) = nuclear (M-Z) := by
    rw [same i hi,sub_self,nuc_zero,sub_zero]
  have g := opt j
  rw [same j hj,←sub_nonpos,←sum_sub_distrib,←sum_add_sum_compl H,
    sum_congr rfl eq,sum_const,nsmul_eq_mul] at g
  have neg : nuclear (Z-M) ≤ nuclear (M-Z) := by
    obtain ⟨A,h,e⟩ := (best_exists (Z-M)).choose_spec.2.1
    have m : -A ∈ ballSq I := fun v => by simpa [neg_mulVec] using h v
    have k := nuclear_gain (M-Z) _ m
    rw [gain_flip,gain_diff] at k
    change gain _ _ = nuclear (Z-M) at e
    rw [gain_diff] at e
    linarith
  have v := sum_le_sum (s:=Hᶜ) (fun i _ => show -nuclear (M-Z) ≤
    nuclear (Y i-Z)-nuclear (Y i-M) by linarith [nuc_reverse (Y i) Z M,nuc_reverse (Y i) M Z])
  rw [sum_const,nsmul_eq_mul] at v
  have c : (Hᶜ.card:ℝ) < H.card := by exact_mod_cast maj
  nlinarith [mul_pos (sub_pos.mpr c) (nuc_pos (M-Z) (sub_ne_zero.mpr (Ne.symm ne)))]
end NNM
