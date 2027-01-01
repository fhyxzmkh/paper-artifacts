import RankEnergy
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {I K S : Type} [Fintype I] [Fintype S] {D : Instance I E K}
  {l r : E → Fin k} {s : ℝ}

/-- Aggregate the cyclic contrasts *before* averaging over global orders.
All missing directions see the same bounded error vector. -/
theorem order_error (h : RotationData D l r S k s)
    {G : Vec I →ₗ[ℝ] Vec E} (hg : valid D.y G) (p : Perm k) :
    ∃ Y : Vec E, (∀ e, |Y e| ≤ (k-2:ℝ)*s*(s-1)) ∧
    ∀ x ∈ D.W, (∀ v ∈ (table D.M).ker.map G, pairing x v = 0) →
      pairing x Y = (k*((k-s-1)*(k-s-2))) * pairing x (ordVec l r p) := by
  let f (i : Fin k) := ((p i).val:ℝ)
  have hf : Function.Injective f := by
    intro i j h
    exact p.injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  obtain ⟨u,hu,he,ht⟩ := h.rotate f hf
  let c := (k-s-1)*(k-s-2)
  let g := fun i => ∑ v, cmp f i v
  let T := fun e => cmp f (l e) (r e)
  have hT : T = ordVec l r p := by
    ext e
    simp only [T,cmp,f,ordVec,order,Nat.cast_lt,Fin.lt_def]
  have ha : table D.H (∑ t, u t) =
      c • ((k:ℝ) • T - (fun e => g (l e) - g (r e))) := by
    ext e
    rw [map_sum,Finset.sum_apply]
    simp only [he]
    rw [Finset.sum_comm]
    calc
      _ = ∑ v, c * tri f (l e) (r e) v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_mul]
        by_cases hv : v = l e ∨ v = r e
        · rw [tri_endpoint f _ _ _ hv,mul_zero,mul_zero]
        · obtain ⟨hl,hr⟩ := not_or.mp hv
          rw [h.triples e v hl hr]
      _ = _ := by
        simp only [← Finset.mul_sum,tri,Finset.sum_sub_distrib,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul,h.size,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,T,g]
  let z := ∑ t, u t
  refine ⟨table D.H z - G z,fun e => ?_,?_⟩
  · exact (bias_bound hg D.baseline z e).trans ((exposure_sum _ _ _).trans (ht e))
  intro x hx hx'
  have hz : table D.M z = 0 := by simp [z,hu]
  rw [map_sub,hx' (G z) ⟨z,hz,rfl⟩,sub_zero,ha,map_smul,map_sub,map_smul,
      h.balanced x hx g,sub_zero,smul_eq_mul,smul_eq_mul,hT]
  unfold c
  ring

theorem energy_box (U : Submodule ℝ (Vec E)) (Y : Perm k → Vec E)
    {A B : ℝ} (hs : Simple l r)
    (hb : ∀ p e, |Y p e| ≤ B)
    (hc : ∀ x ∈ U, ∀ g : Fin k → ℝ, pairing x (fun e => g (l e) - g (r e)) = 0)
    (hm : ∀ x ∈ U, ∀ p, pairing x (Y p) = A * pairing x (ordVec l r p)) :
    A^2 * finrank ℝ U ≤ 3 * Fintype.card E * B^2 := by
  let n : ℝ := Fintype.card (Perm k)
  have hn : 0 < n := by unfold n; positivity
  have he (x) (hx : x ∈ U) :
      3 * ∑ p, (pairing x (Y p))^2 = n*A^2 * pairing x x := by
    simp only [hm x hx,mul_pow,← mul_sum]
    rw [mul_left_comm,order_moment hs x (hc x hx)]
    unfold n;ring
  have hy (p : Perm k) : pairing (Y p) (Y p) ≤ Fintype.card E * B^2 := by
    rw [pair_eq,← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum;intro e _
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb p e) 2
  have hh := sum_le_sum (s := univ) (fun p _ => hy p)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = n*A^2 * finrank ℝ U := by ring
    _ ≤ _ := sum_energy U Y he
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)
    _ = _ := by unfold n; ring

theorem saving_from_rotations (h : RotationData D l r S k s) (hs : Simple l r) :
    (k*((k-s-1)*(k-s-2)))^2 * ((finrank ℝ D.W - rankCost D.M D.y : ℕ):ℝ) ≤
      3 * Fintype.card E * ((k-2:ℝ)*s*(s-1))^2 := by
  obtain ⟨G,hg,hr⟩ := rank_attained D.M D.y D.nonzero
  rw [stacked,Nat.add_sub_cancel_left] at hr
  obtain ⟨U,hU,hv,hd⟩ := annihilator_size D.W ((table D.M).ker.map G)
  choose Y hb hm using order_error h (G := G) hg
  rw [← hr]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (sq_nonneg _)) ?_
  exact energy_box U Y hs hb (fun x hx => h.balanced x (hU hx))
    (fun x hx p => hm p x (hU hx) (hv x hx))

#print axioms order_error
#print axioms energy_box
#print axioms saving_from_rotations
end Wd
end Certificate