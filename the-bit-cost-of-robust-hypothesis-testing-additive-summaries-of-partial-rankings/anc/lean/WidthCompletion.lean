import ProjectedWidth
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {k n : ℕ} {E : Type} [Fintype E]


theorem strict_order (f : Fin k → ℝ) (hf : Function.Injective f) :
    ∃ p : Perm k, ∀ i j, order p i j = cmp f i j := by
  let U := univ.image f
  have hu : U.card = k := (card_image_of_injective univ hf).trans (card_fin _)
  let g := fun i => (⟨f i,mem_image_of_mem f (mem_univ i)⟩ : U)
  let e := U.orderIsoOfFin hu
  have hi : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hp := (Fintype.bijective_iff_injective_and_card (fun i => e.symm (g i))).mpr
    ⟨e.symm.injective.comp hi,rfl⟩
  let p := Equiv.ofBijective _ hp
  have hh (i j : Fin k) : p i < p j ↔ f i < f j :=
    e.symm.lt_iff_lt
  refine ⟨p,fun i j => ?_⟩
  simp only [order,cmp,hh]

theorem two_orders (f : Fin k → ℝ) :
    ∃ p q : Perm k, ∀ i j, order p i j + order q i j = 2 * cmp f i j := by
  let v := fun i : Fin k => (i.val:ℝ)
  have hi : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨a,ha,ha'⟩ := refine_order f v hi
  obtain ⟨b,hb,hb'⟩ := refine_order f (-v) (fun _ _ h => hi (neg_injective h))
  obtain ⟨p,hp⟩ := strict_order a ha
  obtain ⟨q,hq⟩ := strict_order b hb
  exact ⟨p,q,fun i j => by rw [hp,hq,ha',hb',opposite_tie]⟩

theorem full_edges {l r : E → Fin k} (hs : Simple l r) (hc : Fintype.card E = k.choose 2)
    (f : Fin k → Fin k → ℝ) (hz : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ e, (f (l e) (r e) + f (r e) (l e)) := by
  let g : (E ⊕ E) ⊕ Fin k → Fin k × Fin k :=
    Sum.elim (Sum.elim (fun e => (l e,r e)) (fun e => (r e,l e))) (fun i => (i,i))
  have hi : Function.Injective g := by
    rintro ((e|e)|i) ((u|u)|j) h <;> simp [g] at h ⊢
    · exact hs.unique _ _ h.1 h.2
    · exact (hs.directed e u h.1 h.2).elim
    · exact (hs.distinct e (h.1.trans h.2.symm)).elim
    · exact (hs.directed e u h.2 h.1).elim
    · exact hs.unique _ _ h.2 h.1
    · exact (hs.distinct e (h.2.trans h.1.symm)).elim
    · exact (hs.distinct u (h.1.symm.trans h.2)).elim
    · exact (hs.distinct u (h.2.symm.trans h.1)).elim
    · exact h
  have he : Fintype.card ((E ⊕ E) ⊕ Fin k) = Fintype.card (Fin k × Fin k) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hc,Nat.choose_two_right,
      ← two_mul,Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
    cases k <;> simp
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,he⟩)
  have h := e.sum_comp (fun t => f t.1 t.2)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simpa [e,g,hz,sum_add_distrib] using h.symm

theorem row_zero (p : Perm k) (i : Fin k) : ∑ j, projected p i j = 0 := by
  have h : ∑ j, ((p j).val:ℝ) = (k:ℝ)*(k-1:ℝ)/2 := by
    have he : (∑ i, ∑ j, order p i j) = -(∑ i, ∑ j, order p i j) := by
      conv_rhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      exact order_anti p i j
    simp_rw [divergence] at he
    rw [sum_sub_distrib,sum_const,card_fin,nsmul_eq_mul,← mul_sum] at he
    linarith only [he]
  unfold projected
  rw [sum_add_distrib,divergence,← sum_div,← mul_sum,sum_sub_distrib,h,sum_const,
    card_fin,nsmul_eq_mul]
  have hp : (0:ℝ) < k := by exact_mod_cast i.pos
  field_simp
  ring


theorem vec_grad {l r : E → Fin k} (hs : Simple l r) (hc : Fintype.card E = k.choose 2)
    (p : Perm k) (g : Fin k → ℝ) :
    pairing (vecOrder l r p) (fun e => g (l e) - g (r e)) = 0 := by
  have h := full_edges hs hc (fun i j => g i * projected p i j)
    (fun i => by have ht := projected_anti p i i;rw [show projected p i i = 0 by linarith,mul_zero])
  simp only [← mul_sum,row_zero,mul_zero,sum_const_zero] at h
  rw [pair_eq,h]
  apply sum_congr rfl
  intro e _
  rw [projected_anti p (r e) (l e)]
  unfold vecOrder
  ring

variable {I K : Type} [Fintype I] {D : Instance I E K} {l r : E → Fin k}

/-- Weak comparison orders and the correction supplied by the free table. -/
def Ranked (D : Instance I E K) (l r : E → Fin k) : Prop :=
  ∀ i, ∃ f g : Fin k → ℝ, ∀ e,
    col D.R i e = cmp f (l e) (r e) + (g (l e) - g (r e))

theorem two_completions (G : GraphModel D l r) (hs : Simple l r) (hr : Ranked D l r) (i : I) :
    ∃ p q : Perm k, col D.R i = (1/2:ℝ) • (vecOrder l r p + vecOrder l r q) := by
  obtain ⟨f,g,hfg⟩ := hr i
  obtain ⟨p,q,hpq⟩ := two_orders f
  let v := fun j => g j - (((p j).val:ℝ) + (q j).val)/k
  let y := fun e => v (l e) - v (r e)
  have he : col D.R i - (1/2:ℝ) • (vecOrder l r p + vecOrder l r q) = y := by
    ext e
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,hfg,vecOrder,
      projected,v,y]
    have hh := hpq (l e) (r e)
    simp only [div_eq_mul_inv]
    linarith only [hh]
  have hc : Fintype.card E = k.choose 2 := by simpa using G.edges
  have h0 : pairing (col D.R i) y = 0 :=
    annihilate l r G.root _ (by rw [← G.cycles]; exact D.cyclic i) v
  have hp : pairing (vecOrder l r p) y = 0 := vec_grad hs hc p v
  have hq : pairing (vecOrder l r q) y = 0 := vec_grad hs hc q v
  have ht : ∑ e, (y e)^2 = 0 := by
    rw [pair_eq] at h0 hp hq
    calc
      _ = ∑ e, (col D.R i e*y e - (1/2:ℝ)*(vecOrder l r p e*y e + vecOrder l r q e*y e)) := by
        apply sum_congr rfl
        intro e _
        have ha := congrFun he e
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply] at ha
        linarith only [congrArg (fun t => t * y e) ha]
      _ = _ := by rw [sum_sub_distrib,← mul_sum,sum_add_distrib,h0,hp,hq];ring
  refine ⟨p,q,sub_eq_zero.mp (he.trans ?_)⟩
  ext e
  have h := single_le_sum (f := fun e => (y e)^2) (fun _ _ => sq_nonneg _) (mem_univ e)
  simpa using (sq_eq_zero_iff.mp (le_antisymm (h.trans_eq ht) (sq_nonneg _)))

theorem max_target (G : GraphModel D l r) (hs : Simple l r) (hr : Ranked D l r)
    (idx : E ≃ Fin n) (x : Cube n) : targetOK D (signs idx x) (maxOrder idx l r x) := by
  intro i
  obtain ⟨p,q,h⟩ := two_completions G hs hr i
  rw [h,map_smul,map_add,smul_eq_mul]
  have hp := abs_le.mp (order_abs_le idx l r x p)
  have hq := abs_le.mp (order_abs_le idx l r x q)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms max_target

end Wd
end Certificate