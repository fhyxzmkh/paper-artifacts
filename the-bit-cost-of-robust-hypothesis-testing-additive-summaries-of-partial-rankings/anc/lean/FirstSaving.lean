import SavingScale

open Filter Topology Module
open scoped Classical
noncomputable section
namespace Certificate

variable {I E K V S : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S]

/-- The table, pair differences, unfilled comparison matrix, its residual
modulo the free table, and the space of circulations. -/
structure Instance (I E K : Type) [Fintype I] where
  M : K → I → ℚ
  y : E → Vec I
  H : E → I → ℚ
  R : E → I → ℚ
  W : Submodule ℝ (Vec E)
  nonzero : ∀ e, 0 < mass (y e)
  baseline : noTieBias y (table H)
  residual : ∀ v, table M v = 0 → table H v = table R v
  cyclic : ∀ i, col R i ∈ W

variable (D : Instance I E K)

omit [Fintype E] in
theorem residual_mem (x : Vec I) (hx : table D.M x = 0) : table D.H x ∈ D.W := by
  rw [D.residual x hx, table_expand]
  exact D.W.sum_mem fun i _ => D.W.smul_mem _ (D.cyclic i)

def ExactRank : Prop := rankCost D.M D.y = finrank ℝ D.W ∧
    rationalRank D.M D.y = finrank ℝ D.W

def Saved : Prop := rankCost D.M D.y ≤ rationalRank D.M D.y ∧
    rationalRank D.M D.y < finrank ℝ D.W

def cmp (f : V → ℝ) (i j : V) : ℝ :=
  if f i < f j then 1 else if f j < f i then -1 else 0

def tri (f : V → ℝ) (i j v : V) :=
  cmp f i j - (cmp f i v - cmp f j v)

omit [Fintype V] in
theorem tri_endpoint (f : V → ℝ) (i j v : V) (hv : v = i ∨ v = j) : tri f i j v = 0 := by
  rcases hv with rfl | rfl <;> unfold tri cmp <;> split_ifs <;> linarith

/-- The two inputs on the obstruction side are separated. The first
is a weighted-order inequality on the *whole* vertex set. -/
def WeightedOrders (l r : E → V) (k b : ℝ) : Prop :=
  ∀ x ∈ D.W, ∃ f : V → ℝ, Function.Injective f ∧
    b * mass x ≤ Real.sqrt k * pairing x (fun e => cmp f (l e) (r e))

/-- For a fixed order, U indexes displayed supports. Each contrast is
scaled by its support weight. The coefficients of a fixed visible triple
sum to (d-1)(d-2) after multiplication by K(K-1)(K-2). -/
structure RotationData (l r : E → V) (S : Type) [Fintype S] (k s : ℝ) where
  size : (Fintype.card V:ℝ) = k
  dense : 3 ≤ k - s
  balanced : ∀ x ∈ D.W, ∀ g : V → ℝ, pairing x (fun e => g (l e) - g (r e)) = 0
  weight : S → E → V → ℝ
  triples : ∀ e v, v ≠ l e → v ≠ r e →
    ∑ t, weight t e v = (k-s-1)*(k-s-2)
  rotate : ∀ f : V → ℝ, Function.Injective f → ∃ u : S → Vec I,
    (∀ t, table D.M (u t) = 0) ∧
    (∀ t e, table D.H (u t) e = ∑ v, weight t e v * tri f (l e) (r e) v) ∧
    ∀ e, ∑ t, exposure D.y (u t) e ≤ (k-2)*s*(s-1)

omit [Fintype E] in
theorem exposure_sum (y : E → Vec I) (u : S → Vec I) (e : E) :
    exposure y (∑ t, u t) e ≤ ∑ t, exposure y (u t) e := by
  unfold exposure
  rw [Finset.sum_comm (s := Finset.univ (α := S))]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_apply]
  by_cases h : y e i = 0
  · simp only [h,ite_true]
    exact Finset.abs_sum_le_sum_abs _ _
  · simp [h]


variable {D} {l r : E → V} {k s b : ℝ}

theorem cyclic_contrasts (h : RotationData D l r S k s)
    (hs : 0 ≤ s) (hb : WeightedOrders D l r k b) :
    Contrasts D.M D.y (table D.H) D.W
      (k * ((k-s-1)*(k-s-2)) * b / Real.sqrt k) (k*s^2) := by
  have hd := h.dense
  have hk : 0 < k := by linarith
  have hk' := Real.sqrt_pos_of_pos hk
  let c := (k-s-1)*(k-s-2)
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  intro x hx
  obtain ⟨f,hf,hg⟩ := hb x hx
  obtain ⟨u,hu,he,ht⟩ := h.rotate f hf
  refine ⟨∑ t, u t, by rw [map_sum];simp [hu],?_,?_⟩
  · let g := fun i => ∑ v, cmp f i v
    let T := fun e => cmp f (l e) (r e)
    have ha : table D.H (∑ t, u t) =
        c • (k • T - (fun e => g (l e) - g (r e))) := by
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
    rw [ha,map_smul,map_sub,map_smul,h.balanced x hx g,sub_zero,smul_eq_mul,smul_eq_mul,
      div_mul_eq_mul_div,div_le_iff₀ hk']
    change k*c*b*mass x ≤ c * (k * pairing x T) * Real.sqrt k
    change b * mass x ≤ Real.sqrt k * pairing x T at hg
    nlinarith only [mul_le_mul_of_nonneg_left hg (mul_pos hk hc).le]
  · intro e
    apply (exposure_sum _ _ _).trans ((ht e).trans _)
    nlinarith [mul_nonneg hs (show 0 ≤ k-2 by linarith),sq_nonneg s]

theorem exact_of_gap (h : RotationData D l r S k s) (hs : 0 ≤ s)
    (hb : WeightedOrders D l r k b)
    (hgap : s^2 * Real.sqrt k < b * ((k-s-1) * (k-s-2))) : ExactRank D := by
  have hk : 0 < k := by linarith [h.dense]
  have hl := no_saving D.baseline (cyclic_contrasts h hs hb)
    (by rw [lt_div_iff₀ (Real.sqrt_pos_of_pos hk)]; nlinarith only [mul_lt_mul_of_pos_left hgap hk])
    D.nonzero
  have hr := rank_chain D.baseline.1 (residual_mem D)
  exact ⟨le_antisymm (hr.1.trans hr.2) hl,le_antisymm hr.2 (hl.trans hr.1)⟩


/-- A finite sign experiment. Count bad draws for the maximum target
and for each omitted support separately. No independence is assumed
between these events. -/
def targetOK (D : Instance I E K) (a : E → ℚ) (t : ℝ) : Prop :=
  ∀ i, |pairing (ratVec a) (col D.R i)| ≤ t

def capacityOK (D : Instance I E K) (o : I → S) (a : E → ℚ) (j : S) (t : ℝ) : Prop :=
  ∃ z : E → ℚ, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) ∧
    t ≤ pairing (ratVec a) (ratVec z)

variable {A : Type} [Fintype A]

def smallBadSets (D : Instance I E K) (o : I → S) (draw : A → E → ℚ) (t c : ℝ) : Prop :=
  (Finset.univ.filter fun ω => ¬ targetOK D (draw ω) t).card +
    ∑ j, (Finset.univ.filter fun ω => ¬ capacityOK D o (draw ω) j c).card < Fintype.card A

theorem simultaneous_save [Nonempty I] {o : I → S} {draw : A → E → ℚ} {t c : ℝ}
    (hp : smallBadSets D o draw t c) (hg : t < c) : Saved D := by
  let bad := Finset.univ.filter fun ω => ¬ targetOK D (draw ω) t
  let miss := fun j => Finset.univ.filter fun ω => ¬ capacityOK D o (draw ω) j c
  have hn : (bad ∪ Finset.univ.biUnion miss).card < Fintype.card A :=
    lt_of_le_of_lt (Finset.card_union_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add_left Finset.card_biUnion_le _) hp)
  obtain ⟨ω,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (bad ∪ Finset.univ.biUnion miss).card < Finset.univ.card by
      rw [Finset.card_univ]; exact hn)
  have h : targetOK D (draw ω) t ∧ ∀ j, capacityOK D o (draw ω) j c := by
    simpa [bad,miss] using hw.2
  refine ⟨(rank_chain D.baseline.1 (residual_mem D)).1,
    save_one D.baseline D.residual D.cyclic (draw ω) (fun i => ?_)⟩
  obtain ⟨z,hz,he⟩ := h.2 (o i)
  exact ⟨z,hz i rfl,lt_of_le_of_lt (h.1 i) (hg.trans_le he)⟩


/-- Types may vary with k. The threshold does not depend on the number
of reports, edges, supports, or table rows. -/
theorem first_saving_lower {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∃ b : ℝ, a^2 < b ∧ b < Real.sqrt (2/Real.pi) ∧
    ∀ᶠ k : ℝ in atTop, ∀ {I E K V S : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S]
      {D : Instance I E K} {l r : E → V} {s : ℝ},
      0 ≤ s → s ≤ a * boundary k → RotationData D l r S k s →
      WeightedOrders D l r k b → ExactRank D := by
  obtain ⟨b,hb,hb'⟩ := low_constants ha
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [below_gap hb] with k h
  intro I E K V S _ _ _ _ D l r s hs hsk hrot hβ
  exact exact_of_gap hrot hs hβ (h s hs hsk)

theorem first_saving_upper {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∃ b u : ℝ, Real.sqrt (Real.pi/2) < b ∧ 0 < u ∧ u < 1 ∧
    ∀ᶠ k : ℝ in atTop, ∀ {I E K S A : Type} [Fintype I] [Nonempty I] [Fintype E]
      [Fintype S] [Fintype A] {D : Instance I E K} {o : I → S} {draw : A → E → ℚ} {s : ℝ},
      s ≤ k → a * boundary k ≤ s →
      smallBadSets D o draw (b * (k * Real.sqrt k)) (u * (s*(s-1)/2)) → Saved D := by
  obtain ⟨b,u,hb,hu,hu',hgap⟩ := high_constants ha'
  refine ⟨b,u,hb,hu,hu',?_⟩
  filter_upwards [above_gap ha hu hgap] with k h
  intro I E K S A _ _ _ _ _ D o draw s hs hsk hp
  exact simultaneous_save hp (h s hs hsk)

#print axioms first_saving_lower
#print axioms first_saving_upper

end Certificate