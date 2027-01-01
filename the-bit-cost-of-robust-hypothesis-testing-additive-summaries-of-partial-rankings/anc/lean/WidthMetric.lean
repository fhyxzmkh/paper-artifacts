import WidthCoupling
import OrderBlocks
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {k n : ℕ}
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)

def order (p : Perm k) (i j : Fin k) : ℝ := if p i < p j then 1 else if p j < p i then -1 else 0
def rankDiff (p q : Perm k) (i : Fin k) := ((p i).val:ℝ) - (q i).val
def delta (p q : Perm k) (i j : Fin k) := order p i j - order q i j
def projected (p : Perm k) (i j : Fin k) :=
  order p i j + 2*((p i).val-(p j).val:ℝ)/k

theorem order_anti (p : Perm k) (i j : Fin k) : order p i j = -order p j i := by
  unfold order
  rcases lt_trichotomy (p i) (p j) with h|h|h
  · simp [h,h.not_gt]
  · simp [h]
  · simp [h,h.not_gt]

theorem projected_abs (p : Perm k) (i j : Fin k) : |projected p i j| ≤ 1 := by
  have hk : (0:ℝ) < k := by exact_mod_cast i.pos
  have hi : ((p i).val:ℝ) < k := by exact_mod_cast (p i).isLt
  have hj : ((p j).val:ℝ) < k := by exact_mod_cast (p j).isLt
  have hi0 : 0 ≤ ((p i).val:ℝ) := by positivity
  have hj0 : 0 ≤ ((p j).val:ℝ) := by positivity
  unfold projected order
  rcases lt_trichotomy (p i) (p j) with h|h|h
  · rw [ite_eq_left h,abs_le]
    have hh : ((p i).val:ℝ) < (p j).val := by exact_mod_cast Fin.lt_def.mp h
    constructor <;> field_simp <;> linarith
  · simp [h]
  · rw [ite_eq_right h.not_gt,ite_eq_left h,abs_le]
    have hh : ((p j).val:ℝ) < (p i).val := by exact_mod_cast Fin.lt_def.mp h
    constructor <;> field_simp <;> linarith

theorem divergence (p : Perm k) (i : Fin k) :
    ∑ j, order p i j = (k:ℝ) - 1 - 2 * (p i).val := by
  let f := fun j : Fin k => (if p i < j then (1:ℝ) else 0) -
    (if j < p i then (1:ℝ) else 0)
  have h : ∑ j, order p i j = ∑ j, f j := by
    apply Fintype.sum_equiv p
    intro j
    unfold order f
    by_cases hij : p i < p j
    · simp [hij,hij.not_gt]
    · simp [hij]; split <;> norm_num
  rw [h]
  unfold f
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    show (univ.filter fun j => p i < j) = Ioi (p i) by ext; simp,
    show (univ.filter fun j => j < p i) = Iio (p i) by ext; simp,
    Fin.card_Iio,Fin.card_Ioi,nsmul_eq_mul,nsmul_eq_mul]
  have hi := (p i).isLt
  rw [Nat.cast_sub (by omega : (p i).val ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast;ring


def charge (p q : Perm k) (i j : Fin k) : ℝ :=
  if p i < p j ∧ p j ≤ q i then 1 else 0

def invPair (p q : Perm k) (i j : Fin k) : ℝ :=
  if p i < p j ∧ q j < q i then 1 else 0

theorem charge_row (p q : Perm k) (i : Fin k) :
    ∑ j, charge p q i j = ((q i).val - (p i).val : ℕ) := by
  let f := fun j => if p i < j ∧ j ≤ q i then (1:ℝ) else 0
  have he : ∑ j, charge p q i j = ∑ j, f j :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  rw [he]
  unfold f
  rw [← sum_filter,sum_const,
    show (univ.filter fun j => p i < j ∧ j ≤ q i) = Ioc (p i) (q i) by ext; simp,
    Fin.card_Ioc,nsmul_eq_mul,mul_one]

theorem charge_cost (p q : Perm k) (i : Fin k) :
    ∑ j, charge p q i j + ∑ j, charge q p i j = |rankDiff p q i| := by
  rw [charge_row,charge_row,rankDiff]
  rcases le_total (p i).val (q i).val with h|h
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,abs_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    simp
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    simp

theorem inversions (p q : Perm k) :
    ∑ i, ∑ j, invPair p q i j ≤ ∑ i, |rankDiff p q i| := by
  have he (i j) : invPair p q i j ≤ charge p q i j + charge q p j i := by
    by_cases h : p i < p j ∧ q j < q i
    · rw [invPair,ite_eq_left h]
      rcases le_total (p j) (q i) with h'|h'
      · rw [charge,ite_eq_left (And.intro h.1 h')]; unfold charge;split <;> norm_num
      · unfold charge
        rw [ite_eq_left (And.intro h.2 h')]; split <;> norm_num
    · rw [invPair,ite_eq_right h]; unfold charge;split_ifs <;> norm_num
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => he i j))).trans
  simp only [sum_add_distrib]
  rw [← sum_comm (f := charge q p),← sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun i _ => charge_cost p q i))

theorem raw_sq (p q : Perm k) :
    ∑ i, ∑ j, delta p q i j ^ 2 ≤ 8 * ∑ i, |rankDiff p q i| := by
  have he (i j) : delta p q i j ^ 2 = 4*invPair p q i j + 4*invPair p q j i := by
    by_cases hij : i = j
    · subst j;simp [delta,order,invPair]
    rcases lt_or_gt_of_ne (p.injective.ne hij) with hp|hp <;>
      rcases lt_or_gt_of_ne (q.injective.ne hij) with hq|hq <;>
      norm_num [delta,order,invPair,hp,hq,hp.not_gt,hq.not_gt]
  simp only [he,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := invPair p q)]
  have h := inversions p q
  rw [sum_comm] at h
  linarith


theorem projected_anti (p : Perm k) (i j) :
    projected p i j = -projected p j i := by
  unfold projected
  rw [order_anti p i j];ring


theorem cross_metric (p q : Perm k) :
    ∑ i, ∑ j, delta p q i j * (rankDiff p q i - rankDiff p q j) =
      -4 * ∑ i, rankDiff p q i ^ 2 := by
  have h (i) : (∑ j, delta p q i j) = -2 * rankDiff p q i := by
    unfold delta rankDiff;rw [sum_sub_distrib,divergence,divergence];ring
  have h' (i j) : delta p q j i = -delta p q i j := by
    unfold delta;rw [order_anti p j i,order_anti q j i];ring
  simp only [mul_sub,sum_sub_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  have ha : ∑ j, delta p q j i = -(∑ j, delta p q i j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => h' i j
  rw [← sum_mul,← sum_mul,ha,h];ring

theorem projected_metric (hk : 0 < k) (p q : Perm k) :
    (k:ℝ)*(∑ i, ∑ j, (projected p i j - projected q i j)^2) +
      8*(∑ i, rankDiff p q i ^ 2) ≤ 8*k*(∑ i, |rankDiff p q i|) := by
  let a := rankDiff p q
  have h0 : (0:ℝ) < k := by positivity
  have he (i j) : (k:ℝ)*(projected p i j - projected q i j)^2 =
      k*delta p q i j ^ 2 + 4*(delta p q i j*(a i - a j)) + (4/k)*(a i-a j)^2 := by
    unfold projected delta a rankDiff
    field_simp;ring
  have hf : (∑ i, ∑ j, (a i-a j)^2) ≤ 2*((k:ℝ)* ∑ i, a i^2) := by
    have h := pair_sq (fun _ => 1) a
    simp only [one_mul,sum_const,card_fin,nsmul_eq_mul,mul_one] at h
    linarith [sq_nonneg (∑ i, a i)]
  have hq := mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 4/k)
  rw [show (4:ℝ)/k*(2*(k*∑ i,a i^2)) = 8*∑ i, a i^2 by field_simp; ring] at hq
  have ha := mul_le_mul_of_nonneg_left (raw_sq p q) h0.le
  have eq : (k:ℝ)*(∑ i, ∑ j, (projected p i j - projected q i j)^2) =
      k*(∑ i, ∑ j, delta p q i j^2) +
      4*(∑ i, ∑ j, delta p q i j*(a i-a j)) +
      (4/k)*(∑ i, ∑ j, (a i-a j)^2) := by
    simp only [mul_sum,he,sum_add_distrib]
  rw [eq]
  unfold a at *
  linarith only [cross_metric p q,ha,hq]


/-- Squared energy on a simple oriented edge set is at most
half the energy on all ordered pairs. -/
theorem half_energy {E : Type} [Fintype E] {l r : E → Fin k}
    (hs : Simple l r) (p q : Perm k) :
    2*(∑ e, (projected p (l e) (r e) - projected q (l e) (r e))^2) ≤
      ∑ i, ∑ j, (projected p i j-projected q i j)^2 := by
  let f : E ⊕ E → Fin k × Fin k :=
    Sum.elim (fun e => (l e,r e)) (fun e => (r e,l e))
  have hi : Function.Injective f := by
    rintro (e|e) (u|u) h <;> simp [f] at h ⊢
    · exact hs.unique _ _ h.1 h.2
    · exact (hs.directed e u h.1 h.2).elim
    · exact (hs.directed e u h.2 h.1).elim
    · exact hs.unique _ _ h.2 h.1
  let g := fun t : Fin k × Fin k => (projected p t.1 t.2 - projected q t.1 t.2)^2
  have hh : (∑ t, g (f t)) ≤ ∑ t, g t :=
    sum_le_sum_of_injOn f hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  have he (e) : g (f (.inr e)) = g (f (.inl e)) := by
    simp only [g,f,Sum.elim_inr,Sum.elim_inl]
    rw [projected_anti p (r e),projected_anti q (r e)]
    ring
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hh
  simp_rw [he] at hh
  rw [two_mul]; exact hh

def widths {E : Type} (idx : E ≃ Fin n) (l r : E → Fin k) (p : Perm k) (i : Fin n) :=
  projected p (l (idx.symm i)) (r (idx.symm i))

def ranks (p : Perm k) (v : Fin k) : ℕ := (p v).val

theorem metric_ok {E : Type} [Fintype E] (idx : E ≃ Fin n) {l r : E → Fin k}
    (hs : Simple l r) (hk : 0 < k) {N : ℕ} (hN : k ≤ N) :
    MetricOK (widths idx l r) ranks N := by
  intro p q
  let S := ∑ e, (projected p (l e) (r e) - projected q (l e) (r e))^2
  have he : (∑ i, (widths idx l r p i - widths idx l r q i)^2) = S :=
    idx.symm.sum_comp (fun e => (projected p (l e) (r e) - projected q (l e) (r e))^2)
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (half_energy hs p q) (by positivity : (0:ℝ) ≤ k)
  have h2 : (k:ℝ)*S + 4*(∑ i, rankDiff p q i ^ 2) ≤ 4*k*(∑ i, |rankDiff p q i|) := by
    unfold S
    linarith only [h1,projected_metric hk p q]
  have h3 : S ≤ 4*(∑ i, |rankDiff p q i|) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k)
    linarith only [h2,show (0:ℝ) ≤ ∑ i, rankDiff p q i^2 by positivity]
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (Nat.cast_le.mpr hN : (k:ℝ) ≤ N))
  change (N:ℝ) * S ≤ 4 * ∑ i, (N * |rankDiff p q i| - rankDiff p q i ^ 2)
  rw [sum_sub_distrib,← mul_sum]
  linarith only [h4,h2]

#print axioms metric_ok

end Wd
end Certificate