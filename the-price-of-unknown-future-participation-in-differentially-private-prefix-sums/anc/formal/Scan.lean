import Bridge
open Finset
noncomputable section
namespace Roster.Scan
open Transfer
variable {T m w : ℕ} {σ : Type}
abbrev Vec (T : ℕ) := Fin T → ℝ
def dot (x y : Vec T) : ℝ := ∑ j, x j * y j
def cov (H : Fin T → Vec T) (i j : Fin T) := dot (H i) (H j)

/-- The covariance is H Hᵀ. Q i is the whitened response to input i.
    The equation specifies the inclusive prefix matrix. -/
structure Factor (T : ℕ) where
  H : Fin T → Vec T
  Q : Fin T → Vec T
  lower : ∀ t j, t < j → H t j = 0
  diag : ∀ t, 0 < H t t
  decode : ∀ t i, dot (H t) (Q i) = if i ≤ t then 1 else 0

theorem before (A : Factor T) (i t : Fin T) (lt : t < i) : A.Q i t = 0 := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have e := A.decode t i
    simp only [not_le.mpr lt, ↓reduceIte] at e
    unfold dot at e
    rw [sum_eq_single t] at e
    · exact (mul_eq_zero.mp e).resolve_left (A.diag t).ne'
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with h|h
      · rw [ih j h (h.trans lt), mul_zero]
      · rw [A.lower t j h, zero_mul]
    · simp

/-- A stage uses m+1 consecutive scans of w slots, one slot per label.
    We use only the first m columns for the singular-value test. -/
structure Layout (σ : Type) (T m w : ℕ) where
  start : σ → ℕ
  fits : ∀ a, start a + (m+1)*w ≤ T
  labels : σ → Finset (Fin w)
  active : ∀ a, (labels a).Nonempty
  apart : ∀ a b, a ≠ b → start a + (m+1)*w ≤ start b ∨ start b + (m+1)*w ≤ start a

namespace Layout
variable (L : Layout σ T m w)
def rows (a : σ) := univ.filter (fun j : Fin T =>
  L.start a ≤ j.val ∧ j.val < L.start a + (m+1)*w)
def hit (a : σ) (o : Fin w) (i : Fin (m+1)) : Fin T :=
  ⟨L.start a + (i.val*w + o.val), by
    have hi := Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at hi
    have h := L.fits a
    omega⟩

def row (a : σ) (o : Fin w) (j : Fin m) (r : Fin w) : Fin T :=
  ⟨L.start a + (o.val+j.val*w+r.val), by
    have p := scan_rows_fit (m+1) j.val o.val r.val w (by omega) o.isLt r.isLt
    have h := L.fits a
    omega⟩

theorem row_mem (a : σ) (o : Fin w) (j : Fin m) (r : Fin w) :
    L.row a o j r ∈ L.rows a := by
  simp only [rows, mem_filter, mem_univ, true_and, row]
  have h := scan_rows_fit (m+1) j.val o.val r.val w (by omega) o.isLt r.isLt
  omega

theorem row_inj (a : σ) (o : Fin w) :
    Function.Injective (fun x : Fin w × Fin m => L.row a o x.2 x.1) := by
  rintro ⟨r,j⟩ ⟨s,k⟩ eq
  have h := congrArg Fin.val eq
  simp only [row] at h
  have jk : j.val = k.val := by
    rcases lt_trichotomy j.val k.val with h'|h'|h'
    · have b := Nat.mul_le_mul_right w h'
      rw [Nat.succ_mul] at b
      omega
    · exact h'
    · have b := Nat.mul_le_mul_right w h'
      rw [Nat.succ_mul] at b
      omega
  rw [jk] at h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext jk)

def localQ (A : Factor T) (a : σ) (o : Fin w) (i : Fin (m+1)) : Vec T :=
  fun t => if t ∈ L.rows a then A.Q (L.hit a o i) t else 0

theorem restrict_decode (A : Factor T) (a : σ) (o : Fin w) (j i : Fin m) (r : Fin w) :
    dot (A.H (L.row a o j r)) (L.localQ A a o i.castSucc) =
      if i ≤ j then 1 else 0 := by
  have key : L.hit a o i.castSucc ≤ L.row a o j r ↔ i ≤ j := by
    simp only [Fin.le_def, hit, row, Fin.val_castSucc, Nat.add_le_add_iff_left]
    exact scan_entry _ _ _ _ _ r.isLt
  have ee := A.decode (L.row a o j r) (L.hit a o i.castSucc)
  simp only [key] at ee
  rw [← ee]
  unfold dot
  apply sum_congr rfl
  intro t _
  unfold localQ
  split
  · rfl
  · rename_i h
    simp only [rows,mem_filter,mem_univ,true_and] at h
    by_cases l : t < L.hit a o i.castSucc
    · rw [before A _ _ l]
    · have hr := L.row_mem a o j r
      simp only [rows,mem_filter,mem_univ,true_and] at hr
      have h' : L.row a o j r < t := by
        simp only [Fin.lt_def,hit, Fin.val_castSucc] at l
        omega
      rw [A.lower _ _ h',zero_mul,zero_mul]

end Layout

/-- Finite factorization lower bound for the plain prefix matrix. -/
def PrefixLB (T m : ℕ) (b : ℝ) : Prop :=
  ∀ X Y : Fin m → Vec T,
    (∀ j i, dot (X j) (Y i) = if i ≤ j then 1 else 0) →
    b ≤ (∑ j, energy (X j)) * ∑ i, energy (Y i)

theorem inject_sum {α β : Type} [Fintype α] (f : α → β) (g : β → ℝ) (s : Finset β)
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ s) (nn : ∀ j, 0 ≤ g j) :
    ∑ i, g (f i) ≤ ∑ j ∈ s, g j := by
  classical
  rw [← sum_image (f := g) inj.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nn j)
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem i

theorem enn (v : Vec T) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

namespace Layout
variable (L : Layout σ T m w)

def spend (A : Factor T) (a : σ) := ∑ j ∈ L.rows a, energy (A.H j)
def bill (A : Factor T) (a : σ) (o : Fin w) :=
  ∑ i : Fin (m+1), energy (L.localQ A a o i)

theorem block (A : Factor T) (a : σ) (o : Fin w) {b : ℝ}
    (lb : PrefixLB T m b) : w*b ≤ L.spend A a * L.bill A a o := by
  have rr := inject_sum (fun x : Fin w × Fin m => L.row a o x.2 x.1)
    (fun j => energy (A.H j)) (L.rows a) (L.row_inj a o)
    (fun _ => L.row_mem _ _ _ _) (fun _ => enn _)
  rw [Fintype.sum_prod_type] at rr
  have cc := inject_sum (fun i : Fin m => i.castSucc)
    (fun i => energy (L.localQ A a o i)) univ (Fin.castSucc_injective m)
      (fun _ => mem_univ _) (fun _ => enn _)
  have h := sum_le_sum (s := univ) (fun (r : Fin w) _ =>
    lb (fun j => A.H (L.row a o j r)) (fun i => L.localQ A a o i.castSucc)
      (fun j i => L.restrict_decode A a o j i r))
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul, ← sum_mul] at h
  exact h.trans (mul_le_mul rr cc (sum_nonneg fun _ _ => enn _) (sum_nonneg fun _ _ => enn _))

theorem spend_pos (A : Factor T) (a : σ) {b : ℝ} (hb : 0 < b) (lb : PrefixLB T m b) :
    0 < L.spend A a := by
  obtain ⟨o,_⟩ := L.active a
  have hw : 0 < w := Nat.zero_lt_of_lt o.isLt
  have pos : 0 < (w:ℝ)*b := by positivity
  exact pos_of_mul_pos_left (pos.trans_le (L.block A a o lb)) (sum_nonneg fun _ _ => enn _)

def charge (A : Factor T) (b : ℝ) (a : σ) :=
  (w*b/((m:ℝ)+1)) / L.spend A a

theorem causal (A A' : Factor T) (a : σ) (b : ℝ)
    (same : ∀ t : Fin T, t.val < L.start a + (m+1)*w → cov A.H t t = cov A'.H t t) :
    L.charge A b a = L.charge A' b a := by
  have h : L.spend A a = L.spend A' a := by
    refine sum_congr rfl fun j hj => ?_
    simpa only [cov,dot,energy,pow_two] using same j (mem_filter.mp hj).2.2
  unfold charge
  rw [h]

end Layout

namespace Layout
variable (L : Layout σ T m w) [Fintype σ]

def visits (o : Fin w) := univ.filter (fun a => o ∈ L.labels a)

/-- Consequence of privacy for the actual user (o,i). This only uses
    scalar signed changes, and does not require privacy for other shifts. -/
def Private (A : Factor T) : Prop :=
  ∀ (o : Fin w) (i : Fin (m+1)) (z : σ → ℝ), (∀ a, z a = 1 ∨ z a = -1) →
    energy (fun j => ∑ a ∈ L.visits o, z a * A.Q (L.hit a o i) j) ≤ 1

theorem budget (A : Factor T) (priv : L.Private A) {b : ℝ}
    (hb : 0 < b) (lb : PrefixLB T m b) (o : Fin w) :
    ∑ a ∈ L.visits o, L.charge A b a ≤ 1 := by
  apply scan_budget _ (univ : Finset (Fin (m+1))) univ_nonempty _
    (fun a i => energy (L.localQ A a o i))
  · intro i _
    have h := Transfer.budget (L.visits o) (fun a => A.Q (L.hit a o i)) L.rows (priv o i)
    apply le_trans _ h
    apply le_of_eq
    apply sum_congr rfl
    intro a _
    simp only [energy,localQ,rows,sum_filter,mem_filter,mem_univ,true_and]
    apply sum_congr rfl
    intro j _
    split <;> simp
  · intro a _
    rw [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    change _ ≤ L.bill A a o
    have p := L.spend_pos A a hb lb
    have u : 0 < (m:ℝ)+1 := by positivity
    have e := L.block A a o lb
    unfold charge
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm ((m:ℝ)+1), mul_div_cancel_right₀ _ u.ne']
    exact (div_le_iff₀ p).mpr (by linarith)

theorem trace_bound (A : Factor T) {b : ℝ} (hb : 0 < b) (lb : PrefixLB T m b) :
    (w*b/((m:ℝ)+1)) * (∑ a, 1/L.charge A b a) ≤ ∑ j, cov A.H j j := by
  classical
  have hd : (↑(univ : Finset σ) : Set σ).PairwiseDisjoint L.rows := by
    intro a _ b _ h
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have x := (mem_filter.mp hj).2
    have y := (mem_filter.mp hk).2
    rcases L.apart a b h with l|l <;> omega
  have hf := sum_le_sum_of_subset_of_nonneg
    (subset_univ ((univ : Finset σ).biUnion L.rows))
    (f := fun j => energy (A.H j)) (fun j _ _ => enn _)
  rw [sum_biUnion hd] at hf
  have eq (j : Fin T) : cov A.H j j = energy (A.H j) := by simp only [cov,dot,energy,pow_two]
  simp_rw [eq]
  apply le_trans _ hf
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨o,_⟩ := L.active a
  have hw : 0 < w := Nat.zero_lt_of_lt o.isLt
  have hs := L.spend_pos A a hb lb
  change _ ≤ L.spend A a
  unfold charge
  apply le_of_eq
  field_simp

omit [Fintype σ] in
theorem positive (A : Factor T) {b : ℝ} (hb : 0 < b) (lb : PrefixLB T m b) (a : σ) :
    0 < L.charge A b a := by
  obtain ⟨o,_⟩ := L.active a
  have hw : 0 < w := Nat.zero_lt_of_lt o.isLt
  have hs := L.spend_pos A a hb lb
  unfold charge
  positivity
end Layout
#print axioms before
#print axioms Layout.restrict_decode
#print axioms Layout.block
#print axioms Layout.causal
#print axioms Layout.budget
#print axioms Layout.positive
#print axioms Layout.trace_bound
end Roster.Scan
