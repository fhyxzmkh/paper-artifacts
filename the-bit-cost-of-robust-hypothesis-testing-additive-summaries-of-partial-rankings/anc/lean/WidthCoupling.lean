import WidthComparison
import WidthExchange
import CubeTails
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {k n m : ℕ} {J : Type} [Fintype J] [Nonempty J]

abbrev Space (n k m : ℕ) := Cube n × (Fin k → Bridge m)
abbrev Turn (k m : ℕ) := Fin k × Fin (2*m) × Fin (2*m)

def signBit (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else -1
def edges (w : J → Fin n → ℝ) (x : Space n k m) (j : J) :=
  ∑ i, signBit x.1 i * w j i

def flipAt (i : Fin n) (x : Space n k m) : Space n k m :=
  (Function.update x.1 i (!(x.1 i)),x.2)

omit [Fintype J] [Nonempty J] in
theorem edge_flip (w : J → Fin n → ℝ) (x : Space n k m) (i : Fin n) (j : J) :
    edges w x j - edges w (flipAt i x) j = 2*signBit x.1 i*w j i := by
  unfold edges
  rw [← sum_sub_distrib,sum_eq_single i]
  · cases h : x.1 i <;> simp [flipAt,signBit,h] <;> ring
  · intro u _ hu;simp [flipAt,signBit,hu]
  · simp

def mx (w : J → Fin n → ℝ) : Moves (edges (m:=m) (k:=k) w) (Fin n) 2 where
  step := flipAt
  inv := by
    intro i x
    simp [flipAt]
  drift := by
    intro x j
    simp only [edge_flip]
    unfold edges
    simp only [mul_sum,mul_assoc]

def paths (r : J → Fin k → ℕ) (x : Space n k m) (j : J) :=
  2 * ∑ v, walk (x.2 v) (r j v)

def rot (t : Turn k m) (x : Space n k m) : Space n k m :=
  (x.1,Function.update x.2 t.1 (exchange t.2.1 t.2.2 (x.2 t.1)))

omit [Fintype J] [Nonempty J] in
theorem path_flip (r : J → Fin k → ℕ) (x : Space n k m)
    (v : Fin k) (i j : Fin (2*m)) (p : J) :
    paths r x p - paths r (rot (v,i,j) x) p =
      2 * (walk (x.2 v) (r p v) - walk (exchange i j (x.2 v)) (r p v)) := by
  unfold paths
  rw [← mul_sub,← sum_sub_distrib,sum_eq_single v]
  · simp [rot]
  · intro u _ hu;simp [rot,hu]
  · simp

def my (r : J → Fin k → ℕ) : Moves (paths (n:=n) (m:=m) r) (Turn k m) (2*(2*m:ℝ)) where
  step := rot
  inv := by
    rintro ⟨v,i,j⟩ x
    simp [rot,exchange_inv i j _]
  drift := by
    intro x p
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,path_flip,← mul_sum,walk_drift]
    unfold paths
    ring

omit [Fintype J] [Nonempty J] in
theorem edge_dist (w : J → Fin n → ℝ) (x : Space n k m) (p q : J) :
    (mx w).dist2 x p q = 4 * ∑ i, (w p i-w q i)^2 := by
  unfold Moves.dist2 Moves.jump
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (edges w x p - edges w (flipAt i x) p -
    (edges w x q - edges w (flipAt i x) q))^2 = _
  rw [edge_flip,edge_flip,← mul_sub,mul_pow,mul_pow]
  have hs : (signBit x.1 i)^2=1 := by unfold signBit; split <;> norm_num
  rw [hs];ring

omit [Fintype J] [Nonempty J] in
theorem path_dist (r : J → Fin k → ℕ) (hr : ∀ p v, r p v ≤ 2*m) (x : Space n k m) (p q : J) :
    16 * (∑ v, ((2*m:ℝ)*|(r p v:ℝ)-r q v| - ((r p v:ℝ)-r q v)^2)) ≤
      (my r).dist2 x p q := by
  unfold Moves.dist2
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum; intro v _
  rw [Fintype.sum_prod_type]
  have hh := mul_le_mul_of_nonneg_left (walk_dist (x.2 v) (hr p v) (hr q v))
    (by norm_num : (0:ℝ) ≤ 4)
  rw [show (16:ℝ) = 4*4 by norm_num,mul_assoc]
  apply hh.trans
  simp only [mul_sum]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  change _ ≤ (paths r x p - paths r (rot (v,i,j) x) p -
    (paths r x q - paths r (rot (v,i,j) x) q))^2
  rw [path_flip,path_flip]
  exact le_of_eq (by ring)


def MetricOK (w : J → Fin n → ℝ) (r : J → Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ p q, (N:ℝ) * (∑ i, (w p i-w q i)^2) ≤
    4 * ∑ v, ((N:ℝ)*|(r p v:ℝ)-r q v| - ((r p v:ℝ)-r q v)^2)

def joint {w : J → Fin n → ℝ} {r : J → Fin k → ℕ}
    (hw : ∀ p i, |w p i| ≤ 1) (hr : ∀ p v, r p v ≤ 2*m) (hd : MetricOK w r (2*m)) :
    Coupling (edges w) (paths r) (Fin n) (Turn k m) (2*m:ℝ) (Ω:=Space n k m) where
  mx := mx w
  my := my r
  fixedX := by rintro x ⟨v,i,j⟩;rfl
  fixedY := by intros;rfl
  boundX := by
    intro x i p
    change |edges w x p - edges w (flipAt i x) p| ≤ _
    rw [edge_flip,abs_mul,abs_mul,show |signBit x.1 i| = 1 by unfold signBit;split <;> norm_num]
    norm_num
    linarith [hw p i]
  boundY := by
    rintro x ⟨v,i,j⟩ p
    change |paths r x p - paths r (rot (v,i,j) x) p| ≤ _
    rw [path_flip,walk_delta,abs_mul,abs_mul]
    have hc : |cut (r p v) i - cut (r p v) j| ≤ 1 := by
      unfold cut;split_ifs <;> norm_num
    have hm : |mark (x.2 v) i - mark (x.2 v) j| ≤ 2 := by
      unfold mark;split_ifs <;> norm_num
    norm_num
    nlinarith [mul_le_mul hc hm (abs_nonneg _) zero_le_one]
  dominates := by
    intro x p q
    rw [edge_dist]
    apply le_trans _ (path_dist r hr x p q)
    have hh := hd p q
    push_cast at hh
    linarith only [hh]

theorem fst_avg {T S : Type} [Fintype T] [Fintype S] [Nonempty S] (f : T → ℝ) :
    (𝔼 x : T × S, f x.1) = 𝔼 x, f x := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,sum_const,
    nsmul_eq_mul,card_univ,← mul_sum,Fintype.card_prod,Nat.cast_mul]
  have h : (Fintype.card S:ℝ) ≠ 0 := by positivity
  rw [mul_comm (Fintype.card T:ℝ),mul_div_mul_left _ _ h]

theorem bridge_coord (v : Fin k) (m : ℕ) :
    (𝔼 x : Fin k → Bridge m, (2:ℝ)*peak (x v).val) ≤ widthConst*Real.sqrt (2*m+1) := by
  let e := Equiv.piSplitAt v (fun _ => Bridge m)
  let f := fun s : Bridge m => (2:ℝ)*peak s.val
  have h := Fintype.expect_equiv e (fun x => f (x v)) (fun p => f p.1) (fun _ => rfl)
  rw [fst_avg f] at h
  exact h.trans_le (bridge_mean m)

def supportY (x : Space n k m) : ℝ := ∑ v, 2 * (peak (x.2 v).val:ℝ)

theorem bridge_upper (k n m : ℕ) :
    (𝔼 x : Space n k m, supportY x) ≤ k*(widthConst * Real.sqrt (2*m+1)) := by
  let f := fun y : Fin k → Bridge m => (∑ v, 2 * (peak (y v).val:ℝ))
  have he := Fintype.expect_equiv (Equiv.prodComm (Cube n) (Fin k → Bridge m))
    (fun x => supportY x) (fun p => f p.1) (fun _ => rfl)
  rw [fst_avg f] at he
  rw [he]
  unfold f
  rw [expect_sum_comm]
  simpa only [sum_const,card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun v _ => bridge_coord v m)


theorem finite_width {w : J → Fin n → ℝ} {r : J → Fin k → ℕ}
    (hw : ∀ p i, |w p i| ≤ 1) (hr : ∀ p v, r p v ≤ 2*m) (hm : 0 < m)
    (hd : MetricOK w r (2*m)) (Z : Cube n → ℝ)
    (hx : ∀ x, ∃ i, Z x ≤ ∑ j, signBit x j * w i j)
    {d β L : ℝ} (he : Real.exp (2*L) = d) (h1 : 1 ≤ d) (hb : 0 < β) (hL : 4*d*β ≤ L) :
    β * (𝔼 x, Z x) ≤ Real.log (Fintype.card J) +
      β*d*(k*(widthConst * Real.sqrt (2*m+1))) := by
  have hh := compare (joint hw hr hd) (by positivity) he h1 hb hL
    (fun x => Z x.1) supportY (fun x => hx x.1) (by
      intro x i
      rw [paths,mul_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (walk_le _ (hr i v)) (by norm_num))
  have h2 : β * (𝔼 x : Space n k m, Z x.1) ≤ Real.log (Fintype.card J) +
      β*d*(𝔼 x : Space n k m, supportY x) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      ← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity)]
    linarith only [hh]
  rw [fst_avg Z] at h2
  exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bridge_upper k n m)
    (mul_nonneg hb.le (by linarith))))

#print axioms finite_width

end Wd
end Certificate