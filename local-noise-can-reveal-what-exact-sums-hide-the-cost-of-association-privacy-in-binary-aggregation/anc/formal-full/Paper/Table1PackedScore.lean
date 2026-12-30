import Paper.Table1PackedCrt
import Paper.Table1Alias
import Paper.LatticeConvolutionPower

set_option autoImplicit false

namespace Paper

open scoped BigOperators

theorem packedAxisInterval_eq_sum {B stride start length : ℕ} (hB : 1 < B) (hStride : 0 < stride) :
    packedAxisInterval B stride start length =
      ∑ j : Fin length, B^(stride*(start+j.val)) := by
  let b := B^stride
  have hb : 1 < b := one_lt_pow₀ hB hStride.ne'
  have hgeom (n : ℕ) : (∑ j ∈ Finset.range n, b^j)*(b-1) = b^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, pow_succ, Nat.mul_sub_left_distrib, mul_one]
      have h₁ : 1 ≤ b^n := Nat.succ_le_of_lt (pow_pos (by omega) _)
      have h₂ : b^n ≤ b^n*b := Nat.le_mul_of_pos_right _ (by omega)
      omega
  change (b^length-1)/(b-1)*b^start = _
  rw [← hgeom, Nat.mul_div_cancel _ (by omega), Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => B^(stride*(start+j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, Nat.add_comm j start]
  exact (pow_mul B stride (start+j)).symm

private theorem packCyclicDigits_add {N : ℕ} [NeZero N] (B : ℕ) (a b : ZMod N → ℕ) :
    packCyclicDigits B (fun i => a i + b i) = packCyclicDigits B a + packCyclicDigits B b := by
  simp only [packCyclicDigits, add_mul, Finset.sum_add_distrib]

private theorem packCyclicDigits_mul {N : ℕ} [NeZero N] (B c : ℕ) (a : ZMod N → ℕ) :
    packCyclicDigits B (fun i => c*a i) = c*packCyclicDigits B a := by
  simp only [packCyclicDigits, mul_assoc, Finset.mul_sum]

def table1AxisWeight {N P Q : ℕ} (e : ZMod N ≃+ ZMod P × ZMod Q)
    (xAxis : Bool) (start len : ℕ) (i : ZMod N) : ℕ :=
  let a := (e i).1
  let b := (e i).2
  if xAxis then
    if start ≤ a.val ∧ a.val < start+len ∧ b = 0 then 1 else 0
  else
    if start ≤ b.val ∧ b.val < start+len ∧ a = 0 then 1 else 0


private theorem cyclicPushforward_axisX {N P Q : ℕ} [NeZero N] [NeZero P]
    (e : ZMod N ≃+ ZMod P × ZMod Q) (start len : ℕ) (hSize : start+len ≤ P) :
    cyclicPushforward (fun j : Fin len => e.symm ((↑(start+j.val) : ZMod P),0))
      (fun _ => (1 : ℕ)) = table1AxisWeight e true start len := by
  funext i
  simp only [table1AxisWeight, ite_true, cyclicPushforward]
  let x := (e i).1
  let y := (e i).2
  have hiff (j : Fin len) : e.symm ((↑(start+j.val) : ZMod P),0) = i ↔
      start+j.val = x.val ∧ y = 0 := by
    rw [← e.injective.eq_iff]
    rw [AddEquiv.apply_symm_apply, Prod.ext_iff]
    constructor
    · rintro ⟨h,hy⟩
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : start+j.val < P)] at hv
      exact ⟨hv, hy.symm⟩
    · rintro ⟨h,hy⟩
      exact ⟨by rw [h, ZMod.natCast_zmod_val],hy.symm⟩
  simp_rw [hiff]
  change (∑ j : Fin len, if start+j.val = x.val ∧ y = 0 then 1 else 0) =
    if start ≤ x.val ∧ x.val < start+len ∧ y = 0 then 1 else 0
  split_ifs with hi
  · let j : Fin len := ⟨x.val-start, by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show start+j.val=x.val ∧ y=0 from ⟨by dsimp [j]; omega, hi.2.2⟩)]
    · intro k _ hkj
      rw [ite_eq_right]
      intro hk
      exact hkj (Fin.ext (by dsimp [j]; omega))
    · exact fun hj => (hj (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    intro hj
    exact hi ⟨by omega, by omega, hj.2⟩


private theorem table1AxisWeight_x (P : ℕ) [NeZero P] {B start len : ℕ}
    (hB : 1 < B) (hLen : start+len ≤ P) :
    packCyclicDigits B (table1AxisWeight (adjacentBlockEquiv P) true start len) =
      packedAxisInterval B (P+1) start len := by
  rw [← cyclicPushforward_axisX _ _ _ hLen, packCyclicDigits_pushforward,
    packedAxisInterval_eq_sum hB (Nat.succ_pos P)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_mul]
  have he : (adjacentBlockEquiv P).symm ((↑(start+j.val) : ZMod P),0) =
      (↑((P+1)*(start+j.val)) : ZMod (P*(P+1))) := by
    apply (adjacentBlockEquiv P).injective
    rw [AddEquiv.apply_symm_apply]
    simpa only [Nat.cast_mul, Nat.cast_succ, Nat.mul_zero, Nat.cast_zero, mul_zero, add_zero]
      using (adjacentBlockEquiv_encode P (start+j.val) 0).symm
  rw [he, ZMod.val_natCast_of_lt]
  rw [Nat.mul_comm P (P+1)]
  apply Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos P)


private theorem table1AxisWeight_y (P : ℕ) [NeZero P] {B start len : ℕ}
    (hB : 1 < B) (hLen : start+len ≤ P+1) :
    packCyclicDigits B (table1AxisWeight (adjacentBlockEquiv P) false start len) =
      packedAxisInterval B P start len := by
  let swap : ZMod P × ZMod (P+1) ≃+ ZMod (P+1) × ZMod P := AddEquiv.prodComm
  let e := (adjacentBlockEquiv P).trans swap
  change packCyclicDigits B (table1AxisWeight e true start len) = _
  rw [← cyclicPushforward_axisX e _ _ hLen, packCyclicDigits_pushforward,
    packedAxisInterval_eq_sum hB (Nat.pos_of_ne_zero (NeZero.ne _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_mul]
  have he : e.symm ((↑(start+j.val) : ZMod (P+1)),0) =
      (↑(P*(start+j.val)) : ZMod (P*(P+1))) := by
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    change ((↑(start+j.val) : ZMod (P+1)),0) = Prod.swap ((adjacentBlockEquiv P)
      (↑(P*(start+j.val)) : ZMod (P*(P+1))))
    have he := congrArg Prod.swap (adjacentBlockEquiv_encode P 0 (start+j.val))
    simpa using he.symm
  rw [he, ZMod.val_natCast_of_lt]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero (NeZero.ne _))


private theorem table1AxisWeight_convolution {N P Q : ℕ} [NeZero N]
    (e : ZMod N ≃+ ZMod P × ZMod Q) (sx lx sy ly : ℕ) (i : ZMod N) :
    cyclicConvolution (table1AxisWeight e true sx lx) (table1AxisWeight e false sy ly) i =
      if sx ≤ (e i).1.val ∧ (e i).1.val < sx+lx ∧ sy ≤ (e i).2.val ∧ (e i).2.val < sy+ly
      then 1 else 0 := by
  let k := e.symm ((e i).1,0)
  have hk : e k = ((e i).1,0) := AddEquiv.apply_symm_apply _ _
  have hr : e (i-k) = (0,(e i).2) := by
    rw [map_sub, hk]
    change ((e i).1 - (e i).1, (e i).2 - 0) = (0, (e i).2)
    rw [sub_self, sub_zero]
  unfold cyclicConvolution
  rw [Finset.sum_eq_single k]
  · simp only [table1AxisWeight, ite_true, Bool.false_eq_true, ite_false, hk, hr,
      and_true, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc]
  · intro j _ hj
    by_cases h₀ : (e j).2 = 0
    · have h₁ : (e (i-j)).1 ≠ 0 := by
        rw [map_sub, Prod.fst_sub, sub_ne_zero]
        intro h
        apply hj
        apply e.injective
        rw [hk, Prod.ext_iff]
        exact ⟨h.symm,h₀⟩
      simp only [table1AxisWeight, ite_true, Bool.false_eq_true, ite_false, h₁, and_false, mul_zero]
    · simp [table1AxisWeight, h₀]
  · exact fun hh => (hh (Finset.mem_univ _)).elim


def table1ReverseScore {P Q : ℕ} (z : ZMod P × ZMod Q) : ℕ :=
  if z.1 = 0 ∨ z.2 = 0 then 1 else
    if (P/2+1 ≤ z.1.val ∧ z.2.val ≤ Q/2) ∨ (z.1.val ≤ P/2 ∧ Q/2+1 ≤ z.2.val)
      then 2 else 0

theorem table1ReverseScore_le_two {P Q : ℕ} (z : ZMod P × ZMod Q) :
    table1ReverseScore z ≤ 2 := by
  unfold table1ReverseScore
  split_ifs <;> decide

private theorem table1Score_opposite_eq_axis {N P Q : ℕ} [NeZero N] [NeZero P] [NeZero Q]
    (e : ZMod N ≃+ ZMod P × ZMod Q) (i : ZMod N) :
    table1ReverseScore (e i) + cyclicPointMass i =
      table1AxisWeight e true 0 P i + table1AxisWeight e false 0 Q i +
        2*(cyclicConvolution (table1AxisWeight e true (P/2+1) (P-(P/2+1)))
            (table1AxisWeight e false 1 (Q/2)) i +
          cyclicConvolution (table1AxisWeight e true 1 (P/2))
            (table1AxisWeight e false (Q/2+1) (Q-(Q/2+1))) i) := by
  rw [table1AxisWeight_convolution, table1AxisWeight_convolution]
  have hX := ZMod.val_lt (e i).1
  have hY := ZMod.val_lt (e i).2
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hi : i = 0 ↔ (e i).1 = 0 ∧ (e i).2 = 0 := by
    constructor
    · intro h
      simp [h]
    · intro h
      apply e.injective
      rw [e.map_zero]
      exact Prod.ext h.1 h.2
  have hXZ : (e i).1 = 0 ↔ (e i).1.val = 0 := by rw [← ZMod.val_zero, (ZMod.val_injective P).eq_iff]
  have hYZ : (e i).2 = 0 ↔ (e i).2.val = 0 := by rw [← ZMod.val_zero, (ZMod.val_injective Q).eq_iff]
  simp only [table1ReverseScore, table1AxisWeight, cyclicPointMass, ite_true, Bool.false_eq_true,
    ite_false, zero_add, Nat.zero_le, true_and, hX, hY, hi, hXZ, hYZ]
  have hx : P/2+1+(P-(P/2+1)) = P := by omega
  have hy : Q/2+1+(Q-(Q/2+1)) = Q := by omega
  rw [hx,hy]
  split_ifs <;> omega


theorem packedBlockScore_eq_pack (P w : ℕ) [NeZero P] (hw : 0 < w)
    (hSize : (P*(P+1))^2 < 2^w-1) :
    packedBlockScore P (P+1) w =
      packCyclicDigits (2^w) (fun i => table1ReverseScore (adjacentBlockEquiv P i)) := by
  let N := P*(P+1)
  let B := (2 : ℕ)^w
  let e := adjacentBlockEquiv P
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne _)
  have hB : 1 < B := one_lt_pow₀ (by decide) hw.ne'
  have hdelta : packCyclicDigits B (cyclicPointMass : ZMod N → ℕ) = 1 := by
    simp [packCyclicDigits, cyclicPointMass, ite_mul]

  have hAxis (axis : Bool) (a b : ℕ) :
      ∑ i, table1AxisWeight e axis a b i ≤ N := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod N)))
      (g := fun _ => (1 : ℕ)) (fun i _ => show table1AxisWeight e axis a b i ≤ 1 by
        unfold table1AxisWeight
        cases axis <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega)
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id, mul_one] using h
  have hProd {a b c d : ℕ} (xAxis yAxis : Bool) :
      packCyclicDigits B (cyclicConvolution (table1AxisWeight e xAxis a b)
        (table1AxisWeight e yAxis c d)) =
      (packCyclicDigits B (table1AxisWeight e xAxis a b) *
        packCyclicDigits B (table1AxisWeight e yAxis c d)) % (B^N-1) := by
    apply (packCyclicDigits_convolution_mod B hB _ _ ?_).symm
    exact (Nat.mul_le_mul (hAxis _ _ _) (hAxis _ _ _)).trans_lt (by simpa only [pow_two] using hSize)

  have he := congrArg (packCyclicDigits B)
    (funext fun i => table1Score_opposite_eq_axis e i)
  simp only [packCyclicDigits_add, hdelta, packCyclicDigits_mul, hProd] at he
  change _ = packCyclicDigits B (fun i => table1ReverseScore (e i))
  rw [table1AxisWeight_x P hB (by omega), table1AxisWeight_y P hB (by omega),
    table1AxisWeight_x P hB (by omega), table1AxisWeight_y P hB (by omega),
    table1AxisWeight_x P hB (by omega), table1AxisWeight_y P hB (by omega)] at he
  simp only [packedBlockScore]
  change (packedAxisInterval B (P+1) 0 P + packedAxisInterval B P 0 (P+1) - 1) + _ = _
  dsimp only [B,N] at he ⊢
  have hAxisPos : 0 < packedAxisInterval (2^w) (P+1) 0 P := by
    rw [packedAxisInterval_eq_sum hB (Nat.succ_pos P)]
    let _ : Nonempty (Fin P) := ⟨⟨0,hP⟩⟩
    exact Finset.sum_pos (fun _ _ => pow_pos (by positivity) _) Finset.univ_nonempty
  omega

end Paper


