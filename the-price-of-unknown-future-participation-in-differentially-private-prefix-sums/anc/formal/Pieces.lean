import TreeBill
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Oracle Oracle.Noise
variable {T : ℕ} {σ : Domain}

def finish (a b t : ℕ) := a+(t-a)/b*b+b-1
def stop (T a b p t : ℕ) := if p=0 then T else finish a (b*4) t
def piece (T a b p t : ℕ) := seg T (finish a b t) (stop T a b p t)

theorem same (a b p i t : ℕ) (l : a+i*b ≤ t) (u : t < a+i*b+b) :
    finish a b t = a+i*b+b-1 ∧ piece T a b p t = piece T a b p (a+i*b) := by
  have e (j : ℕ) (hj : a+i*b ≤ j) (uj : j < a+i*b+b) : (j-a)/b=i := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have e1 := e t l u
  have e2 := e _ le_rfl (by omega)
  simp only [piece,finish,stop,← Nat.div_div_eq_div_mul,e1,e2,and_self]

theorem end_bounds {a b t : ℕ} (hb : 0 < b) (ht : a ≤ t) :
    t ≤ finish a b t ∧ finish a b t < t+b := by
  have l := Nat.div_mul_le_self (t-a) b
  have u := Nat.lt_mul_div_succ (t-a) hb
  rw [mul_comm b,Nat.succ_mul] at u
  unfold finish
  omega

theorem span {a b p i : ℕ} (hb : 0 < b) (hi : i < 4^p)
    (fit : a+4^p*b ≤ T) (short : T ≤ a+8*(4^p*b)) :
    trace (outer (piece T a b p (a+i*b))).mat ≤ 8*b ∧
    ∀ j : Fin T, j.val < a+i*b+b-1 → piece T a b p (a+i*b) j = 0 := by
  let t := a+i*b
  have e : finish a b t = a+i*b+b-1 := (same (T:=T) a b p i t le_rfl (by unfold t; omega)).1
  have d : a+i*b+b-1 ≤ stop T a b p t ∧ stop T a b p t ≤ a+i*b+b-1+8*b := by
    unfold stop
    split
    · rename_i he
      subst p
      norm_num at hi fit short
      have z : i=0 := by omega
      simp only [z,zero_mul,add_zero]
      omega
    · have q := end_bounds (a:=a) (by omega : 0 < b*4) (show a ≤ t by unfold t; omega)
      have u := Nat.lt_mul_div_succ ((t-a)/b) (by decide : 0 < 4)
      rw [mul_comm 4,Nat.succ_mul] at u
      have v := Nat.mul_le_mul_right b u
      rw [Nat.succ_mul,Nat.add_mul,mul_assoc _ 4 b,mul_comm 4 b] at v
      unfold finish at e q ⊢
      rw [← Nat.div_div_eq_div_mul] at q ⊢
      unfold t at *
      omega
  change trace (outer (seg T (finish a b t) (stop T a b p t))).mat ≤ _ ∧
    ∀ j : Fin T, j.val < a+i*b+b-1 → seg T (finish a b t) (stop T a b p t) j = 0
  rw [e]
  refine ⟨(span_trace _ _ _ d.1).trans ?_,?_⟩
  · exact_mod_cast (show stop T a b p t - (a+i*b+b-1) ≤ 8*b by omega)
  · intro j hj
    simp [seg,step,not_le.mpr hj,not_le.mpr (hj.trans_le d.1)]

def tariff (T p : ℕ) : ℝ := 2*√(depth T)*√((p:ℝ)+1)

theorem tariff_pos (ht : 0 < T) (p : ℕ) : 0 < tariff T p := by
  have := (depth_spec ht).1
  unfold tariff
  positivity

theorem along {a q : ℕ} (fit : a+4^q ≤ T) (t : ℕ) (l : a ≤ t) (x : Vec T) :
    (dot (step T t) x)^2 ≤ ∑ p ∈ range (q+1), tariff T p *
      (dot (piece T a (4^(q-p)) p t) x)^2 := by
  have ht : 0 < T := lt_of_lt_of_le (by positivity) fit
  have z : step T T = 0 := funext fun j => by simp [step,not_le.mpr j.isLt]
  let v := fun p => dot (piece T a (4^(q-p)) p t) x
  have tel (k : ℕ) (h : k ≤ q) : ∑ p ∈ range (k+1), v p =
      dot (step T (finish a (4^(q-k)) t)) x := by
    induction k with
    | zero => simp [v,piece,stop,seg,z]
    | succ k ih =>
      rw [sum_range_succ,ih (by omega)]
      have e : 4^(q-(k+1))*4=(4:ℕ)^(q-k) := by
        rw [← pow_succ,show q-(k+1)+1=q-k by omega]
      simp only [v,piece,stop,Nat.succ_ne_zero,↓reduceIte,e,seg,dot,Pi.sub_apply,
        sub_mul,sum_sub_distrib]
      ring
  have e : ∑ p ∈ range (q+1), v p = dot (step T t) x := by
    rw [tel _ le_rfl,Nat.sub_self,pow_zero]
    simp [finish,Nat.add_sub_of_le l]
  have d := (depth_spec ht).1
  have ql : (q:ℝ)+1 ≤ depth T := by
    have u : 2^q ≤ T := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) q).trans (by omega)
    unfold depth
    exact_mod_cast Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) u) 1
  have cap : (∑ p ∈ range (q+1), 1/tariff T p) ≤ 1 := by
    unfold tariff
    have a := Charges.inv_sum q
    have b := sqrt_le_sqrt ql
    have s : (∑ p ∈ range (q+1), 1/(2*√(depth T)*√((p:ℝ)+1))) =
        (∑ p ∈ range (q+1), 1/√((p:ℝ)+1)) * (2*√(depth T))⁻¹ := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [s,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let u := fun p => √(tariff T p)
  have sq (p : ℕ) : u p ^2 = tariff T p := sq_sqrt (tariff_pos ht p).le
  have c := sum_mul_sq_le_sq_mul_sq (range (q+1)) (fun p => 1/u p) (fun p => u p*v p)
  have un (p : ℕ) : 1/u p * (u p*v p) = v p := by
    have hp := (sqrt_pos.mpr (tariff_pos ht p)).ne'
    unfold u
    field_simp
  simp only [un,div_pow,one_pow,mul_pow,sq,e] at c
  exact c.trans (mul_le_of_le_one_left (sum_nonneg fun p _ =>
    mul_nonneg (tariff_pos ht p).le (sq_nonneg _)) cap)

theorem split_hits (L : Book σ T) (u : σ.U) (a n k : ℕ)
    (g : Fin T → ℝ) :
    ∑ t ∈ portion L u a (n+k), g t =
      (∑ t ∈ portion L u a n, g t) + ∑ t ∈ portion L u (a+n) k, g t := by
  simp only [portion,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  split_ifs <;> first | omega | ring

theorem group_hits (L : Book σ T) (u : σ.U) (a b n : ℕ)
    (g : Fin T → ℝ) :
    ∑ t ∈ portion L u a (n*b), g t =
      ∑ i ∈ range n, ∑ t ∈ portion L u (a+i*b) b, g t := by
  induction n with
  | zero =>
    have e : portion L u a 0 = ∅ := by
      ext t
      simp only [portion,mem_filter]
      exact iff_of_false (fun h => by omega) (notMem_empty _)
    rw [zero_mul,e,sum_empty,range_zero,sum_empty]
  | succ n ih => rw [Nat.succ_mul,split_hits,ih,sum_range_succ]

#print axioms span
#print axioms along
#print axioms group_hits
end Roster.Depth
