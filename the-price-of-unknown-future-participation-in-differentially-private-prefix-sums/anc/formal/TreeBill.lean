import Slab
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Transfer
variable {T : ℕ} {σ : Domain}

/-- Successive slabs have lengths that are powers of four. Each nonfinal
slab has at least its own length left and less than seven times that much. -/
inductive Plan : ℕ → List ℕ → Prop
  | last : Plan 1 [0]
  | cons {q n : ℕ} {s : List ℕ} (lo : 4^q ≤ n) (hi : n < 7*4^q)
      (tail : Plan n s) : Plan (4^q+n) (q::s)

theorem plan_exists (N : ℕ) (ht : 0 < N) : ∃ s, Plan N s := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases e : N=1
    · exact ⟨_,e.symm ▸ Plan.last⟩
    let q := Nat.log 4 (N/2)
    have u : 4^q ≤ N/2 := Nat.pow_log_le_self _ (by omega)
    have l : N/2 < 4^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at l
    have p : (0:ℕ)<4^q := by positivity
    obtain ⟨s,h⟩ := ih (N-4^q) (by omega) (by omega)
    have z := Plan.cons (q:=q) (by omega) (by omega) h
    rw [Nat.add_sub_of_le (by omega : 4^q ≤ N)] at z
    exact ⟨_,z⟩

def total (g : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | a, q::s => g a q + total g (a+4^q) s

theorem win_nn {V : ℕ → ℝ} (pos : ∀ i, 0 ≤ V i) (a n : ℕ) :
    0 ≤ win a n V := by unfold win; exact sum_nonneg fun _ _ => pos _

theorem shorter {V : ℕ → ℝ} (pos : ∀ i, 0 ≤ V i) (a : ℕ) {n m : ℕ} (h : n ≤ m) :
    win a n V ≤ win a m V := by
  unfold win
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => pos _

/-- Each slab may borrow from a short initial part of its successor.
The extra term on the left keeps those rows available for its predecessor. -/
theorem accounting {n a c : ℕ} {s : List ℕ} (plan : Plan n s)
    (fit : a+n ≤ T) (credit : 8*c < n+8)
    (g : ℕ → ℕ → ℝ) (V : ℕ → ℝ) (pos : ∀ i, 0 ≤ V i)
    (last : ∀ j < T, g j 0 ≤ 2*V j)
    (next : ∀ j q, j+4^q+4^q ≤ T →
      ∃ x : ℝ, 0 ≤ x ∧ g j q ≤ win j (4^q) V + (4:ℝ)^q*x ∧
        ∀ t, j+4^q ≤ t → t < T → x ≤ V t) :
    total g a s + 8*win a c V ≤ 10*win a n V := by
  induction plan generalizing a c with
  | last =>
    have h := shorter pos a (show c ≤ 1 by omega)
    have e : win a 1 V = V a := by simp [win]
    simp only [total,add_zero]
    linarith [last a (by omega)]
  | @cons q n s lo hi tail ih =>
    let k := (4^q+7)/8
    have hp : (0:ℕ) < 4^q := by positivity
    have v := ih (a:=a+4^q) (c:=k) (by omega) (by unfold k; omega)
    obtain ⟨x,hx,e,u⟩ := next a q (by omega)
    have b : (4:ℝ)^q*x ≤ 8*win (a+4^q) k V := by
      have l : (4:ℝ)^q ≤ 8*k := by exact_mod_cast (show 4^q ≤ 8*k by unfold k; omega)
      have p : (k:ℝ)*x ≤ win (a+4^q) k V := by
        calc
          _ = ∑ _ ∈ range k, x := by simp
          _ ≤ _ := by
            apply sum_le_sum
            intro i h
            have z := mem_range.mp h
            exact u _ (by omega) (by unfold k at z; omega)
      linarith [mul_le_mul_of_nonneg_right l hx]
    rw [total,cut a (4^q) n]
    have w := shorter pos a (show c ≤ 4^q by omega)
    linarith [win_nn pos a (4^q)]

theorem total_nn {g : ℕ → ℕ → ℝ} (pos : ∀ a q, 0 ≤ g a q) (a : ℕ) (s : List ℕ) :
    0 ≤ total g a s := by
  induction s generalizing a with
  | nil => exact le_rfl
  | cons q s ih => exact add_nonneg (pos a q) (ih _)

theorem root_cs {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √x*√y + √u*√v ≤ √(x+u)*√(y+v) := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := sq_nonneg (√x*√v - √u*√y)
  simp only [add_sq,sub_sq,mul_pow,sq_sqrt hx,sq_sqrt hy,sq_sqrt hu,sq_sqrt hv,
    sq_sqrt (add_nonneg hx hu),sq_sqrt (add_nonneg hy hv)] at h ⊢
  linarith

def res (L : Book σ T) (B : Mat T) (a q : ℕ) := reserve L B a (4^q)
def rate (f : ℕ → ℝ) (a q : ℕ) := pay f a (4^q)
theorem rate_nn (f : ℕ → ℝ) (a q : ℕ) : 0 ≤ rate f a q := by
  unfold rate pay
  positivity

theorem combine_cost {n a : ℕ} {s : List ℕ} (plan : Plan n s)
    (fit : a+n ≤ T) (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (f : ℕ → ℝ) (pos : ∀ t, 0 ≤ f t) (mono : Monotone f) :
    total (slab L f) a s ≤ 2048*depth T*√(total (res L B) a s)*√(total (rate f) a s) := by
  induction plan generalizing a with
  | last =>
    simp only [total,add_zero]
    exact slab_bound L B h ht a 0 fit f pos mono
  | @cons q n s lo hi tail ih =>
    have e := ih (a:=a+4^q) (by omega)
    have t := slab_bound L B h ht a q (by omega) f pos mono
    have p : ∀ i j, 0 ≤ res L B i j := fun _ _ => reserve_nn _ _ _ _
    have m := root_cs (p a q) (rate_nn f a q)
      (total_nn p (a+4^q) s) (total_nn (rate_nn f) (a+4^q) s)
    have d := mul_le_mul_of_nonneg_left m (show 0 ≤ 2048*depth T from
      mul_nonneg (by norm_num) (depth_spec ht).1.le)
    simp only [total]
    unfold res rate at *
    linarith only [e,t,d]

theorem pay_total {s : List ℕ} (plan : Plan T s)
    (f : ℕ → ℝ) (pos : ∀ t, 0 ≤ f t) (mono : Monotone f) :
    total (rate f) 0 s ≤ 10*win 0 T (fun t => (f t)^2) := by
  have last (i : ℕ) (_ : i < T) : rate f i 0 ≤ 2*(f i)^2 := by
    simp [rate,pay]
    nlinarith [sq_nonneg (f i)]
  have h := accounting (T:=T) (a:=0) (c:=0) plan (by omega) (by omega) (rate f)
    (fun t => (f t)^2) (fun _ => sq_nonneg _) last
  simp only [show win 0 0 (fun t => (f t)^2) = 0 by simp [win],mul_zero,add_zero] at h
  apply h
  intro j q _
  refine ⟨(f (j+4^q-1))^2,sq_nonneg _,?_,?_⟩
  · unfold rate pay
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact le_add_of_nonneg_left (win_nn (fun _ => sq_nonneg _) _ _)
  · intro t l _
    exact pow_le_pow_left₀ (pos _) (mono (by omega)) 2

theorem one_peak (L : Book σ T) (a : ℕ) : peak L a 1 ≤ 1 := by
  unfold peak
  apply Finset.sup_le_iff.mpr
  intro u _
  apply card_le_one.mpr
  intro i hi j hj
  have l := (mem_filter.mp hi).2
  have r := (mem_filter.mp hj).2
  exact Fin.ext (by omega)

theorem sum_rows (B : Mat T) :
    win 0 T (fun i => energy (rows B i) + 1) = trace (cov B) + T := by
  simp only [win,zero_add,sum_add_distrib,trace]
  rw [sum_fin_eq_sum_range]
  have e : ∑ i ∈ range T, energy (rows B i) =
      ∑ i ∈ range T, if h : i < T then cov B ⟨i,h⟩ ⟨i,h⟩ else 0 := by
    apply sum_congr rfl
    intro i hi
    simp [rows,mem_range.mp hi,cov,energy,dot,pow_two]
  rw [e]
  simp

theorem res_total {s : List ℕ} (plan : Plan T s) (ht : 0 < T)
    (L : Book σ T) (B : Mat T) (h : Tested L (cov B)) :
    total (res L B) 0 s ≤ 20*trace (cov B) := by
  let V := fun i => energy (rows B i) + 1
  have pos : ∀ i, 0 ≤ V i := fun i => add_nonneg (enn _) one_pos.le
  have last (i : ℕ) (_ : i < T) : res L B i 0 ≤ 2*V i := by
    have t : (peak L i 1:ℝ) ≤ 1 := by exact_mod_cast one_peak L i
    have z := pow_le_pow_left₀ (by positivity) t 2
    simp only [res,reserve,spend,pow_zero,Nat.cast_one,one_mul,win,range_one,
      sum_singleton,add_zero,V]
    linarith [enn (rows B i)]
  have v := accounting (T:=T) (a:=0) (c:=0) plan (by omega) (by omega) (res L B) V pos last
  simp only [show win 0 0 V = 0 by simp [win],mul_zero,add_zero] at v
  have b : 10*win 0 T V ≤ 20*trace (cov B) := by
    unfold V
    rw [sum_rows]
    linarith [diag_lower h]
  apply le_trans _ b
  apply v
  intro j q fit
  refine ⟨(peak L j (4^q):ℝ)^2,sq_nonneg _,?_,?_⟩
  · unfold res reserve spend
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply add_le_add _ le_rfl
    unfold win V
    exact sum_le_sum fun i _ => le_add_of_nonneg_right one_pos.le
  · intro t l u
    exact (after (peak_test L B h ht j (4^q) (by omega)) t l u).trans
      (le_add_of_nonneg_right one_pos.le)

theorem tree_bill {s : List ℕ} (plan : Plan T s) (ht : 0 < T)
    (L : Book σ T) (M : Mat T) (h : Tested L M)
    (f : ℕ → ℝ) (pos : ∀ t, 0 ≤ f t) (mono : Monotone f) :
    total (slab L f) 0 s ≤ 40960*depth T*√(trace M)*√(win 0 T (fun t => (f t)^2)) := by
  obtain ⟨B,_,rfl⟩ := cholesky M h.1 h.2.1
  have r := res_total plan ht L B h
  have u := pay_total plan f pos mono
  have d := (depth_spec ht).1
  have t := combine_cost plan (a:=0) (by omega) L B h ht f pos mono
  have z := win_nn (V:=fun t => (f t)^2) (fun _ => sq_nonneg _) 0 T
  have p := sqrt_le_sqrt (u.trans (show 10*win 0 T (fun t => (f t)^2) ≤
      20*win 0 T (fun t => (f t)^2) by linarith))
  have e := sqrt_le_sqrt r
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 20)] at p e
  apply t.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2048*depth T))
    p (sqrt_nonneg _) (by positivity)).trans
  exact le_of_eq (by
    linear_combination (2048*depth T*√(trace (cov B))*√(win 0 T (fun t => (f t)^2))) *
      sq_sqrt (by norm_num : (0:ℝ) ≤ 20))

#print axioms plan_exists
#print axioms accounting
#print axioms tree_bill
end Roster.Depth
