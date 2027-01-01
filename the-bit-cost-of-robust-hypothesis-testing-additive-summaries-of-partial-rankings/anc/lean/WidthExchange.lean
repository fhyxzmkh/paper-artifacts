import WidthBridge
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {m n : ℕ}

def mark (s : Bridge m) (i : Fin (2*m)) : ℝ := if i ∈ s.val then 1 else -1
def cut (r : ℕ) (i : Fin n) : ℝ := if i.val < r then 1 else 0
def walk (s : Bridge m) (r : ℕ) : ℝ := ∑ i, cut r i * mark s i

theorem mark_sum (s : Bridge m) : ∑ i, mark s i = 0 := by
  have he (i) : mark s i = 2*(if i ∈ s.val then (1:ℝ) else 0)-1 := by
    unfold mark;split <;> norm_num
  simp only [he,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,card_fin,(mem_powersetCard.mp s.property).2]
  push_cast;ring

theorem mark_square (s : Bridge m) (i) : mark s i ^ 2 = 1 := by
  unfold mark;split <;> norm_num

theorem walk_le (s : Bridge m) {r : ℕ} (hr : r ≤ 2*m) : walk s r ≤ peak s.val := by
  have he (i) : cut r i * mark s i = 2 * (if i ∈ s.val then cut r i else 0) - cut r i := by
    unfold mark;split <;> ring
  have ht : (∑ i : Fin (2*m), cut r i) = (r:ℝ) := by
    unfold cut;rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast nup_full r hr
  have hs : ∑ i ∈ s.val, cut r i = (nup s.val r:ℝ) := by
    unfold cut nup; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hp : 2*nup s.val r ≤ peak s.val + r := Nat.sub_le_iff_le_add.mp
    (Finset.le_sup (f := fun j => 2*nup s.val j-j) (mem_range.mpr (Nat.lt_succ_of_le hr)))
  simp only [walk,he,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,ht,hs]
  rw [sub_le_iff_le_add]
  exact_mod_cast hp

def exchange (i j : Fin (2*m)) (s : Bridge m) : Bridge m :=
  ⟨s.val.map (Equiv.swap i j).toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_map,(mem_powersetCard.mp s.property).2]⟩⟩

theorem exchange_mem (i j t : Fin (2*m)) (s : Bridge m) :
    t ∈ (exchange i j s).val ↔ Equiv.swap i j t ∈ s.val := by
  simp [exchange]

theorem exchange_inv (i j : Fin (2*m)) : Function.Involutive (exchange i j) := by
  intro s
  apply Subtype.ext
  ext t
  simp [exchange_mem]

theorem walk_delta (i j : Fin (2*m)) (s : Bridge m) (r : ℕ) :
    walk s r - walk (exchange i j s) r = (cut r i - cut r j) * (mark s i - mark s j) := by
  have he (t) : cut r t * mark s t - cut r t * mark (exchange i j s) t =
      (if t=i then cut r i * (mark s i - mark s j) else 0) -
      (if t=j then cut r j * (mark s i - mark s j) else 0) := by
    have ht : mark (exchange i j s) t = mark s (Equiv.swap i j t) := by simp [mark,exchange_mem]
    rw [ht]
    by_cases hi : t = i
    · subst t; by_cases h : i = j
      · subst j;simp
      · simp [h];ring
    by_cases hj : t = j
    · subst t;simp [hi];ring
    simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  unfold walk
  rw [← sum_sub_distrib]
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true];ring

theorem walk_drift (s : Bridge m) (r : ℕ) :
    ∑ i, ∑ j, (walk s r - walk (exchange i j s) r) = 2*(2*m:ℝ)*walk s r := by
  have h (i j) : walk s r - walk (exchange i j s) r =
      cut r i * mark s i - cut r i * mark s j - mark s i * cut r j + cut r j * mark s j := by
    rw [walk_delta];ring
  simp_rw [h]
  unfold walk
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_fin,nsmul_eq_mul,
    ← mul_sum,← sum_mul,mark_sum,mul_zero,zero_mul]
  push_cast; ring


theorem pair_sq {T : Type} [Fintype T] (w a : T → ℝ) :
    ∑ i, ∑ j, (w i*w j*(a i-a j)^2) =
      2 * ((∑ i, w i)*(∑ i, w i*a i^2) - (∑ i, w i*a i)^2) := by
  have he (i j) : w i*w j*(a i-a j)^2 =
      (w i*a i^2)*w j + w i*(w j*a j^2) - 2*(w i*a i)*(w j*a j) := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul];ring

theorem swap_sq (s : Bridge m) (a : Fin (2*m) → ℝ) :
    ∑ i, ∑ j, ((a i-a j) * (mark s i-mark s j))^2 =
    4 * ((2*m:ℝ)*(∑ i, a i ^ 2) - (∑ i, a i)^2) + 4 * (∑ i, mark s i*a i)^2 := by
  have he (i j) : ((a i-a j)*(mark s i-mark s j))^2 =
      2 * ((1:ℝ)*1*(a i-a j)^2) - 2 * (mark s i*mark s j*(a i-a j)^2) := by
    rw [mul_pow,sub_sq (mark s i),mark_square,mark_square];ring
  simp only [he,sum_sub_distrib,← mul_sum]
  have ha := pair_sq (fun _ => 1) a
  simp only [one_mul,sum_const,card_fin,nsmul_eq_mul,mul_one] at ha
  rw [ha,pair_sq (mark s) a,mark_sum]
  push_cast;ring

theorem cut_mass {r : ℕ} (hr : r ≤ n) : ∑ i : Fin n, cut r i = (r:ℝ) := by
  unfold cut
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast nup_full r hr

theorem cut_sq {r t : ℕ} (hr : r ≤ n) (ht : t ≤ n) :
    ∑ i : Fin n, (cut r i - cut t i)^2 = |(r:ℝ)-t| := by
  have aux (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) (h : v ≤ u) :
      ∑ i : Fin n, (cut u i - cut v i)^2 = |(u:ℝ)-v| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),← cut_mass hu,← cut_mass hv,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold cut; split_ifs <;> first | norm_num;done | omega
  rcases le_total r t with h|h
  · rw [abs_sub_comm,← aux t r ht hr h]
    exact sum_congr rfl fun _ _ => sub_sq_comm _ _
  exact aux _ _ hr ht h

theorem walk_dist (s : Bridge m) {r t : ℕ} (hr : r ≤ 2*m) (ht : t ≤ 2*m) :
    4 * ((2*m:ℝ)*|(r:ℝ)-t| - ((r:ℝ)-t)^2) ≤
      ∑ i, ∑ j, ((walk s r - walk (exchange i j s) r) -
                 (walk s t - walk (exchange i j s) t))^2 := by
  let a := fun i : Fin (2*m) => cut r i - cut t i
  have he (i j) : walk s r - walk (exchange i j s) r - (walk s t - walk (exchange i j s) t) =
      (a i - a j) * (mark s i - mark s j) := by
    rw [walk_delta,walk_delta];unfold a;ring
  simp only [he]
  rw [swap_sq,show (∑ i, a i ^ 2) = _ from cut_sq hr ht,
    show (∑ i, a i) = (r:ℝ)-t by unfold a;rw [sum_sub_distrib,cut_mass hr,cut_mass ht]]
  exact le_add_of_nonneg_right (by positivity)

end Wd
end Certificate