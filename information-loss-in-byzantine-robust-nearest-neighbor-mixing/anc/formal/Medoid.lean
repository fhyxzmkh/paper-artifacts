import Upper
open Finset
noncomputable section
namespace NNM
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

def cost (Y : ι → E) (z : E) := ∑ i, ‖Y i-z‖
def Med (Y : ι → E) (z : E) := ∀ i, cost Y z ≤ cost Y (Y i)
omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem med_exists [Nonempty ι] (Y : ι → E) : ∃ j, Med Y (Y j) := by
  obtain ⟨j,_,h⟩ := exists_min_image univ (fun i => cost Y (Y i)) univ_nonempty
  exact ⟨j,fun i => h i (mem_univ _)⟩

omit [NormedSpace ℝ E] in
theorem med_bound (H : Finset ι) (Y : ι → E) (M Z : E) (hz : Med Y Z)
    (p : 0 < (H.card : ℝ)) (cap : 2*(Hᶜ.card : ℝ) ≤ H.card) :
    (H.card : ℝ) * ‖Z-M‖ ≤ 7*(∑ i ∈ H, ‖Y i-M‖) ∧
    2*((H.card : ℝ) - Hᶜ.card)*‖Z-M‖ ≤ 7*(∑ i ∈ H, ‖Y i-M‖) := by
  let g : ℝ := H.card
  let b : ℝ := Hᶜ.card
  let D := ∑ i ∈ H, ‖Y i-M‖
  have card : (Fintype.card ι : ℝ) = g+b := by
    have t := card_add_card_compl H
    unfold g b
    exact_mod_cast t.symm
  have lt : (g-b)*‖Z-M‖-2*D ≤ cost Y Z - cost Y M := by
    have honest := sum_le_sum (s:=H) (fun i _ =>
      show ‖Z-M‖-2*‖Y i-M‖ ≤ ‖Y i-Z‖-‖Y i-M‖ from by
        have t := norm_sub_le_norm_sub_add_norm_sub Z (Y i) M
        rw [norm_sub_rev Z (Y i)] at t
        linarith)
    have other := sum_le_sum (s:=Hᶜ) (fun i _ =>
      show -‖Z-M‖ ≤ ‖Y i-Z‖-‖Y i-M‖ from by
        linarith [norm_sub_le_norm_sub_add_norm_sub (Y i) Z M])
    simp only [sum_sub_distrib, sum_const,nsmul_eq_mul,←mul_sum] at honest other
    unfold cost D g b
    rw [← sum_add_sum_compl H, ← sum_add_sum_compl H (fun i => ‖Y i-M‖)]
    linarith
  have upper (i : ι) : cost Y Z - cost Y M ≤ (g+b)*‖Y i-M‖ := by
    refine (sub_le_sub (hz i) (le_refl (cost Y M))).trans ?_
    unfold cost
    rw [← card, ← sum_sub_distrib]
    simpa only [card_univ,nsmul_eq_mul] using
      (sum_le_card_nsmul univ (fun j => ‖Y j-Y i‖-‖Y j-M‖) ‖Y i-M‖
        (fun j _ => by
          have t := norm_sub_le_norm_sub_add_norm_sub (Y j) M (Y i)
          rw [norm_sub_rev M (Y i)] at t
          linarith))
  have all := sum_le_sum (s:=H) (fun i _ => upper i)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at all
  have d0 : 0 ≤ D := by unfold D; positivity
  change 2*b ≤ g at cap
  change 0 < g at p
  change g * _ ≤ (g+b)*D at all
  constructor
  · change g * ‖Z-M‖ ≤ 7*D
    apply le_of_mul_le_mul_left _ p
    have u : 0 ≤ g*‖Z-M‖+D := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left lt p.le,all,mul_le_mul_of_nonneg_right cap u]
  · change 2*(g-b)*‖Z-M‖ ≤ 7*D
    apply le_of_mul_le_mul_left _ p
    nlinarith only [mul_le_mul_of_nonneg_left lt p.le,all,mul_le_mul_of_nonneg_right cap d0]

theorem first_rate (H : Finset ι) (S : ι → Finset ι) (x : ι → E) (Z : E)
    (near : ∀ i ∈ H, Near x i (S i)) (count : ∀ i ∈ H, (S i).card ≤ H.card)
    (pos : ∀ i ∈ H, 0 < ((S i).card : ℝ)) (p : 1 < (H.card : ℝ))
    (cap : 2*(Hᶜ.card : ℝ) ≤ H.card)
    (hz : Med (fun i => avg (S i) x) Z)
    (Q : E → ℝ) (L : ℝ) (lp : 0 ≤ L) (lo : ∀ v, ‖v‖ ≤ Q v) (hi : ∀ v, Q v ≤ L * ‖v‖) :
    Q (Z-avg H x) ≤ 14*L*((∑ i ∈ H, ∑ j ∈ H, Q (x j-x i)) /
        ((H.card : ℝ)*(H.card-1 : ℝ))) := by
  have a : 0 < (H.card : ℝ) := by linarith
  have u := med_bound H _ (avg H x) _ hz a cap
  have v := first_spread x H S near count pos a
  have c := sum_le_sum (s:=H) (fun i _ => sum_le_sum (s:=H) (fun j _ => lo (x j-x i)))
  refine (hi _).trans ?_
  rw [mul_comm 14 L, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ lp
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left u.1 a.le, v,c,
    mul_nonneg a.le (norm_nonneg (Z-avg H x))]

theorem second_rate (H : Finset ι) (S : ι → Finset ι) (x : ι → E) (Z : E)
    (near : ∀ i ∈ H, Near x i (S i)) (count : ∀ i ∈ H, (S i).card = H.card)
    (p : 0 < (H.card : ℝ)) (cap : 2*(Hᶜ.card : ℝ) ≤ H.card)
    (hz : Med (fun i => avg (S i) x) Z)
    (Q : E → ℝ) (L : ℝ) (lo : ∀ v, ‖v‖ ≤ Q v) (hi : ∀ v, Q v ≤ L * ‖v‖) :
    Q (Z-avg H x)^2 ≤ 392 * ((Hᶜ.card : ℝ) / (H.card - (Hᶜ.card : ℝ))) *
        L^2 * ((∑ j ∈ H, Q (x j - avg H x)^2) / (H.card : ℝ)) := by
  have med := med_bound H _ (avg H x) _ hz p cap
  have v := second_spread x H S near count p
  have c := cs H (fun i => ‖avg (S i) x - avg H x‖)
  have r := sum_le_sum (s:=H) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (lo (x i-avg H x)) 2)
  have pq : 0 ≤ Q (Z-avg H x) := (norm_nonneg _).trans (lo _)
  refine (pow_le_pow_left₀ pq (hi _) 2).trans ?_
  rw [mul_pow, mul_comm _ (L^2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have b : 0 < (H.card : ℝ) - Hᶜ.card := by linarith
  have aux := mul_le_mul med.1 med.2 (by positivity) (by positivity)
  have t := (c.trans v).trans (mul_le_mul_of_nonneg_left r (by positivity))
  rw [← mul_div_assoc 392,div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith only [aux,t]
end NNM
