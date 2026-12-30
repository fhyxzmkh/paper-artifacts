import RidgeFilter
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Filter Topology
namespace Spectral.Ridge
variable {T : ℕ} {ω : ℝ}

def mass (ω : ℝ) (I : Finset (Fin T)) : ℝ := if 2 ≤ I.card then ω^I.card else 0
lemma power_mass (T : ℕ) (t : ℝ) : ∑ I : Finset (Fin T), t^I.card = (1+t)^T := by
  have h := Fintype.prod_add (fun _ : Fin T => t) (fun _ => (1:ℝ))
  simpa [add_comm t 1] using h.symm

theorem higher_sum (ht : 0 < T) (ho : 0 ≤ ω) (hu : ω*T ≤ 1) :
    (∑ I : Finset (Fin T), mass ω I) ≤ (ω*T)^2 * Real.exp 1 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have he : (1+1/(T:ℝ))^T ≤ Real.exp 1 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (show 1+1/(T:ℝ) ≤ Real.exp (1/T) by simpa [add_comm] using (Real.add_one_le_exp (1/(T:ℝ)))) T) ?_
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ h.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← power_mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  unfold mass
  split
  · next hI =>
    have e : ω^I.card = (ω*T)^I.card * (1/(T:ℝ))^I.card := by
      rw [← mul_pow]; congr 1;field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hu hI) (by positivity)
  · positivity

namespace FilterMap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {w : Row T → ℝ} {V : Row T → ι → ℝ} {τ : ℝ}
    (D : FilterMap w V τ)

def higher (ω : ℝ) (i : ι) :=
  ∑ I : Finset (Fin T), mass ω I * inner w (walshChar I) (image V (D.C (unit i))) ^ 2

theorem walsh_bound (hm : ∑ y, w y = 1) (ht : 0 < T) (ho : 0 ≤ ω) (hu : ω*T ≤ 1) :
    (∑ i, D.higher ω i) ≤ τ*((ω*T)^2*Real.exp 1) := by
  have e (I : Finset (Fin T)) : inner w (walshChar I) (walshChar I) = 1 := by
    have f (y : Row T) : walshChar I y * walshChar I y = 1 := by
      rw [walshChar,← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => by cases y j <;> norm_num [sign]
    simp only [inner,f,mul_one,hm]
  have h := D.total_test (@walshChar T) (mass ω) (fun I => by unfold mass;split <;> positivity)
  simp only [e,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (higher_sum ht ho hu) D.pos.le)

def movement (i : ι) := dot (unit i - D.C (unit i)) (unit i - D.C (unit i))

theorem first_moment (a : ι → ℝ) : (∑ i, dot a (D.C (unit i)) ^ 2) ≤ dot a a := by
  have he (i : ι) : dot a (D.C (unit i)) = D.C a i := by
    rw [← D.symmetry]
    simp [dot,unit,mul_ite]
  simp only [he,sq]
  exact (D.basic a).1

/-- The average loss from filtering, expressed on the scale used by the count
comparison. The square root of T/n controls BOTH error terms. -/
theorem combined {n : ℕ} {R B : ℝ} (hm : ∑ y, w y = 1) (ht : 0 < T) (hn : 0 < n)
    (ho : 0 ≤ ω) (hu : ω*T ≤ 1) (hr : n*ω ≤ R)
    (hs : ∑ i, inner w (fun y => V y i) (fun y => V y i) ≤ B)
    (hτ : τ = 1/((T:ℝ)*Real.sqrt ((T:ℝ)/n))) :
    (∑ i, (D.movement i + ((n:ℝ)*T) * D.higher ω i)) / (T:ℝ) ≤
      (B+R^2*Real.exp 1)*Real.sqrt ((T:ℝ)/n) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := Real.sqrt ((T:ℝ)/n)
  have h0 : 0 < u := by unfold u;positivity
  have hu2 : u^2 = (T:ℝ)/n := Real.sq_sqrt (by positivity)
  have hm' : (∑ i, D.movement i)/(T:ℝ) ≤ B*u := by
    have h := D.total_movement.trans hs
    conv_lhs at h => lhs; rw [hτ]
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ ht']
    unfold movement
    exact h.trans_eq (by unfold u;ring)
  have hw' := mul_le_mul_of_nonneg_left
    (D.walsh_bound hm ht ho hu) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have hw : (n:ℝ)*(∑ i, D.higher ω i) ≤ R^2*Real.exp 1*u := by
    refine hw'.trans ?_
    rw [hτ]
    change (n:ℝ) * (1 / ((T:ℝ)*u) * ((ω*T)^2 * Real.exp 1)) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) (Real.exp_pos 1).le) h0.le)
    apply le_of_eq
    field_simp
    rw [hu2]
    field_simp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_div,add_mul]
  exact add_le_add hm' ((le_of_eq (by field_simp : ((n:ℝ)*T)*(∑ i, D.higher ω i)/T =
    (n:ℝ)*(∑ i, D.higher ω i))).trans hw)

end FilterMap
#print axioms FilterMap.combined
#print axioms FilterMap.first_moment
end Spectral.Ridge
