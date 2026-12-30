import BoundedModel

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
open Spectral.Ridge.FilterMap
variable {H G u v β α : ℝ}

def cost (ε L B G H h γ x y z : ℝ) :=
  budgetV ε L/H +
  Real.sqrt (2*Real.exp B^2*G^4*x^2*(y+z)*(H*budgetV ε L)) +
  Real.sqrt (Real.exp ε*budgetD L*((h^2*(2/γ))^2*Real.sqrt y))

structure Admiss (Q : Channel T) (μ : Fin T → ℝ) (n : ℕ) (γ K ε β G B : ℝ) : Prop where
  ht : 0 < T
  hn : 0 < n
  hp : PureLDP Q ε
  hc : Calibrated Q μ
  hf : Faces Q γ
  hg : 0 < γ
  hk : 2 ≤ K
  ho : 0 ≤ omegaN n β
  hu : omegaN n β ≤ 1
  hr : n * omegaN n β ≤ G
  hb : omegaN n β * T ≤ B

variable {A M : Mat T} {W : Scores T}
def basic (J : Ridge.FilterMap (P Q) (diff Q A W) (H/T)) (n : ℕ) (β : ℝ) (i : Fin T) :=
  J.movement i + ((n:ℝ)*T)*J.higher (omegaN n β) i + (T:ℝ)*mix Q A W i

lemma avg (a : Admiss Q μ n γ K ε β G B) (ha : MatrixBound A L)
    (d : Design Q A W M L L L h) (hH : 0 < H)
    (hw : fourthP Q W ≤ (h^2*(2/γ))^2*Real.sqrt (momentRatio Q))
    (J : Ridge.FilterMap (P Q) (diff Q A W) (H/T)) :
    (∑ i, basic J n β i)/(T:ℝ) ≤
      cost ε L B G H h γ (T/n) (momentRatio Q) (1/T) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast a.ht
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.hn
  have hv := diff_bound ha d a.hp
  have h1 : (∑ i, J.movement i)/(T:ℝ) ≤ budgetV ε L/H := by
    apply (le_div_iff₀' hH).mpr
    rw [← mul_div_assoc, mul_div_right_comm]
    exact J.total_movement.trans hv
  have h2 := trace_estimate J a.ho a.hu a.hb hv
  unfold basic cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    add_div,add_div,mul_div_cancel_left₀ _ ht.ne',mul_assoc,mul_div_assoc,
    mul_div_cancel_left₀ _ ht.ne']
  refine add_le_add (add_le_add h1 (Real.le_sqrt_of_sq_le ?_)) (Real.le_sqrt_of_sq_le ?_)
  · rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg (n:ℝ))).trans ?_
    have := bV ε L
    have := mr_nn Q
    have := a.ho
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.hr 4)
          (by positivity)) (by positivity)) (by positivity)) (by positivity))
    unfold momentRatio
    field_simp

  · have := bD L
    exact (mix_bound ha a.hp W).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
open Spectral.Ridge.FilterMap
variable {H G u v β α : ℝ}

variable {A M : Mat T} {W : Scores T}
lemma parts (J : Ridge.FilterMap (P Q) (diff Q A W) (H/T)) (ho : 0 ≤ omegaN n β)
    (i : Fin T) : 0 ≤ basic J n β i ∧ (T:ℝ)*mix Q A W i ≤ basic J n β i := by
  have hh : 0 ≤ J.higher (omegaN n β) i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold Ridge.mass;split <;> positivity) (sq_nonneg _)
  have hm := mix_nn Q A W i
  have hc : 0 ≤ J.movement i := Ridge.dot_pos _
  unfold basic
  exact ⟨by positivity,le_add_of_nonneg_left (by positivity)⟩

lemma assemble (a : Admiss Q μ n γ K ε β G B) (ha : MatrixBound A L)
    (d : Design Q A W M L L L h)
    (J : Ridge.FilterMap (P Q) (diff Q A W) (H/T)) (i : Fin T)
    (hs : 1-v ≤ A i i) (hw : ∀ y, Real.exp ε * |W y i| ≤ u/2)
    (hc : basic J n β i + J.drift M i ≤ v^2) : Ready Q n ε β L h u v := by
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (mix_nn Q A W i)
  have hd : 0 ≤ J.drift M i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨_,_,_,_,J,i,ha,d,hs,hw,?_,(parts J a.ho i).2.trans (le_trans (le_add_of_nonneg_right hd) hc)⟩
  unfold basic at hc
  unfold Ridge.FilterMap.loss
  linarith

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
open Spectral.Ridge.FilterMap
variable {H G u v β α : ℝ}
variable {Z c : ℝ}
lemma new_filter (Q : Channel T) (A : Mat T) (W : Scores T) (ht : 0 < T) (hH : 0 < H) :
    Nonempty (Ridge.FilterMap (P Q) (diff Q A W) (H/T)) :=
  Ridge.exists_filter _ (uniformAverage_nonneg Q) (by positivity)

lemma zero_case {η : ℝ} (a : Admiss Q μ n γ K ε β G B) (hH : 0 < H)
    (hz : 1 ≤ Z) (hu : 0 < u) (hv : 0 < v) (he : 0 < η)
    (ha : 0 < α) (hi : α ≤ ((band (q Q K μ) (0-η) (0+η)).card:ℝ)/T)
    (hcost : cost ε Z B G H c γ (T/n) (momentRatio Q) (1/T)/α + η^2 ≤ v^2) :
    Ready Q n ε β Z c u v := by
  let I := band (q Q K μ) (0-η) (0+η)
  have d := enlarge (c:=c) (Z:=Z) (zero_design a.hc I)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith [sq_nonneg c])
  obtain ⟨J⟩ := new_filter Q (truncate I) (fun _ _ => 0) a.ht hH
  have hx : MatrixBound (truncate I) Z := by
    refine ⟨?_,d.op⟩
    intro i j
    simp [truncate,unit]
    split_ifs <;> simp
  have g (j : Fin T) : |little I μ j| ≤ η := by
    by_cases hj : j ∈ I
    · have hj' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      rw [zero_add] at hj'
      have hd := pos_d a.hf a.hg a.hk j
      have hd' := Real.sqrt_le_one.mpr (bounds a.hf a.hg a.hk j).2
      have he' := (div_lt_iff₀ (Real.sqrt_pos.mpr hd)).mp hj'
      rw [little,ite_eq_left hj,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (a.hc j).1.le)]
      exact he'.le.trans (mul_le_of_le_one_right he.le hd')
    · simp [little,hj,he.le]

  have ht := avg a hx d hH (by simp [fourthP];positivity) J
  obtain ⟨i,hj,hi'⟩ := choose_in (fun i => (parts J a.ho i).1) ha a.ht hi ht
  refine assemble a hx d J i (by change i ∈ I at hj; simp [truncate,hj,unit,hv.le])
    (by intro y; simp; positivity) ((add_le_add hi' ?_).trans hcost)
  let g' := little I μ
  have hd : J.drift (fun j t => g' j * unit j t) i ≤ η^2 := by
    have e (j : Fin T) : Ridge.dot (fun t => g' j * unit j t) (J.C (unit i)) = g' j * J.C (unit i) j := by
      simp [Ridge.dot,unit,mul_ite,ite_mul]
    have e1 : Ridge.dot (unit i) (unit i) = 1 := by simp [Ridge.dot,unit]
    have h := (J.basic (unit i)).1.trans_eq e1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg η)).trans_eq (mul_one _))
    unfold drift
    simp only [e,mul_pow]
    change _ ≤ η^2 * (∑ j, J.C (unit i) j * J.C (unit i) j)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((g j).trans (le_abs_self η))) (sq_nonneg _)
  exact hd

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
open Spectral.Ridge.FilterMap
variable {H G u v β α : ℝ}
variable {Z c : ℝ}
lemma pos_case {b η : ℝ} (a : Admiss Q μ n γ K ε β G B) (hH : 0 < H)
    (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hsup : Real.exp ε * (c * FaceSharp.mesh T γ K) ≤ u/2) (hb : b ≤ c) (he : 0 < η) (he' : η < b) (hband : 1-v ≤ (b-η)/(b+η))
    (ha : 0 < α) (hi : α ≤ ((band (q Q K μ) (b-η) (b+η)).card:ℝ)/T)
    (hcost : (cost ε Z B G H c γ (T/n) (momentRatio Q) (1/T)
        + (2*(b-η)^2*K^2/γ)*fraction (q Q K μ) (b-η))/α ≤ v^2) :
    Ready Q n ε β Z c u v := by
  let I := band (q Q K μ) (b-η) (b+η)
  have h := sub_pos.mpr he'
  have hK : 0 < K := by linarith [a.hk]
  have hγ := a.hg
  have hs := pow_le_pow_left₀ h.le (show b-η ≤ c by linarith) 2
  have d := enlarge (Z:=Z) (positive_design a.hc a.hf a.hg a.hk h a.ht)
    (pow_le_pow_left₀ (by positivity) hl 2)
    (by rw [Real.sq_sqrt (by positivity)];exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hf)
    (by rw [Real.sq_sqrt (by positivity)];exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hg) hs
  obtain ⟨J⟩ := new_filter Q (means Q K μ (b-η)) (proxy Q K (b-η)) a.ht hH
  have hx : MatrixBound (means Q K μ (b-η)) Z := ⟨Spectral.feasible a.hf a.hg a.hk h,d.op⟩
  have ht := avg a hx d hH (proxy_fourth a.hf a.hg a.hk hs a.ht) J
  let M := mismatch Q K μ (b-η)
  have hd : (∑ i, J.drift M i)/(T:ℝ) ≤ (2*(b-η)^2*K^2/γ)*fraction (q Q K μ) (b-η) := by
    have h0 : 0 < γ/2 := by positivity
    have he1 := (le_div_iff₀' h0).mpr (mismatch_bound a.hf a.hg a.hk h μ)
    have ht' : 0 < (T:ℝ) := by exact_mod_cast a.ht
    refine (div_le_div_of_nonneg_right ((J.drift_bound _).trans he1) ht'.le).trans_eq ?_
    unfold fraction
    field_simp
  have hh (i : Fin T) : 0 ≤ basic J n β i + J.drift M i :=
    add_nonneg (parts J a.ho i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨i,hj,hj'⟩ := choose_in hh ha a.ht hi
    (by rw [Finset.sum_add_distrib,add_div];exact add_le_add ht hd :
      _ ≤ cost ε Z B G H c γ (T/n) (momentRatio Q) (1/T) + (2*(b-η)^2*K^2/γ)*fraction (q Q K μ) (b-η))
  refine assemble a hx d J i ?_ ?_ (hj'.trans hcost)
  case refine_2 =>
    intro y
    have heq : proxy Q K (b-η) y i = (b-η)*proxy Q K 1 y i := by unfold proxy;ring
    rw [heq,abs_mul,abs_of_pos h]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : b-η ≤ c)
      (FaceSharp.small_coeff a.hf a.hg a.hk y i) (abs_nonneg _) (by linarith))
      (Real.exp_pos ε).le) hsup
  obtain ⟨hr,hl'⟩ := Finset.mem_sdiff.mp hj
  have hi' : b-η ≤ q Q K μ i := le_of_not_gt fun h => hl' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Spectral.signal a.hf a.hg a.hk hi']
  exact hband.trans (div_le_div_of_nonneg_left h.le (h.trans_le hi') (Finset.mem_filter.mp hr).2.le)


end Balanced
end


#print axioms Balanced.pos_case
#print axioms Balanced.zero_case
