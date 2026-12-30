import Bounded
import Paper.ArbitraryTolerance

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

def scale (ε : ℝ) := 64*Real.exp ε
def cap (ε R : ℝ) := 32*scale ε*R^2*Real.exp 1
lemma select_column (hp : PureLDP Q ε) (hc : Calibrated Q μ) (ht : 8 ≤ T)
    (ho : 0 ≤ ω) (hu : ω*T ≤ 1) (hr : n*ω ≤ R) (hR : 0 < R)
    (I : Finset (Fin T)) (hi : AtLeastHalf I)
    (J : Ridge.FilterMap (P Q) (err Q (truncate I) (fun _ _ => 0)) (scale ε/T)) :
    ∃ i ∈ I, J.movement i ≤ (1/2:ℝ)^2 ∧ (n:ℝ)^2*J.higher ω i ≤ cap ε R := by
  have ht0 : 0 < T := by omega
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht0
  have hm : (∑ i, J.movement i)/(T:ℝ) ≤ 1/32 := by
    have h := J.total_movement.trans ((zero_design hc I).budget hp)
    rw [show 2*(Real.exp ε * 1^2+(0:ℝ)^2) = scale ε*(1/32) by unfold scale;ring] at h
    apply (mul_le_mul_iff_right₀ (by unfold scale;positivity : 0 < scale ε)).mp
    rw [← mul_div_assoc,mul_div_right_comm]
    exact h
  have hH : 0 < scale ε := by unfold scale;positivity
  have hC : 0 < cap ε R := by unfold cap; positivity
  have hd : ((n:ℝ)^2/cap ε R * ∑ i, J.higher ω i)/(T:ℝ) ≤ 1/32 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (J.walsh_bound (total Q) ht0 ho hu) (by positivity : 0 ≤ (n:ℝ)^2/cap ε R)) ht'.le).trans ?_
    have hh := pow_le_pow_left₀ (by positivity) hr 2
    unfold cap
    field_simp
    nlinarith only [hh]
  have ha : (1/4 : ℝ) ≤ I.card/T := by
    unfold AtLeastHalf at hi
    rw [le_div_iff₀ ht']
    have h : T ≤ 4*I.card := by omega
    have : (T:ℝ) ≤ 4*(I.card:ℝ) := by exact_mod_cast h
    linarith
  have hx (i : Fin T) : 0 ≤ J.movement i := Ridge.dot_pos _
  have hy (i : Fin T) : 0 ≤ J.higher ω i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold Ridge.mass; split <;> positivity) (sq_nonneg _)
  have hf (i : Fin T) : 0 ≤ J.movement i + (n:ℝ)^2/cap ε R * J.higher ω i :=
    add_nonneg (hx i) (mul_nonneg (by positivity) (hy i))
  have hs := add_le_add hm hd
  rw [← add_div,Finset.mul_sum,← Finset.sum_add_distrib] at hs
  obtain ⟨i,hi',h⟩ := choose_in hf (by norm_num) ht0 ha hs
  refine ⟨i,hi',?_,?_⟩
  · linarith only [h,mul_nonneg (by positivity : 0 ≤ (n:ℝ)^2/cap ε R) (hy i)]
  · rw [div_mul_eq_mul_div] at h
    apply (div_le_one hC).mp
    linarith only [h,hx i]

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

lemma first (hc : Calibrated Q μ) (ht : 0 < T) (hv : 0 ≤ v)
    (I : Finset (Fin T)) (hi : ∀ j ∈ I, μ j ≤ v)
    (J : Ridge.FilterMap (P Q) (err Q (truncate I) (fun _ _ => 0)) (H/T)) (i : Fin T) :
    (∑ j, coeff Q (Ridge.image (err Q (truncate I) (fun _ _ => 0)) (J.C (unit i))) {j} ^ 2) ≤ v^2 := by
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast ht : 0 < (T:ℝ))).mp
  rw [High.level_one (zero_design hc I) J i]
  let g' := little I μ
  have g (j : Fin T) : |g' j| ≤ Real.sqrt T*v := by
    by_cases hj : j ∈ I
    · rw [show g' j = Real.sqrt T * μ j by simp [g',little,hj],
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc j).1.le)]
      exact mul_le_mul_of_nonneg_left (hi j hj) (Real.sqrt_nonneg _)
    · simp [g',little,hj,mul_nonneg (Real.sqrt_nonneg _) hv]

  have hd : J.drift (fun j t => g' j * unit j t) i ≤ (Real.sqrt T*v)^2 := by
    have e (j : Fin T) : Ridge.dot (fun t => g' j * unit j t) (J.C (unit i)) = g' j * J.C (unit i) j := by
      simp [Ridge.dot,unit,mul_ite,ite_mul]
    have e1 : Ridge.dot (unit i) (unit i) = 1 := by simp [Ridge.dot,unit]
    have h := (J.basic (unit i)).1.trans_eq e1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg (Real.sqrt T*v))).trans_eq (mul_one _))
    unfold drift
    simp only [e,mul_pow]
    change _ ≤ (Real.sqrt T)^2*v^2 * (∑ j, J.C (unit i) j * J.C (unit i) j)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← sq,← mul_pow (Real.sqrt T) v]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((g j).trans (le_abs_self (Real.sqrt T*v)))) (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hd
  exact hd

def factor (ε R : ℝ) := R * (8192*Real.exp ε) + cap ε R

lemma walsh (hc : Calibrated Q μ) (ht : 0 < T) (hv : 0 ≤ v)
    (I : Finset (Fin T)) (hi : ∀ j ∈ I, μ j ≤ v)
    (J : Ridge.FilterMap (P Q) (err Q (truncate I) (fun _ _ => 0)) (H/T)) (i : Fin T)
    (ho : 0 ≤ ω) (hr : n*ω ≤ R) (hR : 0 < R)
    (hh : (n:ℝ)^2*J.higher ω i ≤ cap ε R)
    (hs : s^2 ≤ ξ) (hg : n*s^2*v^2 ≤ ξ*(8192*Real.exp ε))
    {a : ℝ} (ha : a^2 ≤ s^2) :
    (n:ℝ)^2*a^2 * (∑ U ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
        (coeff Q (Ridge.image (err Q (truncate I) (fun _ _ => 0)) (J.C (unit i))) U)^2 *
          ω^U.card) ≤ ξ*factor ε R := by
  have hx : 0 ≤ ξ := (sq_nonneg _).trans hs
  rw [split_levels]
  let z := ∑ j, coeff Q (Ridge.image (err Q (truncate I) (fun _ _ => 0)) (J.C (unit i))) {j} ^ 2
  change _ * (ω*z + J.higher ω i) ≤ _
  have hz : 0 ≤ z := by unfold z;positivity
  have hy : 0 ≤ J.higher ω i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold Ridge.mass;split <;> positivity) (sq_nonneg _)
  have h1 : (n:ℝ)*a^2*z ≤ ξ*(8192*Real.exp ε) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) (first hc ht hv I hi J i)
      hz (by positivity)).trans hg
  have h2 := mul_le_mul hr h1 (by positivity) hR.le
  have h3 := mul_le_mul (ha.trans hs) hh (by positivity) hx
  unfold factor
  linarith only [h2,h3]

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

theorem build (hp : PureLDP Q ε) (hc : Calibrated Q μ) (ht : 8 ≤ T)
    (hb : 0 < β) (hu : omegaN n β*T ≤ 1) (hr : n*omegaN n β ≤ R) (hR : 0 < R)
    (hv : 0 ≤ v) (hi : AtLeastHalf (Finset.univ.filter fun j => μ j ≤ v))
    (hs : 0 < s) (hs' : s^2 ≤ ξ) (hx : ξ ≤ 1)
    (hg : n*s^2*v^2 ≤ ξ*(8192*Real.exp ε))
    (hcst : ξ*factor ε R ≤ (1/1024)^2) (htail : remainder n T β ≤ 1/2048) :
    ∃ (r : ℝ) (D : Model Q r), s/4 ≤ r ∧ D.g.energy ≤ 0 ∧ D.delta n β ≤ 1/1024 := by
  let I := Finset.univ.filter fun j => μ j ≤ v
  have ht' : 0 < T := by omega
  have ho : 0 ≤ omegaN n β := by unfold omegaN;positivity
  obtain ⟨J⟩ := Ridge.exists_filter (err Q (truncate I) (fun _ _ => 0)) (uniformAverage_nonneg Q)
    (by unfold scale;positivity : 0 < scale ε/(T:ℝ))
  obtain ⟨i,hii,hm,hh⟩ := select_column hp hc ht ho hu hr hR I hi J
  let x := J.C (unit i)
  let A := truncate I
  let z := act A x
  have d := zero_design hc I
  have hz : 1/2 ≤ z i := by
    have h1 := High.steady d J i (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
      ((High.move_eq J i).trans_le hm)
    have ha : truncate I i i = 1 := by simp [truncate,hii,unit]
    rw [ha] at h1
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1-1*(1/2)) h1
  have ha := adjust_bound s z
  have ha0 : 0 < adjust s z := zero_lt_one.trans_le ha.1
  have hcap : adjust s z ≤ 2 := by
    have h : norm2 z ≤ 1 := (d.op x).trans (by simpa [x] using High.norm_filter J i)
    have h1 := ha.2.trans (mul_le_mul (hs'.trans hx) h (nn_norm _) zero_le_one)
    nlinarith
  obtain ⟨D,hE,hgap⟩ := make_model Q z (fun _ => 0) i (by linarith) hs
    (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (by simp) (by simp)
  refine ⟨_,D,?_,by simpa [Ridge.inner] using hE,?_⟩
  · apply (le_div_iff₀ ha0).mpr
    nlinarith
  let f := coeff Q (Ridge.image (err Q A (fun _ _ => 0)) x)
  have hgap' (U : Finset (Fin T)) :
      walshGap (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) U =
        -(s/adjust s z) * f U := by
    unfold f coeff
    rw [err_image]
    simpa [Ridge.image,Ridge.dot] using hgap U
  have hw := walsh hc ht' hv I (fun _ hj => (Finset.mem_filter.mp hj).2) J i ho hr hR hh hs' hg
    (pow_le_pow_left₀ (by positivity) (div_le_self hs.le ha.1) 2)
  have h := delta_le D hb.le f hgap' (hw.trans hcst)
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/1024)] at h
  linarith

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

lemma finite (hp : PureLDP Q ε) (hf : Faces Q γ) (hg : 0 < γ)
    (hb : (Real.exp ε)⁻¹/2*γ ≤ 1) (hn : 0 < n)
    (hi : Hard n (1/Real.sqrt n) (1/32))
    (hs : 0 < s) {r : ℝ} (D : Model Q r) (hr : s/4 ≤ r)
    (hE : D.g.energy ≤ 0) (hd : D.delta n ((Real.exp ε)⁻¹/2*γ) ≤ 1/1024) :
    s^2/8192 - 1/(4*(n:ℝ)) ≤ jointRisk n Q := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 1/Real.sqrt n ≤ 1 := (div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr h1)
  obtain ⟨w⟩ := D.witness hn hp hf hg hb (by positivity) hu (hE.trans (sq_nonneg _))
  refine le_trans ?_ (Comparison.lower w hn zero_lt_one hi)
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hr 2)
    (by linarith : (1:ℝ)/64 ≤ 1/32-8*D.delta n ((Real.exp ε)⁻¹/2*γ))
    (by norm_num) (sq_nonneg _)
  rw [inv_one,show 1/(4*(n:ℝ)) = (1+1)/(n:ℝ)/8 by ring]
  linarith only [h]

lemma hard : ∀ᶠ n : ℕ in atTop, Hard n (1/Real.sqrt n) (1/32) := by
  have hx := root_signal (n:=fun n => n) tendsto_id 1
  apply information_limit hx.1 (Eventually.of_forall fun j => by positivity) hx.2 (1/32)
  rw [one_div,inv_lt_inv₀ (by norm_num) (by positivity)]
  nlinarith [Real.pi_lt_four,Real.pi_pos]

lemma tails {β : ℝ} (hb : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ T ≤ n, remainder n T β ≤ 1/2048 := by
  have he : Tendsto (aspectRatio id id) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [aspectRatio,hn.ne']
  filter_upwards [(Balanced.rsmall hb tendsto_id he).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2048))] with n h T ht
  refine le_trans ?_ h.le
  change _ ≤ remainder n n β
  unfold remainder
  gcongr

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}
private theorem largeOrder_leak_small {n T : ℕ} (hn : 2 ≤ n) {δ d : ℝ}
    (hd : 0 ≤ d) (hδ : d ≤ δ) (hJ : 256 ≤ momentOrder n T δ) : d ≤ 1/8 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := hδ.trans (tolerance_le_momentOrder_power (T := T) hn (hd.trans hδ))
  have h₂ : (n : ℝ) ^ (1 - momentOrder n T δ) ≤ (n : ℝ)^(-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine h₁.trans (h₂.trans ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hInv : ((n : ℝ)^3)⁻¹ ≤ ((2 : ℝ)^3)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hn' 3)
  norm_num at hInv
  change ((n : ℝ)^((3 : ℕ) : ℝ))⁻¹ ≤ 1/8
  rw [Real.rpow_natCast]
  exact hInv


lemma median (ε : ℝ) : ∃ M : ℕ, 8 ≤ M ∧
    ∀ n T : ℕ, M ≤ n → M ≤ T → T ≤ n →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → 256 ≤ momentOrder n T δ →
    ∀ (Q : Channel T) (μ : Fin T → ℝ), PureLDP Q ε → Calibrated Q μ → D Q n ≤ δ →
    ∃ v : ℝ, 0 ≤ v ∧ AtLeastHalf (Finset.univ.filter fun j => μ j ≤ v) ∧
      v^2*T*momentOrder n T δ ≤ 8192*Real.exp ε := by
  obtain ⟨C,hC,hMom⟩ := quantitative_moment_extraction ε
  obtain ⟨M,hM⟩ := exists_nat_gt C
  refine ⟨max M 8,by omega,?_⟩
  intro n T hn ht hTn δ hδ₀ hδ₁ hJ Q μ hQ hcal hD
  have hln : 2 ≤ n := by omega
  have hlT : 8 ≤ T := by omega
  have hzT : 0 < T := by omega
  have hC₁ : C ≤ n := hM.le.trans (by exact_mod_cast (show M ≤ n by omega))
  have hμ (t : Fin T) := ScalarRisk.calibrated_gain_mem_Icc hcal t
  let h := lowerMomentOrder n T δ
  obtain ⟨he,h4,_,_,h2⟩ := lowerMomentOrder_bounds hln hzT hδ₀ hδ₁ hJ
  have hd₀ : 0 ≤ D Q n := (D_mem_unitInterval Q n).1
  have hGap := (hMom T n h (by dsimp [h]; omega) (by dsimp [h]; omega) hTn Q μ hQ hcal
    (largeOrder_leak_small hln hd₀ hD hJ)).2 he
  have hGap' := hGap.trans (lowerMomentOrder_error_bound hln hTn hzT hd₀ hD hδ₁ hJ hC.le hC₁)
  have hTwo : (2 : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hln)
  obtain ⟨v,hv,hl,hg⟩ := largeOrder_exists_median Q μ hQ hcal hμ hln hlT hδ₀ hδ₁ hJ (hGap'.trans hTwo)
  exact ⟨v,hv,hl,hg⟩

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

lemma endgame (hp : PureLDP Q ε) (hc : Calibrated Q μ) (hf : Faces Q γ) (hg : 0 < γ)
    (hb : (Real.exp ε)⁻¹/2*γ ≤ 1) (hn : 2 ≤ n) (ht : 8 ≤ T)
    (hi : Hard n (1/Real.sqrt n) (1/32))
    (hu : omegaN n ((Real.exp ε)⁻¹/2*γ)*T ≤ 1)
    (hr : n*omegaN n ((Real.exp ε)⁻¹/2*γ) ≤ R) (hR : 0 < R)
    (hv : 0 ≤ v) (hI : AtLeastHalf (Finset.univ.filter fun j => μ j ≤ v))
    (hv' : v^2*T*momentOrder n T δ ≤ 8192*Real.exp ε)
    (hx : 0 < ξ) (hx' : ξ ≤ 1) (hcst : ξ*factor ε R ≤ (1/1024)^2)
    (htail : remainder n T ((Real.exp ε)⁻¹/2*γ) ≤ 1/2048)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hN : 8 ≤ ξ/512*n) (hT : 8 ≤ ξ/512*T) :
    ξ/512/32 * rateTarget n T δ ≤ jointRisk n Q := by
  have ht0 : 0 < T := by omega
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hj := (momentOrder_bounds hn ht0 hδ hδ').1
  have hj' : 0 < momentOrder n T δ := by linarith
  have hpos : 0 < rateTarget n T δ := lt_min zero_lt_one (by positivity)
  let s := rateBias n T δ ξ
  have hs : s^2 = ξ*rateTarget n T δ := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by unfold s rateBias; positivity
  have hs' : s^2 ≤ ξ := hs.trans_le (mul_le_of_le_one_right hx.le (min_le_left _ _))
  have hv2 : n*s^2*v^2 ≤ ξ*(8192*Real.exp ε) := by
    rw [hs]
    have hm : rateTarget n T δ*n ≤ T*momentOrder n T δ :=
      (le_div_iff₀ hn').mp (min_le_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv' hx.le)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ ξ*v^2 by positivity)]
  obtain ⟨r,D,hr',he,hd⟩ := build hp hc ht (by positivity) hu hr hR hv hI hs0 hs' hx' hv2 hcst htail
  have h := finite hp hf hg hb hn0 hi hs0 D hr' he hd
  refine le_trans (rateBias_empirical_transfer hn ht0 hδ hδ' (by positivity) hN hT) (le_trans ?_ h)
  rw [hs,rateBias,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma moderate (hR : 1 ≤ R) (hn : 0 < n) (hh : (n:ℝ) ≤ R*T) :
    rateTarget n T δ ≤ R * min 1 ((T:ℝ)/n) := by
  refine (min_le_left _ _).trans ?_
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hR),mul_one,← mul_div_assoc]
  exact le_min hR ((one_le_div (by positivity)).mpr hh)

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

theorem lower (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ (Q : Channel T) (μ : Fin T → ℝ), PureLDP Q ε → Calibrated Q μ →
        Faces Q γ → D Q n ≤ δ → c * rateTarget n T δ ≤ jointRisk n Q := by
  let β := (Real.exp ε)⁻¹/2*γ
  have hb : 0 < β := by unfold β;positivity
  have hb1 : β ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr he.le)
    exact (mul_le_mul (by linarith : (Real.exp ε)⁻¹/2 ≤ 1) hg' hg.le zero_le_one).trans_eq (one_mul _)
  let R := 2/β
  have hR : 1 ≤ R := (le_div_iff₀ hb).mpr (by linarith)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hF : 0 < factor ε R := by unfold factor cap scale;positivity
  let ξ := min 1 ((1/1024)^2/factor ε R)
  have hx : 0 < ξ := lt_min zero_lt_one (by positivity)
  have hx' : ξ*factor ε R ≤ (1/1024)^2 := (le_div_iff₀ hF).mp (min_le_right _ _)
  obtain ⟨a,ha,A,_,ha'⟩ := boundedOrder_rate_lower ε
  obtain ⟨b,hb',B,_,hb''⟩ := jointRisk_dimension_lower_of_pureLDP ε
  obtain ⟨M,hM,hm⟩ := median ε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (max M (max A B))).and (tails hb)).and
    (hard.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8/(ξ/512))))))
  have hN' (j : ℕ) (hj : N ≤ j) : 8 ≤ ξ/512*j :=
    (div_le_iff₀' (by positivity : 0 < ξ/512)).mp (hN j hj).2.2
  let c := min a (min (b/R) (ξ/512/32))
  have hc : 0 < c := lt_min ha (lt_min (by positivity) (by positivity))
  have hMN := (hN N le_rfl).1.1
  refine ⟨c,hc,N,by omega,?_⟩
  intro n T hn ht δ hδ hδ' Q μ hp hcal hf hd
  have hn' : 0 < n := by omega
  have hj := (momentOrder_bounds (by omega : 2 ≤ n) (by omega : 0 < T) hδ hδ').1
  have hpos : 0 ≤ rateTarget n T δ := le_min zero_le_one (by positivity)
  by_cases hsmall : momentOrder n T δ ≤ 256
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos).trans
      (ha' n T (by omega) (by omega) δ (.inl hsmall) Q hp).1
  by_cases hmild : (n:ℝ) ≤ R*T
  · have hh := moderate (δ:=δ) hR hn' hmild
    have hc' : c ≤ b/R := (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul hc' hh hpos (by positivity)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hR0.ne']
    exact hb'' n T (by omega) (by omega) Q hp
  have htn : T ≤ n := by
    have hh := (le_mul_of_one_le_left (Nat.cast_nonneg T) hR).trans (le_of_not_ge hmild)
    exact_mod_cast hh
  obtain ⟨v,hv,hl,hv'⟩ := hm n T (by omega) (by omega) htn δ hδ hδ' (le_of_not_ge hsmall) Q μ hp hcal hd
  have hw := (omega_bounds hb hb1 hn').2
  have hu : omegaN n β*T ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n)).mp
    rw [← mul_assoc,mul_one]
    exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans (le_of_not_ge hmild)
  have hc' : c ≤ ξ/512/32 := (min_le_right _ _).trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right hc' hpos).trans (endgame hp hcal hf hg hb1 (by omega)
    (by omega) (hN n hn).2.1 hu hw hR0 hv hl hv' hx (min_le_left _ _) hx'
      ((hN n hn).1.2 T htn) hδ hδ' (hN' n hn) (hN' T ht))

end FaceRate
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace FaceRate
open Spectral.Ridge.FilterMap
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {β v s H C δ ξ : ℝ} {μ : Fin T → ℝ}

def valid (Q : Channel T) (n : ℕ) (ε γ δ : ℝ) :=
  PureLDP Q ε ∧ (∃ μ, Calibrated Q μ) ∧ Faces Q γ ∧ D Q n ≤ δ

def optimum (n T : ℕ) (ε γ δ : ℝ) :=
  sInf ((fun Q : Channel T => jointRisk n Q) '' {Q | valid Q n ε γ δ})

/-- All tolerances simultaneously, both sample-size regimes, with only the
face condition on the average output. The upper witness also handles feedback. -/
theorem sandwich (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        c*rateTarget n T δ ≤ optimum n T ε γ δ ∧
        optimum n T ε γ δ ≤ C*rateTarget n T δ ∧
        ∃ q : MaskLaw T, valid q.channel n ε γ δ ∧ Dfb q n ≤ δ ∧
          jointRisk n q.channel ≤ C*rateTarget n T δ := by
  obtain ⟨c,hc,N,hN,hl⟩ := FaceRate.lower he hg hg'
  obtain ⟨U,hU,M,_,hu⟩ := arbitraryTolerance_upper he hg' (le_refl 1)
  refine ⟨c,U,hc,hU,max N M,by omega,?_⟩
  intro n T hn ht δ hd hd'
  obtain ⟨_,_,q,hp,hcal,hr,hf,hq,_⟩ := hu n T (by omega) (by omega) δ hd hd'
  have hv : valid q.channel n ε γ δ :=
    ⟨hp,hcal,(old_implies_faces_and_fourth hg.le hr).1,(D_le_Dfb q n).trans hf⟩
  let Z := (fun Q : Channel T => jointRisk n Q) '' {Q | valid Q n ε γ δ}
  have hz : jointRisk n q.channel ∈ Z := ⟨q.channel,hv,rfl⟩
  have hlow : c*rateTarget n T δ ∈ lowerBounds Z := by
    rintro _ ⟨Q,⟨hp',⟨μ,hc'⟩,hf',hd''⟩,rfl⟩
    exact hl n T (by omega) (by omega) δ hd hd' Q μ hp' hc' hf' hd''
  exact ⟨le_csInf ⟨_,hz⟩ hlow,(csInf_le ⟨_,hlow⟩ hz).trans hq,q,hv,hf,hq⟩

#print axioms FaceRate.lower
#print axioms FaceRate.sandwich

end FaceRate
end

