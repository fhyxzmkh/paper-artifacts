import V8Math.Quantile
import V8Math.LogRisk

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- Explicit control of the logarithmic centering, including rounding k upwards. -/
theorem log_center_bound {t A c n : ℝ} (ht : 4 ≤ t) (ha : 0 < A) (ha' : A ≤ 1)
    (_hc : 0 < c) (_hn : 0 < n) (he : 2*n*A^2*c*phi t = t^3)
    (k : ℝ) (hk : t^2/(2*A^2) ≤ k) (hk' : k ≤ t^2/(2*A^2)+1) :
    Real.log (c*Q t/(k/n)) ∈ Icc (-4/t^2) 0 := by
  have ht' : 0 < t := by linarith
  let a := t^2/(2*A^2)
  have ha0 : 0 < a := by unfold a; positivity
  have hk0 := ha0.trans_le hk
  have hp := phi_pos t
  have hq := Q_pos t
  have h : c*Q t/(k/n) = a/k * (t*R t) := by
    unfold R a
    field_simp
    linarith [congrArg (fun x => x * Q t) he]
  rw [h]
  have h₁ : k/a ≤ 1 + 2/t^2 := by
    rw [div_le_iff₀ ha0]
    apply hk'.trans
    unfold a
    field_simp
    nlinarith
  have hr : 0 < R t := div_pos hq hp
  have h₂ : 1/(t*R t) ≤ 1+1/t^2 := by
    have hlow : t/(t^2+1) ≤ R t := by
      rw [R,le_div_iff₀ hp,mul_comm]; exact mills_lower t
    rw [div_le_iff₀ (by positivity)]
    field_simp
    rw [div_le_iff₀ (by positivity)] at hlow
    linarith
  constructor
  · have hi : (a/k*(t*R t))⁻¹ ≤ 1+4/t^2 := by
      rw [mul_inv,inv_div,← one_div (t*R t)]
      apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
      field_simp; nlinarith
    have hpos : 0 < a/k*(t*R t) := by positivity
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hl
    rw [neg_div]
    linarith
  · apply Real.log_nonpos (by positivity)
    apply (mul_le_of_le_one_left (by positivity) ((div_le_one hk0).mpr hk)).trans
    rw [R,← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact mills t

theorem radius_bounds {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    0 < radius ε ∧ radius ε ≤ 0.55 := by
  have hl : 0 < 1-ε := by linarith
  have hp : 1 < (1+ε)/(1-ε) := (one_lt_div hl).mpr (by linarith)
  have h := Real.log_le_log (by linarith : 0 < (1+ε)/(1-ε))
    (show (1+ε)/(1-ε) ≤ 3 from (div_le_iff₀ hl).mpr (by linarith))
  unfold radius
  exact ⟨by linarith [Real.log_pos hp],by linarith [Real.log_three_lt_d9]⟩

def normalizer (ε : ℝ) := Real.sqrt (1-ε^2)
def ranks (t ε : ℝ) : ℕ := ⌈t^2/(2*(radius ε)^2)⌉₊
def cutoff (t ε : ℝ) (n : ℕ) := (ranks t ε : ℝ)/n
def offset (t ε : ℝ) (n : ℕ) := Real.log (normalizer ε * Q t / cutoff t ε n)
def rankCenter (t ε : ℝ) (n : ℕ) (u : ℝ) := Real.log (cutoff t ε n/u) + offset t ε n

theorem width_parameters {t ε : ℝ} {n : ℕ} (ht : 4 ≤ t) (hε : 0 < ε)
    (he : ε ≤ 1/2) (hn : 0 < n) (eq : 2*n*radius ε^2*normalizer ε*phi t = t^3) :
    0 < cutoff t ε n ∧ offset t ε n ∈ Icc (-4/t^2) 0 := by
  have ht' : 0 < t := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < normalizer ε := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨ha,ha'⟩ := radius_bounds hε he
  have hh : 0 < t^2/(2*(radius ε)^2) := by positivity
  have hk : 0 < (ranks t ε:ℝ) := hh.trans_le (Nat.le_ceil _)
  exact ⟨div_pos hk hn',log_center_bound ht ha (by linarith) hc hn' eq _
    (Nat.le_ceil _) (Nat.ceil_lt_add_one hh.le).le⟩

/-- A clipped rank argument gives the actual two Gaussian bounding quantiles,
    with a uniform deterministic remainder before averaging the ranks. -/
theorem rank_width {t ε u : ℝ} {n : ℕ} (ht : 4 ≤ t) (hε : 0 < ε)
    (he : ε ≤ 1/2) (hn : 0 < n) (eq : 2*n*radius ε^2*normalizer ε*phi t = t^3)
    (hu : 0 < u) (hcap : u ≤ 2*cutoff t ε n) :
    let A := radius ε
    let c := rankCenter t ε n u
    ∃ upper lower : ℝ, Q upper = u/(1+ε) ∧ Q lower = u/(1-ε) ∧
      |(upper-lower)/2 - A*(1/t-(1+c)/t^3)| ≤ 100*A*(1+(|c|+A)^2)/t^5 := by
  intro A c
  obtain ⟨ha,ha'⟩ := radius_bounds hε he
  obtain ⟨hτ,hβ⟩ := width_parameters ht hε he hn eq
  have hq := Q_pos t
  have hm : 0 < 1-ε := by linarith
  have hp : 0 < 1+ε := by linarith
  have hc : 0 < normalizer ε := Real.sqrt_pos.mpr (by nlinarith)
  have hl : -2 ≤ c-A := by
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
      (show (2:ℝ)⁻¹ ≤ cutoff t ε n/u from (le_div_iff₀ hu).mpr (by linarith))
    rw [Real.log_inv] at hlog
    have h : -(1/4:ℝ) ≤ -4/t^2 := by
      have ht0 : 0 < t := by linarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    unfold c A rankCenter
    linarith [Real.log_two_lt_d9,hβ.1]
  refine ⟨quantile t (c+A),quantile t (c-A),?_,?_,quantile_width ht ha.le hl⟩
  all_goals
    have hc' : c = Real.log (Q t) - Real.log u + Real.log (normalizer ε) := by
      unfold c rankCenter offset
      rw [Real.log_div hτ.ne' hu.ne',Real.log_div (mul_pos hc hq).ne' hτ.ne',
        Real.log_mul hc.ne' hq.ne']
      ring
    have hh : Real.log (normalizer ε) =
        (Real.log (1+ε) + Real.log (1-ε))/2 := by
      rw [normalizer,Real.log_sqrt (by nlinarith),show 1-ε^2 = (1+ε)*(1-ε) by ring,
        Real.log_mul hp.ne' hm.ne']
    have ar : A = (Real.log (1+ε) - Real.log (1-ε))/2 := by
      unfold A radius; rw [Real.log_div hp.ne' hm.ne']
  · apply Real.log_injOn_pos (Q_pos _) (div_pos hu hp)
    change Real.log (Q (quantile t (c+A))) = Real.log (u/(1+ε))
    rw [Real.log_div hu.ne' hp.ne']
    have hs := (quantile_spec ht (by linarith [show 0 < A from ha] : -3 ≤ c+A)).1
    unfold level at hs
    linarith only [ar,hs,hc',hh]
  · apply Real.log_injOn_pos (Q_pos _) (div_pos hu hm)
    change Real.log (Q (quantile t (c-A))) = Real.log (u/(1-ε))
    rw [Real.log_div hu.ne' hm.ne']
    have hs := (quantile_spec ht (by linarith : -3 ≤ c-A)).1
    unfold level at hs
    linarith only [ar,hs,hc',hh]

end
end V8.RealModel
