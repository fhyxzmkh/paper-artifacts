import RatesCore

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

def metric (s : ScaleRegime) (n T : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  s.metric (n i) (T i) (x i)

def limitRisk (s : ScaleRegime) (n T : ℕ → ℕ) (x : ℕ → ℝ) :=
  liminf (fun i => (metric s n T x i : EReal)) atTop

def base (s : ScaleRegime) (ε : ℝ) (k : ℕ) :=
  s.value (gaussianMomentValue ε k)

def output (s : ScaleRegime) (k : ℕ) (Q : ∀ i, Channel (T i)) (γ : ℝ) : Prop :=
  match s with
  | .highInformation => (∀ᶠ i in atTop, Faces (Q i) γ) ∧ (3 ≤ k → Spectral.S Q)
  | .boundedInformation _ _ => (∀ᶠ i in atTop, Faces (Q i) γ) ∧
      Balanced.Overlap Q ∧ (3 ≤ k → Spectral.S Q)
  | .saturation => True

def leak (s : ScaleRegime) (k : ℕ) (n : ℕ → ℕ) (Q : ∀ i, Channel (T i)) :=
  s ≠ .saturation → 3 ≤ k → StaticOrderTarget k n (fun i => D (Q i) (n i))

def calibrated (Q : ∀ i, Channel (T i)) := ∀ i, ∃ μ, Calibrated (Q i) μ

lemma saturation (hp : ∀ i, PureLDP (Q i) ε) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : ScaleRegime.saturation.valid n T) (mode : DecoderMode) :
    (base .saturation ε k : EReal) ≤
      limitRisk .saturation n T (fun i => mode.risk (n i) (Q i)) := by
  apply Comparison.real_eventual_liminf
  intro a ha
  exact ((saturation_risk_limit Q hp hn ht hs mode).eventually
    (lt_mem_nhds ha)).mono fun _ h => h.le

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

variable {s : ScaleRegime}

theorem joint_lower (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : 1 ≤ k)
    (ht : ∀ i, 0 < T i) (hn : Tendsto n atTop atTop) (ht' : Tendsto T atTop atTop)
    (hs : s.valid n T) (hp : ∀ i, PureLDP (Q i) ε)
    (hc : s ≠ .saturation → calibrated Q) (ho : output s k Q γ) (hd : leak s k n Q) :
    (base s ε k : EReal) ≤ limitRisk s n T (fun i => jointRisk (n i) (Q i)) := by
  cases s with
  | saturation => exact saturation hp hn ht' hs .joint
  | highInformation =>
    have h := hc (by simp)
    rcases le_or_gt 3 k with h3|h3
    · exact High.high_lower he hg hg' hk ht hn ht' hp h ho.1 (ho.2 h3) hs (hd (by simp) h3)
    · exact FaceSharp.lower he hg hg' (by omega : k = 1 ∨ k = 2) ht hn ht' hp h ho.1 hs
  | boundedInformation r hr =>
    have h := hc (by simp)
    rcases le_or_gt 3 k with h3|h3
    · exact Balanced.lower he hg hg' hk ht hn ht' hp h ho.1 (ho.2.2 h3) ho.2.1 hr hs (hd (by simp) h3)
    · exact Balanced.first_two he hg hg' (by omega : k = 1 ∨ k = 2) ht hn ht' hp h ho.1 ho.2.1 hr hs

theorem coordinate_lower (he : 0 < ε) (hk : 1 ≤ k)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) (hp : ∀ i, PureLDP (Q i) ε)
    (hc : s ≠ .saturation → calibrated Q) (hd : leak s k n Q) :
    (base s ε k : EReal) ≤ limitRisk s n T (fun i => coordinateRisk (n i) (Q i)) := by
  by_cases hsat : s = .saturation
  · subst s
    exact saturation hp hn ht hs .coordinate
  have hq (i : ℕ) : DecoderMode.coordinate.admissible (Q i) ε 1 1 :=
    ⟨hp i,hc hsat i,trivial⟩
  have hd' := (sharpOrder_rate ε 1 1 he zero_lt_one le_rfl le_rfl).2.2
  by_cases h3 : 3 ≤ k
  · exact (hd' k hk n T hpos hn ht s hs .coordinate).1 Q hq (hd hsat h3)
  · unfold base
    rw [FaceSharp.same_value he (by omega : k = 1 ∨ k = 2)]
    exact (hd' 1 le_rfl n T hpos hn ht s hs .coordinate).1 Q hq (.inl rfl)

lemma upper_lower_squeeze {x y : ℕ → ℝ} {b : ℝ}
    (hl : (b : EReal) ≤ liminf (fun i => (x i : EReal)) atTop)
    (hxy : ∀ i, x i ≤ y i) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto x atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr ha).trans_le hl)).mono
      fun _ h => EReal.coe_lt_coe_iff.mp h
  · intro a ha
    exact (hy.eventually (gt_mem_nhds ha)).mono fun i h => (hxy i).trans_lt h

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

variable {s : ScaleRegime}

def sameMask (n T : ℕ → ℕ) (s : ScaleRegime) (ε : ℝ) (k : ℕ) (q : ∀ i, MaskLaw (T i)) :=
  (∀ i, PureLDP (q i).channel ε ∧ (∃ μ, Calibrated (q i).channel μ) ∧
    Faces (q i).channel 1 ∧ fourth (q i).channel ≤ 3*(T i:ℝ)^2) ∧
  Spectral.S (fun i => (q i).channel) ∧ Balanced.Overlap (fun i => (q i).channel) ∧
  StaticOrderTarget k n (fun i => D (q i).channel (n i)) ∧
  FeedbackOrderTarget k n (fun i => Dfb (q i) (n i)) ∧
  ∀ mode : DecoderMode, Tendsto (metric s n T (fun i => mode.risk (n i) (q i).channel))
    atTop (𝓝 (base s ε k))

lemma overlap_of_fourth {L : ℝ} (ht : ∀ i, 0 < T i) (ht' : Tendsto T atTop atTop)
    (hf : ∀ᶠ i in atTop, fourth (Q i) ≤ L*(T i:ℝ)^2) : Balanced.Overlap Q := by
  have h : Tendsto (fun j => L/(T j:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht').const_div_atTop L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => Balanced.mr_nn _) ?_
  filter_upwards [hf] with j hj
  have htj : 0 < (T j:ℝ) := by exact_mod_cast ht j
  refine (div_le_div_of_nonneg_right hj (pow_nonneg htj.le 3)).trans_eq ?_
  field_simp

theorem common_mask (he : 0 < ε) (hk : 1 ≤ k)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) :
    ∃ q : ∀ i, MaskLaw (T i), sameMask n T s ε k q := by
  have h := (sharpOrder_rate ε 1 1 he zero_lt_one le_rfl le_rfl).2.2 k hk n T hpos hn ht s hs
  obtain ⟨q,hq,hD,hfb,hc⟩ := (h .coordinate).2
  have ha (i : ℕ) : DecoderMode.joint.admissible (q i).channel ε 1 1 :=
    ⟨(hq i).1,(hq i).2.1,(q i).channel_regular le_rfl le_rfl⟩
  have h4 (i : ℕ) : Faces (q i).channel 1 ∧ fourth (q i).channel ≤ 3*(T i:ℝ)^2 := by
    have hh : Regular (q i).channel 1 1 := (ha i).2.2
    simpa using old_implies_faces_and_fourth zero_le_one hh
  have hfo := Eventually.of_forall (f:=atTop) fun i => (h4 i).2
  have ht0 (i : ℕ) := (hpos i).2
  refine ⟨q,fun i => ⟨(hq i).1,(hq i).2.1,h4 i⟩,Spectral.of_fourth ht0 hfo,
    overlap_of_fourth ht0 ht hfo,hD,hfb,?_⟩
  intro mode
  cases mode with
  | coordinate => exact hc
  | joint =>
    apply upper_lower_squeeze ((h .joint).1 _ ha hD) _ hc
    intro i
    let _ : Nonempty (Fin (T i)) := ⟨⟨0,ht0 i⟩⟩
    have hl := jointRisk_le_coordinateRisk (n i) (q i).channel
    cases s with
    | highInformation => exact mul_le_mul_of_nonneg_left hl (by positivity)
    | boundedInformation | saturation => exact hl

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

open Asymptotics
variable {s : ScaleRegime}

lemma exponents {a b : ℝ} (hab : a ≤ b) (hp : ∀ i, 0 < n i) :
    (fun i => (n i:ℝ)^a) =O[atTop] (fun i => (n i:ℝ)^b) := by
  apply IsBigO.of_bound 1
  filter_upwards with i
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp i) hab

lemma pair_step (he : 0 < ε) (hk : Odd k) (hp : ∀ i, 0 < n i)
    {q : ∀ i, MaskLaw (T i)} (h : sameMask n T s ε (k+1) q) :
    sameMask n T s ε k q := by
  obtain ⟨a,b,c,d,f,g⟩ := h
  have heq : base s ε k = base s ε (k+1) := by
    unfold base
    rw [(gaussianMomentValue_adjacent_orders he hk).1]
  have k0 : 0 < k := Odd.pos hk
  refine ⟨a,b,c,?_,?_,by rw [heq]; exact g⟩
  · by_cases h1 : k = 1
    · exact .inl h1
    · have ht := (d.resolve_left (by omega)).2
      exact .inr ⟨by omega,ht.trans_isBigO (exponents (by push_cast;linarith) hp)⟩
  · intro h2
    exact (f (by omega)).trans (exponents (by push_cast;linarith) hp)

/-- A single sequence meets both leakage budgets and both decoder limits
for each adjacent odd-even pair. -/
theorem paired (he : 0 < ε) (hk : Odd k)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) :
    gaussianMomentValue ε k = gaussianMomentValue ε (k+1) ∧
    gaussianMomentValue ε (k+2) < gaussianMomentValue ε (k+1) ∧
    ∃ q : ∀ i, MaskLaw (T i), sameMask n T s ε k q ∧ sameMask n T s ε (k+1) q := by
  obtain ⟨q,hq⟩ := common_mask he (by omega : 1 ≤ k+1) hpos hn ht hs
  have h := gaussianMomentValue_adjacent_orders he hk
  exact ⟨h.1,h.2,q,pair_step he hk (fun i => (hpos i).1) hq,hq⟩

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

variable {s : ScaleRegime}

theorem no_leading_cost (he : 0 < ε)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) :
    ∃ q : ∀ i, MaskLaw (T i), sameMask n T s ε 2 q ∧
      Tendsto (fun i => D (q i).channel (n i)) atTop (𝓝 0) ∧
      Tendsto (fun i => Dfb (q i) (n i)) atTop (𝓝 0) ∧
      ∀ mode : DecoderMode, Tendsto (metric s n T (fun i => mode.risk (n i) (q i).channel))
        atTop (𝓝 (base s ε 1)) := by
  obtain ⟨_,_,q,h1,h2⟩ := paired he (by decide : Odd 1) hpos hn ht hs
  obtain ⟨hd,hf⟩ := FaceSharp.vanishing hn h2.2.2.2.1 h2.2.2.2.2.1
  exact ⟨q,h2,hd,hf,h1.2.2.2.2.2⟩

lemma old_output {B : ℝ} (hg : 0 ≤ γ) (ht : ∀ i, 0 < T i) (ht' : Tendsto T atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (Q i) γ B) : output s k Q γ := by
  have ha := hr.mono fun _ h => old_implies_faces_and_fourth hg h
  have hf := ha.mono fun _ h => h.1
  have h4 := ha.mono fun _ h => h.2
  have hs := Spectral.of_fourth ht h4
  cases s with
  | highInformation => exact ⟨hf,fun _ => hs⟩
  | boundedInformation => exact ⟨hf,overlap_of_fourth ht ht' h4,fun _ => hs⟩
  | saturation => trivial

#print axioms CorePaper.joint_lower
#print axioms CorePaper.coordinate_lower
#print axioms CorePaper.paired
#print axioms CorePaper.no_leading_cost

end CorePaper
end
