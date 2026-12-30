import SharpCore

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

open Asymptotics
variable {s : ScaleRegime} {δ u : ℕ → ℝ} {L : ℝ}

/-- Odd k indexes the pair k,k+1. The left edge uses the even mask and
the right edge uses the odd converse. Neither open endpoint is asserted. -/
def window (k : ℕ) (n : ℕ → ℕ) (δ : ℕ → ℝ) :=
  (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧
  ((fun i => (n i:ℝ)^(-(k:ℝ)/2)) =o[atTop] δ) ∧
  (3 ≤ k → δ =o[atTop] (fun i => (n i:ℝ)^(1-(k:ℝ)/2)))

/-- A finite family of admissible channels. For higher pairs a fixed
fourth-moment bound supplies uniform spectral control. For the first pair
only the positive-ratio regime uses an overlap envelope. -/
def family (s : ScaleRegime) (mode : DecoderMode) (k : ℕ)
    (n t : ℕ) (ε γ L u δ : ℝ) : Set (Channel t) :=
  {q | q ∈ admissibleChannels n t ε δ ∧
    (mode = .joint → s ≠ .saturation →
      Faces q γ ∧ (3 ≤ k → fourth q ≤ L*(t:ℝ)^2) ∧
      (∀ r hr, s = .boundedInformation r hr → Balanced.momentRatio q ≤ u))}

def best (s : ScaleRegime) (mode : DecoderMode) (k : ℕ)
    (n t : ℕ) (ε γ L u δ : ℝ) :=
  sInf (mode.risk n '' family s mode k n t ε γ L u δ)

lemma feedback_fits (hk : 1 ≤ k) (hw : window k n δ)
    {q : ∀ i, MaskLaw (T i)} (h : sameMask n T s ε (k+1) q) :
    ∀ᶠ i in atTop, Dfb (q i) (n i) ≤ δ i := by
  have hb := h.2.2.2.2.1 (by omega)
  have he : (1-((k+1:ℕ):ℝ))/2 = -(k:ℝ)/2 := by push_cast;ring
  simp only [he] at hb
  filter_upwards [(hb.trans_isLittleO hw.2.1).def zero_lt_one] with i hi
  simpa only [one_mul,Real.norm_of_nonneg (Dfb_nonneg _ _),
    Real.norm_of_nonneg (hw.1 i).1] using hi

lemma mask_mem (hg : γ ≤ 1) (hL : 3 ≤ L) (hk : 1 ≤ k) (hw : window k n δ)
    (hT : ∀ i, 0 < T i) (hu : ∀ᶠ i in atTop, 3/(T i:ℝ) ≤ u i)
    {q : ∀ i, MaskLaw (T i)} (h : sameMask n T s ε (k+1) q) (mode : DecoderMode) :
    ∀ᶠ i in atTop, (q i).channel ∈ family s mode k (n i) (T i) ε γ L (u i) (δ i) := by
  filter_upwards [feedback_fits hk hw h,hu] with i hi hcap
  obtain ⟨hp,hc,_,h4⟩ := h.1 i
  refine ⟨⟨hp,hc,(D_le_Dfb (q i) (n i)).trans hi⟩,fun _ _ => ⟨?_,fun _ => ?_,fun _ _ _ => ?_⟩⟩
  · obtain ⟨I,inst,π,f,g,hp',hw',he,hf⟩ := (h.1 i).2.2.1
    exact ⟨I,inst,π,f,g,hp',hw',he,fun j => hg.trans (hf j)⟩
  · exact h4.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
  · have ht : 0 < (T i:ℝ) := by exact_mod_cast hT i
    refine le_trans ?_ hcap
    refine (div_le_div_of_nonneg_right h4 (by positivity : 0 ≤ (T i:ℝ)^3)).trans_eq ?_
    field_simp

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}
open Asymptotics
variable {s : ScaleRegime} {δ u : ℕ → ℝ} {L : ℝ} {mode : DecoderMode}

lemma sequence_lower_envelope (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hk : 1 ≤ k) (hw : 3 ≤ k → δ =o[atTop] (fun i => (n i:ℝ)^(1-(k:ℝ)/2)))
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ i, PureLDP (Q i) ε) (hc : calibrated Q)
    (hQ : ∀ᶠ i in atTop, Q i ∈ family s mode k (n i) (T i) ε γ L (u i) (δ i)) :
    (base s ε k : EReal) ≤ limitRisk s n T (fun i => mode.risk (n i) (Q i)) := by
  have hd : leak s k n Q := by
    intro _ h3
    have hle : (fun i => D (Q i) (n i)) =O[atTop] δ := by
      apply IsBigO.of_bound 1
      filter_upwards [hQ] with i hi
      rw [one_mul,Real.norm_of_nonneg (D_mem_unitInterval _ _).1,
        Real.norm_of_nonneg ((D_mem_unitInterval _ _).1.trans hi.1.2.2)]
      exact hi.1.2.2
    exact Or.inr ⟨by omega,hle.trans_isLittleO (hw h3)⟩
  cases mode with
  | coordinate => exact coordinate_lower he hk hpos hn ht hs hp (fun _ => hc) hd
  | joint =>
    have hT i := (hpos i).2
    apply joint_lower he hg hg' hk hT hn ht hs hp (fun _ => hc) _ hd
    have hS (hn' : s ≠ .saturation) (h3 : 3 ≤ k) : Spectral.S Q :=
      Spectral.of_fourth hT (hQ.mono fun _ h => (h.2 rfl hn').2.1 h3)
    have hF (hn' : s ≠ .saturation) : ∀ᶠ i in atTop, Faces (Q i) γ :=
      hQ.mono fun _ h => (h.2 rfl hn').1
    cases s with
    | saturation => trivial
    | highInformation => exact ⟨hF (by simp),hS (by simp)⟩
    | boundedInformation r hr =>
      refine ⟨hF (by simp),?_,hS (by simp)⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (Eventually.of_forall fun _ => Balanced.mr_nn _) ?_
      exact hQ.mono fun _ h => (h.2 rfl (by simp)).2.2 r hr rfl

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}
open Asymptotics
variable {s : ScaleRegime} {δ u : ℕ → ℝ} {L : ℝ} {mode : DecoderMode}

lemma metric_mono {x y : ℝ} (s : ScaleRegime) (n t : ℕ) (h : x ≤ y) :
    s.metric n t x ≤ s.metric n t y := by
  cases s with
  | highInformation => exact mul_le_mul_of_nonneg_left h (by positivity)
  | boundedInformation | saturation => exact h

lemma inf_bound {m t : ℕ} {b : ℝ} {A : Set (Channel t)} (hn : 0 < m) (ht : 0 < t)
    (ha : A.Nonempty) (hl : ∀ q ∈ A, b ≤ s.metric m t (mode.risk m q)) :
    b ≤ s.metric m t (sInf (mode.risk m '' A)) := by
  have hi := ha.image (mode.risk m)
  cases s with
  | highInformation =>
    have hw : (0:ℝ) < (m:ℝ)/t := by positivity
    refine (div_le_iff₀' hw).mp (le_csInf hi ?_)
    rintro _ ⟨q,hq,rfl⟩
    exact (div_le_iff₀' hw).mpr (hl q hq)
  | boundedInformation | saturation =>
    apply le_csInf hi
    rintro _ ⟨q,hq,rfl⟩
    exact hl q hq

lemma inf_upper {m t : ℕ} {A : Set (Channel t)} (ht : 0 < t)
    {q : Channel t} (h : q ∈ A) :
    sInf (mode.risk m '' A) ≤ mode.risk m q := by
  let _ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  apply csInf_le _ (show mode.risk m q ∈ mode.risk m '' A from ⟨q,h,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨w,_,rfl⟩
  cases mode
  · exact jointRisk_nonneg _ _
  · exact coordinateRisk_nonneg _ _

/-- Reduces an infimum varying with sample size to sequence lower bounds.
No minimizer or compactness of the admissible channels is assumed. -/
lemma inf_limit {A : ∀ i, Set (Channel (T i))} {b : ℝ}
    (hpos : ∀ i, 0 < n i ∧ 0 < T i)
    (hseq : ∀ P : ∀ i, Channel (T i), (∀ i, PureLDP (P i) ε) → calibrated P →
      (∀ᶠ i in atTop, P i ∈ A i) →
      (b:EReal) ≤ limitRisk s n T (fun i => mode.risk (n i) (P i)))
    (hall : ∀ i, ∀ q ∈ A i, PureLDP q ε ∧ ∃ μ, Calibrated q μ)
    (hp : ∀ i, PureLDP (Q i) ε) (hc : calibrated Q) (hq : ∀ᶠ i in atTop, Q i ∈ A i)
    (hlim : Tendsto (metric s n T (fun i => mode.risk (n i) (Q i))) atTop (𝓝 b)) :
    Tendsto (metric s n T (fun i => sInf (mode.risk (n i) '' A i))) atTop (𝓝 b) := by
  classical
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨w,haw,hwb⟩ := exists_between ha
    have choose (i : ℕ) : ∃ P : Channel (T i),
        (P = Q i ∨ P ∈ A i) ∧
        (w ≤ s.metric (n i) (T i) (mode.risk (n i) P) →
          ∀ q ∈ A i, w ≤ s.metric (n i) (T i) (mode.risk (n i) q)) := by
      by_cases h : ∀ q ∈ A i, w ≤ s.metric (n i) (T i) (mode.risk (n i) q)
      · exact ⟨Q i, .inl rfl,fun _ => h⟩
      push Not at h
      obtain ⟨q,h1,h2⟩ := h
      exact ⟨q,.inr h1,fun h3 => (h2.not_ge h3).elim⟩
    choose P hP hsel using choose
    have hv (i : ℕ) : PureLDP (P i) ε ∧ ∃ μ, Calibrated (P i) μ := by
      rcases hP i with e|h
      · rw [e];exact ⟨hp i,hc i⟩
      · exact hall i _ h
    have hm : ∀ᶠ i in atTop, P i ∈ A i := by
      filter_upwards [hq] with i hi
      exact (hP i).elim (fun he => he.symm ▸ hi) id
    have hl := hseq P (fun i => (hv i).1) (fun i => (hv i).2) hm
    filter_upwards [hq,eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hwb).trans_le hl)]
      with i hi hx
    exact haw.trans_le (inf_bound (hpos i).1 (hpos i).2 ⟨_,hi⟩
      (hsel i (EReal.coe_lt_coe_iff.mp hx).le))
  · intro a ha
    filter_upwards [hq,hlim.eventually (gt_mem_nhds ha)] with i hi hx
    exact lt_of_le_of_lt (metric_mono _ _ _ (inf_upper (hpos i).2 hi)) hx

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}
open Asymptotics
variable {s : ScaleRegime} {δ u : ℕ → ℝ} {L : ℝ} {mode : DecoderMode}

/-- Pointwise minimax limits at prescribed tolerances in the open window.
Both decoder classes use the very same feedback-feasible upper construction. -/
theorem prescribed (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hk : Odd k) (hw : window k n δ)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T)
    (hL : 3 ≤ L) (hu : Tendsto u atTop (𝓝 0)) (hcap : ∀ᶠ i in atTop, 3/(T i:ℝ) ≤ u i) :
    ∃ q : ∀ i, MaskLaw (T i), sameMask n T s ε k q ∧ sameMask n T s ε (k+1) q ∧
      (∀ᶠ i in atTop, Dfb (q i) (n i) ≤ δ i) ∧
      ∀ mode : DecoderMode,
        (∀ᶠ i in atTop, (q i).channel ∈ family s mode k (n i) (T i) ε γ L (u i) (δ i)) ∧
        Tendsto (metric s n T (fun i => best s mode k (n i) (T i) ε γ L (u i) (δ i)))
          atTop (𝓝 (base s ε k)) := by
  obtain ⟨_,_,q,h1,h2⟩ := paired he hk hpos hn ht hs
  have hk' : 1 ≤ k := Odd.pos hk
  refine ⟨q,h1,h2,feedback_fits hk' hw h2,?_⟩
  intro m
  have ha := mask_mem hg' hL hk' hw (fun i => (hpos i).2) hcap h2 m
  refine ⟨ha,inf_limit hpos ?_ ?_ (fun i => (h1.1 i).1)
    (fun i => (h1.1 i).2.1) ha (h1.2.2.2.2.2 m)⟩
  · exact fun _ hp hc h => sequence_lower_envelope he hg hg' hk' hw.2.2 hpos hn ht hs hu hp hc h
  · exact fun _ _ h => ⟨h.1.1,h.1.2.1⟩

lemma first_family (m t : ℕ) (ε γ L u δ : ℝ) :
    best .highInformation .joint 1 m t ε γ L u δ = FaceRate.optimum m t ε γ δ := by
  have h : family .highInformation .joint 1 m t ε γ L u δ =
      {q | FaceRate.valid q m ε γ δ} := by
    ext q
    simp [family,FaceRate.valid,admissibleChannels,and_assoc,and_left_comm,and_comm]
  unfold best
  rw [h]
  rfl

lemma coord_family (s : ScaleRegime) (k m t : ℕ) (ε γ L u δ : ℝ) :
    best s .coordinate k m t ε γ L u δ = optimalCoordinateRisk m t ε δ := by
  have h : family s .coordinate k m t ε γ L u δ = admissibleChannels m t ε δ := by
    ext q
    simp [family]
  unfold best
  rw [h]
  rfl

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}
open Asymptotics
variable {s : ScaleRegime} {δ u : ℕ → ℝ} {L : ℝ} {mode : DecoderMode}

/-- The normalized infima in the rate theorem have the same sharp limit
for every requested tolerance asymptotically larger than 1/sqrt(n). -/
theorem first_window (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (hd : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1)
    (hw : (fun i => 1/Real.sqrt (n i)) =o[atTop] δ) :
    Tendsto (fun i => (n i:ℝ)/T i * FaceRate.optimum (n i) (T i) ε γ (δ i))
      atTop (𝓝 (1/(4*(gaussianMomentValue ε 1)^2))) ∧
    Tendsto (fun i => (n i:ℝ)/T i * optimalCoordinateRisk (n i) (T i) ε (δ i))
      atTop (𝓝 (1/(4*(gaussianMomentValue ε 1)^2))) ∧
    ∃ q : ∀ i, MaskLaw (T i), sameMask n T .highInformation ε 2 q ∧
      (∀ᶠ i in atTop, Dfb (q i) (n i) ≤ δ i) ∧
      ∀ m : DecoderMode, Tendsto (fun i => (n i:ℝ)/T i * m.risk (n i) (q i).channel)
        atTop (𝓝 (1/(4*(gaussianMomentValue ε 1)^2))) := by
  have hw' : window 1 n δ := by
    refine ⟨hd,?_,by intro h;omega⟩
    have h (i : ℕ) : (n i:ℝ)^(-((1:ℕ):ℝ)/2) = 1/Real.sqrt (n i) := by
      rw [Nat.cast_one,neg_div,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,one_div]
    simp_rw [h]
    exact hw
  have hu : Tendsto (fun i => 3/(T i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).const_div_atTop _
  obtain ⟨q,h1,h2,hfb,h⟩ := prescribed he hg hg' (by decide : Odd 1) hw' hpos hn ht
    (s:=.highInformation) hs le_rfl hu (Eventually.of_forall fun _ => le_rfl)
  have hj := (h .joint).2
  have hc := (h .coordinate).2
  simp only [first_family] at hj
  simp only [coord_family] at hc
  exact ⟨hj,hc,q,h2,hfb,h1.2.2.2.2.2⟩
#print axioms prescribed
#print axioms first_window

end CorePaper
end
