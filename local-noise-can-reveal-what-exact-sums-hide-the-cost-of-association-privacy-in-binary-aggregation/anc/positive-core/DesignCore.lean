import WindowsCore

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

open Asymptotics

def byDim (q : ∀ t : ℕ, MaskLaw (t+1)) : ∀ t : ℕ, MaskLaw t
  | 0 => productMask (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
  | t+1 => q t

structure Design (ε : ℝ) (k : ℕ) (C : ℝ) (q : ∀ t, MaskLaw t) (m : ℕ → ℝ) : Prop where
  pos : 0 < C
  gain : Tendsto m atTop (𝓝 (gaussianMomentValue ε k))
  priv : ∀ t, 0 < t → PureLDP (q t).channel ε
  cal : ∀ t, 0 < t → Calibrated (q t).channel (fun _ => m t/Real.sqrt t)
  moments : ∀ t, 0 < t → ∀ I : Finset (Fin t), I.card ≤ k →
      (q t).moment I = (m t/Real.sqrt t)^I.card
  bound : ∀ n t : ℕ, 2 ≤ n → 0 < t →
      Dfb (q t) n ≤ C*(n:ℝ)^((1-(k:ℝ))/2)

theorem exists_design (he : 0 < ε) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (q : ∀ t : ℕ, MaskLaw t) (m : ℕ → ℝ), Design ε k C q m := by
  obtain ⟨q,m,hm,hc,hp,_,_,hmo⟩ := gaussianCapacity_mask_sequence_with_moments he
    (le_refl 1) (le_refl 1) hk (T:=fun j => j+1) Nat.succ_pos (tendsto_add_atTop_nat 1)
      (tendsto_add_atTop_nat 1)
  obtain ⟨C,hC,hfb⟩ := calibrated_mask_fixed_feedback_order he k
  refine ⟨C,byDim q,fun t => m (t-1),hC,hm.comp (tendsto_sub_atTop_nat 1),?_,?_,?_,?_⟩
  · rintro (_|i) hi
    · omega
    exact (hp .joint i).1
  · rintro (_|i) hi
    · omega
    exact hc i
  · rintro (_|i) hi
    · omega
    exact hmo i
  · rintro n (_|i) hn hi
    · omega
    apply hfb n (i+1) hn _ _ (hp .joint i).1 (hc i)
    intro I hI
    rw [hmo i I hI,Finset.prod_const]

lemma feedback_gap {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (k : ℕ) :
    (fun j => (n j : ℝ)^((1 - (k : ℝ))/2)) =o[atTop]
      (fun j => (n j : ℝ)^(1 - (k : ℝ)/2)) := by
  have hpos : ∀ᶠ j in atTop, 0 < (n j : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact_mod_cast hj
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.comp hn)
    refine (tendsto_inv_atTop_zero.comp ht).congr' ?_
    filter_upwards [hpos] with j hj
    change ((n j : ℝ)^((1 : ℝ)/2))⁻¹ =
      (n j : ℝ)^((1-(k : ℝ))/2)/(n j : ℝ)^(1-(k : ℝ)/2)
    rw [← Real.rpow_neg hj.le, ← Real.rpow_sub hj]
    congr 1
    ring
  · filter_upwards [hpos] with j hj
    exact fun h => False.elim ((Real.rpow_pos_of_pos hj _).ne' h)


end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

open Asymptotics
variable {C : ℝ} {q : ∀ t : ℕ, MaskLaw t} {m : ℕ → ℝ} {s : ScaleRegime}

theorem Design.optimal (a : Design ε k C q m) (he : 0 < ε) (hk : 1 ≤ k)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto T atTop atTop) (hs : s.valid n T) :
    sameMask n T s ε k (fun i => q (T i)) := by
  let p := fun i => q (T i)
  have ht0 i := (hpos i).2
  have hp i := a.priv (T i) (ht0 i)
  have hc i := a.cal (T i) (ht0 i)
  have h4 (i : ℕ) : Faces (p i).channel 1 ∧ fourth (p i).channel ≤ 3*(T i:ℝ)^2 := by
    simpa using old_implies_faces_and_fourth zero_le_one
      ((p i).channel_regular le_rfl (le_refl 1))
  have hfo := Eventually.of_forall (f:=atTop) fun i => (h4 i).2
  have hfb : (fun i => Dfb (p i) (n i)) =O[atTop]
      (fun i => (n i:ℝ)^((1-(k:ℝ))/2)) := by
    apply IsBigO.of_bound C
    filter_upwards [hn.eventually (eventually_ge_atTop 2)] with i hi
    rw [Real.norm_of_nonneg (Dfb_nonneg _ _),Real.norm_of_nonneg (by positivity)]
    exact a.bound _ _ hi (ht0 i)
  have hd : StaticOrderTarget k n (fun i => D (p i).channel (n i)) := by
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    have hle : (fun i => D (p i).channel (n i)) =O[atTop] (fun i => Dfb (p i) (n i)) := by
      apply isBigO_of_le
      intro i
      rw [Real.norm_of_nonneg (D_mem_unitInterval _ _).1,Real.norm_of_nonneg (Dfb_nonneg _ _)]
      exact D_le_Dfb _ _
    exact .inr ⟨by omega,(hle.trans hfb).trans_isLittleO (feedback_gap hn k)⟩
  refine ⟨fun i => ⟨hp i,⟨_,hc i⟩,h4 i⟩,Spectral.of_fourth ht0 hfo,
    overlap_of_fourth ht0 ht hfo,hd,fun _ => hfb,?_⟩
  intro mode
  have ha (i : ℕ) : mode.admissible (p i).channel ε 1 1 := by
    refine ⟨hp i,⟨_,hc i⟩,?_⟩
    cases mode
    · exact (p i).channel_regular le_rfl le_rfl
    · trivial
  have hl := ((sharpOrder_rate ε 1 1 he zero_lt_one le_rfl le_rfl).2.2
    k hk n T hpos hn ht s hs mode).1 _ ha hd
  have hgain := a.gain.comp ht
  cases s with
  | saturation => exact saturation_risk_limit _ hp hn ht hs mode
  | highInformation =>
    exact highInformation_risk_limit_of_lower_bound mode p (m ∘ T)
      (gaussianMomentValue_positive_attained he hk).1 hgain hn ht hc hl
  | boundedInformation r hr =>
    have hu := boundedInformation_eventually_upper_of_uniformMask p (m ∘ T)
      hr hp hgain hn ht hs hc mode
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      exact (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hb).trans_le hl)).mono
        fun _ h => EReal.coe_lt_coe_iff.mp h
    · intro b hb
      obtain ⟨w,hw,hw'⟩ := exists_between hb
      exact (hu w hw).mono fun _ h => h.trans_lt hw'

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

variable {C : ℝ} {q : ∀ t : ℕ, MaskLaw t} {m : ℕ → ℝ}

def fits (k : ℕ) (C : ℝ) (n : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧
  (∀ᶠ i in atTop, C*(n i:ℝ)^(-(k:ℝ)/2) ≤ δ i) ∧
  (3 ≤ k → δ =o[atTop] (fun i => (n i:ℝ)^(1-(k:ℝ)/2)))

lemma Design.feasible (a : Design ε (k+1) C q m) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hpos : ∀ i, 0 < n i ∧ 0 < T i) (hn : Tendsto n atTop atTop)
    (hL : 3 ≤ L) (hcap : ∀ᶠ i in atTop, 3/(T i:ℝ) ≤ u i) (hd : fits k C n δ) :
    ∀ᶠ i in atTop, Dfb (q (T i)) (n i) ≤ δ i ∧
      ∀ mode, (q (T i)).channel ∈ family s mode k (n i) (T i) ε γ L (u i) (δ i) := by
  filter_upwards [hn.eventually (eventually_ge_atTop 2),hd.2.1,hcap] with i hi hi' hcap'
  have ht := (hpos i).2
  have hfb := a.bound (n i) (T i) hi ht
  rw [show (1-((k+1:ℕ):ℝ))/2 = -(k:ℝ)/2 by push_cast;ring] at hfb
  have h := hfb.trans hi'
  have h4 : Faces (q (T i)).channel γ ∧ fourth (q (T i)).channel ≤ 3*(T i:ℝ)^2 := by
    simpa using old_implies_faces_and_fourth hg
      ((q (T i)).channel_regular hg' (le_refl 1))
  refine ⟨h,fun _ => ⟨⟨a.priv _ ht,⟨_,a.cal _ ht⟩,(D_le_Dfb _ _).trans h⟩,
    fun _ _ => ⟨h4.1,fun _ => h4.2.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),?_⟩⟩⟩
  intro _ _ _
  have hti : 0 < (T i:ℝ) := by exact_mod_cast ht
  refine le_trans ?_ hcap'
  refine (div_le_div_of_nonneg_right h4.2 (by positivity : 0 ≤ (T i:ℝ)^3)).trans_eq ?_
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

def feedbackBest (mode : DecoderMode) (n t : ℕ) (ε δ : ℝ) :=
  sInf ((fun q : MaskLaw t => mode.risk n q.channel) ''
    {q | PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧ Dfb q n ≤ δ})

/-- The gain and mask family are chosen before the sample sizes, regime,
decoder and tolerances. The sufficient constant C need not be sharp. -/
theorem universal (he : 0 < ε) (hk : Odd k) :
    ∃ (C : ℝ) (q : ∀ t : ℕ, MaskLaw t) (m : ℕ → ℝ), Design ε (k+1) C q m ∧
    ∀ (n T : ℕ → ℕ), (∀ i, 0 < n i ∧ 0 < T i) →
      Tendsto n atTop atTop → Tendsto T atTop atTop →
      ∀ s : ScaleRegime, s.valid n T →
        sameMask n T s ε k (fun i => q (T i)) ∧ sameMask n T s ε (k+1) (fun i => q (T i)) ∧
        ∀ γ L : ℝ, 0 < γ → γ ≤ 1 → 3 ≤ L →
        ∀ u δ : ℕ → ℝ, Tendsto u atTop (𝓝 0) → (∀ᶠ i in atTop, 3/(T i:ℝ) ≤ u i) →
          fits k C n δ →
          (∀ᶠ i in atTop, Dfb (q (T i)) (n i) ≤ δ i) ∧
          ∀ mode : DecoderMode,
            Tendsto (metric s n T (fun i => best s mode k (n i) (T i) ε γ L (u i) (δ i)))
              atTop (𝓝 (base s ε k)) ∧
            Tendsto (metric s n T (fun i => feedbackBest mode (n i) (T i) ε (δ i)))
              atTop (𝓝 (base s ε k)) := by
  obtain ⟨C,q,m,a⟩ := exists_design he (by omega : 1 ≤ k+1)
  refine ⟨C,q,m,a,?_⟩
  intro n T hpos hn ht s hs
  have h2 := a.optimal he (by omega) hpos hn ht hs
  have h1 := pair_step he hk (fun i => (hpos i).1) h2
  refine ⟨h1,h2,?_⟩
  intro γ L hg hg' hL u δ hu hcap hd
  have hq := a.feasible (s:=s) hg.le hg' hpos hn hL hcap hd
  refine ⟨hq.mono fun _ h => h.1,?_⟩
  intro mode
  have hm := hq.mono fun _ h => h.2 mode
  have hlim := h1.2.2.2.2.2 mode
  have hbest : Tendsto (metric s n T (fun i => best s mode k (n i) (T i) ε γ L (u i) (δ i)))
      atTop (𝓝 (base s ε k)) := by
    refine inf_limit hpos ?_ ?_ (fun i => (h1.1 i).1)
      (fun i => (h1.1 i).2.1) hm hlim
    · exact fun _ hp hc h => sequence_lower_envelope he hg hg' (Odd.pos hk) hd.2.2
        hpos hn ht hs hu hp hc h
    · exact fun _ _ h => ⟨h.1.1,h.1.2.1⟩
  refine ⟨hbest,tendsto_of_tendsto_of_tendsto_of_le_of_le' hbest hlim ?_ ?_⟩
  · filter_upwards [hq,hcap] with i hi hi'
    have ht0 := (hpos i).2
    have ht' : 0 < (T i:ℝ) := by exact_mod_cast ht0
    apply metric_mono
    apply le_csInf
    · exact ⟨_,q (T i),⟨a.priv _ ht0,⟨_,a.cal _ ht0⟩,hi.1⟩,rfl⟩
    rintro _ ⟨p,⟨hp,hc,hf⟩,rfl⟩
    have h4 : Faces p.channel γ ∧ fourth p.channel ≤ 3*(T i:ℝ)^2 := by
      simpa using old_implies_faces_and_fourth hg.le (p.channel_regular hg' (le_refl 1))
    apply inf_upper ht0
    refine ⟨⟨hp,hc,(D_le_Dfb _ _).trans hf⟩,fun _ _ =>
      ⟨h4.1,fun _ => h4.2.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),fun _ _ _ => ?_⟩⟩
    refine le_trans ?_ hi'
    refine (div_le_div_of_nonneg_right h4.2 (by positivity : 0 ≤ (T i:ℝ)^3)).trans_eq ?_
    field_simp
  · filter_upwards [hq] with i hi
    have ht0 := (hpos i).2
    let _ : Nonempty (Fin (T i)) := ⟨⟨0,ht0⟩⟩
    apply metric_mono
    unfold feedbackBest
    refine csInf_le ?_ ⟨q (T i),⟨a.priv _ ht0,⟨_,a.cal _ ht0⟩,hi.1⟩,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨p,_,rfl⟩
    cases mode
    · exact jointRisk_nonneg _ _
    · exact coordinateRisk_nonneg _ _

#print axioms universal

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

open Asymptotics

lemma strict_power {a b : ℝ} (hn : Tendsto n atTop atTop) (hab : a < b) :
    (fun i => (n i:ℝ)^a) =o[atTop] (fun i => (n i:ℝ)^b) := by
  have hp : ∀ᶠ i in atTop, 0 < (n i:ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact_mod_cast hi
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
      (tendsto_natCast_atTop_atTop.comp hn)
    refine ht.congr' ?_
    filter_upwards [hp] with i hi
    change (n i:ℝ)^(-(b-a)) = (n i:ℝ)^a/(n i:ℝ)^b
    rw [← Real.rpow_sub hi,neg_sub]
  · filter_upwards [hp] with i hi
    exact fun h => False.elim ((Real.rpow_pos_of_pos hi _).ne' h)

theorem power_fits {C a : ℝ} (hC : 0 < C) (hn : Tendsto n atTop atTop)
    (hp : ∀ i, 0 < n i) (ha : 0 ≤ a) (hup : a < (k:ℝ)/2)
    (hlo : (k:ℝ)/2-1 < a) :
    fits k C n (fun i => (n i:ℝ)^(-a)) := by
  refine ⟨?_,?_,fun _ => strict_power hn (by linarith)⟩
  · intro i
    have h1 : 1 ≤ (n i:ℝ) := by exact_mod_cast hp i
    exact ⟨by positivity,(Real.rpow_le_rpow_of_exponent_le h1
      (neg_nonpos.mpr ha)).trans_eq (Real.rpow_zero _)⟩
  · have h := strict_power hn (by linarith : -(k:ℝ)/2 < -a)
    filter_upwards [h.def (inv_pos.mpr hC)] with i hi
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hi
    exact (le_inv_mul_iff₀ hC).mp hi

#print axioms power_fits

end CorePaper
end
