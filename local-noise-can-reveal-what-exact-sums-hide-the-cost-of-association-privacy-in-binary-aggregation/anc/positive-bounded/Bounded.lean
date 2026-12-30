import JointChoice

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β G Z c u v a M r : ℝ} {k : ℕ}

lemma vanishing (ε Z B G H c γ : ℝ)
    (ht : Tendsto t atTop atTop) (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    (hf : Tendsto (fun j => momentRatio (p j)) atTop (𝓝 0)) :
    Tendsto (fun j => cost ε Z B G H c γ (t j/N j) (momentRatio (p j)) (1/t j))
      atTop (𝓝 (budgetV ε Z/H)) := by
  have h1 : Tendsto (fun j => 1/(t j:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).const_div_atTop 1
  have h2 := ((((hr.pow 2).const_mul (2*Real.exp B^2*G^4)).mul (hf.add h1)).mul_const
    (H*budgetV ε Z)).sqrt
  have h3 := ((hf.sqrt.const_mul ((c^2*(2/γ))^2)).const_mul (Real.exp ε*budgetD Z)).sqrt
  simpa [cost,aspectRatio] using (h2.const_add (budgetV ε Z/H)).add h3

lemma pick_H (ε Z : ℝ) {d α : ℝ} (hd : d < v^2) :
    ∃ H : ℝ, 0 < H ∧ budgetV ε Z/H/α + d < v^2 := by
  have h := (((tendsto_id (α:=ℝ) (x:=atTop)).const_div_atTop (budgetV ε Z)).div_const α).add_const d
  rw [zero_div,zero_add] at h
  exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hd))).exists

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β G Z c u v a M r : ℝ} {k : ℕ}
variable {w : ℝ}
theorem frequent (ht : ∀ j, 0 < t j)
    (hC : ∀ j, Calibrated (p j) (m j))
    (hA : ∀ᶠ j in atTop, Admiss (p j) (m j) (N j) γ K ε β G B)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    (htt : Tendsto t atTop atTop) (ho : Tendsto (fun j => momentRatio (p j)) atTop (𝓝 0))
    (hsup : ∀ᶠ j in atTop, Real.exp ε * (c * FaceSharp.mesh (t j) γ K) ≤ u/2)
    (hc : 0 < c) (hac : a < c)
    (hm : ∀ᶠ j in atTop, (∑ i, q (p j) K (m j) i) / (t j:ℝ) ≤ a)
    (hz : 1 ≤ Z) (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hu : 0 < u) (hw : 0 < w) :
    ∃ᶠ j in atTop, Ready (p j) (N j) ε β Z c u w := by
  let v := fun j => q (p j) K (m j)
  have hn : ∀ᶠ j in atTop, ∀ i, 0 ≤ v j i :=
    Eventually.of_forall fun j i => div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) ((hC j) i).1.le) (Real.sqrt_nonneg _)
  obtain ⟨b,h0,hb,h⟩ := threshold v ht hn hac hc hm
  rcases h0.eq_or_lt with e|e
  · subst b
    obtain ⟨η,he,he'⟩ := exists_between hw
    obtain ⟨_,α,ha,hj⟩ := h η he
    have hu' : η^2 < w^2 := by nlinarith
    obtain ⟨H,hH,hu''⟩ := pick_H ε Z (α:=α) hu'
    have hs := vanishing ε Z B G H c γ htt hr ho
    have hlim := (hs.div_const α).add_const (η^2)
    refine (hj.and_eventually (hA.and (hlim.eventually (gt_mem_nhds hu'')))).mono ?_
    rintro j ⟨hi,ha',hcost⟩
    exact Balanced.zero_case ha' hH hz hu hw he ha hi hcost.le
  · have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), 1-w < (b-η)/(b+η) :=
      ((show ContinuousAt (fun z : ℝ => (b-z)/(b+z)) 0 by
        fun_prop (disch:=positivity)).eventually
        (lt_mem_nhds (by simp [div_self e.ne',hw]))).filter_mono nhdsWithin_le_nhds
    obtain ⟨η,he,he',hh⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from
      self_mem_nhdsWithin).and (((gt_mem_nhds e : ∀ᶠ x in 𝓝 (0:ℝ), x < b).filter_mono
        nhdsWithin_le_nhds).and h1)).exists
    obtain ⟨hx,α,ha,hj⟩ := h η he
    obtain ⟨H,hH,hb'⟩ := pick_H ε Z (α:=α) (sq_pos_of_pos hw)
    rw [add_zero] at hb'
    have hs := vanishing ε Z B G H c γ htt hr ho
    have hlim := (hs.add (hx.const_mul (2*(b-η)^2*K^2/γ))).div_const α
    rw [mul_zero,add_zero] at hlim
    refine (hj.and_eventually (hA.and (hsup.and
      (hlim.eventually (gt_mem_nhds hb'))))).mono ?_
    rintro j ⟨hi,ha',hsp,hcost⟩
    exact Balanced.pos_case ha' hH hl hf hg hsp hb he he' hh.le ha hi hcost.le

theorem eventual_candidate (ht : ∀ j, 0 < t j)
    (hC : ∀ j, Calibrated (p j) (m j))
    (hA : ∀ᶠ j in atTop, Admiss (p j) (m j) (N j) γ K ε β G B)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    (htt : Tendsto t atTop atTop) (ho : Tendsto (fun j => momentRatio (p j)) atTop (𝓝 0))
    (hsup : ∀ᶠ j in atTop, Real.exp ε * (c * FaceSharp.mesh (t j) γ K) ≤ u/2)
    (hc : 0 < c) (hac : a < c)
    (hm : ∀ᶠ j in atTop, (∑ i, q (p j) K (m j) i) / (t j:ℝ) ≤ a)
    (hz : 1 ≤ Z) (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hu : 0 < u) (hw : 0 < w) :
    ∀ᶠ j in atTop, Ready (p j) (N j) ε β Z c u w := by
  by_contra he
  obtain ⟨f,hf',hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  have h := frequent (p:=fun j => p (f j)) (m:=fun j => m (f j)) (N:=N ∘ f) (t:=t ∘ f)
    (fun j => ht (f j)) (fun j => hC (f j)) (hf'.eventually hA) (hr.comp hf')
    (htt.comp hf') (ho.comp hf') (hf'.eventually hsup) hc hac (hf'.eventually hm) hz hl hf hg hu hw
  obtain ⟨j,hj⟩ := h.exists
  exact hbad j hj

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
lemma slack {m δ c β u C : ℝ} (ε R Z : ℝ) (hd : 0 < δ) (hu : 0 < u) (hs : u ≤ 1/2) (hb : 0 < β)
    (hc : C*((1+2*u)*((1+u)*c^2)) < (m+δ)^2) :
    ∃ v : ℝ, Balanced.Slack ε β Z c u v C R m δ := by
  have h1 : ∀ᶠ v : ℝ in 𝓝 (0:ℝ), Real.exp ε*(Z*v) < u/2 :=
    (show ContinuousAt (fun v : ℝ => Real.exp ε*(Z*v)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp [hu]))
  have h2 : ∀ᶠ v : ℝ in 𝓝 (0:ℝ), 0 < 1-v-Z*v :=
    (show ContinuousAt (fun v : ℝ => 1-v-Z*v) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ v : ℝ in 𝓝 (0:ℝ), 1-δ < ((1-v-Z*v)/(1+Real.sqrt (budgetD Z)*v))^2 :=
    (show ContinuousAt (fun v : ℝ => ((1-v-Z*v)/(1+Real.sqrt (budgetD Z)*v))^2) 0 by
      fun_prop (disch:=norm_num)).eventually (lt_mem_nhds (by simpa using hd))
  have h4 : ∀ᶠ v : ℝ in 𝓝 (0:ℝ), C*scoreEnergy u (Real.exp ε) Z c v < (m+δ)^2 :=
    (show ContinuousAt (fun v : ℝ => C*scoreEnergy u (Real.exp ε) Z c v) 0 by
      unfold scoreEnergy;fun_prop).eventually (gt_mem_nhds (by simpa [scoreEnergy] using hc))
  have h5 : ∀ᶠ v : ℝ in 𝓝 (0:ℝ), Real.sqrt (C * (R*v^2))/2 + v < δ :=
    (show ContinuousAt (fun v : ℝ => Real.sqrt (C * (R*v^2))/2 + v) 0 by
      fun_prop).eventually (gt_mem_nhds (by simpa using hd))
  have h := (h1.and (h2.and (h3.and (h4.and h5)))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨v,hv,h1',h2',h3',h4',h5'⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from
    self_mem_nhdsWithin).and h).exists
  exact ⟨v,hv,hu,hs,hb,h1'.le,h2',h3'.le,h4'.le,h5'.le⟩


lemma outer {r M δ : ℝ} (hr : 0 < r) (hm : 0 < M) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧
    (1/r+u)*((1+2*u)*((1+u)*(M+u)^2)) < (M/Real.sqrt r+δ)^2 := by
  let F := fun u : ℝ => (1/r+u)*((1+2*u)*((1+u)*(M+u)^2))
  have h0 : F 0 = (M/Real.sqrt r)^2 := by
    rw [div_pow,Real.sq_sqrt hr.le]
    simp [F,div_eq_mul_inv,mul_comm]
  have h : F 0 < (M/Real.sqrt r+δ)^2 := by
    rw [h0]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hh := (show ContinuousAt F 0 by unfold F;fun_prop).eventually (gt_mem_nhds h)
  have hu := hh.and (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨u,hu',hx,hy⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from
    self_mem_nhdsWithin).and (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,hu',hy.le,hx⟩

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
lemma rsmall {r : ℝ} {N t : ℕ → ℕ} {β : ℝ} (hb : 0 < β)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (aspectRatio N t) atTop (𝓝 r)) :
    Tendsto (fun j => remainder (N j) (t j) β) atTop (𝓝 0) := by
  let a := β/24
  have ha : 0 < a := by unfold a; positivity
  have hm : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (hm.const_mul_atTop ha)).div_const (a^3)
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun j => by unfold remainder;positivity
  filter_upwards [hm.eventually (eventually_ge_atTop 2),hm.eventually (eventually_ge_atTop (r+1)),hr.eventually (gt_mem_nhds (lt_add_one r))]
    with j hj hrj hx
  have hp : 0 < (N j:ℝ) := by linarith
  have hj' : 1 ≤ N j := by exact_mod_cast (show 1 ≤ (N j:ℝ) by linarith)
  have hle : (t j:ℝ) ≤ (N j:ℝ)^2 := by
    unfold aspectRatio at hx
    rw [sq];exact (div_le_iff₀ hp).mp (hx.le.trans hrj)
  change _ ≤ (a * N j)^3 * Real.exp (-(a*N j))/a^3
  have he : (a * N j)^3 * Real.exp (-(a*N j))/a^3 =
      (N j:ℝ)*(N j:ℝ)^2*Real.exp (-(a*N j)) := by field_simp
  rw [he,remainder,Nat.cast_sub hj',Nat.cast_one]
  gcongr
  unfold a
  nlinarith


lemma meshes {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (ε γ c : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ j in atTop, Real.exp ε * (c * FaceSharp.mesh (t j) γ K) ≤ u/2 := by
  let F (x y : ℝ) := Real.exp ε*(c*((x+y)/Real.sqrt (γ/2)))
  have hK : Tendsto (fun k : ℝ => 1/Real.sqrt k) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  have h1 := (show ContinuousAt (F 0) 0 by unfold F; fun_prop).tendsto.comp hK
  filter_upwards [h1.eventually (gt_mem_nhds (by simp [F,hu] : F 0 0 < u/2))] with K hk
  have hj : Tendsto (fun j => 1/Real.sqrt (t j:ℝ)) atTop (𝓝 0) :=
    hK.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h3 := (show ContinuousAt (fun x => F x (1/Real.sqrt K)) 0 by unfold F;fun_prop).tendsto.comp hj
  exact (h3.eventually (gt_mem_nhds hk)).mono fun _ he => he.le

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β G Z c u v a M r : ℝ} {k : ℕ}
theorem construct (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 0 < M)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, Calibrated (p j) (m j))
    (hf : ∀ᶠ j in atTop, Faces (p j) γ)
    (ht' : Tendsto t atTop atTop) (hrp : 0 < r)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    (hmr : Tendsto (fun j => momentRatio (p j)) atTop (𝓝 0))
    (hgain : GainBound p m M) : localModels N p ε γ M (.boundedInformation r hrp) := by
  intro δ hd
  let β := (Real.exp ε)⁻¹/2*γ
  have hb : 0 < β := by unfold β;positivity
  have hb1 : β ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr he.le)
    exact (mul_le_mul (by linarith : (Real.exp ε)⁻¹/2 ≤ 1) hg' hg.le zero_le_one).trans_eq (one_mul _)
  let R := 2/β
  have hR : 1 ≤ R := (le_div_iff₀ hb).mpr (by linarith)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨u,hu,hu',hcost⟩ := outer hrp hm hd
  let c := M+u
  have hmc : M < c := lt_add_of_pos_right _ hu
  have hpos := hm.trans hmc
  obtain ⟨a,ha,hac⟩ := exists_between hmc
  obtain ⟨K,hK,hav,hmesh⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((hgain a ha).and (meshes ht' ε γ c hu))).exists
  obtain ⟨Z,hz,hl,h1,h2⟩ := largeZ γ K c
  obtain ⟨v,sl⟩ := slack ε R Z hd hu hu' hb hcost
  have hN := hn.eventually (eventually_gt_atTop 0)
  have ho : ∀ᶠ j in atTop, Admiss (p j) (m j) (N j) γ K ε β R (R*(r+1)) := by
    have hx : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    filter_upwards [hf,hN,hr.eventually (gt_mem_nhds (lt_add_one r)),
      hx.eventually (eventually_ge_atTop R)] with j hj hjn hjr hjR
    have hw := omega_bounds hb hb1 hjn
    refine ⟨ht j,hjn,hp j,hc j,hj,hg,hK,hw.1,?_,hw.2,?_⟩
    · have hnp : 0 < (N j:ℝ) := by exact_mod_cast hjn
      exact (mul_le_mul_iff_right₀ hnp).mp (by rw [mul_one];exact hw.2.trans hjR)
    have hn' : 0 < (N j:ℝ) := by exact_mod_cast hjn
    exact le_trans (le_of_eq (by field_simp :
      omegaN (N j) β * t j = ((N j:ℝ)*omegaN (N j) β) * ((t j:ℝ)/N j)))
      (mul_le_mul hw.2 hjr.le (by positivity) hR0.le)
  have hA := Balanced.eventual_candidate ht hc ho hr ht' hmr hmesh hpos hac (hav.mono fun _ h => h.le)
    hz hl h1 h2 hu sl.pos
  have hinv := hr.inv₀ hrp.ne'
  rw [← one_div] at hinv
  filter_upwards [ho,hA,hinv.eventually (gt_mem_nhds (lt_add_of_pos_right _ hu)),
    (Balanced.rsmall hb hn hr).eventually (gt_mem_nhds sl.pos)] with j hj hA' hs' htail
  have hcap : (N j:ℝ)/t j ≤ 1/r+u := by simpa [aspectRatio] using hs'.le
  exact Balanced.realize hj.hp hj.hc hj.ht (zero_le_one.trans hz) hR hj.hr hcap htail.le sl hA'

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β G Z c u v a M r : ℝ} {k : ℕ}

def Overlap (p : ∀ j, Channel (t j)) := Tendsto (fun j => momentRatio (p j)) atTop (𝓝 0)

theorem first_two (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : k = 1 ∨ k = 2)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, ∃ m, Calibrated (p j) m)
    (hf : ∀ᶠ j in atTop, Faces (p j) γ)
    (ho : Overlap p)
    (hrp : 0 < r) (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    :
    ((normalMinimax (gaussianMomentValue ε k / Real.sqrt r)/4:ℝ):EReal) ≤
      liminf (fun j => ((jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  rw [FaceSharp.same_value he hk]
  choose m hm using hc
  have ha := Balanced.construct he hg hg' (gaussianMomentValue_positive_attained he
    (by decide : 0 < 1)).1 ht hn hp hm hf ht' hrp hr ho (FaceSharp.normalized_one he hg ht ht' hp hm hf)
  exact Comparison.sharp_lower he hg hg' (by decide : 1 ≤ 1) hn ht' (.boundedInformation r hrp) hr hp
    (fun _ => hf) ha

theorem lower (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : 0 < k)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, ∃ m, Calibrated (p j) m)
    (hf : ∀ᶠ j in atTop, Faces (p j) γ) (hs : S p)
    (ho : Overlap p)
    (hrp : 0 < r) (hr : Tendsto (aspectRatio N t) atTop (𝓝 r))
    (hD : StaticOrderTarget k N (fun j => D (p j) (N j))) :
    ((normalMinimax (gaussianMomentValue ε k / Real.sqrt r)/4:ℝ):EReal) ≤
      liminf (fun j => ((jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  choose m hm using hc
  have ha := Balanced.construct he hg hg' (gaussianMomentValue_positive_attained he hk).1 ht hn hp hm hf ht' hrp hr ho
    (normalized_upper he hg hk ht hn ht' hp hm hf hs hD)
  exact sharp_lower he hg hg' hk hn ht' (.boundedInformation r hrp) hr hp (fun _ => hf) ha

theorem upper (he : 0 < ε) (hk : 0 < k) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hrp : 0 < r) (hr : Tendsto (aspectRatio N t) atTop (𝓝 r)) :
    ∃ q : ∀ j, MaskLaw (t j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ m, Calibrated (q j).channel m) ∧
        Faces (q j).channel 1 ∧ fourth (q j).channel ≤ 3*(t j:ℝ)^2) ∧
      S (fun j => (q j).channel) ∧ Overlap (fun j => (q j).channel) ∧
      StaticOrderTarget k N (fun j => D (q j).channel (N j)) ∧
      FeedbackOrderTarget k N (fun j => Dfb (q j) (N j)) ∧
      Tendsto (fun j => jointRisk (N j) (q j).channel)
        atTop (𝓝 (normalMinimax (gaussianMomentValue ε k / Real.sqrt r)/4)) := by
  obtain ⟨q,hq,hD,hf,hL⟩ := mask_upper he hk hpos hn ht (.boundedInformation r hrp) hr
  refine ⟨q,hq,of_fourth (L:=3) (fun j => (hpos j).2)
    (Eventually.of_forall fun j => (hq j).2.2.2),?_,hD,hf,hL⟩

  have h : Tendsto (fun j => 3/(t j:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).const_div_atTop 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => mr_nn _) (fun j => ?_)
  have htj : 0 < (t j:ℝ) := by exact_mod_cast (hpos j).2
  refine (div_le_div_of_nonneg_right (hq j).2.2.2 (pow_nonneg htj.le 3)).trans_eq ?_
  field_simp

#print axioms Balanced.lower
#print axioms Balanced.upper
#print axioms Balanced.first_two

end Balanced
end

