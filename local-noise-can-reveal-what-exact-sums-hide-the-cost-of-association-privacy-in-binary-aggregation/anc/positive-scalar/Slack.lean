import ScalarReduction
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Sprint Filter Topology
namespace Comparison
variable {T n : ℕ → ℕ} {Q : ∀ j, Channel (T j)} {s : ℕ → ℝ}
    {ε γ A B : ℝ}

def attainable (n : ℕ → ℕ) (Q : ∀ j, Channel (T j)) (s : ℕ → ℝ) (ε γ A B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    ∃ (r : ℝ) (D : Model (Q j) r), A-δ ≤ s j*r^2 ∧
      (n j:ℝ)*D.g.energy ≤ (B+δ)^2 ∧
      D.delta (n j) ((Real.exp ε)⁻¹/2*γ) ≤ δ

structure Setting (n : ℕ → ℕ) (Q : ∀ j, Channel (T j)) (s : ℕ → ℝ) (ε γ : ℝ) : Prop where
  hn : Tendsto n atTop atTop
  hp : ∀ᶠ j in atTop, PureLDP (Q j) ε
  hf : ∀ᶠ j in atTop, Faces (Q j) γ
  hg : 0 < γ
  hu : (Real.exp ε)⁻¹/2*γ ≤ 1
  hs : ∀ᶠ j in atTop, 0 ≤ s j
  rare : Tendsto (fun j => s j/(n j:ℝ)) atTop (𝓝 0)

def limitingRisk (n : ℕ → ℕ) (Q : ∀ j, Channel (T j)) (s : ℕ → ℝ) :=
  liminf (fun j => ((s j * jointRisk (n j) (Q j):ℝ):EReal)) atTop

lemma scaled_bound {N U : ℕ} {q : Channel U} {r v m e δ L : ℝ}
    (hn : 0 < N) (w : Witness q N m r e)
    (hv : 0 ≤ v) (hd : 0 < δ) (he : e ≤ δ)
    (hr : A-δ ≤ v*r^2) (hl : 0 ≤ L-8*δ) (h : Hard N m L) :
    ((A-δ)*(L-8*δ) - (1+δ⁻¹)*(v/(N:ℝ))) / (4*(1+δ)) ≤ v*jointRisk N q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower w hn hd h) hv)
  rw [← mul_div_assoc v]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := mul_le_mul hr (show L-8*δ ≤ L-8*e by linarith) hl (by positivity)
  linarith only [g,show (1+δ⁻¹)*(v/(N:ℝ)) = v*((1+δ⁻¹)/(N:ℝ)) by ring]

lemma fixed {F : ℝ → ℝ} (S : Setting n Q s ε γ) (ha : 0 < A) (hb : 0 ≤ B)
    (H : attainable n Q s ε γ A B)
    (hf : ∀ b : ℝ, 0 < b → EventuallyHard n (fun j => b/Real.sqrt (n j)) (F b))
    (hc : ContinuousAt F B) :
    ((A*F B/4:ℝ):EReal) ≤ limitingRisk n Q s := by
  unfold limitingRisk
  apply real_eventual_liminf
  intro c h
  by_cases hz : c ≤ 0
  · filter_upwards [S.hs,H 1 zero_lt_one] with j hj hw
    obtain ⟨r,D,_⟩ := hw
    let _ : Nonempty (Fin (T j)) := ⟨D.t⟩
    exact hz.trans (mul_nonneg hj (jointRisk_nonneg _ _))
  let f (δ : ℝ) := ((A-δ)*((F (B+δ)-δ)-8*δ)) / (4*(1+δ))
  have Hf : ContinuousAt f 0 := by
    have hFB : ContinuousAt (fun x => F (B+x)) 0 :=
      ContinuousAt.comp (f:=fun x => B+x) (g:=F) (by simpa using hc)
        (by fun_prop)
    have hi : ContinuousAt (fun x : ℝ => x) (0:ℝ) := continuousAt_id
    exact ((continuousAt_const.sub hi).mul ((hFB.sub hi).sub
      (continuousAt_const.mul hi))).div
        (continuousAt_const.mul (continuousAt_const.add hi)) (by norm_num)
  have hzero : c < f 0 := by simpa [f] using h
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), c < f δ :=
    (Hf.tendsto.eventually (lt_mem_nhds hzero)).filter_mono nhdsWithin_le_nhds
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioo (0:ℝ) A := Ioo_mem_nhdsGT ha
  obtain ⟨δ,h1,h2⟩ := (hh.and hδ).exists
  have hd : 0 < δ := h2.1
  let L := F (B+δ)-δ
  have hl : 0 ≤ L-8*δ := by
    by_contra! hg
    have hle := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h2.2.le) hg.le)
      (show 0 ≤ 4*(1+δ) by positivity)
    exact hz (h1.le.trans hle)
  have hlim : Tendsto (fun j =>
      ((A-δ)*(L-8*δ) - (1+δ⁻¹)*(s j/(n j:ℝ))) / (4*(1+δ))) atTop (𝓝 (f δ)) := by
    simpa only [f,L,mul_zero,sub_zero] using
      ((tendsto_const_nhds (x:=(A-δ)*(L-8*δ))).sub
        (S.rare.const_mul (1+δ⁻¹))).div_const (4*(1+δ))
  have hB := add_pos_of_nonneg_of_pos hb hd
  have hm : Tendsto (fun j => (B+δ)/Real.sqrt (n j)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp S.hn)).const_div_atTop _
  filter_upwards [S.hn.eventually (eventually_gt_atTop 0),S.hp,S.hf,S.hs,H δ hd,
      hf (B+δ) hB L (sub_lt_self _ hd),hlim.eventually (lt_mem_nhds h1),
      hm.eventually (gt_mem_nhds zero_lt_one)] with j hn hp hface hs hD hh' hv hu
  obtain ⟨r,D,hr,hi,he⟩ := hD
  have hn' : 0 < (n j:ℝ) := by exact_mod_cast hn
  have hE : D.g.energy ≤ ((B+δ)/Real.sqrt (n j))^2 := by
    rw [div_pow,Real.sq_sqrt hn'.le,le_div_iff₀ hn',mul_comm]
    exact hi
  obtain ⟨w⟩ := D.witness hn hp hface S.hg S.hu (by positivity) hu.le hE
  exact hv.le.trans (scaled_bound hn w hs hd he hr hl hh')

lemma root_signal (hn : Tendsto n atTop atTop) (b : ℝ) :
    Tendsto (fun j => b/Real.sqrt (n j)) atTop (𝓝 0) ∧
    Tendsto (fun j => Real.sqrt (n j)*(b/Real.sqrt (n j))) atTop (𝓝 b) := by
  refine ⟨(Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_div_atTop b,?_⟩
  apply (tendsto_const_nhds (x:=b)).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  have h : 0 < (n j:ℝ) := by exact_mod_cast hj
  field_simp

theorem via_gaussian (S : Setting n Q s ε γ) (ha : 0 < A) (hb : 0 ≤ B)
    (H : attainable n Q s ε γ A B) :
    ((A*normalMinimax B/4:ℝ):EReal) ≤ limitingRisk n Q s := by
  apply fixed (F:=normalMinimax) S ha hb H _ normalMinimax_continuous.continuousAt
  intro b _
  exact gaussian_limit S.hn (root_signal S.hn b).1 (root_signal S.hn b).2

theorem via_information (S : Setting n Q s ε γ) (ha : 0 < A) (hb : 0 ≤ B)
    (H : attainable n Q s ε γ A B) :
    ((A*(B^2+Real.pi^2)⁻¹/4:ℝ):EReal) ≤ limitingRisk n Q s := by
  apply fixed (F:=fun b => (b^2+Real.pi^2)⁻¹) S ha hb H
  · intro b h
    exact information_limit (root_signal S.hn b).1
      (Eventually.of_forall fun j => by positivity) (root_signal S.hn b).2
  · fun_prop (disch:=positivity)

#print axioms via_information
#print axioms via_gaussian
end Comparison
