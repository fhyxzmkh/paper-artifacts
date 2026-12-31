import V8Math.SignedScalar
import V8Math.FixedBasis
import V8Math.SignedBayes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedBayesFactor (v : ℝ) := 1-(Real.exp (0.03045*v)-1)/(√2-1)

/-- The common two-point prior is evaluated before drawing the design seed. -/
theorem signed_bayes_rows {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : κ → ι → ℝ} (ha : HalfCap a) {δ : (κ → ℝ) → ℝ}
    (hm : Measurable δ) (hb : ∀ r, δ r ∈ Icc (-1:ℝ) 1) {t : ℝ}
    (ht : 0 < t) (he : t ≤ 0.015) :
    let u := t*capBiasUnit
    u^2*signedBayesFactor (Fintype.card κ * t^2) ≤
      ((∫ y, (fixedOutput a δ y-u)^2 ∂signSample ι t) +
        (∫ y, (fixedOutput a δ y+u)^2 ∂signSample ι (-t)))/2 := by
  intro u
  have htp : 0 < |t| := by rwa [abs_of_pos ht]
  have hte : |t| ≤ 0.015 := by rwa [abs_of_pos ht]
  have hn : |-t| = |t| := abs_neg _
  obtain ⟨k,hk,b,ho,hr⟩ := exists_ortho_rows a
  obtain ⟨ψ,mψ,bψ,eq⟩ := fixedOutput_transfer hr hm hb
  rw [eq]
  have hcap := (halfCap_congr hr).mp ha
  obtain ⟨L₁,d₁,i₁,b₁⟩ := signed_likelihood_second ho hcap htp hte
  obtain ⟨L₂,d₂,i₂,b₂⟩ := signed_likelihood_second ho hcap
    (show 0 < |-t| by rwa [hn]) (show |-t| ≤ 0.015 by rwa [hn])
  rw [Fintype.card_fin] at b₁ b₂
  have hk' : (k:ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  let A := Real.exp (0.0609*(Fintype.card κ : ℝ)*t^2)
  have hA : (1+0.0609*t^2)^k ≤ A := calc
    _ ≤ (Real.exp (0.0609*t^2))^k :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (0.0609*t^2)) _
    _ = Real.exp (0.0609*t^2*k) := (Real.exp_mul_natCast _ _).symm
    _ ≤ A := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hk' (sq_nonneg t)]
  have k₂ : ∫ z, L₂ z^2 ∂gaussianRows (Fin k) ≤ A := by
    rw [neg_sq] at b₂
    exact b₂.trans hA
  have hmass {s : ℝ} (hs : |s| ≤ 1) {L : (Fin k → ℝ) → ℝ}
      (hd : ProjectedDensity (observeRows b) (signSample ι s) (gaussianRows (Fin k)) L) :
      (∫ z, L z ∂gaussianRows (Fin k)) = 1 := by
    let _ := signSample_prob ι hs
    have h := (density_change_variables (g := fun _ => (1:ℝ)) (observeRows_meas b) hd
      measurable_const (integrable_const _)).2
    simpa only [Function.comp_def,integral_const,probReal_univ,one_smul,one_mul] using h.symm
  have hu : |t| ≤ 1 := hte.trans (by norm_num)
  have hneg : |-t| ≤ 1 := hn.trans_le hu
  have hweighted {s v : ℝ} (hs : |s| ≤ 1) {L : (Fin k → ℝ) → ℝ}
      (hd : ProjectedDensity (observeRows b) (signSample ι s) (gaussianRows (Fin k)) L) :
      Integrable (fun z => (ψ z-v)^2*L z) (gaussianRows (Fin k)) ∧
      (∫ y, (fixedOutput b ψ y-v)^2 ∂signSample ι s) =
        ∫ z, (ψ z-v)^2*L z ∂gaussianRows (Fin k) := by
    let _ := signSample_prob ι hs
    have hψ : UniformBound (fixedOutput b ψ) :=
      ⟨1,zero_le_one,fun y => abs_le.mpr (bψ (observeRows b y))⟩
    have hg := ((hψ.sub (UniformBound.const v)).sq.integrable
      (((fixedOutput_meas b mψ).sub_const v).pow_const 2) :
      Integrable (fun y => (fixedOutput b ψ y-v)^2) (signSample ι s))
    exact density_change_variables (observeRows_meas b) hd ((mψ.sub_const v).pow_const 2) hg
  obtain ⟨ip,ep⟩ := hweighted (v := u) hu d₁
  obtain ⟨in',en⟩ := hweighted (v := -u) hneg d₂
  simp only [sub_neg_eq_add] at in' en
  rw [ep,en]
  have h := signed_bayes_integral d₁.1 d₂.1 d₁.2.1 d₂.2.1 i₁ i₂ (hmass hu d₁)
    (hmass hneg d₂) (b₁.trans hA) k₂ ip in'
  rw [← Real.exp_half] at h
  rw [show 0.0609*(Fintype.card κ:ℝ)*t^2/2 =
    0.03045*(Fintype.card κ*t^2) by ring] at h
  exact h

theorem signed_cap_fixed_lower {N l : ℕ} {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    capSquare t * signedBayesFactor (l*t^2) ≤
      linearMinimax (HalfCap (ι := Fin N) (κ := Fin l)) false t := by
  apply le_csInf (planRisks_nonempty (halfCap_zero (Fin N) (Fin l)) false t)
  rintro _ ⟨seed,d,hd,rfl⟩
  let u := t*capBiasUnit
  have hupos : 0 < u := mul_pos ht biasUnit_pos
  have hule : u ≤ 1 := (mul_le_of_le_one_right ht.le biasUnit_bounds.2.2.2).trans
    (he.trans (by norm_num))
  have h₁ := signSignal_inBand (by rw [abs_of_pos ht]) (he.trans (by norm_num : (0.015:ℝ) ≤ 1))
  have h₂ := signSignal_inBand (t := -t) (by rw [abs_neg,abs_of_pos ht])
    (he.trans (by norm_num : (0.015:ℝ) ≤ 1))
  have hμ₁ : u ∈ Icc (-1:ℝ) 1 := ⟨by linarith,hule⟩
  have hμ₂ : -u ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hp₂ : InBand (-u) t (signSignal (-t)) := by simpa only [neg_mul] using h₂
  let _ := h₁.1
  let _ := hp₂.1
  have i₁ := planLoss_integrable seed d hμ₁ (signSignal t)
  have i₂ := planLoss_integrable seed d hμ₂ (signSignal (-t))
  have hb : BddAbove (planLosses seed d t) := bddAbove_Icc.mono (planLosses_range seed d t)
  have p₁ := le_csSup hb ⟨u,hμ₁,signSignal t,h₁,rfl⟩
  have p₂ := le_csSup hb ⟨-u,hμ₂,signSignal (-t),hp₂,rfl⟩
  unfold planLaw at i₁ i₂ p₁ p₂
  let f₁ : seed.space → ℝ := fun s =>
    ∫ y, (planOutput d (s,y)-u)^2 ∂signSample (Fin N) t
  let f₂ : seed.space → ℝ := fun s =>
    ∫ y, (planOutput d (s,y)- -u)^2 ∂signSample (Fin N) (-t)
  have j₁ : Integrable f₁ seed.law := i₁.integral_prod_left
  have j₂ : Integrable f₂ seed.law := i₂.integral_prod_left
  have q₁ : (∫ s, f₁ s ∂seed.law) ≤ sSup (planLosses seed d t) :=
    (integral_prod _ i₁).symm.le.trans p₁
  have q₂ : (∫ s, f₂ s ∂seed.law) ≤ sSup (planLosses seed d t) :=
    (integral_prod _ i₂).symm.le.trans p₂
  have hpoint (s : seed.space) : 2*(capSquare t*signedBayesFactor (l*t^2)) ≤ f₁ s + f₂ s := by
    obtain ⟨ha,δ,hm,hδ,eq⟩ := fixed_plan_representation (d := d) (seed := seed) hd s
    have h := signed_bayes_rows ha hm hδ ht he
    simp only [Fintype.card_fin] at h
    change u^2*signedBayesFactor (l*t^2) ≤ _ at h
    have hp (y : Fin N → ℝ) : planOutput d (s,y) = fixedOutput (d.first s) δ y := congrFun eq y
    simp only [f₁,f₂,hp,sub_neg_eq_add]
    rw [show capSquare t = u^2 by unfold capSquare u; ring,mul_comm 2]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp h
  have h := integral_mono (integrable_const (μ := seed.law)
      (2*(capSquare t*signedBayesFactor (l*t^2)))) (j₁.add j₂) hpoint
  rw [integral_add' j₁ j₂,integral_const,probReal_univ,one_smul] at h
  have hu := h.trans (add_le_add q₁ q₂)
  rw [← two_mul] at hu
  exact le_of_mul_le_mul_left hu (by norm_num)


def signedFixedFactor (v : ℝ) :=
  1-(0.03045*v+0.52*(0.03045*v)^2)/0.4142

theorem signed_fixedFactor_lt_bayesFactor {v : ℝ} (hv : 0 < v)
    (hu : 0.03045*v ≤ 0.06) : signedFixedFactor v < signedBayesFactor v := by
  let z := 0.03045*v
  have hz : 0 < z := by dsimp [z]; positivity
  have hzu : z ≤ 0.06 := hu
  have ht : Real.exp z-1 ≤ z+0.52*z^2 := by
    have he := Real.exp_bound' hz.le (by linarith : z ≤ 1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    nlinarith only [he,mul_le_mul_of_nonneg_right hzu (sq_nonneg z),sq_nonneg z]
  have hr : 0.4142 < √(2:ℝ)-1 := by
    have h := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1.4142)).mpr
      (by norm_num : (1.4142:ℝ)^2 < 2)
    linarith
  have hd : 0 < √(2:ℝ)-1 := by linarith
  have hnum : 0 < z+0.52*z^2 := by positivity
  have he := (div_le_div_of_nonneg_right ht hd.le).trans_lt
    (div_lt_div_of_pos_left hnum (by norm_num : (0:ℝ) < 0.4142) hr)
  exact sub_lt_sub_left he 1

/-- The strict polynomial Bayes lower bound (signedlower) in MSE units. -/
theorem signed_cap_fixed_strict {N l : ℕ} {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015)
    (hl : 0 < l) (hu : 0.03045*((l:ℝ)*t^2) ≤ 0.06) :
    capSquare t * signedFixedFactor (l*t^2) <
      linearMinimax (HalfCap (ι := Fin N) (κ := Fin l)) false t := by
  have h : 0 < (l:ℝ)*t^2 := by exact mul_pos (by exact_mod_cast hl) (sq_pos_of_pos ht)
  have hp : 0 < capSquare t := by unfold capSquare; positivity [biasUnit_pos]
  exact (mul_lt_mul_of_pos_left (signed_fixedFactor_lt_bayesFactor h hu) hp).trans_le
    (signed_cap_fixed_lower ht he)

end
end V8.RealModel


