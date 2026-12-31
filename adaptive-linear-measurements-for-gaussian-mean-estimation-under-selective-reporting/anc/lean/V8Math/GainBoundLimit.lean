import V8Math.GainPilotLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

def gainLimiting (lam : ℝ) :=
  gainBiasBound (lam/2) gainInfo (3-capBiasUnit)^2+(lam/2)*gainInfo

def gainEnvelope (N m : ℕ) (ε : ℝ) :=
  gainUpper (gainN N m) ε (gainQ m ε) (gainInfo+gainRatio m*signVariance)
    (3-capBiasUnit+gainRatio m)

variable {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ} {lam : ℝ}

theorem gain_envelope_limit (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) (hl : 0 < lam) :
    Tendsto (fun i => gainEnvelope (N i) (m i) (ε i)) F (𝓝 (gainLimiting lam)) := by
  have hq := gainQ_limit hs he hm
  have ha := gainRatio_limit hs hp he hm hl
  have hi := (ha.mul_const signVariance).const_add gainInfo
  have hd := ha.const_add (3-capBiasUnit)
  rw [zero_mul,add_zero] at hi
  rw [add_zero] at hd
  have hb := ((hi.mul hq).const_sub 1).add
    (((hd.pow 2).const_mul (capBiasUnit^2)).mul (hq.pow 2))
  have hx := (hb.pow 2).add (gain_sample_limit he (gainN_limit hs hn hm))
  have ht := ((hx.sqrt.add ((hq.const_mul 55).mul he)).pow 2).add
    (hq.mul (hi.add (he.const_mul 4)))
  rw [add_zero,mul_zero,add_zero,Real.sq_sqrt (sq_nonneg _),mul_zero,add_zero] at ht
  exact ht

theorem gain_eventual_upper (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) :
    ∀ᶠ i in F, twoBatchMinimax (N i) (m i) (ε i)/(capBiasUnit*ε i)^2 ≤
      gainEnvelope (N i) (m i) (ε i) := by
  filter_upwards [hs,gain_ready hs hp he hn hm] with i hi h
  obtain ⟨hk,_,hj,hq,_⟩ := gain_counts hi
  exact gain_upper h.1 (.adaptive _ _ hk hj) h.2.1 hq

theorem twoBatch_nonneg (N m : ℕ) (ε : ℝ) : 0 ≤ twoBatchMinimax N m ε := by
  apply Real.sInf_nonneg
  rintro _ ⟨seed,d,_,rfl⟩
  apply Real.sSup_nonneg
  exact fun _ h => (planLosses_range seed d ε h).1

theorem gain_adaptive_limit [F.NeBot] (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) (hl : 0 < lam) :
    limsup (fun i => twoBatchMinimax (N i) (m i) (ε i)/(capBiasUnit*ε i)^2) F ≤
      gainLimiting lam := by
  have ht := gain_envelope_limit hs hp he hn hm hl
  rw [← ht.limsup_eq]
  exact limsup_le_limsup (gain_eventual_upper hs hp he hn hm)
    (isCoboundedUnder_le_of_le F (x := 0) fun _ =>
      div_nonneg (twoBatch_nonneg _ _ _) (sq_nonneg _)) ht.isBoundedUnder_le

end
end V8.RealModel
