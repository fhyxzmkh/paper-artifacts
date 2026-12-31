import V8Math.Million

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- A common randomized rule evaluated using independent U[0,1) draws.
    Off the support of the uniform law the coin is set to zero. -/
structure Encoder where
  f : ℝ → ℝ
  meas : Measurable f
  valid : ∀ y, f y ∈ Icc (0:ℝ) 1

def uniformCoin : Measure ℝ := volume.restrict (Ico 0 1)

instance uniform_prob : IsProbabilityMeasure uniformCoin := by
  constructor
  simp [uniformCoin,Real.volume_Ico]

def coin (x : ℝ) := if x ∈ Ico (0:ℝ) 1 then x else 0

theorem coin_mem (x : ℝ) : coin x ∈ Ico (0:ℝ) 1 := by
  unfold coin
  split
  · assumption
  · exact ⟨le_rfl,zero_lt_one⟩

theorem coin_meas : Measurable coin :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const

theorem coin_success (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    uniformCoin.real {x | coin x < a} = a := by
  have e : {x | coin x < a} ∩ Ico (0:ℝ) 1 = Ico 0 a := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨hx.1,by simpa [coin,hx] using (show coin x < a from h)⟩
    · intro hx
      have h : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le ha.2⟩
      exact ⟨show coin x < a by simpa [coin,h] using hx.2,h⟩
  rw [Measure.real_def,uniformCoin,Measure.restrict_apply
    (measurableSet_lt coin_meas measurable_const),e,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ha.1]

abbrev Reports (n : ℕ) := Fin n → ℝ
def coinScores {n : ℕ} (f : Encoder) (i : Fin n) (z : Reports n × Reports n) :=
  f.f (z.1 i) - coin (z.2 i)

theorem coinScores_meas {n : ℕ} (f : Encoder) (i : Fin n) :
    Measurable (coinScores f i) :=
  (f.meas.comp ((measurable_pi_apply i).comp measurable_fst)).sub
    (coin_meas.comp ((measurable_pi_apply i).comp measurable_snd))

def privateLaw (n : ℕ) (p : Measure ℝ) : Measure (Reports n × Reports n) :=
  (Measure.pi (fun _ : Fin n => p)).prod (Measure.pi (fun _ : Fin n => uniformCoin))

instance private_prob (n : ℕ) (p : Measure ℝ) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (privateLaw n p) := by unfold privateLaw; infer_instance

theorem private_integrable (n : ℕ) (p : Measure ℝ) [IsProbabilityMeasure p]
    (f : Encoder) (d : ℕ → ℝ) (μ : ℝ) :
    Integrable (fun z => (d (hits (coinScores f) 0 z)-μ)^2) (privateLaw n p) :=
  test_integrable (privateLaw n p) (coinScores_meas f) 0 (fun k => (d k-μ)^2)

def thresholdRule (t : ℝ) : Encoder where
  f := fun y => if t < y then 1 else 0
  meas := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  valid := by intro y; split <;> norm_num

theorem threshold_identity {n : ℕ} (t : ℝ) (z : Reports n × Reports n) :
    hits (coinScores (thresholdRule t)) 0 z =
    hits (fun i (y : Reports n) => y i) t z.1 := by
  apply Finset.sum_congr rfl
  intro i _
  have hc := coin_mem (z.2 i)
  by_cases h : t < z.1 i
  · simp [coinScores,thresholdRule,h,sub_pos.mpr hc.2]
  · simp [coinScores,thresholdRule,h,not_lt.mpr hc.1]

def coinLosses (n : ℕ) (ε : ℝ) (f : Encoder) (d : ℕ → ℝ) : Set ℝ :=
  {x | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ p : Measure ℝ, InBand μ ε p ∧
    x = ∫ z, (d (hits (coinScores f) 0 z)-μ)^2 ∂privateLaw n p}

theorem coinLosses_bounded (n : ℕ) (ε : ℝ) (f : Encoder) (d : ℕ → ℝ) :
    BddAbove (coinLosses n ε f d) := by
  obtain ⟨M,hM⟩ := ((Set.finite_Iic n).image (fun k => (|d k|+1)^2)).bddAbove
  refine ⟨M,?_⟩
  rintro _ ⟨μ,hμ,p,hp,rfl⟩
  let inst : IsProbabilityMeasure p := hp.1
  apply le_trans (integral_mono (private_integrable n p f d μ) (integrable_const M) _)
  · simp
  intro z
  let k := hits (coinScores f) 0 z
  have h : (|d k|+1)^2 ≤ M := hM ⟨k,hits_bound _ _ z,rfl⟩
  apply le_trans _ h
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_le.mpr hμ))

theorem threshold_losses (n : ℕ) (ε t : ℝ) (d : ℕ → ℝ) :
    coinLosses n ε (thresholdRule t) d = iidLosses n ε t d := by
  have e (μ : ℝ) (p : Measure ℝ) (hp : InBand μ ε p) :
      (∫ z, (d (hits (coinScores (thresholdRule t)) 0 z)-μ)^2 ∂privateLaw n p) =
      ∫ y, (d (hits (fun i (y : Reports n) => y i) t y)-μ)^2
        ∂Measure.pi (fun _ : Fin n => p) := by
    let inst : IsProbabilityMeasure p := hp.1
    simp_rw [threshold_identity]
    unfold privateLaw
    rw [integral_fun_fst (fun y => (d (hits (fun i (y : Reports n) => y i) t y)-μ)^2),
        probReal_univ,one_smul]
  ext x
  constructor
  · rintro ⟨μ,hμ,p,hp,hx⟩
    exact ⟨μ,hμ,p,hp,hx.trans (e μ p hp)⟩
  · rintro ⟨μ,hμ,p,hp,hx⟩
    exact ⟨μ,hμ,p,hp,hx.trans (e μ p hp).symm⟩

/-- The infimum over one common measurable encoder and all count decoders. -/
def privateRisk (n : ℕ) (ε : ℝ) :=
  sInf (range (fun a : Encoder × (ℕ → ℝ) => sSup (coinLosses n ε a.1 a.2)))

theorem private_le_count (n : ℕ) (ε t : ℝ) :
    privateRisk n ε ≤ countRisk n ε t := by
  have lb : BddBelow (range (fun a : Encoder × (ℕ → ℝ) => sSup (coinLosses n ε a.1 a.2))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨μ,_,p,_,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  apply le_csInf (range_nonempty _)
  rintro _ ⟨d,rfl⟩
  change privateRisk n ε ≤ sSup (iidLosses n ε t d)
  rw [← threshold_losses]
  exact csInf_le lb (mem_range_self (thresholdRule t,d))

/-- Both inequalities on the count side of the million-report comparison. -/
theorem million_private_count :
    privateRisk 1000000 (1/2) ≤ countRisk 1000000 (1/2) 3.25 ∧
    countRisk 1000000 (1/2) 3.25 < 0.049 :=
  ⟨private_le_count _ _ _,million_count.2⟩

end
end V8.RealModel
