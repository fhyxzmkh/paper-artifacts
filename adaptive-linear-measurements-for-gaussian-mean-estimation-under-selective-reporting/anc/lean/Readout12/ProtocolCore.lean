import Readout12.ProtocolGeometry

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace V8.RealModel.Readout12
noncomputable section

variable {n k : ℕ}

abbrev ReadoutCoins (k : ℕ) := ((Fin k → ℝ) × ℝ) × ℝ
abbrev ReadoutFirst (k : ℕ) := Option (Fin k) → Fin 4096

def readoutCoinLaw (k : ℕ) : Measure (ReadoutCoins k) :=
  ((Measure.pi (fun _ : Fin k => uniformCoin)).prod uniformCoin).prod uniformCoin

instance readoutCoinLaw_prob (k : ℕ) : IsProbabilityMeasure (readoutCoinLaw k) := by
  unfold readoutCoinLaw
  infer_instance

/-- The contrast, pilot and last-query coins are independent, and the
    existing product-law construction makes them independent of the sample. -/
def readoutSeed (k : ℕ) : QuerySeed :=
  ⟨ReadoutCoins k, inferInstance, readoutCoinLaw k, readoutCoinLaw_prob k⟩

structure ReadoutDevice where
  encode : ℝ → ℝ → ℝ → Fin 4096
  decode : ℝ → Fin 4096 → ℝ
  measurable_encode : ∀ r, Measurable (fun z : ℝ × ℝ => encode r z.1 z.2)

namespace ReadoutDevice

variable (d : ReadoutDevice)

def quantize (r x u : ℝ) : ℝ := d.decode r (d.encode r x u)

theorem measurable_decode (r : ℝ) : Measurable (d.decode r) := measurable_of_countable _

theorem measurable_quantize (r : ℝ) : Measurable (fun z : ℝ × ℝ => d.quantize r z.1 z.2) :=
  (d.measurable_decode r).comp (d.measurable_encode r)

def encodeFirst (s : ReadoutCoins k) (P : ℝ) (D : Fin k → ℝ) : ReadoutFirst k :=
  fun j => j.elim (d.encode 1.05 P s.1.2) (fun i => d.encode 8 (D i) (s.1.1 i))

def firstCodes (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ReadoutFirst k :=
  d.encodeFirst s (signedSamplePilot x) (signedGroupContrast x)

def decodedPilot (t : ReadoutFirst k) : ℝ := d.decode 1.05 (t none)

def decodedContrasts (t : ReadoutFirst k) (j : Fin k) : ℝ := d.decode 8 (t (some j))


def lastHardwareRow (n : ℕ) (t : ReadoutFirst k) : SignedSite n k → ℝ :=
  readoutRows n (d.decodedContrasts t) none

/-- On a stopped trace no last code exists. On an active trace only the scalar
    projection onto the selected row enters the encoder. -/
def lastCode (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : Option (Fin 4096) :=
  let t := d.firstCodes s x
  if 213 ≤ signedWeightEnergy (d.decodedContrasts t) then
    some (d.encode 1.05 (rowRead (d.lastHardwareRow n t) x) s.2)
  else none

def decodeTrace (a : ℝ) (t : ReadoutFirst k) (last : Option (Fin 4096)) : ℝ :=
  let P := d.decodedPilot t
  match last with
  | none => P
  | some c => P + a*(d.decode 1.05 c - √2 * P * readoutWeightMean (d.decodedContrasts t))

def hardwareOutput (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℝ :=
  clipLocation (d.decodeTrace a (d.firstCodes s x) (d.lastCode s x))

theorem lastCode_of_stop (s : ReadoutCoins k) (x : SignedSite n k → ℝ)
    (h : signedWeightEnergy (d.decodedContrasts (d.firstCodes s x)) < 213) :
    d.lastCode s x = none := by
  simp [lastCode, not_le.mpr h]

/-- The simultaneous first batch has k contrasts and one pilot. The second
    batch has at most one scalar, represented by a code of type Fin 4096. -/
def queryCount (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℕ :=
  k+1 + (d.lastCode s x).elim 0 (fun _ => 1)

theorem queryCount_le (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    d.queryCount s x ≤ k+2 := by
  unfold queryCount
  cases d.lastCode s x <;> simp

def analogOutput (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℝ :=
  let t := d.firstCodes s x
  let D := d.decodedContrasts t
  let P := d.decodedPilot t
  if 213 ≤ signedWeightEnergy D then
    P + a*(d.quantize 1.05 (readoutAverage D x) s.2 - √2*P*readoutWeightMean D)
  else P

theorem hardwareOutput_eq (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    d.hardwareOutput a s x = clipLocation (d.analogOutput a s x) := by
  apply congrArg clipLocation
  let t := d.firstCodes s x
  let D := d.decodedContrasts t
  have hshape (h : 213 ≤ signedWeightEnergy D) :
      rowRead (d.lastHardwareRow n t) x = readoutAverage D x := by
    change rowRead (if 213 ≤ signedWeightEnergy D then readoutLastRow n D else 0) x = _
    rw [ite_eq_left h]
    exact readout_last_eq _ (lt_of_lt_of_le (by norm_num) h) x
  by_cases h : 213 ≤ signedWeightEnergy D
  · have hc : d.lastCode s x = some (d.encode 1.05 (readoutAverage D x) s.2) := by
      unfold lastCode
      change (if 213 ≤ signedWeightEnergy D then _ else _) = _
      rw [ite_eq_left h, hshape h]
    change d.decodeTrace a t (d.lastCode s x) = _
    unfold analogOutput
    change _ = if 213 ≤ signedWeightEnergy D then _ else _
    rw [hc, ite_eq_left h]
    rfl
  · have hc : d.lastCode s x = none := by
      unfold lastCode
      change (if 213 ≤ signedWeightEnergy D then _ else _) = _
      rw [ite_eq_right h]
    change d.decodeTrace a t (d.lastCode s x) = _
    unfold analogOutput
    change _ = if 213 ≤ signedWeightEnergy D then _ else _
    rw [hc, ite_eq_right h]
    rfl

/-- The exact-read simulation applies the encoder to the real row returns.
    The next row and decoder use the resulting finite record. -/
def encodeExactFirst (s : ReadoutCoins k) (r : SignedSlot k → ℝ) : ReadoutFirst k :=
  d.encodeFirst s (r (some none)) (fun i => r (some (some i)))

theorem encodeExactFirst_meas (j : Option (Fin k)) :
    Measurable (fun z : ReadoutCoins k × (SignedSlot k → ℝ) => d.encodeExactFirst z.1 z.2 j) := by
  let Ω := ReadoutCoins k × (SignedSlot k → ℝ)
  cases j with
  | none =>
    have hP : Measurable (fun z : Ω => z.2 (some none)) :=
      (measurable_pi_apply (some none)).comp measurable_snd
    have hc : Measurable (fun z : Ω => z.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    exact (d.measurable_encode 1.05).comp (hP.prodMk hc)
  | some j =>
    have hD : Measurable (fun z : Ω => z.2 (some (some j))) :=
      (measurable_pi_apply (some (some j))).comp measurable_snd
    have hc : Measurable (fun z : Ω => z.1.1.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    exact (d.measurable_encode 8).comp (hD.prodMk hc)

theorem decodeExactContrast_meas :
    Measurable (fun z : ReadoutCoins k × (SignedSlot k → ℝ) =>
      d.decodedContrasts (d.encodeExactFirst z.1 z.2)) := by
  apply Measurable.of_eval
  intro j
  exact (d.measurable_decode 8).comp (d.encodeExactFirst_meas (some j))

theorem decodeExactPilot_meas :
    Measurable (fun z : ReadoutCoins k × (SignedSlot k → ℝ) =>
      d.decodedPilot (d.encodeExactFirst z.1 z.2)) :=
  (d.measurable_decode 1.05).comp (d.encodeExactFirst_meas none)

theorem energy_meas : Measurable (signedWeightEnergy (k:=k)) := by
  unfold signedWeightEnergy
  apply Finset.measurable_sum
  intro j _
  exact ((signedWeight_meas 2 0.497).comp (measurable_pi_apply j)).pow_const 2

theorem weightMean_meas : Measurable (readoutWeightMean (k:=k)) := by
  unfold readoutWeightMean
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  exact (signedWeight_meas 2 0.497).comp (measurable_pi_apply j)

theorem lastPosition_meas (i : SignedSite n k) :
    Measurable (fun D : Fin k → ℝ => readoutRows n D none i) := by
  simp only [readoutRows, Option.elim, ite_apply, Pi.zero_apply]
  apply Measurable.ite (measurableSet_le measurable_const energy_meas) _ measurable_const
  have he : Measurable (fun D : Fin k → ℝ => √(signedWeightEnergy D)) :=
    Real.continuous_sqrt.measurable.comp energy_meas
  cases i with
  | inl i =>
    simp only [readoutLastRow, signedNormalizedRow, mul_zero]
    exact measurable_const
  | inr ji =>
    obtain ⟨j,i⟩ := ji
    change Measurable (fun D : Fin k → ℝ =>
        (√(signedWeightEnergy D)/(k:ℝ)) *
        (signedWeight 2 0.497 (D j)/√(signedWeightEnergy D) * signedTotal2 i))
    have hw : Measurable (fun D : Fin k → ℝ => signedWeight 2 0.497 (D j)) :=
      (signedWeight_meas 2 0.497).comp (measurable_pi_apply j)
    exact (he.div_const _).mul ((hw.div he).mul_const _)

def exactNext (n : ℕ) (z : ReadoutCoins k × (SignedSlot k → ℝ))
    (j : SignedSlot k) : SignedSite n k → ℝ :=
  j.elim (d.lastHardwareRow n (d.encodeExactFirst z.1 z.2)) (fun _ => 0)

theorem exactNext_meas (j : SignedSlot k) (i : SignedSite n k) :
    Measurable (fun z : ReadoutCoins k × (SignedSlot k → ℝ) => d.exactNext n z j i) := by
  cases j with
  | none => exact (lastPosition_meas i).comp d.decodeExactContrast_meas
  | some j => exact measurable_const

def exactDecode (a : ℝ) (z : ReadoutCoins k × (SignedSlot k → ℝ) × (SignedSlot k → ℝ)) : ℝ :=
  let c := d.encodeExactFirst z.1 z.2.1
  let D := d.decodedContrasts c
  let P := d.decodedPilot c
  if 213 ≤ signedWeightEnergy D then
    P + a*(d.quantize 1.05 (z.2.2 none) z.1.2 - √2*P*readoutWeightMean D)
  else P

theorem exactDecode_meas (a : ℝ) : Measurable (d.exactDecode (k:=k) a) := by
  let Ω := ReadoutCoins k × (SignedSlot k → ℝ) × (SignedSlot k → ℝ)
  let first : Ω → ReadoutCoins k × (SignedSlot k → ℝ) := fun z => (z.1, z.2.1)
  have hfirst : Measurable first := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hD := d.decodeExactContrast_meas.comp hfirst
  have hP := d.decodeExactPilot_meas.comp hfirst
  have hAraw : Measurable (fun z : Ω => z.2.2 none) :=
    (measurable_pi_apply none).comp (measurable_snd.comp measurable_snd)
  have hAc : Measurable (fun z : Ω => z.1.2) := measurable_snd.comp measurable_fst
  have hA : Measurable (fun z : Ω => d.quantize 1.05 (z.2.2 none) z.1.2) :=
    (d.measurable_quantize 1.05).comp (hAraw.prodMk hAc)
  exact Measurable.ite (measurableSet_le measurable_const (energy_meas.comp hD))
    (hP.add ((hA.sub ((measurable_const.mul hP).mul (weightMean_meas.comp hD))).const_mul a))
    hP

def exactPlan (n k : ℕ) (a : ℝ) :
    LinearPlan (SignedSite n k) (SignedSlot k) (ReadoutCoins k) where
  first _ j := j.elim 0 (readoutFirstRow n k)
  next := d.exactNext n
  decode := d.exactDecode a
  mfirst _ _ := measurable_const
  mnext := d.exactNext_meas
  mdecode := d.exactDecode_meas a
  budget := by
    intro _ j
    cases j
    · exact Or.inl rfl
    · exact Or.inr fun _ => rfl

theorem exactPlan_first (hn : 0 < n) (a : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) :
    d.encodeExactFirst s (pilotAnswers (d.exactPlan n k a) (s,x)) = d.firstCodes s x := by
  have hP : pilotAnswers (d.exactPlan n k a) (s,x) (some none) = signedSamplePilot x :=
    readout_pilot_eq hn x
  have hD (i : Fin k) :
      pilotAnswers (d.exactPlan n k a) (s,x) (some (some i)) = signedGroupContrast x i :=
    readout_contrast_eq i x
  funext j
  cases j with
  | none => exact congrArg (fun y => d.encode 1.05 y s.1.2) hP
  | some i => exact congrArg (fun y => d.encode 8 y (s.1.1 i)) (hD i)

theorem exactPlan_halfCap (hn : 2 ≤ n) (a : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) :
    HalfCap (realizedRows (d.exactPlan n k a) (s,x)) := by
  let r := pilotAnswers (d.exactPlan n k a) (s,x)
  let D := d.decodedContrasts (d.encodeExactFirst s r)
  have he : realizedRows (d.exactPlan n k a) (s,x) = readoutRows n D := by
    funext j i
    cases j with
    | none =>
      change (0:ℝ) + readoutRows n D none i = _
      exact zero_add _
    | some j =>
      change readoutFirstRow n k j i + (0:ℝ) = _
      exact add_zero _
  rw [he]
  exact readout_rows_halfCap hn D

theorem exactPlan_allowed (hn : 2 ≤ n) (a : ℝ) :
    AllowedPlan HalfCap true (d.exactPlan n k a) :=
  ⟨fun z => d.exactPlan_halfCap hn a z.1 z.2, by simp⟩

theorem exactPlan_output (hn : 0 < n) (a : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) :
    planOutput (d.exactPlan n k a) (s,x) = d.hardwareOutput a s x := by
  rw [d.hardwareOutput_eq]
  apply congrArg clipLocation
  let R := pilotAnswers (d.exactPlan n k a) (s,x)
  let S := secondAnswers (d.exactPlan n k a) (s,x)
  let t := d.firstCodes s x
  let D := d.decodedContrasts t
  have hc : d.encodeExactFirst s R = t := d.exactPlan_first hn a s x
  have hA (h : 213 ≤ signedWeightEnergy D) : S none = readoutAverage D x := by
    change rowRead (d.lastHardwareRow n (d.encodeExactFirst s R)) x = _
    rw [hc]
    change rowRead (if 213 ≤ signedWeightEnergy D then readoutLastRow n D else 0) x = _
    rw [ite_eq_left h]
    exact readout_last_eq _ (lt_of_lt_of_le (by norm_num) h) x
  change d.exactDecode a (s,R,S) = d.analogOutput a s x
  unfold exactDecode analogOutput
  dsimp only
  rw [hc]
  by_cases h : 213 ≤ signedWeightEnergy D
  · rw [ite_eq_left h, ite_eq_left h, hA h]
  · rw [ite_eq_right h, ite_eq_right h]

end ReadoutDevice

end
end V8.RealModel.Readout12
