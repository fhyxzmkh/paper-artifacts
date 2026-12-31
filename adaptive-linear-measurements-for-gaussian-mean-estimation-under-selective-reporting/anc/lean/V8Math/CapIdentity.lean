import V8Math.CapProtocol

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace V8.RealModel
noncomputable section

variable {n : ℕ} {S : Type} [MeasurableSpace S]

def samplePilot (y : CapSite n → ℝ) : ℝ :=
  (∑ i, y (Sum.inl i)) / n

def samplePair (y : CapSite n → ℝ) (j : Fin 8) (k : Fin 3) :=
  y (.inr (j,k,true)) + y (.inr (j,k,false))

def blockZ (y : CapSite n → ℝ) (j : Fin 8) (k : Fin 3) : ℝ :=
  centeredPair (samplePilot y) (samplePair y j k)

def blockU (y : CapSite n → ℝ) (j : Fin 8) : ℝ :=
  (blockZ y j 0 + blockZ y j 1) / Real.sqrt 2

def blockT (y : CapSite n → ℝ) (j : Fin 8) : ℝ :=
  if |blockU y j| ≤ 1/2 then capScore 4 (blockU y j) + capScore 2 (blockZ y j 2)
  else capScore 2 (blockZ y j 0) + capScore 2 (blockZ y j 1)

def capStatistic (ε : ℝ) (y : CapSite n → ℝ) : ℝ :=
  samplePilot y + capBiasUnit * ε^2 * ∑ j, blockT y j

theorem cap_read_pair (y : CapSite n → ℝ) (j : Fin 8) (k : Fin 3) :
    rowRead (capPairRow n j k) y = samplePair y j k := by
  simp [rowRead,Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib,
    capPairRow,samplePair,ite_mul,ite_and]

theorem cap_read_pilot (y : CapSite n → ℝ) :
    rowRead (capPilotRow n) y = ∑ i, y (.inl i) := by
  simp [rowRead,Fintype.sum_sum_type,capPilotRow]

theorem cap_first_total (y : CapSite n → ℝ) (j : Fin 8) :
    rowRead (capFirst n (.inl (some j))) y = samplePair y j 0 + samplePair y j 1 := by
  rw [← cap_read_pair, ← cap_read_pair]
  simp [capFirst,rowRead,add_mul,Finset.sum_add_distrib]

theorem cap_blockU_eq (y : CapSite n → ℝ) (j : Fin 8) :
    blockU y j = (samplePair y j 0 + samplePair y j 1 - 4 * samplePilot y) / 2 := by
  unfold blockU blockZ centeredPair
  rw [← add_div,div_div, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem cap_central_eq (y : CapSite n → ℝ) (j : Fin 8) :
    |blockU y j| ≤ 1/2 ↔ |samplePair y j 0 + samplePair y j 1 - 4*samplePilot y| ≤ 1 := by
  rw [cap_blockU_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_iff_of_pos_right (by norm_num)

theorem cap_decode_term (ε : ℝ) (z : S × (CapSite n → ℝ)) (j : Fin 8) :
    let d := capProcedure n ε S
    let a := pilotAnswers d z
    capContribution (pilotOf n a) (fourTotal a j) (secondAnswers d z (.inr j)) = blockT z.2 j := by
  let d := capProcedure n ε S
  let a := pilotAnswers d z
  have hm : pilotOf n a = samplePilot z.2 :=
    congrArg (fun x : ℝ => x/n) (cap_read_pilot z.2)
  have hf : fourTotal a j = samplePair z.2 j 0 + samplePair z.2 j 1 :=
    cap_first_total z.2 j
  have hs : secondAnswers d z (.inr j) =
      if centralGroup n a j then samplePair z.2 j 2 else samplePair z.2 j 0 := by
    change rowRead (capNext n a (.inr j)) z.2 = _
    rw [capNext]
    split <;> exact cap_read_pair .. 
  change capContribution (pilotOf n a) (fourTotal a j) (secondAnswers d z (.inr j)) = _
  rw [hs]
  have hc : centralGroup n a j ↔ |blockU z.2 j| ≤ 1/2 := by
    unfold centralGroup
    rw [hm,hf,cap_central_eq]
  simp only [hc, hm, hf, capContribution, blockT, cap_blockU_eq, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
  split <;> simp [blockZ]

theorem capProcedure_output (ε : ℝ) (z : S × (CapSite n → ℝ)) :
    planOutput (capProcedure n ε S) z = clipLocation (capStatistic ε z.2) := by
  let d := capProcedure n ε S
  change clipLocation (capDecode n ε (pilotAnswers d z) (secondAnswers d z)) = _
  have hm : pilotOf n (pilotAnswers d z) = samplePilot z.2 :=
    congrArg (fun x : ℝ => x/n) (cap_read_pilot z.2)
  have ht (j : Fin 8) : capContribution (pilotOf n (pilotAnswers d z))
      (fourTotal (pilotAnswers d z) j) (secondAnswers d z (.inr j)) = blockT z.2 j :=
    cap_decode_term ε z j
  simp only [capDecode, ht]
  rw [hm]
  rfl

end
end V8.RealModel
