import V8Math.ScreenGridIntegerCuts
import V8Math.ScreenMarkedProfiles

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000
namespace V8.RealModel.ScreenGrid
noncomputable section

def widthPenaltyNumerator (row : CellEndpoint) (i : ℕ) : ℕ :=
  (row.upper-row.lower)*(cellMassNumerator (i+1)-cellMassNumerator i)^2

def widthPenaltyDenominator : ℕ := 10^6*gridDenominator^2

theorem widthPenalty_eq {n : ℕ} (hn : 0 < n) {row : CellEndpoint} (hRow : row.lower ≤ row.upper)
    (i : ℕ) :
    (micros row.upper-micros row.lower)*
      ((n:ℝ)*(gridArgument n (i+1)-gridArgument n i))^2 =
        (widthPenaltyNumerator row i:ℝ)/widthPenaltyDenominator := by
  have hMono := cellMassNumerator_mono i.le_succ
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hG : (gridDenominator:ℝ) ≠ 0 := by exact_mod_cast (show gridDenominator ≠ 0 by decide)
  unfold widthPenaltyNumerator widthPenaltyDenominator micros gridArgument cellMassDenominator
  push_cast [Nat.cast_sub hRow,Nat.cast_sub hMono]
  have hE : ((rowsPerGrid:ℕ):ℝ)^2 = (gridDenominator:ℝ) := by simp [gridDenominator]
  rw [hE]
  field_simp [hn',hG]
  ring

theorem fullGrid_inside {n : ℕ} (hn : 100 < n) :
    cellMassNumerator rowsPerGrid < cellMassDenominator n := by
  unfold cellMassNumerator cellMassDenominator
  exact Nat.mul_lt_mul_of_pos_right hn (by decide)

theorem marked_trimmed_grid_upper {P : Measure ℝ} (hP : InBand 0 (1/2) P) {n : ℕ}
    (hn : 100 < n+2) (p : Fin (n+1))
    (hSmall : ((p.val+1:ℕ):ℝ)/((n:ℝ)+3-(p.val+1:ℕ))*(1+4/((p.val+1:ℕ):ℝ)) ≤ 1/100)
    {r cap c : ℕ} (hR : 0 < r) (hCap : cap ≤ r)
    (data : Fin rowsPerGrid → CellEndpoint)
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ}
    (hTail : ∀ x, (tail x).Holds (Q (micros x)))
    (hNodes : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hCert : ∀ i, (data i).CertifiedBy tail nodes (n+2) r cap c i.val)
    (hLow : Antitone (fun i => (data i).lower)) (hHigh : Antitone (fun i => (data i).upper))
    (hLo : ∀ i, (data i).lower < 8000000)
    (dCap : ℕ) (hCapD : ∀ i, widthPenaltyNumerator (data i) i.val ≤ dCap)
    (base : ℤ) (hBase₀ : 0 ≤ base)
    (hBase : ∀ a ∈ roundedGridCuts (n+2) (p.val+1) data, base ≤ a.mean) :
    let N := n+2
    let k := p.val+1
    let ρ := (k:ℝ)/(n+3-k)
    let θ := gridMaximum N
    let f := truncatedQuantile (markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    let g := truncatedQuantile (markMarginal (P.map fun x => -x) (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    pairRankRisk N k ρ f g ≤
      (gridEnvelopeNumerator N k base (roundedGridCuts N k data):ℝ)/(100*roundedEnvelopeDenominator N k)+
        (101/100)*((dCap:ℝ)/widthPenaltyDenominator)/k := by
  let N := n+2
  let k := p.val+1
  let ρ := (k:ℝ)/(n+3-k)
  let lo := fun j : Fin rowsPerGrid => micros (data j).lower
  let hi := fun j : Fin rowsPerGrid => micros (data j).upper
  let l := boundedGridProfile N lo
  let h := boundedGridProfile N hi
  have hN : 0 < N := by unfold N; omega
  have hk : 0 < k := Nat.succ_pos _
  have hkn : k ≤ N := by have hp := p.isLt; unfold N k; omega
  have hρ : 0 ≤ ρ := by
    have hK : (k:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hkn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith only [hK])
  have hGap (i : Fin rowsPerGrid) :
      (hi i-lo i)*((N:ℝ)*(gridArgument N (i.val+1)-gridArgument N i.val))^2 ≤
        (dCap:ℝ)/widthPenaltyDenominator := by
    rw [widthPenalty_eq hN (hCert i).2.1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hCapD i) (Nat.cast_nonneg _)
  obtain ⟨i,j,s,t,hs,ht,hRisk⟩ :=
    marked_profiles_cut hP hn p hρ hSmall hR hCap data hTail hNodes hCert hLow hHigh hLo
      (fun i => by simpa only [N,Nat.cast_add,Nat.cast_ofNat] using hGap i)
  obtain ⟨a,ha,hsa⟩ : ∃ a ≤ rowsPerGrid, s=gridArgument N a := by
    rcases hs with hs|hs
    · exact ⟨i.val,i.isLt.le,hs⟩
    · exact ⟨i.val+1,Nat.succ_le_of_lt i.isLt,hs⟩
  obtain ⟨b,hb,htb⟩ : ∃ b ≤ rowsPerGrid, t=gridArgument N b := by
    rcases ht with ht|ht
    · exact ⟨j.val,j.isLt.le,ht⟩
    · exact ⟨j.val+1,Nat.succ_le_of_lt j.isLt,ht⟩
  have hB := fullGrid_inside hn
  have hL (j : Fin rowsPerGrid) (x : ℝ) (hx : x ∈ Ico (gridArgument N j.val) (gridArgument N (j.val+1))) :
      l x = ((data j).lower:ℝ)/10^6 := by
    change boundedGridProfile N lo x = _
    rw [boundedGridProfile_cell hN lo j hx]
    simp [lo,micros]
  have hH (j : Fin rowsPerGrid) (x : ℝ) (hx : x ∈ Ico (gridArgument N j.val) (gridArgument N (j.val+1))) :
      h x = ((data j).upper:ℝ)/10^6 := by
    change boundedGridProfile N hi x = _
    rw [boundedGridProfile_cell hN hi j hx]
    simp [hi,micros]
  have hOut (x : ℝ) (hx : gridArgument N rowsPerGrid ≤ x) : l x = 0 := by
    apply boundedGridProfile_after hN lo
    rwa [← gridArgument_last hN]
  have hExact := actualGridCut_risk_eq (n:=n+1) hk ha hb hB.le ρ
    (fun j => (data j).lower) (fun j => (data j).upper) hL hH hOut
  have hEnv := pairRiskFormula_gridEnvelope (n:=n+1) hk hkn hB ha hb data base hBase₀ hBase
  dsimp only at hRisk hExact hEnv
  rw [hsa,htb,hExact] at hRisk
  have hρeq : (k:ℝ)/(((n:ℝ)+1)+2-k) = ρ := by
    unfold ρ
    congr 1
    ring
  have hEnv' := hEnv
  push_cast at hEnv'
  rw [hρeq] at hEnv'
  exact hRisk.trans (add_le_add hEnv' le_rfl)

end
end V8.RealModel.ScreenGrid