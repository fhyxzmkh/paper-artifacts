import V8Math.ScreenGridExactProfile
import V8Math.ScreenGridExactEndpoints
import V8Math.ScreenSingleGrid

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 460000

namespace V8.RealModel.ScreenGrid
noncomputable section

def actualGridCutValues {m : ℕ} (low high : Fin m → ℕ) (cut : ℕ) : List ℕ :=
  List.ofFn fun j => if j.val < cut then high j else low j

@[simp] theorem actualGridCutValues_length {m : ℕ} (low high : Fin m → ℕ) (cut : ℕ) :
    (actualGridCutValues low high cut).length = m := List.length_ofFn

theorem actualGridCutValues_get {m : ℕ} (low high : Fin m → ℕ) (cut : ℕ)
    (j : Fin (actualGridCutValues low high cut).length) :
    (actualGridCutValues low high cut).get j =
      if j.val < cut then high (Fin.cast (actualGridCutValues_length low high cut) j)
      else low (Fin.cast (actualGridCutValues_length low high cut) j) := by
  let f (i : Fin m) := if i.val < cut then high i else low i
  have hj : j.val < (List.ofFn f).length := j.isLt
  change (List.ofFn f)[j.val]'hj = _
  exact List.getElem_ofFn hj

theorem actualGridCut_profile_ae {N m cut : ℕ} (hN : 0 < N) (hc : cut ≤ m)
    (low high : Fin m → ℕ) {l h : ℝ → ℝ}
    (hL : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument N j.val) (gridArgument N (j.val+1)), l x = (low j:ℝ)/10^6)
    (hH : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument N j.val) (gridArgument N (j.val+1)), h x = (high j:ℝ)/10^6)
    (hOut : ∀ x, gridArgument N m ≤ x → l x = 0) :
    cutProfile (gridArgument N cut) l h =ᵐ[uniformCoin] actualGridProfile N 0 (actualGridCutValues low high cut) := by
  let vs := actualGridCutValues low high cut
  have hlen : vs.length = m := actualGridCutValues_length low high cut
  let a (j : Fin vs.length) := gridArgument N j.val
  let b (j : Fin vs.length) := gridArgument N (j.val+1)
  let L (j : Fin vs.length) := (low (Fin.cast hlen j):ℝ)/10^6
  let H (j : Fin vs.length) := (high (Fin.cast hlen j):ℝ)/10^6
  let V (j : Fin vs.length) := (vs.get j:ℝ)/10^6
  have hc' : gridArgument N cut ≤ gridArgument N m := gridArgument_mono N hc
  have hCover (x : ℝ) (hx : x ∈ Ico (0:ℝ) (gridArgument N m)) :
      ∃ j : Fin vs.length, x ∈ Ico (a j) (b j) := by
    rw [← hlen] at hx
    exact gridArgument_Ico_cover hx
  have hRight (j : Fin vs.length) : b j ≤ gridArgument N m := by
    have hj : j.val < m := hlen ▸ j.isLt
    exact gridArgument_mono N (Nat.succ_le_of_lt hj)
  have hSep (j : Fin vs.length) : gridArgument N cut ≤ a j ∨ b j ≤ gridArgument N cut := by
    by_cases hj : j.val < cut
    · exact Or.inr (gridArgument_mono N (Nat.succ_le_of_lt hj))
    · exact Or.inl (gridArgument_mono N (le_of_not_gt hj))
  have hL' (j : Fin vs.length) (x : ℝ) (hx : x ∈ Ico (a j) (b j)) : l x = L j :=
    hL (Fin.cast hlen j) x hx
  have hH' (j : Fin vs.length) (x : ℝ) (hx : x ∈ Ico (a j) (b j)) : h x = H j :=
    hH (Fin.cast hlen j) x hx
  have he : gridCutCellValue a b L H (gridArgument N cut) = V := by
    funext j
    have hj : b j ≤ gridArgument N cut ↔ j.val < cut := by
      change gridArgument N (j.val+1) ≤ gridArgument N cut ↔ j.val < cut
      rw [(gridArgument_strictMono hN).le_iff_le]
      omega
    have hE := actualGridCutValues_get low high cut j
    change vs.get j = if j.val < cut then high (Fin.cast hlen j) else low (Fin.cast hlen j) at hE
    dsimp only [gridCutCellValue,V,L,H]
    simp only [hj,hE]
    split_ifs <;> rfl
  have hw := gridCut_profile_ae hc' a b L H hCover (fun h => gridArgument_cells_disjoint h)
    hRight hSep hL' hH' hOut
  rw [he] at hw
  have hGrid : actualGridProfile N 0 vs = gridProfile a b V := by
    simpa only [a,b,V,Nat.zero_add] using actualGridProfile_eq_gridProfile N 0 vs
  rw [hGrid]
  exact hw

theorem actualGridCut_risk_eq {n k m c d : ℕ} (hk : 0 < k) (hc : c ≤ m) (hd : d ≤ m)
    (hB : cellMassNumerator m ≤ cellMassDenominator (n+1)) (ρ : ℝ)
    (low high : Fin m → ℕ) {l h : ℝ → ℝ}
    (hL : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument (n+1) j.val) (gridArgument (n+1) (j.val+1)),
      l x = (low j:ℝ)/10^6)
    (hH : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument (n+1) j.val) (gridArgument (n+1) (j.val+1)),
      h x = (high j:ℝ)/10^6)
    (hOut : ∀ x, gridArgument (n+1) m ≤ x → l x = 0) :
    let x := actualGridAggregate (n+1) k 0 (actualGridCutValues low high c)
    let y := actualGridAggregate (n+1) k 0 (actualGridCutValues low high d)
    pairRankRisk (n+1) k ρ (cutProfile (gridArgument (n+1) c) l h)
      (cutProfile (gridArgument (n+1) d) l h) =
        pairRiskFormula ρ (scaledMean k x) (scaledMean k y) (scaledSecond k x) (scaledSecond k y) := by
  have hC := actualGridCut_profile_ae (Nat.succ_pos n) hc low high hL hH hOut
  have hD := actualGridCut_profile_ae (Nat.succ_pos n) hd low high hL hH hOut
  refine (pairRankRisk_ae_congr (n := n+1) (k := k) (ρ := ρ) hC hD).trans ?_
  exact actualGridProfile_pairRisk hk _ _ ρ (by simpa using hB) (by simpa using hB)

theorem pairRankRisk_actualGridCuts {n m : ℕ} (r : Fin (n+1))
    (hm : 0 < m) {ρ cap : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ*(1+4/((r.val+1:ℕ):ℝ)) ≤ 1/100)
    (hB : cellMassNumerator m < cellMassDenominator (n+2))
    (low high : Fin m → ℕ)
    (hCap : ∀ j : Fin m, ((high j:ℝ)/10^6-(low j:ℝ)/10^6)*
      (((n+2:ℝ)*(gridArgument (n+2) (j.val+1)-gridArgument (n+2) j.val))^2) ≤ cap)
    {f g l h : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (hl : Antitone l) (hh : Antitone h)
    (hf₀ : ∀ x, f x ∈ Icc (0:ℝ) 8) (hg₀ : ∀ x, g x ∈ Icc (0:ℝ) 8)
    (hl₀ : ∀ x, l x ∈ Icc (0:ℝ) 8) (hh₀ : ∀ x, h x ∈ Icc (0:ℝ) 8)
    (hlf : ∀ x, l x ≤ f x) (hlg : ∀ x, l x ≤ g x)
    (hfh : ∀ x, f x ≤ h x) (hgh : ∀ x, g x ≤ h x)
    (hfSame : ∀ x, gridArgument (n+2) m < x → l x = f x)
    (hgSame : ∀ x, gridArgument (n+2) m < x → l x = g x)
    (hL : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument (n+2) j.val) (gridArgument (n+2) (j.val+1)),
      l x = (low j:ℝ)/10^6)
    (hH : ∀ j : Fin m, ∀ x ∈ Ico (gridArgument (n+2) j.val) (gridArgument (n+2) (j.val+1)),
      h x = (high j:ℝ)/10^6)
    (hOut : ∀ x, gridArgument (n+2) m ≤ x → l x = 0) :
    let N := n+2
    let k := r.val+1
    ∃ c d : ℕ, c ≤ m ∧ d ≤ m ∧
      let x := actualGridAggregate N k 0 (actualGridCutValues low high c)
      let y := actualGridAggregate N k 0 (actualGridCutValues low high d)
      pairRankRisk N k ρ f g ≤
        pairRiskFormula ρ (scaledMean k x) (scaledMean k y) (scaledSecond k x) (scaledSecond k y)+
          (101/100)*cap/(k:ℝ) := by
  let N := n+2
  let k := r.val+1
  let a (j : Fin m) := gridArgument N j.val
  let b (j : Fin m) := gridArgument N (j.val+1)
  let E := gridArgument N m
  have hN : 0 < N := by unfold N; omega
  have hden : 0 < (cellMassDenominator N:ℝ) :=
    by exact_mod_cast (show 0 < cellMassDenominator N from Nat.mul_pos hN (by decide))
  have hE : E ∈ Ico (0:ℝ) 1 :=
    ⟨(gridArgument_mem hN hB.le).1,(div_lt_one hden).2 (by exact_mod_cast hB)⟩
  have Ha (j : Fin m) : a j ∈ Icc (0:ℝ) 1 :=
    gridArgument_mem hN ((cellMassNumerator_mono j.isLt.le).trans hB.le)
  have Hb (j : Fin m) : b j ∈ Icc (0:ℝ) 1 :=
    gridArgument_mem hN ((cellMassNumerator_mono (Nat.succ_le_of_lt j.isLt)).trans hB.le)
  have hAB (j : Fin m) : a j < b j := gridArgument_strictMono hN j.val.lt_succ_self
  obtain ⟨i,j,s,t,hs,ht,hRisk⟩ := pairRankRisk_gridCuts r hρ hsmall hE a b
    (fun j => (low j:ℝ)/10^6) (fun j => (high j:ℝ)/10^6) Ha Hb hAB
    (fun _ hx => gridArgument_Icc_cover hm hx) hCap hf hg hl hh hf₀ hg₀ hl₀ hh₀ hlf hlg hfh hgh
    hfSame hgSame hL hH
  have hIndex (i : Fin m) {u : ℝ} (hu : u = a i ∨ u = b i) :
      ∃ c ≤ m, u = gridArgument N c := by
    rcases hu with hu|hu
    · exact ⟨i.val,i.isLt.le,hu⟩
    · exact ⟨i.val+1,Nat.succ_le_of_lt i.isLt,hu⟩
  obtain ⟨c,hc,hs'⟩ := hIndex i hs
  obtain ⟨d,hd,ht'⟩ := hIndex j ht
  have hk : 0 < k := Nat.succ_pos _
  have hr := actualGridCut_risk_eq (n := n+1) hk hc hd hB.le ρ low high hL hH hOut
  change pairRankRisk N k ρ f g ≤
    pairRankRisk N k ρ (cutProfile s l h) (cutProfile t l h)+(101/100)*cap/(k:ℝ) at hRisk
  rw [hs',ht',hr] at hRisk
  exact ⟨c,d,hc,hd,hRisk⟩

end
end V8.RealModel.ScreenGrid
