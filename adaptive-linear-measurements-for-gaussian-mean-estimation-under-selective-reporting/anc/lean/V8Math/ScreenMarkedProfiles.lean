import V8Math.ScreenGridProfiles
import V8Math.ScreenMarkJoint
import V8Math.ScreenGridMarginals
import V8Math.ScreenSingleGrid

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem marked_cell_bounds {P : Measure ℝ} (hP : InBand 0 (1/2) P) {n r cap c i : ℕ}
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ} {row : CellEndpoint}
    (hTail : ∀ x, (tail x).Holds (Q (micros x)))
    (hNodes : ∀ i ≤ 1000, nodes i = gainNode r cap i) (hN : 0 < n) (hR : 0 < r) (hCap : cap ≤ r)
    (hI : i < rowsPerGrid) (hLo : row.lower < 8000000)
    (hCert : row.CertifiedBy tail nodes n r cap c i) {u : ℝ}
    (hu : u ∈ Ico (gridArgument n i) (gridArgument n (i+1))) :
    let ν := markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8
    truncatedQuantile ν 8 (gridMaximum n) u ∈ Icc (micros row.lower) (micros row.upper) := by
  have _ := hP.1
  let ν := markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8
  have : IsProbabilityMeasure ν := markMarginal_probability P (r-1) _ _ _
  have hl : 0 ≤ micros (row.lower:ℕ) := by unfold micros; positivity
  have hL : micros (row.lower:ℕ) < 8 := by
    apply (div_lt_iff₀ (by norm_num)).2
    change ((row.lower:ℕ):ℝ) < 8*10^6
    exact_mod_cast hLo
  have hh : 0 ≤ micros (row.upper:ℕ) := by unfold micros; positivity
  have hR' : 0 < (r:ℝ) := by exact_mod_cast hR
  have hα : ((cap:ℝ)/r) ∈ Icc 0 1 := ⟨by positivity,(div_le_one hR').2 (by exact_mod_cast hCap)⟩
  have hSmall : gridArgument n (i+1) ≤ gridMaximum n := by
    rw [← gridArgument_last hN]
    exact (gridArgument_strictMono hN).monotone hI
  have hSL : gridArgument n (i+1) ≤ survival ν (micros row.lower) := by
    rw [survival_eq_measureReal,show ν = _ from rfl,markMarginal_tail P (r-1) _ _ hl hL]
    exact (CellEndpoint.certifiedBy_lower hTail hR hN hNodes hCert).trans
      (marked_maximum_grid_lower hP hR hCap (by positivity) (by exact_mod_cast hCert.2.2.2.1))
  have hSH : micros (row.upper:ℕ)=8 ∨ survival ν (micros row.upper) ≤ gridArgument n i := by
    by_cases h : row.upper=8000000
    · left
      rw [h]
      norm_num [micros]
    right
    have hi : 0 < i := by
      by_contra! hi
      have hi₀ : i=0 := by omega
      apply h
      simpa only [hi₀,ite_true] using hCert.2.2.2.2.2
    have hy : micros (row.upper:ℕ) < 8 := by
      apply (div_lt_iff₀ (by norm_num)).2
      change ((row.upper:ℕ):ℝ) < 8*10^6
      exact_mod_cast lt_of_le_of_ne hCert.2.2.1 h
    rw [survival_eq_measureReal,show ν = _ from rfl,markMarginal_tail P (r-1) _ _ hh hy]
    have hc : 0 ≤ micros (c:ℕ) := by unfold micros; positivity
    exact (marked_maximum_upper hP (r-1) hα hc hh).trans
      (by rw [← mul_div_assoc]; exact CellEndpoint.certifiedBy_upper hTail hR hN hi hCert)
  exact truncatedQuantile_cell hu hSmall hl hL hh hSL hSH

theorem marked_profiles_cut {P : Measure ℝ} (hP : InBand 0 (1/2) P) {n : ℕ}
    (hn : 100 < n+2) (p : Fin (n+1)) {ρ D : ℝ}
    (hρ : 0 ≤ ρ) (hSmall : ρ*(1+4/((p.val+1:ℕ):ℝ)) ≤ 1/100)
    {r cap c : ℕ} (hR : 0 < r) (hCap : cap ≤ r)
    (data : Fin rowsPerGrid → CellEndpoint)
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ}
    (hTail : ∀ x, (tail x).Holds (Q (micros x)))
    (hNodes : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hCert : ∀ i, (data i).CertifiedBy tail nodes (n+2) r cap c i.val)
    (hLow : Antitone (fun i => (data i).lower)) (hHigh : Antitone (fun i => (data i).upper))
    (hLo : ∀ i, (data i).lower < 8000000)
    (hCapD : ∀ i, (micros (data i).upper-micros (data i).lower)*
      ((n+2:ℝ)*(gridArgument (n+2) (i.val+1)-gridArgument (n+2) i.val))^2 ≤ D) :
    let N := n+2
    let k := p.val+1
    let θ := gridMaximum N
    let f := truncatedQuantile (markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    let g := truncatedQuantile (markMarginal (P.map fun x => -x) (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    let l := boundedGridProfile N (fun j => micros (data j).lower)
    let h := boundedGridProfile N (fun j => micros (data j).upper)
    ∃ i j : Fin rowsPerGrid, ∃ s t : ℝ,
      (s = gridArgument N i.val ∨ s = gridArgument N (i.val+1)) ∧
      (t = gridArgument N j.val ∨ t = gridArgument N (j.val+1)) ∧
      pairRankRisk N k ρ f g ≤ pairRankRisk N k ρ (cutProfile s l h) (cutProfile t l h)+(101/100)*D/k := by
  let N := n+2
  let θ := gridMaximum N
  let a := fun i : Fin rowsPerGrid => gridArgument N i.val
  let b := fun i : Fin rowsPerGrid => gridArgument N (i.val+1)
  let lo := fun i : Fin rowsPerGrid => micros (data i).lower
  let hi := fun i : Fin rowsPerGrid => micros (data i).upper
  let l := boundedGridProfile N lo
  let h := boundedGridProfile N hi
  let p' := P.map fun x : ℝ => -x
  let source := fun P => markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8
  let f := truncatedQuantile (source P) 8 θ
  let g := truncatedQuantile (source p') 8 θ
  have hP' : InBand 0 (1/2) p' := by simpa only [neg_zero] using hP.reflect
  have hN : 0 < N := by unfold N; omega
  have hθ : θ ∈ Ico 0 1 := by
    unfold θ gridMaximum
    exact ⟨by positivity,(div_lt_one (by exact_mod_cast hN)).2 (by exact_mod_cast hn)⟩
  have hθ' : ∀ i : Fin rowsPerGrid, b i ≤ θ := by
    intro i
    dsimp only [b,θ]
    rw [← gridArgument_last hN]
    exact (gridArgument_strictMono hN).monotone i.isLt
  have hA (i : Fin rowsPerGrid) : a i ∈ Icc 0 1 := by
    refine ⟨?_, ((gridArgument_strictMono hN).monotone i.val.le_succ |>.trans (hθ' i)).trans hθ.2.le⟩
    rw [← gridArgument_zero N]
    exact (gridArgument_strictMono hN).monotone (Nat.zero_le _)
  have hab (i : Fin rowsPerGrid) : a i < b i := gridArgument_strictMono hN i.val.lt_succ_self
  have hB (i : Fin rowsPerGrid) : b i ∈ Icc 0 1 := ⟨(hA i).1.trans (hab i).le,(hθ' i).trans hθ.2.le⟩
  have hHi (i : Fin rowsPerGrid) : hi i ∈ Icc 0 8 := ⟨by unfold hi micros; positivity,
    (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (hCert i).2.2.1)⟩
  have hLo' (i : Fin rowsPerGrid) : lo i ∈ Icc 0 8 := ⟨by unfold lo micros; positivity,
    (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (hCert i).2.1.trans (hCert i).2.2.1)⟩
  have ml : Antitone l := boundedGridProfile_antitone hN hLo'
    (fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast hLow h) (by norm_num))
  have mh : Antitone h := boundedGridProfile_antitone hN hHi
    (fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast hHigh h) (by norm_num))
  have hb {P : Measure ℝ} (hP : InBand 0 (1/2) P) (u : ℝ) :
      truncatedQuantile (source P) 8 θ u ∈ Icc (l u) (h u) := by
    by_cases h0 : u < 0
    · have hu : u < θ := h0.trans_le hθ.1
      have _ := hP.1
      have : IsProbabilityMeasure (source P) := markMarginal_probability P (r-1) _ _ _
      have hf : upperQuantile (source P) 8 u = 8 := by
        apply le_antisymm (upperQuantile_mem _ (by norm_num) _).2
        apply le_csSup
        · refine ⟨8,?_⟩
          intro z hz
          rcases hz with hz|hz
          · exact hz.1.2
          · rw [mem_singleton_iff.mp hz]
            norm_num
        · refine Or.inl ⟨by norm_num,?_⟩
          rw [survival_eq_measureReal]
          exact h0.trans_le measureReal_nonneg
      simp only [l,h,boundedGridProfile,ite_eq_left h0,truncatedQuantile,ite_eq_left hu,hf]
      refine ⟨(hLo' _).2,?_⟩
      have h := (hCert ⟨0,by decide⟩).2.2.2.2.2
      simp only [ite_true] at h
      unfold hi
      rw [h]
      norm_num [micros]
    by_cases he : u < θ
    · obtain ⟨i,hU⟩ := gridArgument_cover hN ⟨le_of_not_gt h0,he⟩
      change _ ∈ Icc (boundedGridProfile N lo u) (boundedGridProfile N hi u)
      rw [boundedGridProfile_cell hN lo i hU,boundedGridProfile_cell hN hi i hU]
      exact marked_cell_bounds hP hTail hNodes hN hR hCap i.isLt (hLo i) (hCert i) hU
    · have hh := le_of_not_gt he
      change _ ∈ Icc (boundedGridProfile N lo u) (boundedGridProfile N hi u)
      rw [truncatedQuantile,ite_eq_right he,boundedGridProfile_after hN lo hh,boundedGridProfile_after hN hi hh]
      exact ⟨le_rfl,le_rfl⟩
  exact pairRankRisk_gridCuts p hρ hSmall hθ a b lo hi hA hB hab
    (fun u hu => gridArgument_closed_cover hN hu) hCapD
    (truncatedQuantile_antitone _ (by norm_num) _) (truncatedQuantile_antitone _ (by norm_num) _) ml mh
    (truncatedQuantile_range _ (by norm_num) _) (truncatedQuantile_range _ (by norm_num) _)
    (boundedGridProfile_range hN hLo') (boundedGridProfile_range hN hHi)
    (fun u => (hb hP u).1) (fun u => (hb hP' u).1)
    (fun u => (hb hP u).2) (fun u => (hb hP' u).2)
    (fun u hu => by
      change boundedGridProfile N lo u = truncatedQuantile (source P) 8 θ u
      rw [boundedGridProfile_after hN lo hu.le,truncatedQuantile,ite_eq_right hu.not_gt])
    (fun u hu => by
      change boundedGridProfile N lo u = truncatedQuantile (source (P.map fun x => -x)) 8 θ u
      rw [boundedGridProfile_after hN lo hu.le,truncatedQuantile,ite_eq_right hu.not_gt])
    (boundedGridProfile_cell hN lo) (boundedGridProfile_cell hN hi)

end ScreenGrid
end
end V8.RealModel