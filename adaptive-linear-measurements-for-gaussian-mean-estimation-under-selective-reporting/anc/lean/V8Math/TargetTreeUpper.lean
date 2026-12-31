import V8Math.TargetFixed
import V8Math.TreeUpperUniform
import V8Math.TreeCountBudget
import V8Math.QueryReportPrefix
import V8Math.QueryBudgetPad

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section

private theorem individual_tail_witness {n r : ℕ} {ε t ξ : ℝ} (hrt : 0 < r)
    (z : Ranks.Zone n ε t) (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ P, InBand μ ε P →
      (∫ x, (clipLocation (Ranks.rawTailMidpoint (ranks t ε) x)-μ)^2 ∂copies P n) ≤
        radius ε^2*(1/t^2-2/t^4+ξ/t^4)) :
    ∃ q : QueryStrategy n n, q.Fits r ∧ q.Subsets ∧ q.risk ε ≤ sharpLoss ε t ξ := by
  let q := staticQuery (N := n) (fun j : Fin n => unitRow j) (Ranks.rawTailMidpoint_meas n (ranks t ε))
  refine ⟨q,q.fits_static (fun _ _ => rfl) hrt,?_,?_⟩
  · intro _ i j
    change unitRow i j = 0 ∨ unitRow i j = 1
    by_cases he : i = j <;> simp [unitRow,he]
  · apply q.risk_le z.sel.1.le
    intro μ hμ P hp
    let _ := hp.1
    have hh := h μ hμ P hp
    unfold sharpLoss
    rw [show 1/t^2+(-2+ξ)/t^4 = 1/t^2-2/t^4+ξ/t^4 by ring]
    rw [show q = staticQuery (N := n) (fun j : Fin n => unitRow j)
      (Ranks.rawTailMidpoint_meas n (ranks t ε)) from rfl,staticQuery_loss]
    simpa only [rowRead_unit] using hh

private theorem cap_witness {N m r : ℕ} {ε δ L : ℝ}
    (hL : 0 ≤ L) (hmN : m ≤ N) (hmL : (m:ℝ) ≤ L)
    (q : QueryStrategy N m) (hf : q.Fits r) (hs : q.Subsets) (hq : q.risk ε ≤ δ^2) :
    let cap := min N ⌊L⌋₊
    (cap:ℝ) ≤ L ∧ targetQueryBudget N r ε δ ≤ (cap:WithTop ℕ) ∧
      ∃ p : QueryStrategy N cap, p.Fits r ∧ p.Subsets ∧ p.risk ε ≤ δ^2 := by
  intro cap
  have hm : m ≤ cap := le_min hmN (Nat.le_floor hmL)
  have hcap : (cap:ℝ) ≤ L :=
    (Nat.cast_le.mpr (min_le_right N ⌊L⌋₊)).trans (Nat.floor_le hL)
  have hQ : targetQueryBudget N r ε δ ≤ (cap:WithTop ℕ) :=
    leastBudget_le_iff.mpr ⟨m,hm,hmN,(batch_le hf ε).trans hq⟩
  refine ⟨hcap,hQ,q.padQueries hm,q.padQueries_fits hf hm,q.padQueries_subsets hs hm,?_⟩
  exact (q.padQueries_risk hm ε).trans_le hq

private theorem tree_target_cap_eventually
    {ι : Type*} {F : Filter ι} {ε u : ι → ℝ} {η : ℝ} (hη : 0 < η)
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop) :
    ∃ C > 0, ∀ᶠ i in F,
      let δ := radius (ε i)/u i
      let S := starBudget (ε i) (u i)
      ∃ M : ℕ, targetReportBudget (ε i) δ = (M : WithTop ℕ) ∧
        ∀ (N : ℕ), (1+η)*(M:ℝ) ≤ N → ∀ l : ℕ,
          let L := C*S/roundWeight l (u i)
          let cap := min N ⌊L⌋₊
          (cap:ℝ) ≤ L ∧ targetQueryBudget N (l+1) (ε i) δ ≤ (cap:WithTop ℕ) ∧
            ∃ q : QueryStrategy N cap, q.Fits (l+1) ∧ q.Subsets ∧ q.risk (ε i) ≤ δ^2 := by
  let b := 1+η/2
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hb : 0 < b := zero_lt_one.trans hb1
  let κ := η/(4*(1+η))
  have hκ : 0 < κ := by
    unfold κ
    exact div_pos hη (by positivity)
  have hcoeff : (1+η)*(1-κ) = b+η/4 := by
    dsimp [κ,b]
    have hh : 1+η ≠ 0 := ne_of_gt (show 0 < 1+η by positivity)
    field_simp [hh]
    ring
  let ξ := Real.log b
  have hξ : 0 < ξ := Real.log_pos hb1
  obtain ⟨D,T,hD,_,hUpper⟩ := tree_upper_uniform hξ
  obtain ⟨T',hRead⟩ := Ranks.tail_read_upper_uniform hξ
  obtain ⟨U,hMin⟩ := fixed_target_uniform hκ
  let C := 112*D*b
  have hD0 : 0 < D := by linarith only [hD]
  have hC : 0 < C := by unfold C; positivity
  let S := fun i => starBudget (ε i) (u i)
  let n := fun i => ⌊b*S i⌋₊
  let t := fun i => fixedThreshold (n i) (ε i)
  have hGrowth := star_growth he hu
  have hS : ∀ᶠ i in F, 0 < S i := hGrowth.eventually (eventually_gt_atTop 0)
  have hRound : ∀ᶠ i in F, |(n i:ℝ)-b*S i| ≤ 1 := by
    filter_upwards [hS] with i hi
    have hh := Nat.floor_le (mul_nonneg hb.le hi.le : 0 ≤ b*S i)
    have hl := Nat.lt_floor_add_one (b*S i)
    exact abs_le.mpr ⟨by dsimp [n]; linarith,by dsimp [n]; linarith⟩
  have hn := budget_positive hGrowth hb (budget_rounded hGrowth hRound)
  obtain ⟨hRatio,_,hGrowT⟩ := star_rounded he hu hb hRound
  have hSharp := star_rounded_loss he hu hb hRound (ξ := ξ) (v := fun _ => ξ) tendsto_const_nhds
  have hNeg : -2*Real.log b+ξ < 0 := by dsimp [ξ]; linarith [Real.log_pos hb1]
  let Tbig := max T (max T' (max 128 (8*b/η)))
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hS,hn,hu.eventually (eventually_ge_atTop U),
    hu.eventually (eventually_ge_atTop (1:ℝ)),
    hRatio.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    hGrowT.eventually (eventually_ge_atTop Tbig),
    hSharp.eventually (gt_mem_nhds hNeg)] with i hei hSi hni hui hui1 htiU hti hSharpI
  intro δ S'
  obtain ⟨M,hM,hMlo,_,_⟩ := hMin (u i) hui (ε i) hei
  refine ⟨M,hM,?_⟩
  intro N hN l L cap
  have htT : T ≤ t i := (le_max_left _ _).trans hti
  have htT' : T' ≤ t i := ((le_max_left _ _).trans (le_max_right _ _)).trans hti
  have ht128 : 128 ≤ t i := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hti
  have htlarge : 8*b/η ≤ t i :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hti
  have ht1 : 1 ≤ t i := by linarith
  have ht0 : 0 < t i := by linarith
  have hz : Ranks.Zone (n i) (ε i) (t i) := ⟨hei,fixedThreshold_spec hei hni,ht128⟩
  have hSafe : sharpLoss (ε i) (t i) ξ ≤ δ^2 := by
    change (u i)^4/(radius (ε i))^2*(sharpLoss (ε i) (t i) ξ-δ^2) < 0 at hSharpI
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonneg (by positivity) (sub_nonneg.mpr hbad.le))) hSharpI
  have hFloor : (n i:ℝ) ≤ b*S' := Nat.floor_le (mul_nonneg hb.le hSi.le)
  have hReports : (b+η/4)*S' ≤ N := by
    rw [← hcoeff,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hMlo (by positivity)).trans hN
  have hOver : 2*b/(t i)^2 ≤ η/4 := by
    have ht2 : t i ≤ (t i)^2 := by nlinarith only [mul_nonneg ht0.le (show 0 ≤ t i-1 by linarith)]
    have h := (div_le_iff₀ hη).mp (htlarge.trans ht2)
    rw [div_le_iff₀ (sq_pos_of_pos ht0)]
    nlinarith
  have hRlimit : (n i:ℝ)+2*n i/(t i)^2 ≤ N := by
    calc
      _ ≤ b*S'+2*(b*S')/(t i)^2 :=
        add_le_add hFloor (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFloor (by norm_num))
          (sq_nonneg _))
      _ = (b+2*b/(t i)^2)*S' := by ring
      _ ≤ (b+η/4)*S' := mul_le_mul_of_nonneg_right (add_le_add le_rfl hOver) hSi.le
      _ ≤ _ := hReports
  have hnN : n i ≤ N := by
    exact_mod_cast (le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(n i:ℝ)/(t i)^2)) hRlimit)
  have hL : 0 ≤ L :=
    div_nonneg (mul_nonneg hC.le hSi.le) (zero_le_one.trans (roundWeight_one l hui1))
  let c := treeParameters (n i) l (ε i) (t i) D
  let R := c.totalReports
  let B := c.budget
  let q : QueryStrategy R B := c.strategy
  obtain ⟨hF,hSub,hR,hB,hRisk⟩ := hUpper hz htT l
  have hR' : R ≤ N := by exact_mod_cast hR.trans hRlimit
  have hLane : (B:ℝ) ≤ L := by
    have hHalf : u i/2 ≤ t i := by
      have hi := (le_div_iff₀ (zero_lt_one.trans_le hui1)).mp htiU
      linarith only [hi]
    have hw := Search.roundWeight_le_four_of_half l hui1 ht1 hHalf
    have hWt : 0 < roundWeight l (t i) := zero_lt_one.trans_le (roundWeight_one l ht1)
    have hWu : 0 < roundWeight l (u i) := zero_lt_one.trans_le (roundWeight_one l hui1)
    have hInv : 1/roundWeight l (t i) ≤ 4/roundWeight l (u i) := by
      rw [div_le_div_iff₀ hWt hWu,one_mul]
      exact hw
    calc
      _ ≤ 28*D*n i/roundWeight l (t i) := hB
      _ ≤ (28*D)*(b*S')/roundWeight l (t i) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFloor (by positivity)) hWt.le
      _ = (28*D*b*S')*(1/roundWeight l (t i)) := by ring
      _ ≤ (28*D*b*S')*(4/roundWeight l (u i)) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = L := by dsimp [L,C]; ring
  by_cases hBN : B ≤ N
  · have hSafeQ : (q.reportPrefix N).risk (ε i) ≤ δ^2 := by
      rw [q.reportPrefix_risk hR']
      have heq : radius (ε i)^2*(1/(t i)^2-2/(t i)^4+ξ/(t i)^4) =
          sharpLoss (ε i) (t i) ξ := by unfold sharpLoss; ring
      exact hRisk.trans (heq.trans_le hSafe)
    exact cap_witness hL hBN hLane (q.reportPrefix N)
      (QueryStrategy.reportPrefix_fits hF) (QueryStrategy.reportPrefix_subsets hSub) hSafeQ
  · have hnLane : (n i:ℝ) ≤ L :=
      (show (n i:ℝ) ≤ B by exact_mod_cast hnN.trans (le_of_lt (lt_of_not_ge hBN))).trans hLane
    obtain ⟨p,hPf,hPs,hPr⟩ := individual_tail_witness (Nat.succ_pos l) hz (fun μ hμ P hp => hRead hz htT' (μ := μ) (P := P) hμ hp)
    exact cap_witness hL hnN hnLane (p.reportPrefix N)
      (QueryStrategy.reportPrefix_fits hPf) (QueryStrategy.reportPrefix_subsets hPs)
      ((p.reportPrefix_risk hnN (ε i)).trans_le (hPr.trans hSafe))



/-- A fixed positive report surplus suffices for the multi-batch query bound.
The bound is uniform in the contamination fraction and the number of batches. -/
theorem multi_batch_target_upper_uniform {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ U : ℝ, ∀ u ≥ U, ∀ ε ∈ Ioc (0:ℝ) (1/2),
      let δ := radius ε/u
      let S := starBudget ε u
      ∃ M : ℕ, targetReportBudget ε δ = (M : WithTop ℕ) ∧
        ∀ (N : ℕ), (1+η)*(M:ℝ) ≤ N → ∀ r : ℕ, 0 < r →
          ∃ m : ℕ, targetQueryBudget N r ε δ = (m : WithTop ℕ) ∧
            (m:ℝ) ≤ C*S/roundWeight (r-1) u ∧
            ∃ B ≤ N, (B:ℝ) ≤ C*S/roundWeight (r-1) u ∧
              ∃ q : QueryStrategy N B, q.Fits r ∧ q.Subsets ∧ q.risk ε ≤ δ^2 := by
  let D := Ioc (0:ℝ) (1/2)
  let FF := (atTop : Filter ℝ) ×ˢ 𝓟 D
  have he : ∀ᶠ z : ℝ × ℝ in FF, z.2 ∈ D := Filter.tendsto_snd.eventually (by simp)
  have hu : Tendsto Prod.fst FF atTop := Filter.tendsto_fst
  obtain ⟨C,hC,h⟩ := tree_target_cap_eventually (F := FF) hη he hu
  obtain ⟨p,hp,q,hq,hprod⟩ := eventually_prod_iff.mp h
  obtain ⟨U,hU⟩ := eventually_atTop.mp hp
  rw [eventually_principal] at hq
  refine ⟨C,hC,U,?_⟩
  intro u hu' ε he' δ S
  obtain ⟨M,hM,hCap⟩ := hprod (hU u hu') (hq ε he')
  refine ⟨M,hM,?_⟩
  intro N hN r hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let L := C*S/roundWeight l u
  let cap := min N ⌊L⌋₊
  obtain ⟨hBound,hBudget,hWitness⟩ := hCap N hN l
  have hb : targetQueryBudget N (l+1) ε δ ≤ (cap:WithTop ℕ) := hBudget
  obtain ⟨m,hm,hEq,_⟩ := leastBudget_exists_of_le hb
  have hm' : (m:ℝ) ≤ L := (Nat.cast_le.mpr hm).trans hBound
  simpa only [Nat.succ_sub_one] using
    (show ∃ m : ℕ, targetQueryBudget N (l+1) ε δ = (m:WithTop ℕ) ∧ (m:ℝ) ≤ L ∧
        ∃ B ≤ N, (B:ℝ) ≤ L ∧
          ∃ p : QueryStrategy N B, p.Fits (l+1) ∧ p.Subsets ∧ p.risk ε ≤ δ^2 from
      ⟨m,hEq,hm',cap,min_le_left _ _,hBound,hWitness⟩)

end
end V8.RealModel


