import V8Math.ScreenMarkPair
import V8Math.ScreenGridSurvival
import Mathlib.Topology.Algebra.Polynomial

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem gain_retention_eq (r : ℕ) (α p : ℝ) : gain r α p = screenRetention r α p := by
  rw [gain,bernsteinSum_eval,screenRetention]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem binomial_all (r : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range (r+1), Ranks.binWeight r j p)=1 := by
  unfold Ranks.binWeight
  simpa only [add_sub_cancel,one_pow,mul_left_comm,mul_comm,mul_assoc] using
    (add_pow p (1-p) r).symm

theorem gain_mem {r : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : p ∈ Icc 0 1) :
    gain r α p ∈ Icc 0 α := by
  rw [gain,bernsteinSum_eval]
  have h (j : ℕ) : 0 ≤ Ranks.binWeight r j p := by
    unfold Ranks.binWeight
    have := hp.1
    have := sub_nonneg.mpr hp.2
    positivity
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (le_min hα (by positivity)) (h j)),?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range (r+1), α*Ranks.binWeight r j p := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (h j))
    _ = α := by rw [← Finset.mul_sum,binomial_all,mul_one]

private theorem gain_partner_meas (P : Measure ℝ) (r : ℕ) (α c : ℝ) :
    Measurable (fun x => gain r α (cdf P (x-c))) := by
  unfold gain
  exact (Polynomial.continuous _).measurable.comp ((cdf P).mono.measurable.comp (measurable_id.sub_const _))

theorem marked_maximum_upper {P : Measure ℝ} (hP : InBand 0 (1/2) P)
    (n : ℕ) {α : ℝ} (hα : α ∈ Icc 0 1) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    (markInputLaw P n).real {v | y < markedMaximum n α c v} ≤ 3*α*Q y := by
  let _ := hP.1
  have hC := hP.full (by norm_num)
  rw [marked_maximum_survival hC n hα hc hy]
  simp_rw [← gain_retention_eq]
  let f := fun x => gain (n+1) α (cdf P (x-c))
  have hf (x : ℝ) : f x ∈ Icc 0 α := gain_mem hα.1 (Ioo_subset_Icc_self (hC.inside _))
  have hI : Integrable f P := by
    apply Integrable.of_bound (gain_partner_meas P (n+1) α c).aestronglyMeasurable α
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (hf x).1]
    exact (hf x).2
  have h₁ := setIntegral_mono_on (s:=Ioi y) hI.integrableOn integrableOn_const measurableSet_Ioi
    (fun x _ => (hf x).2)
  rw [setIntegral_const,smul_eq_mul] at h₁
  have h₂ := (band_event (by norm_num : (1:ℝ)/2 ≤ 1/2) hP
    (measurableSet_Ioi (a:=y))).2
  rw [real_tail,sub_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hα.1
  change 2*(∫ x in Ioi y, f x ∂P) ≤ _
  linarith only [h₁,h₃]

theorem band_cell_lower {P : Measure ℝ} (hP : InBand 0 (1/2) P) {a b : ℝ} (hab : a ≤ b) :
    (Q a-Q b)/2 ≤ P.real (Ioc a b) := by
  let G := gaussianReal 0 1
  have hD : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr (fun x hx hz => hz.not_ge hx.2)
  have hU : Ioc a b ∪ Ioi b = Ioi a := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hab.trans_lt h
    · intro h
      exact if hb : x ≤ b then Or.inl ⟨h,hb⟩ else Or.inr (lt_of_not_ge hb)
  have hg : G.real (Ioc a b)=Q a-Q b := by
    have h := measureReal_union (μ:=G) hD measurableSet_Ioi
    rw [hU] at h
    dsimp only [G] at h ⊢
    rw [real_tail,real_tail,sub_zero,sub_zero] at h
    linarith only [h]
  have h := (band_event (by norm_num : (1:ℝ)/2 ≤ 1/2) hP (measurableSet_Ioc (a:=a) (b:=b))).1
  change (1-1/2)*G.real (Ioc a b) ≤ _ at h
  rw [hg] at h
  linarith only [h]

theorem gain_partner_lower {P : Measure ℝ} (hP : InBand 0 (1/2) P) (r : ℕ)
    {α c a x : ℝ} (ha : c ≤ a) (hx : a ≤ x) :
    gain r α (1-(3/2)*Q (a-c)) ≤ gain r α (cdf P (x-c)) := by
  have hC := hP.full (by norm_num)
  have hQ : Q (a-c)≤1/2 := (Q_anti.antitone (sub_nonneg.mpr ha)).trans_eq rampQ_zero
  have ha' : 1-(3/2)*Q (a-c) ∈ Icc 0 1 :=
    ⟨by linarith only [hQ],by linarith only [Q_pos (a-c)]⟩
  apply gain_monotone r α ha' (Ioo_subset_Icc_self (hC.inside _))
  have h := (band_event (by norm_num : (1:ℝ)/2 ≤ 1/2) hP
    (measurableSet_Ioi (a:=x-c))).2
  rw [hC.tail,real_tail,sub_zero] at h
  have h' := Q_anti.antitone (sub_le_sub_right hx c)
  linarith only [h,h']


private theorem partner_gate_mem {a c : ℝ} (ha : c ≤ a) :
    1-(3/2)*Q (a-c) ∈ Icc 0 (1:ℝ) := by
  have hQ : Q (a-c)≤1/2 := (Q_anti.antitone (sub_nonneg.mpr ha)).trans_eq rampQ_zero
  exact ⟨by linarith only [hQ],by linarith only [Q_pos (a-c)]⟩

theorem marked_maximum_grid_lower {P : Measure ℝ} (hP : InBand 0 (1/2) P)
    {r cap : ℕ} (hr : 0 < r) (hcap : cap ≤ r) {c y : ℤ} (hc : 0 ≤ c) (hy : c ≤ y) :
    pairSurvivalExpr r cap y c ≤ (markInputLaw P (r-1)).real
      {v | micros y < markedMaximum (r-1) ((cap:ℝ)/r) (micros c) v} := by
  let _ := hP.1
  have hC := hP.full (by norm_num)
  let a : ℕ → ℝ := fun j => micros (y+screenOffset j)
  let c₀ := micros c
  let α : ℝ := (cap:ℝ)/r
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hR).2 (by exact_mod_cast hcap)⟩
  have ha₀ : a 0 = micros y := by simp [a,screenOffset]
  have hca : ∀ j, c₀ ≤ a j := by
    intro j
    have ho : 0 ≤ screenOffset j := (monotone_nat_of_le_succ screenOffset_next) (Nat.zero_le _)
    unfold c₀ a micros
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show c ≤ y+screenOffset j by omega)
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro j
    change micros (y+screenOffset j)≤micros (y+screenOffset (j+1))
    unfold micros
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show y+screenOffset j ≤ y+screenOffset (j+1) by have := screenOffset_next j; omega)) (by norm_num)
  have hc₀ : 0 ≤ c₀ := by unfold c₀ micros; exact div_nonneg (by exact_mod_cast hc) (by norm_num)
  have hy₀ : 0 ≤ micros y := hc₀.trans (ha₀ ▸ hca 0)
  let f := fun x => gain r α (cdf P (x-c₀))
  have hf (x : ℝ) : f x ∈ Icc 0 α := gain_mem hα.1 (Ioo_subset_Icc_self (hC.inside _))
  have hI : Integrable f P := by
    refine Integrable.of_bound (gain_partner_meas P r α c₀).aestronglyMeasurable α (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hf x).1]
    exact (hf x).2
  let g := fun j => gain r α (1-(3/2)*Q (a j-c₀))
  let F := fun j => if j < 6 then (∫ x in Ioi (a j), f x ∂P) else 0
  have hg (j : ℕ) : 0 ≤ g j := (gain_mem hα.1 (partner_gate_mem (hca j))).1
  have hStep (j : ℕ) (hj : j ∈ Finset.range 6) :
      (boundedTail y j-boundedTail y (j+1))*g j ≤ 2*(F j-F (j+1)) := by
    have hj₀ := Finset.mem_range.mp hj
    by_cases hNext : j+1 < 6
    · let E := Ioc (a j) (a (j+1))
      let D := Ioi (a (j+1))
      have hMeas : MeasurableSet E := measurableSet_Ioc
      have hd : Disjoint E D :=
        Set.disjoint_left.mpr (fun x hx hd => hd.not_ge hx.2)
      have hU : E ∪ D = Ioi (a j) := by
        ext x
        simp only [E,D,mem_union,mem_Ioc,mem_Ioi]
        constructor
        · rintro (h|h)
          · exact h.1
          · exact (ha (Nat.le_succ j)).trans_lt h
        · intro h
          exact if hx : x ≤ a (j+1) then Or.inl ⟨h,hx⟩ else Or.inr (lt_of_not_ge hx)
      have hEq : F j-F (j+1) = ∫ x in E, f x ∂P := by
        simp only [F,ite_eq_left hj₀,ite_eq_left hNext]
        change (∫ x in Ioi (a j), f x ∂P)-(∫ x in D, f x ∂P) = _
        rw [← hU,setIntegral_union hd measurableSet_Ioi hI.integrableOn hI.integrableOn,add_sub_cancel_right]
      have h₁ := setIntegral_mono_on (s:=E) integrableOn_const hI.integrableOn hMeas
        (fun x hx => gain_partner_lower hP r (hca j) hx.1.le)
      rw [setIntegral_const,smul_eq_mul] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (band_cell_lower hP (ha (Nat.le_succ j))) (hg j)
      rw [hEq]
      simp only [boundedTail,ite_eq_left hj₀,ite_eq_left hNext]
      change (Q (a j)-Q (a (j+1)))*g j ≤ _
      linarith only [h₁,h₂]
    · have h₁ := setIntegral_mono_on (s:=Ioi (a j)) integrableOn_const hI.integrableOn measurableSet_Ioi
        (fun x hx => gain_partner_lower hP r (hca j) (le_of_lt (show a j < x from hx)))
      rw [setIntegral_const,smul_eq_mul] at h₁
      have h₂ := (band_event (by norm_num : (1:ℝ)/2≤1/2) hP (measurableSet_Ioi (a:=a j))).1
      rw [real_tail,sub_zero] at h₂
      have h₃ := mul_le_mul_of_nonneg_right h₂ (hg j)
      simp only [boundedTail,ite_eq_left hj₀,ite_eq_right hNext,sub_zero,F]
      change Q (a j)*g j ≤ 2*(∫ x in Ioi (a j), f x ∂P)
      linarith only [h₁,h₃]
  have hEq (j : ℕ) : a j-c₀ = micros (y+screenOffset j-c) := by
    unfold a c₀ micros
    push_cast
    ring
  have hS : pairSurvivalExpr r cap y c ≤ 2*(F 0-F 6) := by
    unfold pairSurvivalExpr
    simp_rw [← hEq]
    rw [← Finset.sum_range_sub' F 6,Finset.mul_sum]
    exact Finset.sum_le_sum hStep
  rw [marked_maximum_survival hC (r-1) hα hc₀ hy₀]
  rw [Nat.sub_add_cancel (by omega : 1≤r)]
  simp_rw [← gain_retention_eq]
  simpa only [F,ite_eq_left (by decide : (0:ℕ)<6),ite_eq_right (by decide : ¬(6:ℕ)<6),sub_zero,ha₀] using hS

end ScreenGrid
end
end V8.RealModel