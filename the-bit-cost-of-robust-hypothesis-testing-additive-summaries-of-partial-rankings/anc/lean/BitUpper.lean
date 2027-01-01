import Theorem
noncomputable section
open MeasureTheory Filter Topology Module Submodule
open scoped Classical ENNReal
namespace Certificate
variable {I J K L Ω : Type} [Fintype I] [Fintype J] [Fintype L] [LinearOrder L] [MeasurableSpace Ω]


theorem expand_linear (f : Vec I →ₗ[ℝ] ℝ) (x : Vec I) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Pi.single i (x i) : Vec I) = x i • Pi.single i 1 by
    ext j; simp [Pi.single_apply], map_smul, smul_eq_mul]

theorem signs_score {y : Vec I} {f : Vec I →ₗ[ℝ] ℝ} (h : Signs y f) : Score y f := by
  constructor
  · intro x
    rw [expand_linear]
    apply Finset.sum_le_sum
    intro i _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h i).1)
  · rw [expand_linear]
    exact Finset.sum_congr rfl fun i _ => (h i).2

omit [Fintype J] in
theorem factor_scores (M : K → I → ℚ) (y : J → Vec I) (hd : ∀ j, 0 < mass (y j)) :
    ∃ (A : Vec I →ₗ[ℝ] Vec (Fin (rankCost M y))) (B : Vec (Fin (rankCost M y)) →ₗ[ℝ] Vec J)
      (G : Vec I →ₗ[ℝ] Vec J), (∀ j, Score (y j) ((LinearMap.proj j).comp G)) ∧
      ∀ x, table M x = 0 → B (A x) = G x := by
  obtain ⟨G,hg,hr⟩ := rank_attained M y hd
  rw [stacked, Nat.add_sub_cancel_left] at hr
  let W := (table M).ker.map G
  let E := LinearEquiv.ofFinrankEq (R := ℝ) W (Vec (Fin (rankCost M y)))
    (by rw [hr]; simp [Vec])
  obtain ⟨D,hD⟩ := E.toLinearMap.exists_extend
  refine ⟨D.comp G,W.subtype.comp E.symm.toLinearMap,G,fun j => signs_score (hg j),?_⟩
  intro x hx
  let z : W := ⟨G x,⟨x,hx,rfl⟩⟩
  have he : D (G x) = E z := LinearMap.congr_fun hD z
  change (E.symm (D (G x)) : Vec J) = G x
  rw [he,E.symm_apply_apply]


variable {r : ℕ}

def qsum (A : Vec I →ₗ[ℝ] Vec (Fin r)) (n : ℕ) : Hist I →+ Hist (Fin r) where
  toFun x := fun j => ∑ i, x i * ⌊Real.logb 2 n * A (Pi.single i 1) j⌋
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]

theorem qerror (A : Vec I →ₗ[ℝ] Vec (Fin r)) {n : ℕ} {x : Hist I} (hx : Legal n x)
    (j : Fin r) : |Real.logb 2 n * A (liftZ I x) j - (qsum A n x j : ℝ)| ≤ n := by
  have h := expand_linear ((LinearMap.proj j).comp A) (liftZ I x)
  change A (liftZ I x) j = ∑ i, (x i:ℝ) * A (Pi.single i 1) j at h
  rw [h, Finset.mul_sum]
  simp only [qsum,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,Int.cast_mul]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hn : ∑ i, (x i:ℝ) = n := by exact_mod_cast hx.1
  apply le_trans _ hn.le
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ (x i:ℝ) := by exact_mod_cast hx.2 i
  let w := Real.logb 2 n * A (Pi.single i 1) j
  rw [mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg hi]
  apply mul_le_of_le_one_right hi
  change |w - (⌊w⌋:ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [Int.floor_le w],by linarith [Int.lt_floor_add_one w]⟩

theorem small_collision (A : Vec I →ₗ[ℝ] Vec (Fin r)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x y, Legal n x → Legal n y → qsum A n x = qsum A n y →
      ‖A (emp n x - emp n y)‖ < δ := by
  have ht := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (2 / δ)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  change 2 / δ < Real.logb 2 n at hn
  have hp : 0 < Real.logb 2 n := lt_trans (by positivity) hn
  have hn0 : 0 < (n:ℝ) := by positivity
  intro x y hx hy he
  apply (pi_norm_lt_iff hd).mpr
  intro j
  have h1 := abs_le.mp (qerror A hx j)
  have h2 := abs_le.mp (qerror A hy j)
  rw [he] at h1
  simp only [emp,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹),inv_mul_lt_iff₀ hn0]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  have ha := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hn) hn0
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩


variable {r : ℕ}

theorem nat_log_limit {N : ℕ} {t : ℝ} (ht : 1 ≤ t) (h : (N:ℝ) ≤ t) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 t + 1 := by
  by_cases hn : 1 < N
  · have hh : (2:ℝ)^(Nat.clog 2 N).pred < (N:ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 hn
    have hq := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) (hh.le.trans h)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hq
    have hs : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 := by
      have := Nat.clog_pos (by decide : 1 < 2) hn
      exact (Nat.succ_pred_eq_of_pos this).symm
    have ht' : (Nat.clog 2 N:ℝ) = ((Nat.clog 2 N).pred:ℝ) + 1 := by exact_mod_cast hs
    linarith
  · have hz : Nat.clog 2 N ≤ 0 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (by simp;omega)
    have hn0 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) zero_lt_one ht
    rw [Real.logb_one] at hn0
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero]; linarith

theorem values_witness {T H : Type} [AddCommGroup T] [AddCommGroup H]
    (F : Hist I →+ T) (S : ℕ → Hist I →+ H) (n : ℕ) (a : T) {v : H}
    (hv : v ∈ values F S n a) : ∃ x, Legal n x ∧ S n x = v := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hv
  exact ⟨x,(mem_types n x).mp (Finset.mem_filter.mp hx).1,he⟩

theorem state_box {A : Type} [AddCommGroup A] (F : Hist I →+ A) (S : ∀ _ : ℕ, Hist I →+ Hist (Fin r))
    (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hs : ∀ x, Legal n x → ∀ j, |(S n x j:ℝ)| ≤ b) :
    (states F S n:ℝ) ≤ (2 * b + 1)^r := by
  let t := Finset.Icc (-⌊b⌋) ⌊b⌋
  have ht : (t.card:ℝ) ≤ 2 * b + 1 := by
    have hh := Int.floor_nonneg.mpr hb
    unfold t
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le b]
  have h : states F S n ≤ t.card ^ r := by
    apply Finset.sup_le
    intro u _
    let V := values F S n (F u)
    have hm : ∀ v : V, ∀ j, v.val j ∈ t := by
      intro v j
      obtain ⟨x,hx,he⟩ := values_witness F S n (F u) v.property
      have h := hs x hx j
      rw [he] at h
      have h' : |v.val j| ≤ ⌊b⌋ := Int.le_floor.mpr (by rwa [Int.cast_abs])
      exact Finset.mem_Icc.mpr (abs_le.mp h')
    let f : V → (Fin r → t) := fun v j => ⟨v.val j,hm v j⟩
    have hi : Function.Injective f := fun u v h =>
      Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
    simpa [Fintype.card_fun,V] using Fintype.card_le_of_injective f hi
  exact (Nat.cast_le.mpr h : (states F S n:ℝ) ≤ ↑(t.card^r)).trans (by
    rw [Nat.cast_pow]; gcongr)


variable {μ : L → Measure Ω} {P : L → Vec I}
variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)]

theorem near_replacement {n : ℕ} (hn : 0 < n) {ε e : ℝ} (hε : 0 ≤ ε)
    {x u : Hist I} {p : Vec I} (hx : Legal n x) (hu : Legal n u)
    (hc : changes x u ≤ ⌊(n:ℝ) * ε⌋₊) (hp : mass (p - emp n x) < e - 2 * ε) :
    mass (emp n u - p) < e := by
  have ht : mass (emp n u - emp n x) ≤ 2 * ε := by
    rw [changes_mass hx hu, inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)]
    have ha : (changes x u : ℝ) ≤ (n:ℝ) * ε :=
      (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    linarith
  have hs : mass (emp n x - p) = mass (p - emp n x) := by
    simp [mass,abs_sub_comm]
  rw [show emp n u - p = emp n u - emp n x + (emp n x - p) by abel]
  exact (mass_add _ _).trans_lt (by linarith)

theorem full_of_safe [Nonempty L] [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Source (μ i) (P i)) {M : K → I → ℚ} {S : ∀ n, Hist I →+ Γ n} {Δ : ℝ}
    (hd : ∀ j : Pairs L, mass (differences P j) = 2 * Δ)
    (hs : ∀ j : Pairs L, Safe (free M) S (P j.val.1) (P j.val.2)) :
    FullRadius X M S Δ := by
  intro ε hε hlt
  obtain ⟨e,he,he'⟩ := exists_between (show 2 * ε < Δ by linarith)
  have hsep : ∀ᶠ n in atTop, ∀ j : Pairs L, ∀ u v, Legal n u → Legal n v →
      mass (emp n u - P j.val.1) < e → mass (emp n v - P j.val.2) < e →
      free M u = free M v → S n u ≠ S n v := by
    apply eventually_all.mpr
    intro j
    exact hs j e (by linarith) (by have ha := hd j; unfold differences at ha; linarith)
  let ok (n : ℕ) (a : Vec K) (s : Γ n) (i : L) :=
    ∃ u, Legal n u ∧ mass (emp n u - P i) < e ∧ free M u = a ∧ S n u = s
  let ψ := fun n a s => if h : ∃ i, ok n a s i then h.choose else Classical.arbitrary L
  refine ⟨ψ, fun i => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (concentration (X i) (sub_pos.mpr he)) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hsep,eventually_gt_atTop (0:ℕ)] with n hn hn'
  apply measure_mono
  rintro ω ⟨u,hu,hc,hw⟩
  change e - 2 * ε ≤ mass (P i - emp n (counts (X i) n ω))
  by_contra! hm
  have hu' := near_replacement hn' hε (counts_legal (X i) n ω) hu hc hm
  have hex : ∃ k, ok n (free M u) (S n u) k := ⟨i,u,hu,hu',rfl,rfl⟩
  have hok : ok n (free M u) (S n u) (ψ n (free M u) (S n u)) := by
    simp only [ψ,dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨v,hv,hv',hf,hs'⟩ := hok
  rcases lt_or_gt_of_ne hw with h|h
  · exact hn ⟨(_,i),h⟩ v u hv hu hv' hu' hf hs'
  · exact hn ⟨(i,_),h⟩ u v hu hv hu' hv' hf.symm hs'.symm


omit [Fintype J] in
theorem quant_safe {M : K → I → ℚ} {A : Vec I →ₗ[ℝ] Vec (Fin r)}
    {B : Vec (Fin r) →ₗ[ℝ] Vec J} {G : Vec I →ₗ[ℝ] Vec J}
    {p q : Vec I} {j : J} (h : Score (p-q) ((LinearMap.proj j).comp G))
    (he : ∀ x, table M x = 0 → B (A x) = G x) :
    Safe (free M) (qsum A) p q := by
  intro e _ hδ
  let f := (LinearMap.proj j).comp G
  let b := (LinearMap.proj j).comp B
  obtain ⟨δ,hδ',hc⟩ := Metric.continuousAt_iff.mp
    (b.continuous_of_finiteDimensional.continuousAt (x := 0)) _ (sub_pos.mpr hδ)
  filter_upwards [small_collision A hδ'] with n hn
  intro x y hx hy dx dy hf hs
  have h0 : table M (emp n x - emp n y) = 0 := by
    change table M (liftZ I x) = table M (liftZ I y) at hf
    rw [emp,emp,map_sub,map_smul,map_smul,hf,sub_self]
  have ha := hc (x := A (emp n x - emp n y)) (by rw [dist_zero_right]; exact hn x y hx hy hs)
  rw [map_zero,dist_zero_right,Real.norm_eq_abs] at ha
  have hb : f (emp n x - emp n y) < mass (p-q) - 2 * e := by
    change G _ j < _
    rw [← he _ h0]
    exact (le_abs_self _).trans_lt ha
  have hx' : f (p - emp n x) < e := (h.1 _).trans_lt (by simpa [mass,abs_sub_comm] using dx)
  have hy' : f (emp n y - q) < e := (h.1 _).trans_lt dy
  have hf' : f (p-q) = mass (p-q) := h.2
  simp only [map_sub] at hb hx' hy' hf'
  linarith


theorem qcost {T : Type} [AddCommGroup T] (F : Hist I →+ T)
    (A : Vec I →ₗ[ℝ] Vec (Fin r)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (bits F (qsum A) n:ℝ) ≤ r * Real.logb 2 n + r * Real.logb 2 (Real.logb 2 n) + C := by
  let c := ∑ i, ‖A (Pi.single i 1)‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let d := 2*c+3
  have hd : 1 ≤ d := by unfold d;linarith
  have hd' : 0 < d := by linarith
  refine ⟨(r:ℝ) * Real.logb 2 d + 1, ?_⟩
  have ht := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1:ℕ)] with n hq hn
  let Q := Real.logb 2 n
  change 1 ≤ Q at hq
  have hq' : 0 < Q := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let b := Q * (n * c) + n
  have hb : 0 ≤ b := by unfold b; positivity
  have hm (x : Hist I) (hx : Legal n x) (j : Fin r) : |(qsum A n x j:ℝ)| ≤ b := by
    have ha : |A (liftZ I x) j| ≤ n * c := by
      have h := expand_linear ((LinearMap.proj j).comp A) (liftZ I x)
      change A (liftZ I x) j = ∑ i, (x i:ℝ) * A (Pi.single i 1) j at h
      have he : ∑ i, (x i:ℝ) = n := by exact_mod_cast hx.1
      rw [h,← he,Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hi : (0:ℝ) ≤ x i := by exact_mod_cast hx.2 i
      rw [abs_mul,abs_of_nonneg hi]
      apply mul_le_mul_of_nonneg_left _ hi
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans
        (Finset.single_le_sum (f := fun i => ‖A (Pi.single i 1)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    have hp := abs_le.mp (qerror A hx j)
    have hz : |Q * A (liftZ I x) j| ≤ Q * (n*c) := by
      rw [abs_mul,abs_of_pos hq']; exact mul_le_mul_of_nonneg_left ha hq'.le
    obtain ⟨h1,h2⟩ := abs_le.mp hz
    unfold b
    unfold Q at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : 1 ≤ n * Q := one_le_mul_of_one_le_of_one_le hn' hq
  have h2 : 2*b+1 ≤ n * Q * d := by unfold b d; nlinarith [mul_le_mul_of_nonneg_left hq hn0.le]
  have h3 := (state_box F (qsum A) n hb hm).trans (pow_le_pow_left₀ (by positivity) h2 r)
  have h4 := nat_log_limit (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 hd)) h3
  rw [Real.logb_pow, Real.logb_mul (mul_pos hn0 hq').ne' hd'.ne',Real.logb_mul hn0.ne' hq'.ne'] at h4
  unfold bits
  unfold Q at h4
  linarith


theorem bit_upper_bound [Nonempty L] [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Source (μ i) (P i)) (M : K → I → ℚ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ j : Pairs L, mass (differences P j) = 2 * Δ) :
    let R := rankCost M (differences P)
    ∃ S : ℕ → Hist I →+ Hist (Fin R), FullRadius X M S Δ ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (bits (free M) S n:ℝ) ≤
        R * Real.logb 2 n + R * Real.logb 2 (Real.logb 2 n) + C := by
  obtain ⟨A,B,G,hg,he⟩ := factor_scores M (differences P) (fun j => by rw [hd j]; positivity)
  exact ⟨qsum A, full_of_safe X hd (fun j => quant_safe (hg j) he), qcost (free M) A⟩

#print axioms bit_upper_bound
end Certificate