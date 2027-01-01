import MeanBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open scoped Classical BigOperators
open Filter Topology Finset
namespace Certificate
variable {I E K S J : Type} [Fintype I] [Fintype E] [Fintype J] {n : ℕ}

/-- Incidence data for one omitted support. Each row of the divergence
map touches at most s edges. Only deterministic properties are required. -/
structure Omitted (D : Instance I E K) (o : I → S) (j : S) (idx : E ≃ Fin n)
    (s : ℕ) (J : Type) [Fintype J] where
  size : Fintype.card J = s
  edges : Finset E
  count : (edges.card : ℝ) = s*(s-1:ℝ)/2
  ties : ∀ i, o i = j → ∀ e ∈ edges, D.y e i = 0
  l : E → J
  r : E → J
  row : J → Vec E
  degree : ∀ v, ∑ e, (row v e)^2 ≤ s
  div : Cube n → J → ℚ
  linear : ∀ x v, (div x v:ℝ) = pairing (ratVec (signs idx x)) (row v)
  projected : ∀ x, ratVec (fun e => if e ∈ edges then
    signs idx x e - (div x (l e) - div x (r e)) / s else 0) ∈ D.W

variable {D : Instance I E K} {o : I → S} {j : S} {idx : E ≃ Fin n} {s : ℕ}

theorem centered_signs (idx : E ≃ Fin n) (z : Vec E) :
    (𝔼 x, pairing (ratVec (signs idx x)) z) = 0 := by
  let e : Cube n ≃ Cube n :=
    ⟨fun x i => !(x i),fun x i => !(x i),by intro x;ext; simp,by intro x;ext; simp⟩
  let f := fun x => pairing (ratVec (signs idx x)) z
  have h : (𝔼 x, -f x) = 𝔼 x, f x := by
    apply Fintype.expect_equiv e
    intro x
    unfold f
    rw [pair_eq,pair_eq,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases h : x (idx i) <;> simp [ratVec,signs,e,h]
  rw [expect_neg_distrib] at h
  change (𝔼 x, f x) = 0
  linarith

theorem div_bad (U : Omitted D o j idx s J) {δ : ℝ} (hd : 0 < δ) (v : J) :
    ((univ.filter fun x => δ*s ≤ |(U.div x v : ℝ)|).card:ℝ) ≤
      2 * Real.exp (-(δ^2/2)*s) * Fintype.card (Cube n) := by
  let f := fun x => (U.div x v : ℝ)
  let w := fun i => |U.row v (idx.symm i)|
  have hw : ∑ i, w i ^ 2 ≤ s := by
    simp only [w,sq_abs]
    rw [idx.symm.sum_comp (fun i => (U.row v i)^2)]; exact U.degree v
  have hf : Osc f w := by
    intro i x y h
    simp only [f,U.linear]
    exact one_change idx _ _ _ _ h
  have hm : (𝔼 x, f x) = 0 := by simp only [f,U.linear,centered_signs]
  have hn : Osc (fun x => -f x) w := by
    intro i x y h
    rw [neg_sub_neg,abs_sub_comm];exact hf i x y h
  have h₁ := cube_tail (fun x => δ*s ≤ f x) hf hd hw (by simp [hm])
  have h₂ := cube_tail (fun x => δ*s ≤ -f x) hn hd hw (by simp [expect_neg_distrib,hm])
  have hh : (univ.filter fun x => δ*s ≤ |f x|).card ≤
      (univ.filter fun x => δ*s ≤ f x).card + (univ.filter fun x => δ*s ≤ -f x).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x
    simp [le_abs]
  have he := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_add] at he
  change ((univ.filter fun x => δ*s ≤ |f x|).card:ℝ) ≤ _
  linarith


theorem local_correction (U : Omitted D o j idx s J) {δ : ℚ} (hd : 0 < (δ:ℝ))
    (hd' : (δ:ℝ) < 1/4) (hs : 0 < (s:ℝ)) (x : Cube n)
    (hx : ∀ v, |(U.div x v:ℝ)| < (δ:ℝ)*s) :
    ∃ z : E → ℚ, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) ∧
      (∀ e ∉ U.edges, z e = 0) ∧
      (1-4*(δ:ℝ)) * U.edges.card ≤ pairing (ratVec (signs idx x)) (ratVec z) := by
  let m := 1-2*δ
  have hm : (m:ℝ) = 1-2*(δ:ℝ) := by simp [m]
  have hmp : 0 ≤ (m:ℝ) := by linarith
  let z := fun e => if e ∈ U.edges then
    signs idx x e - (U.div x (U.l e) - U.div x (U.r e)) / s else 0
  let g := fun e => m * z e
  have hg : ratVec g = (m:ℝ) • ratVec z := by ext; simp [g,ratVec]
  have hn (e : E) (he : e ∉ U.edges) : g e = 0 := by simp [g,z,he]
  have ht (e : E) (he : e ∈ U.edges) :
      |ratVec g e| ≤ 1 ∧ 1-4*(δ:ℝ) ≤ ratVec (signs idx x) e * ratVec g e := by
    let b := ((U.div x (U.l e):ℝ) - (U.div x (U.r e):ℝ)) / s
    have hb : |b| ≤ 2*(δ:ℝ) := by
      unfold b
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
      exact (abs_sub _ _).trans (by linarith [hx (U.l e),hx (U.r e)])
    have heq : ratVec g e = (m:ℝ) * (ratVec (signs idx x) e - b) := by
      simp [g,z,he,ratVec,b]
    rw [heq]
    have ha : |ratVec (signs idx x) e| = 1 := by simp [ratVec,signs];split <;> norm_num
    constructor
    · rw [abs_mul,abs_of_nonneg hmp]
      apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha.le hb)) hmp).trans
      rw [hm]
      nlinarith [sq_nonneg (δ:ℝ)]
    · have h2 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha
      have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hmp
      have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hmp
      rcases h2 with h|h <;> rw [h] <;> nlinarith [sq_nonneg (δ:ℝ)]
  refine ⟨g,fun i hi => ⟨?_,fun e => ?_⟩,hn,?_⟩
  · rw [hg]; exact D.W.smul_mem _ (U.projected x)
  · by_cases he : e ∈ U.edges
    · exact ⟨(ht e he).1,fun h => (h (U.ties i hi e he)).elim⟩
    · simp [ratVec,hn e he]
  · rw [pair_eq,← sum_subset (subset_univ U.edges) (by intro e _ he; simp [ratVec,hn e he])]
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => (ht e he).2


theorem availability_finite (U : Omitted D o j idx s J) {δ : ℚ} (hd : 0 < (δ:ℝ))
    (hd' : (δ:ℝ) < 1/4) (hs : 0 < (s:ℝ))
    (hsmall : s * (2 * Real.exp (-((δ:ℝ)^2/2)*s)) ≤ (δ:ℝ))
    (F : Cube n → ℝ) (h0 : ∀ x, 0 ≤ F x)
    (hsup : ∀ x z, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) →
      (∀ e ∉ U.edges, z e = 0) → pairing (ratVec (signs idx x)) (ratVec z) ≤ F x) :
    (1-5*(δ:ℝ)) * (s*(s-1:ℝ)/2) ≤ 𝔼 x, F x := by
  let bad := fun v => univ.filter fun x => (δ:ℝ)*s ≤ |(U.div x v:ℝ)|
  let B := univ.biUnion bad
  let N := (Fintype.card (Cube n) : ℝ)
  let L := (1-4*(δ:ℝ)) * U.edges.card
  have hL : 0 ≤ L := mul_nonneg (by linarith) (by positivity)
  have hB : (B.card:ℝ) ≤ (δ:ℝ)*N := by
    have hb : B.card ≤ ∑ v, (bad v).card := card_biUnion_le
    have ht := (Nat.cast_le (α := ℝ)).mpr hb
    rw [Nat.cast_sum] at ht
    apply ht.trans
    apply (sum_le_sum (s := univ) (fun v _ => div_bad U hd v)).trans
    rw [sum_const,card_univ,U.size,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hh : ∑ _x : Cube n, L ≤ (∑ x, F x) + ∑ x : Cube n, (if x ∈ B then L else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ B
    · simpa [hx] using h0 x
    · have hc : ∀ v, |(U.div x v:ℝ)| < (δ:ℝ)*s := by
        intro v
        exact lt_of_not_ge (fun h => hx (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
      obtain ⟨z,hz,hz',he⟩ := local_correction U hd hd' hs x hc
      simp only [hx,ite_false,add_zero]
      exact he.trans (hsup x z hz hz')
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at hh
  rw [expect_eq_sum_div_card,card_univ,le_div_iff₀ (by positivity),← U.count]
  have hm := mul_le_mul_of_nonneg_right hB hL
  change N * L ≤ _ at hh
  have h1 : (1-(δ:ℝ))*L*N ≤ ∑ x, F x := by nlinarith only [hh,hm]
  apply le_trans _ h1
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold L
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (δ:ℝ)]) (by positivity)


theorem capacity_mean {u : ℝ} (hu : u < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ {I E K S J : Type} [Fintype I] [Fintype E] [Fintype J] {n : ℕ}
      {D : Instance I E K} {o : I → S} {j : S} {idx : E ≃ Fin n}
      (U : Omitted D o j idx s J) (F : Cube n → ℝ), (∀ x, 0 ≤ F x) →
      (∀ x z, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) →
        (∀ e ∉ U.edges, z e = 0) → pairing (ratVec (signs idx x)) (ratVec z) ≤ F x) →
      u * (s*(s-1:ℝ)/2) ≤ 𝔼 x, F x := by
  obtain ⟨δ,hd,hd'⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/4) ((1-u)/5) by rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd'
  let c := (δ:ℝ)^2/2
  have hc : 0 < c := by unfold c; positivity
  have hp : Tendsto (fun s : ℕ => c*(s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hp
  filter_upwards [eventually_gt_atTop (0:ℕ),he.eventually_lt_const
    (show 0 < c * δ / 2 by positivity)] with s hs h
  intro I E K S J _ _ _ n D o j idx U F h0 hsup
  have hsmall : s * (2 * Real.exp (-((δ:ℝ)^2/2)*s)) ≤ (δ:ℝ) := by
    change (c * (s:ℝ))^1 * Real.exp (-(c*s)) < _ at h
    apply le_of_mul_le_mul_left _ hc
    change c * (s * (2 * Real.exp (-c * s))) ≤ _
    rw [neg_mul]
    nlinarith only [h]
  apply le_trans _ (availability_finite U hd hd1 (by positivity) hsmall F h0 hsup)
  rw [← U.count]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms capacity_mean

/-- Data needed after the probabilistic bound on the projected orders.
All support-side hypotheses concern deterministic finite linear programs.
The support function has an attaining rational vertex. -/
structure WidthModel [Fintype S] (D : Instance I E K) (o : I → S) (idx : E ≃ Fin n)
    (s : ℕ) (k b : ℝ) where
  count : (Fintype.card S:ℝ) ≤ Real.exp k
  size : (n:ℝ) ≤ k^2
  Z : Cube n → ℝ
  bound : ∀ x, targetOK D (signs idx x) (Z x)
  tight : ∀ x, ∃ z : Vec E, (∀ e, |z e| ≤ 1) ∧
    Z x = pairing (ratVec (signs idx x)) z ∧ ∀ y, pairing (ratVec (signs idx y)) z ≤ Z y
  width : (𝔼 x, Z x) ≤ b*(k*Real.sqrt k)
  U : ∀ j : S, Omitted D o j idx s (Fin s)
  val : S → Cube n → ℝ
  covers : Function.Surjective o
  lower : ∀ j x z, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) →
    (∀ e ∉ (U j).edges, z e = 0) → pairing (ratVec (signs idx x)) (ratVec z) ≤ val j x
  attains : ∀ j x, ∃ z : E → ℚ, (∀ i, o i = j → fillable D.y D.W i (ratVec z)) ∧
    (∀ e ∉ (U j).edges, z e = 0) ∧ val j x = pairing (ratVec (signs idx x)) (ratVec z)

theorem assemble_means {u η : ℝ} (hu : u+η < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ {I E K S : Type} [Fintype I] [Fintype E] [Fintype S]
      {n : ℕ} {D : Instance I E K} {o : I → S} {idx : E ≃ Fin n} {k b : ℝ},
      WidthModel D o idx s k (b-η) → Nonempty (MeanBounds D o idx k s b u η) := by
  filter_upwards [capacity_mean hu] with s hav
  intro I E K S _ _ _ n D o idx k b H
  let w := fun j i => if idx.symm i ∈ (H.U j).edges then (1:ℝ) else 0
  refine ⟨⟨H.count,H.size,H.Z,H.bound,H.tight,H.width,w,?_,H.val,?_,?_⟩⟩
  · intro j
    let g := fun e => if e ∈ (H.U j).edges then (1:ℝ) else 0
    change ∑ i, (g (idx.symm i))^2 ≤ _
    rw [idx.symm.sum_comp (fun e => (g e)^2),← (H.U j).count]
    simp [g,ite_pow]
  · intro j x
    obtain ⟨z,hz,hs,hx⟩ := H.attains j x
    refine ⟨z,hz,?_,hx,fun y => H.lower j y z hz hs⟩
    intro e
    obtain ⟨i,hi⟩ := H.covers j
    simp only [w,idx.symm_apply_apply]
    split
    · exact ((hz i hi).2 e).1
    · next he => simp [ratVec,hs e he]
  · intro j
    apply hav (H.U j) (H.val j) _ (H.lower j)
    intro x
    have h := H.lower j x 0 (fun _ _ => by
      constructor
      · rw [show ratVec (0 : E → ℚ) = 0 by ext; simp [ratVec]]; exact D.W.zero_mem
      · simp [ratVec]) (by simp)
    simpa [ratVec,pair_eq] using h


/-- Apart from the deterministic identification of the ranking model,
only the upper estimate on the expected maximum over orders is needed. -/
theorem first_saving_of_width {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∃ b' : ℝ, Real.sqrt (Real.pi/2) < b' ∧
    ∀ᶠ k : ℝ in atTop, ∀ {I E K S : Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype S]
      {n s : ℕ} {D : Instance I E K} {o : I → S} {idx : E ≃ Fin n},
      (s:ℝ) ≤ k → a * boundary k ≤ s → WidthModel D o idx s k b' → Saved D := by
  obtain ⟨b,u,hb,_,hu,hg⟩ := first_saving_of_means ha ha'
  obtain ⟨η,hη,hη'⟩ := exists_between
    (show (0:ℝ) < min (1-u) (b-Real.sqrt (Real.pi/2)) by rw [lt_min_iff];constructor <;> linarith)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hη'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (assemble_means (u := u) (η := η) (by linarith))
  have ht : Tendsto (fun k : ℝ => a * boundary k) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).const_mul_atTop ha
  refine ⟨b-η,by linarith,?_⟩
  filter_upwards [hg η hη,ht.eventually (eventually_ge_atTop (N:ℝ))] with k h hk
  intro I E K S _ _ _ _ n s D o idx hs hsk H
  have hn : N ≤ s := by exact_mod_cast hk.trans hsk
  have hnn : Nonempty (MeanBounds D o idx k s b u η) := hN s hn H
  obtain ⟨hm⟩ := hnn
  exact h hs hsk hm

#print axioms first_saving_of_width
end Certificate