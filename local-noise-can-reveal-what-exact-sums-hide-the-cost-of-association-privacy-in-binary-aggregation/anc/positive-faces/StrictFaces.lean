import FacesOnly

/-! Two calibrated witnesses showing the strict enlargement of the channel class. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

/-- A private channel with an input-independent repeated random sign branch. -/
def sync (T : ℕ) (y : Row T) :=
  (if y = (fun _ => true) then (1/4:ℝ) else 0) +
  (if y = (fun _ => false) then (1/4:ℝ) else 0)

lemma sync_nonneg (y : Row T) : 0 ≤ sync T y := by
  unfold sync; split_ifs <;> norm_num

def mixture (Q : Channel T) : Channel T where
  weight x y := Q.weight x y/2 + sync T y
  nonneg x y := add_nonneg (div_nonneg (Q.nonneg x y) (by norm_num)) (sync_nonneg y)
  mass x := by
    simp only [sync,Finset.sum_add_distrib,← Finset.sum_div,Q.mass,Fintype.sum_ite_eq']
    norm_num

lemma mixed_privacy (he : 0 < ε) (hp : PureLDP Q ε) : PureLDP (mixture Q) ε := by
  intro x z y
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr he.le) (sync_nonneg y)
  simp only [mixture]
  linarith only [hp x z y,h]

lemma mixed_gain (hc : Calibrated Q μ) :
    Calibrated (mixture Q) (fun i => μ i / 2) := by
  intro i
  refine ⟨half_pos (hc i).1,fun x => ?_⟩
  simp only [mixture,sync,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,
    (hc i).2,ite_mul,zero_mul,Fintype.sum_ite_eq']
  simp [sign]
  ring

lemma avg_mix (Q : Channel T) (y : Row T) :
    P (mixture Q) y = P Q y / 2 + sync T y := by
  unfold P uniformAverage
  simp only [mixture,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h := cardPos T
  field_simp

lemma mixed_faces (q : MaskLaw T) : Faces (mixture q.channel) (1/2) := by
  apply floor_implies_faces (by norm_num)
  intro y
  have h := (q.channel_regular (γ:=1) (B:=1) le_rfl le_rfl).1 y
  change 1/2 ≤ (Fintype.card (Row T):ℝ) * P (mixture q.channel) y
  rw [avg_mix]
  change 1 ≤ (Fintype.card (Row T):ℝ) * P q.channel y at h
  linarith only [h,mul_nonneg (cardPos T).le (sync_nonneg y)]

lemma repeated_energy (Q : Channel T) :
    (T:ℝ)^2/2 ≤ ∑ y, P (mixture Q) y * ip (fun _ => 1) (Positive.signs y) ^ 2 := by
  let f (y : Row T) := ip (fun _ => 1) (Positive.signs y) ^ 2
  have h : (∑ y, sync T y * f y) = (T:ℝ)^2/2 := by
    simp [sync,add_mul,Finset.sum_add_distrib,ite_mul,f,ip,Positive.signs,sign]
    ring
  rw [← h]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [avg_mix]
  exact le_add_of_nonneg_left (div_nonneg (uniformAverage_nonneg Q y) (by norm_num))

lemma rayleigh (Q : Channel T) (v : Fin T → ℝ) :
    ∑ y, P Q y * ip v (Positive.signs y)^2 =
      ∑ a, ev Q a * (Spec Q v a)^2 := by
  rw [show P Q = uniformAverage Q from rfl,quadratic]
  simp only [ip,expand Q,Spectral.form,Finset.sum_mul,Finset.mul_sum]
  have h (i : Fin T) :
      ∑ j, ∑ a, v i * (ev Q a * U Q i a * U Q j a * v j) =
      ∑ a, ev Q a * (U Q i a * v i) * Spec Q v a := by
    rw [Finset.sum_comm]
    simp only [Spec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul,← Finset.mul_sum,sq,mul_assoc]
  rfl

lemma trace_burst (Q : Channel T) (ht : 0 < T) (K : ℝ) (hk : 0 < K) :
    (T:ℝ)/2 ≤ K+tail (mixture Q) K := by
  let p := mixture Q
  have hu (a : Fin T) : ev p a ≤ K+tail p K := by
    have he : 0 ≤ tail p K := by
      apply Finset.sum_nonneg
      intro i _
      split
      · linarith
      · exact le_rfl
    by_cases ha : ev p a ≤ K
    · exact ha.trans (le_add_of_nonneg_right he)
    have hp : K < ev p a := lt_of_not_ge ha
    have hb : ev p a ≤ tail p K := by
      unfold Spectral.tail
      have g := Finset.single_le_sum (s:=Finset.univ) (f:=fun b => if K < ev p b then ev p b else 0)
        (fun b _ => by split <;> linarith) (Finset.mem_univ a)
      simpa only [ite_eq_left hp] using g
    exact hb.trans (le_add_of_nonneg_left (by linarith))
  have g := repeated_energy Q
  rw [rayleigh] at g
  have e := g.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hu a) (sq_nonneg _))
  rw [← Finset.mul_sum,← show norm2 (Spec p (fun _ => 1)) =
    ∑ a, Spec p (fun _ => 1) a ^2 from rfl,spec_norm] at e
  have h1 : norm2 (fun _ : Fin T => 1) = (T:ℝ) := by simp [norm2]
  rw [h1] at e
  exact le_of_mul_le_mul_right (by linarith only [e]) (show 0 < (T:ℝ) by exact_mod_cast ht)

#print axioms trace_burst
end FaceSharp
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

variable {t N : ℕ → ℕ}

theorem not_S (p : ∀ j, Channel (t j)) (ht : Tendsto t atTop atTop) :
    ¬ Spectral.S (fun j => mixture (p j)) := by
  intro hs
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs (1/4) (by norm_num))).exists
  have ht' : Tendsto (fun j => (t j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  obtain ⟨j,hj,htj,hk'⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
    ((ht'.eventually (eventually_gt_atTop (4*K))).and hk)).exists
  have hU := (div_le_iff₀ (show 0 < (t j:ℝ) by exact_mod_cast hj)).mp hk'
  change 4*K < (t j:ℝ) at htj
  linarith only [trace_burst (p j) hj K hK,htj,hU]

/-- The new class is strictly larger even for calibrated pure-private
channel sequences. This is a witness at unrestricted leakage. -/
theorem strict (he : 0 < ε) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ∃ p : ∀ j, Channel (t j),
      (∀ j, PureLDP (p j) ε ∧ (∃ m, Calibrated (p j) m) ∧ Faces (p j) (1/2)) ∧
      ¬ Spectral.S p ∧
      ((1/(4*(gaussianMomentValue ε 1)^2):ℝ):EReal) ≤
        liminf (fun j => (((N j:ℝ)/t j * jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  obtain ⟨q,hq,_,_,_⟩ := upper he (k:=1) (.inl rfl) hpos hn ht hr
  let p := fun j => mixture (q j).channel
  have hp (j : ℕ) : PureLDP (p j) ε := mixed_privacy he (hq j).1
  have hc (j : ℕ) : ∃ m, Calibrated (p j) m := by
    obtain ⟨μ,hμ⟩ := (hq j).2.1
    exact ⟨_,mixed_gain hμ⟩
  have hf (j : ℕ) : Faces (p j) (1/2) := mixed_faces (q j)
  refine ⟨p,fun j => ⟨hp j,hc j,hf j⟩,not_S (fun j => (q j).channel) ht,?_⟩
  exact lower he (by norm_num : (0:ℝ)<1/2) (by norm_num) (.inl rfl)
    (fun j => (hpos j).2) hn ht hp hc (Eventually.of_forall hf) hr

#print axioms strict
end FaceSharp
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

variable {n : ℕ}
lemma ratio (hp : PureLDP Q ε) (x z : Paper.Matrix n T) (k : Counts n T) :
    releaseMass Q x k ≤ Real.exp (n*ε)*releaseMass Q z k := by
  have h (y : Paper.Matrix n T) : outputWeight Q x y ≤ Real.exp (n*ε)*outputWeight Q z y := by
    have g (s : Finset (Fin n)) : (∏ i ∈ s, Q.weight (x i) (y i)) ≤
        ∏ i ∈ s, Real.exp ε * Q.weight (z i) (y i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih =>
        rw [Finset.prod_insert h,Finset.prod_insert h]
        exact mul_le_mul (hp _ _ _) ih (Finset.prod_nonneg fun _ _ => Q.nonneg _ _)
          (mul_nonneg (Real.exp_pos _).le (Q.nonneg _ _))
    simpa only [outputWeight,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Real.exp_natCast_mul] using g Finset.univ
  unfold releaseMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  split
  · exact h y
  · simp

theorem small_budget (he : 0 < ε) (hp : PureLDP Q ε) (n : ℕ) :
    0 ≤ D Q n ∧ D Q n ≤ Real.exp (n*ε)-1 := by
  constructor
  · obtain ⟨a,ha⟩ := sameTotalsTV_nonempty Q n
    have h := le_csSup (sameTotalsTV_bddAbove Q n) ha
    obtain ⟨x,z,_,rfl⟩ := ha
    exact (TV_nonneg _ _).trans h
  apply csSup_le (sameTotalsTV_nonempty Q n)
  rintro _ ⟨x,z,_,rfl⟩
  let A := Real.exp (n*ε)-1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have h (k : Counts n T) : |releaseMass Q x k-releaseMass Q z k| ≤
      A * (releaseMass Q x k+releaseMass Q z k) := by
    have h1 := mul_nonneg hA (releaseMass_nonneg Q x k)
    have h2 := mul_nonneg hA (releaseMass_nonneg Q z k)
    apply abs_le.mpr
    unfold A at *
    constructor <;> linarith only [h1,h2,ratio hp x z k,ratio hp z x k]
  unfold TV
  refine le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.univ) fun k _ => h k) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,releaseMass_sum,releaseMass_sum]
  exact le_of_eq (by unfold A;ring)

variable {t N : ℕ → ℕ}

/-- Even among order-two admissible sequences, (F) does not imply (S).
The witness deliberately underuses the privacy budget. -/
theorem strict_two (he : 0 < ε) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ∃ p : ∀ j, Channel (t j),
      (∀ j, PureLDP (p j) ε ∧ (∃ m, Calibrated (p j) m) ∧ Faces (p j) (1/2)) ∧
      ¬ Spectral.S p ∧ StaticOrderTarget 2 N (fun j => D (p j) (N j)) ∧
      ((1/(4*(gaussianMomentValue ε 2)^2):ℝ):EReal) ≤
        liminf (fun j => (((N j:ℝ)/t j * jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  let δ (j : ℕ) := ε/(N j:ℝ)^2
  have nd (j : ℕ) : 1 ≤ (N j:ℝ) := by exact_mod_cast (hpos j).1
  have np (j : ℕ) : 0 < (N j:ℝ) := by exact_mod_cast (hpos j).1
  have hd (j : ℕ) : 0 < δ j := div_pos he (sq_pos_of_pos (np j))
  have h (j : ℕ) : ∃ p : MaskLaw (t j),
      PureLDP p.channel (δ j) ∧ ∃ m, Calibrated p.channel m := by
    obtain ⟨q,hq,_,_,_⟩ := upper (hd j) (k:=1) (.inl rfl) hpos hn ht hr
    exact ⟨q j,(hq j).1,(hq j).2.1⟩
  choose q hq hc using h
  let p := fun j => mixture (q j).channel
  have hp (j : ℕ) : PureLDP (p j) (δ j) := mixed_privacy (hd j) (hq j)
  have hε (j : ℕ) : PureLDP (p j) ε := by
    have hu : δ j ≤ ε := div_le_self he.le (by nlinarith [nd j])
    exact fun x z y => (hp j x z y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) ((p j).nonneg _ _))
  have hcal (j : ℕ) : ∃ m, Calibrated (p j) m := by
    obtain ⟨μ,hμ⟩ := hc j
    exact ⟨_,mixed_gain hμ⟩
  have hf (j : ℕ) : Faces (p j) (1/2) := mixed_faces (q j)
  refine ⟨p,fun j => ⟨hε j,hcal j,hf j⟩,not_S (fun j => (q j).channel) ht,?_,
    lower he (by norm_num : (0:ℝ)<1/2) (by norm_num) (.inr rfl)
      (fun j => (hpos j).2) hn ht hε hcal (Eventually.of_forall hf) hr⟩
  refine Or.inr ⟨le_rfl,?_⟩
  have eq : 1-((↑(2:ℕ)):ℝ)/2 = 0 := by norm_num
  simp only [eq, Real.rpow_zero]
  apply (Asymptotics.isLittleO_one_iff ℝ).mpr
  have hl : Tendsto (fun j => (N j:ℝ)*δ j) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    refine (hh.const_div_atTop ε).congr fun j => ?_
    have := np j
    unfold δ
    field_simp
  have hv := ((Real.continuous_exp.tendsto 0).comp hl).sub_const 1
  rw [Real.exp_zero,sub_self] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun j => (small_budget (hd j) (hp j) (N j)).1)
    (fun j => (small_budget (hd j) (hp j) (N j)).2)

#print axioms strict_two
end FaceSharp
end
