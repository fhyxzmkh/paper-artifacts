import Converse
import WordChannel
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace Dropout

/-- One value of the public observation A, with all latent randomness
    (except the message channel itself) included in the input space. -/
structure PublicSlice (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  p : AuxWord → Ω → ℝ
  W : AuxWord → Ω → ℝ
  L : ℝ
  G : ℝ
  hp : ∀ m, ∀ᵐ x ∂law, p m x ∈ Set.Icc (0:ℝ) 1
  hi : ∀ m, Integrable (p m) law
  hk : ∀ m, Integrable (fun x => p m x *
        (Real.log (p m x) - Real.log (∫ y, p m y ∂law))) law
  hw : ∀ m, Integrable (fun x => p m x * W m x) law
  he : ∀ m, Integrable (fun x => Real.exp (W m x)) law
  hb : ∀ m, (∫ x, Real.exp (W m x) ∂law) ≤ 1
  mass : HasSum (fun m => ∫ x, p m x ∂law) 1
  length : HasSum (fun m => (m.1:ℝ) * ∫ x, p m x ∂law) L
  score : HasSum (fun m => ∫ x, p m x * W m x ∂law) G

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
def infoNats (c : PublicSlice Ω) := ∑' m, wordKL c.law (c.p m)

theorem public_integral (ν : Measure A) [IsProbabilityMeasure ν] (c : A → PublicSlice Ω)
    (k : ℝ) (hk : 0 < k)
    (hi : Integrable (fun a => infoNats (c a)) ν)
    (hl : Integrable (fun a => (c a).L) ν)
    (hg : Integrable (fun a => (c a).G) ν) :
    (∫ a, (c a).G ∂ν) ≤ (∫ a, infoNats (c a) ∂ν) ∧
    (∫ a, infoNats (c a) ∂ν) ≤
      -Real.log (wordWeight k)*(∫ a, (c a).L ∂ν)+(1-2*wordWeight k)⁻¹-1 := by
  obtain ⟨ha,hb,_,_⟩ := weight_facts k hk
  have hh (z : PublicSlice Ω) : z.G ≤ infoNats z ∧
      infoNats z ≤ -Real.log (wordWeight k)*z.L+(1-2*wordWeight k)⁻¹-1 := by
    let _ := z.prob
    exact (word_sandwich z.p z.W _ _ _ ha hb z.hp z.hi z.hk z.hw z.he z.hb
      z.mass z.length z.score).2
  refine ⟨integral_mono hg hi (fun a => (hh (c a)).1),?_⟩
  have im := hl.const_mul (-Real.log (wordWeight k))
  have ic := (integrable_const (μ:=ν) ((1-2*wordWeight k)⁻¹))
  have h := integral_mono hi ((im.add ic).sub (integrable_const (1:ℝ)))
    (fun a => (hh (c a)).2)
  rw [integral_sub' (im.add ic) (integrable_const _),integral_add' im ic,
    integral_const_mul] at h
  simpa using h

/-- Two alternatives from the homogeneous and local tests, measured in nats. -/
def gainRate (B b v R : ℝ) := min (2/B^2) (v^2/(2*b^2*R))/2

theorem mixture_lower {B b v R d C D L H t q : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hR : 0 < R) (hd : 1 ≤ d)
    (hgap : D/48 ≤ L) (hprior : H ≤ C*d)
    (hlocal : D ≤ 48*(C+1)*d → v*d ≤ t) (hq : q ≤ R*d) :
    let l := v/(b^2*R)
    gainRate B b v R * d ≤ max (2/B^2*(L-H)) (l*t - (2*b*l)^2/8*q) / 2 := by
  intro l
  have h := branch_test hB hb hv hR hgap hprior hlocal hq
  have hd0 : 0 ≤ d := by linarith
  unfold gainRate
  rcases h with h|h
  · linarith [mul_le_mul_of_nonneg_right (min_le_left (2/B^2) (v^2/(2*b^2*R))) hd0,
      le_max_left (2/B^2*(L-H)) (l*t - (2*b*l)^2/8*q)]
  · change v^2/(2*b^2*R)*d ≤ l*t - (2*b*l)^2/8*q at h
    linarith [mul_le_mul_of_nonneg_right (min_le_right (2/B^2) (v^2/(2*b^2*R))) hd0,
      le_max_right (2/B^2*(L-H)) (l*t - (2*b*l)^2/8*q)]

/-- A common prior over a finite nonempty set of rosters. The high-gain
    branch can be chosen globally and the inactive half uses zero score. -/
theorem roster_information {ι : Type} (S : Finset ι) (hs : S.Nonempty)
    (ν : ι → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (c : ι → A → PublicSlice Ω)
    (hi : ∀ i ∈ S, Integrable (fun a => infoNats (c i a)) (ν i))
    (hl : ∀ i ∈ S, Integrable (fun a => (c i a).L) (ν i))
    (hg : ∀ i ∈ S, Integrable (fun a => (c i a).G) (ν i))
    {B b v R d C D L H t q : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hR : 0 < R) (hd : 1 ≤ d)
    (hgap : D/48 ≤ L) (hprior : H ≤ C*d)
    (hlocal : D ≤ 48*(C+1)*d → v*d ≤ t) (hq : q ≤ R*d)
    (hscore : let l := v/(b^2*R)
      (S.card:ℝ) * (max (2/B^2*(L-H)) (l*t - (2*b*l)^2/8*q) / 2)
       ≤ ∑ i ∈ S, ∫ a, (c i a).G ∂(ν i)) :
    let k := gainRate B b v R
    0 < k ∧ 0 < lengthRate k ∧ ∃ i ∈ S,
      k / Real.log 2 * d ≤ (∫ a, infoNats (c i a) ∂(ν i)) / Real.log 2 ∧
      lengthRate k * d ≤ ∫ a, (c i a).L ∂(ν i) := by
  intro k
  have hk : 0 < k := by
    unfold k gainRate
    exact div_pos (lt_min (by positivity) (by positivity)) (by norm_num)
  have low := mixture_lower hB hb hv hR hd hgap hprior hlocal hq
  have hsum : (∑ _i ∈ S, k*d) ≤ ∑ i ∈ S, ∫ a, (c i a).G ∂(ν i) := by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg S.card)).trans hscore
  obtain ⟨i,his,hg'⟩ := exists_le_of_sum_le hs hsum
  obtain ⟨h1,h2⟩ := public_integral (ν i) (c i) k hk (hi i his) (hl i his) (hg i his)
  have h := hg'.trans h1
  refine ⟨hk,(weight_facts k hk).2.2.2,i,his,?_,linear_length hk hd h h2⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le


/-- Forget the auxiliary prior labels (A' down to A) for one fixed word.
    The final equality is the disintegration identity for this test. -/
theorem forget_test_labels {ι : Type*}
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : A → Measure Ω)
    [∀ a, IsProbabilityMeasure (κ a)] (I : Finset ι)
    (U : A → ι → Ω → ℝ) (l u : A → ι → ℝ)
    (hi : ∀ a, iIndepFun (U a) (κ a))
    (hm : ∀ a i, AEMeasurable (U a i) (κ a))
    (hb : ∀ a i, ∀ᵐ x ∂κ a, U a i x ∈ Set.Icc (l a i) (u a i))
    (ρ : Measure Ω) (W : Ω → ℝ)
    (he : Integrable (fun a => ∫ x, Real.exp (gain (κ a) I (U a) (l a) (u a) x) ∂κ a) ν)
    (tower : (∫ x, Real.exp (W x) ∂ρ) =
        ∫ a, ∫ x, Real.exp (gain (κ a) I (U a) (l a) (u a) x) ∂κ a ∂ν) :
    (∫ x, Real.exp (W x) ∂ρ) ≤ 1 := by
  rw [tower]
  have h := integral_mono he (integrable_const (1:ℝ))
    (fun a => (exponential_gain I (U a) (l a) (u a) (hi a) (hm a) (hb a)).2)
  simpa using h

/-- Budget of equation (13) after grouping the uniform penalties as
    specified in the proof. This is the local premise of roster_information. -/
theorem certificate_signal {V v sparse smooth bias rare endpt diffuse heavy
    residue raw centered d : ℝ}
    (hd : 1 ≤ d) (hV : v ≤ V)
    (test : (V-sparse-smooth)/2-bias-rare-endpt-diffuse-heavy ≤ raw)
    (a : smooth/2+endpt+diffuse ≤ V/8)
    (b : sparse/2+rare+heavy ≤ V/8)
    (c : bias ≤ v/16) (e : residue ≤ v/16)
    (h : (raw-residue)*d ≤ centered) :
    v/8*d ≤ centered := by
  have p : v/8 ≤ raw-residue := by linarith
  exact (mul_le_mul_of_nonneg_right p (by linarith : 0 ≤ d)).trans h

end Dropout

#print axioms Dropout.public_integral
#print axioms Dropout.mixture_lower
#print axioms Dropout.roster_information
#print axioms Dropout.forget_test_labels
#print axioms Dropout.certificate_signal
