import LocalCertificate
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000
variable {Ω X A Ξ Γ Ε : Type*}
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace Ξ] [MeasurableSpace Γ] [MeasurableSpace Ε]

/-- Under a message kernel that only reads physical inputs, dropping
    the latent experiment labels preserves the entire word divergence. -/
theorem word_physical (ρ : Measure Ω) (x : Ω → X) (f : X → ℝ)
    (hx : Measurable x) (hf : Measurable f) :
    wordKL ρ (fun w => f (x w)) = wordKL (ρ.map x) f := by
  unfold wordKL
  rw [integral_map hx.aemeasurable hf.aestronglyMeasurable]
  let g := fun a => f a * (Real.log (f a) - Real.log (∫ y, f (x y) ∂ρ))
  have hg : Measurable g := hf.mul (hf.log.sub measurable_const)
  exact (integral_map hx.aemeasurable hg.aestronglyMeasurable).symm

/-- A fixed, physical randomized channel on a public slice. -/
structure PhysicalKernel (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X] where
  law : Measure Ω
  input : Ω → X
  hx : Measurable input
  prob : AuxWord → X → ℝ
  hp : ∀ m, Measurable (prob m)
  nonneg : ∀ m x, 0 ≤ prob m x
  total : ∀ x, HasSum (fun m => prob m x) 1

def physicalInfo (k : PhysicalKernel Ω X) :=
  ∑' m, wordKL (k.law.map k.input) (k.prob m)

def physicalLength (k : PhysicalKernel Ω X) :=
  ∑' m : AuxWord, (m.1:ℝ) * ∫ x, k.prob m x ∂k.law.map k.input

def usesKernel (c : PublicSlice Ω) (k : PhysicalKernel Ω X) :=
  c.law = k.law ∧ ∀ m w, c.p m w = k.prob m (k.input w)

theorem kernel_observables (c : PublicSlice Ω) (k : PhysicalKernel Ω X)
    (h : usesKernel c k) :
    infoNats c = physicalInfo k ∧ c.L = physicalLength k := by
  obtain ⟨hl,hp⟩ := h
  constructor
  · unfold infoNats physicalInfo
    apply tsum_congr
    intro m
    rw [hl,show c.p m = fun w => k.prob m (k.input w) from funext (hp m)]
    exact word_physical k.law k.input (k.prob m) k.hx (k.hp m)
  · unfold physicalLength
    rw [← c.length.tsum_eq]
    apply tsum_congr
    intro m
    simp only [hl,hp,integral_map k.hx.aemeasurable (k.hp m).aestronglyMeasurable]


/-- Both scoring rules are evaluated on the very same public and
    physical law. Only the test changes, never the protocol or its input.
    b is the bounded-test envelope after fixing F. The coefficient b₀ in
    the crude step estimate is independent of F.
    The two identities specify the score integrals on the fair mixture. -/
theorem auxiliary_bridge {ι : Type} (S : Finset ι) (hs : S.Nonempty)
    (ν : ι → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (kernel : ι → A → PhysicalKernel Ω X)
    (c : Bool → ι → A → PublicSlice Ω)
    (same : ∀ j i a, usesKernel (c j i a) (kernel i a))
    (hi : ∀ j i, i ∈ S → Integrable (fun a => infoNats (c j i a)) (ν i))
    (hl : ∀ j i, i ∈ S → Integrable (fun a => (c j i a).L) (ν i))
    (hg : ∀ j i, i ∈ S → Integrable (fun a => (c j i a).G) (ν i))
    {B b v R Y d C D L H t q K Cw b₀ : ℝ} {J F : ℕ}
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hY : 0 < Y) (hd : 1 ≤ d)
    (hgap : D/48 ≤ L) (hprior : H ≤ C*d) (hq : q ≤ Y*d)
    (localLaw : Measure Ξ) (windows : Measure Γ) (reference : Measure Ε) [SFinite reference]
    (model : D ≤ 48*(C+1)*d →
      Nonempty (V3Experiment localLaw windows reference v R Y K Cw b₀ d t J F))
    (gapSum : (∑ i ∈ S, ∫ a, (c false i a).G ∂(ν i)) =
      (S.card:ℝ) * (2/B^2*(L-H) / 2))
    (testSum : let l := (v/8)/(b^2*Y)
      (∑ i ∈ S, ∫ a, (c true i a).G ∂(ν i)) =
      (S.card:ℝ) * ((l*t-(2*b*l)^2/8*q) / 2)) :
    let k := gainRate B b (v/8) Y
    0 < k ∧ 0 < lengthRate k ∧ ∃ i ∈ S,
      k / Real.log 2 * d ≤ (∫ a, physicalInfo (kernel i a) ∂(ν i)) / Real.log 2 ∧
      lengthRate k * d ≤ ∫ a, physicalLength (kernel i a) ∂(ν i) := by
  have ht : D ≤ 48*(C+1)*d → v/8*d ≤ t := by
    intro h
    obtain ⟨w⟩ := model h
    exact local_certificate hd w
  let l := (v/8)/(b^2*Y)
  let g := 2/B^2*(L-H)
  let h := l*t-(2*b*l)^2/8*q
  have active : ∃ j, S.card * (max g h / 2) ≤ ∑ i ∈ S, ∫ a, (c j i a).G ∂(ν i) := by
    rcases le_total g h with h1|h1
    · exact ⟨true,by rw [max_eq_right h1]; exact testSum.ge⟩
    · exact ⟨false,by rw [max_eq_left h1]; exact gapSum.ge⟩
  obtain ⟨j,hj⟩ := active
  obtain ⟨hk,hc,i,his,ha,hb'⟩ := roster_information S hs ν (c j)
    (hi j) (hl j) (hg j) hB hb (by positivity : 0 < v/8) hY hd hgap hprior ht hq hj
  have he (a : A) := kernel_observables _ _ (same j i a)
  simp_rw [fun a => (he a).1] at ha
  simp_rw [fun a => (he a).2] at hb'
  exact ⟨hk,hc,i,his,ha,hb'⟩

end Dropout

#print axioms Dropout.word_physical
#print axioms Dropout.kernel_observables
#print axioms Dropout.auxiliary_bridge
