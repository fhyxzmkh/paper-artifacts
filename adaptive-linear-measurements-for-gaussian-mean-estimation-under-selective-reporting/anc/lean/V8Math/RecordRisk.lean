import V8Math.CommonMass
import V8Math.LinearPlan

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X]

/-- A fixed observation law, with an optional independent seed at decoding.
    Clipping is without loss on the parameter interval by clipLocation_sq. -/
def recordLosses (R : Measure ℝ → Measure X) (S : ℝ → Measure ℝ → Prop)
    (a : QuerySeed) (δ : X × a.space → ℝ) : Set ℝ :=
  {r | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ P : Measure ℝ, S μ P ∧
    r = ∫ z, (clipLocation (δ z)-μ)^2 ∂(R P).prod a.law}

def recordMinimax (R : Measure ℝ → Measure X) (S : ℝ → Measure ℝ → Prop) :=
  sInf {r | ∃ (a : QuerySeed) (δ : X × a.space → ℝ), Measurable δ ∧
    r = sSup (recordLosses R S a δ)}

theorem record_upper {R : Measure ℝ → Measure X} {S : ℝ → Measure ℝ → Prop}
    (hr : ∀ μ P, S μ P → IsProbabilityMeasure (R P))
    (a : QuerySeed) {δ : X × a.space → ℝ} (md : Measurable δ) :
    BddAbove (recordLosses R S a δ) := by
  refine ⟨4,?_⟩
  rintro _ ⟨μ,hμ,P,hp,rfl⟩
  let _ := hr μ P hp
  have hδ : Measurable (fun z => clipLocation (δ z)) :=
    measurable_const.max (md.min measurable_const)
  have h : MemLp (fun z => clipLocation (δ z)) 2 ((R P).prod a.law) :=
    MemLp.of_bound hδ.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr (clipLocation_mem _))
  have hi : Integrable (fun z => (clipLocation (δ z)-μ)^2) ((R P).prod a.law) :=
    (h.sub (memLp_const _)).integrable_sq
  have hb (z : X × a.space) : (clipLocation (δ z)-μ)^2 ≤ 4 := by
    have hh := clipLocation_mem (δ z)
    nlinarith [hh.1,hh.2,hμ.1,hμ.2]
  have ha := integral_mono hi (integrable_const 4) hb
  rwa [integral_const,probReal_univ,one_smul] at ha

theorem record_pair_lower {R : Measure ℝ → Measure X} {S : ℝ → Measure ℝ → Prop}
    {u c : ℝ} {P Q : Measure ℝ}
    (hr : ∀ μ P, S μ P → IsProbabilityMeasure (R P)) (hu : u ∈ Icc (-1:ℝ) 1)
    (hp : S u P) (hq : S (-u) Q) (h : CommonMass (R P) (R Q) c) :
    u^2*c ≤ recordMinimax R S := by
  let _ := hr u P hp
  let _ := hr (-u) Q hq
  have hn : -u ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  unfold recordMinimax
  refine le_csInf ⟨_,noSeed,fun _ => 0,measurable_const,rfl⟩ ?_
  rintro _ ⟨a,δ,md,rfl⟩
  have hb := record_upper hr a md
  have hδ : Measurable (fun z => clipLocation (δ z)) :=
    measurable_const.max (md.min measurable_const)
  have he := (h.prod a.law).bounded_risk u hδ (fun _ => clipLocation_mem _)
  have ha : (∫ z, (clipLocation (δ z)-u)^2 ∂(R P).prod a.law) ≤
      sSup (recordLosses R S a δ) := le_csSup hb ⟨u,hu,P,hp,rfl⟩
  have hd : (∫ z, (clipLocation (δ z)- -u)^2 ∂(R Q).prod a.law) ≤
      sSup (recordLosses R S a δ) := le_csSup hb ⟨-u,hn,Q,hq,rfl⟩
  simp only [sub_neg_eq_add] at hd
  linarith only [ha,hd,he]

end
end V8.RealModel
