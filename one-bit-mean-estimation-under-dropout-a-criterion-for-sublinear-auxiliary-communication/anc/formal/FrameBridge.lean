import FrameScores
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2200000

structure Packet (ι U Y X : Type*) [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace X] (B b l : ℝ) where
  w : PosteriorFrame ι U Y
  k : PhysicalKernel (Y × (ι → U)) X
  law : k.law = frameLaw w
  bounds : FrameBounds w B b
  len : wordLengthFinite k
  hf : ∀ j, Payable k (firstTerm w j)
  hg : ∀ j, Payable k (secondTerm w j)
  meas : ∀ j m, Measurable (candidate w B b l j m)

variable {ι U Y X A : Type*} [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace X] [MeasurableSpace A] {B b l : ℝ}

def makeSlice (p : Packet ι U Y X B b l) (hB : 0 < B) (j : Bool) :
    PublicSlice (Y × (ι → U)) := by
  let _ : IsProbabilityMeasure p.k.law := by rw [p.law]; exact frame_probability p.w
  exact channelSlice p.k p.len (p.hf j) (p.hg j) (rateA B l j) (rateB B b l j)
    (fun m => by rw [p.law]; exact frame_mgf p.w B b l hB p.bounds j m (p.meas j m))

theorem shared_packet (p : Packet ι U Y X B b l) (hB : 0 < B) (j : Bool) :
    usesKernel (makeSlice p hB j) p.k := ⟨rfl,fun _ _ => rfl⟩

variable {N : Type} (S : Finset N) (ν : N → Measure A)
  (p : N → A → Packet ι U Y X B b l)

def entry (j : Bool) (i : N) (a : A) :=
  valueAt (p i a).k (firstTerm (p i a).w j)

def debit (j : Bool) (i : N) (a : A) :=
  valueAt (p i a).k (secondTerm (p i a).w j)

/-- Twice a masked unconditional mean. Only the outer prior is fair. -/
def branchTotal (f : N → A → ℝ) :=
  (2 / (S.card:ℝ)) * ∑ i ∈ S, ∫ a, f i a ∂ν i

theorem score_total (hs : S.Nonempty) (hB : 0 < B) (j : Bool)
    (hf : ∀ i ∈ S, Integrable (entry p j i) (ν i))
    (hg : ∀ i ∈ S, Integrable (debit p j i) (ν i)) :
    (∑ i ∈ S, ∫ a, (makeSlice (p i a) hB j).G ∂ν i) =
      (S.card:ℝ) * ((rateA B l j * branchTotal S ν (entry p j) -
        rateB B b l j * branchTotal S ν (debit p j))/2) := by
  have he (i : N) (hi : i ∈ S) :
      (∫ a, (makeSlice (p i a) hB j).G ∂ν i) =
      rateA B l j * (∫ a, entry p j i a ∂ν i) -
        rateB B b l j * (∫ a, debit p j i a ∂ν i) := by
    change (∫ a, rateA B l j * entry p j i a - rateB B b l j * debit p j i a ∂ν i) = _
    rw [integral_sub ((hf i hi).const_mul _) ((hg i hi).const_mul _),
      integral_const_mul,integral_const_mul]
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold branchTotal
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,← mul_sum]
  field_simp

variable {Ξ Γ Ε : Type*} [MeasurableSpace Ξ] [MeasurableSpace Γ] [MeasurableSpace Ε]

theorem frame_information (hs : S.Nonempty) [∀ i, IsProbabilityMeasure (ν i)]
    {v R Y₀ C D K Cw b₀ : ℝ} {J F : ℕ}
    (family : N → A → Packet ι U Y X B b ((v/8)/(b^2*Y₀)))
    (hi : ∀ i ∈ S, Integrable (fun a => physicalInfo (family i a).k) (ν i))
    (hl : ∀ i ∈ S, Integrable (fun a => physicalLength (family i a).k) (ν i))
    (hf : ∀ j i, i ∈ S → Integrable (entry family j i) (ν i))
    (hg : ∀ j i, i ∈ S → Integrable (debit family j i) (ν i))
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hY : 0 < Y₀)
    (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hgap : D/48 ≤ branchTotal S ν (entry family false))
    (hprior : branchTotal S ν (debit family false) ≤ C * Fintype.card ι)
    (hq : branchTotal S ν (debit family true) ≤ Y₀ * Fintype.card ι)
    (localLaw : Measure Ξ) (windows : Measure Γ) (reference : Measure Ε) [SFinite reference]
    (model : D ≤ 48*(C+1)*Fintype.card ι →
      Nonempty (V3Experiment localLaw windows reference v R Y₀ K Cw b₀ (Fintype.card ι)
        (branchTotal S ν (entry family true)) J F)) :
    let k := gainRate B b (v/8) Y₀
    0 < k ∧ 0 < lengthRate k ∧ ∃ i ∈ S,
      k / Real.log 2 * Fintype.card ι ≤
        (∫ a, physicalInfo (family i a).k ∂ν i) / Real.log 2 ∧
      lengthRate k * Fintype.card ι ≤ ∫ a, physicalLength (family i a).k ∂ν i := by
  let c := fun j i a => makeSlice (family i a) hB j
  have hin (j : Bool) (i : N) (his : i ∈ S) :
      Integrable (fun a => infoNats (c j i a)) (ν i) := by
    simp_rw [show ∀ a, infoNats (c j i a) = physicalInfo (family i a).k from
      fun a => (kernel_observables _ _ (shared_packet (family i a) hB j)).1]
    exact hi i his
  refine auxiliary_bridge S hs ν (fun i a => (family i a).k) c
    (fun j i a => shared_packet (family i a) hB j) hin (fun _ i => hl i)
    (fun j i h => ((hf j i h).const_mul (rateA B ((v/8)/(b^2*Y₀)) j)).sub
      ((hg j i h).const_mul (rateB B b ((v/8)/(b^2*Y₀)) j)))
    hB hb hv hY hd hgap hprior hq localLaw windows reference model ?_ ?_
  · rw [mul_sub]
    exact score_total S ν family hs hB false (hf false) (hg false)
  · exact score_total S ν family hs hB true (hf true) (hg true)

end Dropout

#print axioms Dropout.shared_packet
#print axioms Dropout.score_total
#print axioms Dropout.frame_information
