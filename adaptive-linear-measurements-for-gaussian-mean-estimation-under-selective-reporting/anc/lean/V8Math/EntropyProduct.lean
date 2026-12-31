import V8Math.EntropyTestLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
variable {I : Type} [Fintype I] {n : ℕ} {B : Fin n → I → ℝ}
    {f : I → ℝ → ℝ} {g : I → ℕ → ℝ → ℝ}

def independentWeight (f : I → ℝ → ℝ) (x : I → ℝ) := ∏ i, f i (x i)

theorem independentWeight_meas (mf : ∀ i, Measurable (f i)) : Measurable (independentWeight f) :=
  Finset.measurable_prod _ fun i _ => (mf i).comp (measurable_pi_apply i)

theorem independentWeight_nonneg (hf : ∀ i, EntropyWeight (f i)) (x : I → ℝ) :
    0 ≤ independentWeight f x := Finset.prod_nonneg fun i _ => (hf i).nonneg _

theorem independentWeight_one (hn : ∀ i, gMass (f i) = 1) :
    (∫ x, independentWeight f x ∂gaussianRows I) = 1 := by
  unfold independentWeight gaussianRows
  rw [integral_fintype_prod_eq_prod f]
  unfold gMass at hn
  simp only [hn,Finset.prod_const_one]

theorem independentWeight_int (hf : ∀ i, EntropyWeight (f i)) :
    Integrable (independentWeight f) (gaussianRows I) :=
  Integrable.fintype_prod (fun i => (hf i).integrable)

theorem independentWeight_ae (he : ∀ i, EntropyLimit (g i) (f i)) :
    ∀ᵐ x ∂gaussianRows I, Tendsto (fun k => independentWeight (fun i => g i k) x)
      atTop (𝓝 (independentWeight f x)) := by
  have h : ∀ᵐ x ∂gaussianRows I, ∀ i, Tendsto (fun k => g i k (x i)) atTop (𝓝 (f i (x i))) :=
    ae_all_iff.mpr fun i => (gaussianCoord i).quasiMeasurePreserving.ae (he i).value
  filter_upwards [h] with x hx
  exact tendsto_finsetProd (f := fun i k => g i k (x i)) _ fun i _ => hx i

def TestComparison (B : Fin n → I → ℝ) (f : I → ℝ → ℝ) :=
  ∀ z : (Fin n → ℝ) → ℝ, Measurable z → UniformBound z →
    (∫ x, independentWeight f x*z (observeRows B x) ∂gaussianRows I) ≤
      (∑ i, leverage B i*gEnt (f i))+(∑ i, gFirst (f i)^2)/2+
      (∫ y, Real.exp (z y) ∂gaussianRows (Fin n))-1

theorem testComparison_limit (hf : ∀ i, EntropyWeight (f i)) (hn : ∀ i, gMass (f i) = 1)
    (hg : ∀ i k, EntropyWeight (g i k)) (hm : ∀ i k, gMass (g i k) = 1)
    (he : ∀ i, EntropyLimit (g i) (f i)) (ht : ∀ k, TestComparison B (fun i => g i k)) :
    TestComparison B f := by
  intro z mz bz
  have h₁ := normalized_test_limit
    (F := fun k => independentWeight (fun i => g i k))
    (independentWeight_int hf) (independentWeight_nonneg hf) (independentWeight_one hn)
    (fun k => independentWeight_int (fun i => hg i k))
    (fun k => independentWeight_nonneg (fun i => hg i k))
    (fun k => independentWeight_one (fun i => hm i k))
    (independentWeight_ae he) (mz.comp (observeRows_meas B)) (bz.comp _)
  have h₂ := tendsto_finsetSum (f := fun i k => leverage B i*gEnt (g i k)) Finset.univ
    (fun i _ => (he i).entropy.const_mul (leverage B i))
  have h₃ := tendsto_finsetSum (f := fun i k => gFirst (g i k)^2) Finset.univ
    (fun i _ => (he i).first.pow 2)
  exact le_of_tendsto_of_tendsto' h₁ (((h₂.add (h₃.div_const 2)).add_const _).sub_const 1)
    (fun k => ht k z mz bz)

theorem testComparison_bounded (ho : OrthoRows B)
    (hf : ∀ i, EntropyWeight (f i)) (hn : ∀ i, gMass (f i) = 1)
    (hb : ∀ i, UniformBound (f i)) : TestComparison B f := by
  choose u hm he using fun i => (hf i).smooth_sequence (hn i) (hb i)
  exact testComparison_limit hf hn (fun i k => (u i k).weight) hm he
    (fun k _ mz bz => ou_project_test (u := fun i => u i k) ho (fun i => hm i k) mz bz)

theorem testComparison (ho : OrthoRows B)
    (hf : ∀ i, EntropyWeight (f i)) (hn : ∀ i, gMass (f i) = 1) : TestComparison B f := by
  choose g hg hm hb he using fun i => (hf i).clip_sequence (hn i)
  exact testComparison_limit hf hn hg hm he (fun k => testComparison_bounded ho
    (fun i => hg i k) (fun i => hm i k) (fun i => hb i k))

end
end V8.RealModel
