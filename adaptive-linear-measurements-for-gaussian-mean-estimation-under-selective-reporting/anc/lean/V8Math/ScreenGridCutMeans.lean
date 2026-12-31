import V8Math.ScreenGridCutShape
import V8Math.OrderSample
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def runningIntegralMean (f : ℝ → ℝ) (t : ℝ) := (∫ x in (0:ℝ)..t, f x)/t

theorem runningIntegralMean_antitoneOn {f : ℝ → ℝ}
    (hf : AntitoneOn f (Icc 0 1))
    (hI : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → IntervalIntegrable f volume a b) :
    AntitoneOn (runningIntegralMean f) (Ioc 0 1) := by
  intro x hx y hy hxy
  have hx₁ : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy₁ : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hA := hI 0 x (by constructor <;> norm_num) hx₁
  have hB := hI x y hx₁ hy₁
  have hL := intervalIntegral.integral_mono_on hx.1.le intervalIntegrable_const hA
    (fun t ht => hf ⟨ht.1,ht.2.trans hx.2⟩ hx₁ ht.2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm x] at hL
  have hMean : f x ≤ runningIntegralMean f x := (le_div_iff₀ hx.1).2 hL
  have hU := intervalIntegral.integral_mono_on hxy hB intervalIntegrable_const
    (fun t ht => (hf hx₁ ⟨hx.1.le.trans ht.1,ht.2.trans hy.2⟩ ht.1).trans hMean)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hU
  have hSum := intervalIntegral.integral_add_adjacent_intervals hA hB
  have hxEq : (∫ t in (0:ℝ)..x, f t)=x*runningIntegralMean f x := by
    unfold runningIntegralMean
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hx.1.ne']
  apply (div_le_iff₀ hy.1).2
  rw [← hSum,hxEq]
  linarith only [hU]

def survivalMean (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  (∫ x in Ici t, f x ∂μ)/μ.real (Ici t)

theorem survivalMean_antitoneOn (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Antitone f) (hI : Integrable f μ) :
    AntitoneOn (survivalMean μ f) {t | 0 < μ.real (Ici t)} := by
  intro x hx y hy hxy
  have hD : Disjoint (Ico x y) (Ici y) :=
    Set.disjoint_left.mpr (fun z hz hu => hz.2.not_ge hu)
  have hU : Ico x y ∪ Ici y = Ici x := by
    ext z
    simp only [mem_union,mem_Ico,mem_Ici]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hxy.trans h
    · intro hz
      exact if h : z < y then Or.inl ⟨hz,h⟩ else Or.inr (not_lt.mp h)
  have hMass : μ.real (Ici x) = μ.real (Ico x y)+μ.real (Ici y) := by
    rw [← hU,measureReal_union hD measurableSet_Ici]
  have hSum : (∫ z in Ici x, f z ∂μ) =
      (∫ z in Ico x y, f z ∂μ)+(∫ z in Ici y, f z ∂μ) := by
    rw [← hU,setIntegral_union hD measurableSet_Ici hI.integrableOn hI.integrableOn]
  have hyb : survivalMean μ f y ≤ f y := by
    apply (div_le_iff₀ hy).2
    have h := setIntegral_mono_on hI.integrableOn integrableOn_const
      (measurableSet_Ici (a := y)) (fun z hz => hf hz)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at h
  have hComp : μ.real (Ico x y)*survivalMean μ f y ≤ ∫ z in Ico x y, f z ∂μ := by
    have h := setIntegral_mono_on integrableOn_const hI.integrableOn
      measurableSet_Ico (fun z hz => hyb.trans (hf hz.2.le))
    rwa [setIntegral_const,smul_eq_mul] at h
  have hyMean : μ.real (Ici y)*survivalMean μ f y = ∫ z in Ici y, f z ∂μ := by
    unfold survivalMean
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (show 0 < μ.real (Ici y) from hy).ne']
  apply (le_div_iff₀ hx).2
  rw [hMass,hSum,mul_comm,add_mul,hyMean]
  exact add_le_add_left hComp _

end ScreenGrid
end
end V8.RealModel