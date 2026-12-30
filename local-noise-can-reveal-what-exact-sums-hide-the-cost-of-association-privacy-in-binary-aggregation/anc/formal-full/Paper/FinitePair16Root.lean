import Paper.FiniteFrontierCertificate
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace Paper

namespace FinitePair16

def gainLo : ℝ := 0.368933337675796
def gainHi : ℝ := 0.36893333767579681

noncomputable def firstFree (g : ℝ) : ℝ := 4368 * (3/8 - g)
noncomputable def secondFree (g : ℝ) : ℝ := 4368 * (1/12 - g^2)

noncomputable def firstRest (g R : ℝ) : ℝ := 65536*g - (R-1)*(1365-2517*g)
noncomputable def secondRest (g R : ℝ) : ℝ := 65536*g^2 - (R-1)*(637-2517*g^2)

private noncomputable def residual (g R : ℝ) : ℝ :=
  secondFree g * firstRest g R - firstFree g * secondRest g R

private theorem expFour_simple : (54.59815 : ℝ) ≤ Real.exp 4 ∧ Real.exp 4 ≤ 54.598151 := by
  exact ⟨(by norm_num : (54.59815 : ℝ) ≤ (2.71828182845904523534 : ℝ)^4).trans
    frontier_expFour_lower, frontier_expFour_upper.trans (by norm_num)⟩

private theorem residual_lo : 0 ≤ residual gainLo (Real.exp 4) := by
  have h₀ := frontier_expFour_lower
  have h₁ := frontier_expFour_upper
  norm_num [residual, gainLo, firstFree, secondFree, firstRest, secondRest]
  nlinarith only [h₀,h₁]

private theorem residual_hi : residual gainHi (Real.exp 4) ≤ 0 := by
  have h₀ := frontier_expFour_lower
  have h₁ := frontier_expFour_upper
  norm_num [residual, gainHi, firstFree, secondFree, firstRest, secondRest]
  nlinarith only [h₀,h₁]

private theorem root_exists :
    ∃ g ∈ Set.Icc gainLo gainHi, residual g (Real.exp 4) = 0 := by
  have hc : Continuous (fun g : ℝ => residual g (Real.exp 4)) := by
    unfold residual firstFree secondFree firstRest secondRest
    fun_prop
  exact intermediate_value_Icc' (by norm_num [gainLo,gainHi]) hc.continuousOn
    ⟨residual_hi,residual_lo⟩

/-- The fractional layer weight at the exact solution of the two moment equations. -/
theorem root_and_weight :
    ∃ g ∈ Set.Icc gainLo gainHi, ∃ x ∈ Set.Icc (1 : ℝ) (Real.exp 4),
      (x-1)*firstFree g = firstRest g (Real.exp 4) ∧
        (x-1)*secondFree g = secondRest g (Real.exp 4) := by
  obtain ⟨g,hg,hr⟩ := root_exists
  obtain ⟨hR₀,hR₁⟩ := expFour_simple
  have hg₀ : (0.368933337675796 : ℝ) ≤ g := hg.1
  have hg₁ : g ≤ (0.36893333767579681 : ℝ) := hg.2
  have ha : (26.49 : ℝ) ≤ firstFree g := by
    unfold firstFree
    linarith only [hg₁]
  have ha' : 0 < firstFree g := (by norm_num : (0 : ℝ) < 26.49).trans_le ha
  have hbLow : (788.44 : ℝ) ≤ firstRest g (Real.exp 4) := by
    have hx : (0 : ℝ) ≤ 1365 - 2517 * g := by linarith only [hg₁]
    have hmul := mul_le_mul (sub_le_sub_right hR₁ 1)
      (show 1365-2517*g ≤ 1365-2517*0.368933337675796 by linarith only [hg₀])
      hx (by norm_num : 0 ≤ (54.598151 : ℝ)-1)
    unfold firstRest
    linarith only [hmul,hg₀]
  have hbHigh : firstRest g (Real.exp 4) ≤ 788.49 := by
    have hx : (0 : ℝ) ≤ 1365 - 2517 * 0.36893333767579681 := by norm_num
    have hmul := mul_le_mul (sub_le_sub_right hR₀ 1)
      (show 1365-2517*0.36893333767579681 ≤ 1365-2517*g by linarith only [hg₁]) hx
      (by linarith only [hR₀] : 0 ≤ Real.exp 4 - 1)
    unfold firstRest
    linarith only [hmul,hg₁]
  let x := 1 + firstRest g (Real.exp 4) / firstFree g
  have hx₀ : 1 ≤ x := le_add_of_nonneg_right (div_nonneg ((by norm_num : (0 : ℝ) ≤ 788.44).trans hbLow) ha'.le)
  have hx₁ : x ≤ Real.exp 4 := by
    have h : firstRest g (Real.exp 4) / firstFree g ≤ 30 := by
      apply (div_le_iff₀ ha').2
      linarith only [hbHigh,ha]
    dsimp only [x]
    linarith only [h,hR₀]
  refine ⟨g,hg,x,⟨hx₀,hx₁⟩,?_ ,?_⟩
  · dsimp only [x]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ ha'.ne']
  · dsimp only [x]
    rw [add_sub_cancel_left]
    field_simp
    unfold residual at hr
    nlinarith only [hr]

end FinitePair16

end Paper

