import Paper.GaussianThirdRows

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper

open Set

def gaussianThirdShown : Fin 4 → ℚ := ![0.256461,0.509927,1.000395,1.905356]
def gaussianPremiumShownLower : Fin 4 → ℚ := ![140.18802,137.88046,129.53441,107.24400]
def gaussianPremiumShownUpper : Fin 4 → ℚ := ![140.18804,137.88047,129.53443,107.24401]

theorem gaussianMomentValue_third_rounding (i : Fin 4) :
    |gaussianMomentValue (gaussianCertEpsilon i : ℝ) 3-(gaussianThirdShown i : ℝ)| <
      1/2000000 := by
  obtain ⟨hl,hu⟩ := gaussianMomentValue_third_mem_certified_box i
  have h₁ : (gaussianThirdShown i : ℝ)-1/2000000 <
      (gaussianCubicCenter i 3-gaussianCertRadius : ℚ) := by
    fin_cases i <;> norm_num [gaussianThirdShown,gaussianCubicCenter,gaussianCertRadius]
  have h₂ : ((gaussianCubicCenter i 3+gaussianCertRadius : ℚ) : ℝ) <
      (gaussianThirdShown i : ℝ)+1/2000000 := by
    fin_cases i <;> norm_num [gaussianThirdShown,gaussianCubicCenter,gaussianCertRadius]
  exact abs_lt.mpr ⟨by linarith only [h₁,hl],by linarith only [h₂,hu]⟩

theorem gaussianMomentPremium_mem_certified_interval (i : Fin 4) :
    100*((gaussianMomentValue (gaussianCertEpsilon i : ℝ) 1 /
      gaussianMomentValue (gaussianCertEpsilon i : ℝ) 3)^2-1) ∈
        Icc (gaussianPremiumShownLower i : ℝ) (gaussianPremiumShownUpper i : ℝ) := by
  let c := gaussianMomentValue (gaussianCertEpsilon i : ℝ) 1
  let m := gaussianMomentValue (gaussianCertEpsilon i : ℝ) 3
  let cL : ℚ := gaussianFirstCenter i-gaussianCertRadius
  let cU : ℚ := gaussianFirstCenter i+gaussianCertRadius
  let mL : ℚ := gaussianCubicCenter i 3-gaussianCertRadius
  let mU : ℚ := gaussianCubicCenter i 3+gaussianCertRadius
  have hcL : 0 ≤ (cL : ℝ) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel : 0 ≤ cL)
  have hmL : 0 < (mL : ℝ) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel : 0 < mL)
  have hc : c ∈ Icc ((cL : ℚ) : ℝ) ((cU : ℚ) : ℝ) := gaussianMomentValue_first_mem_certified_box i
  have hm : m ∈ Icc ((mL : ℚ) : ℝ) ((mU : ℚ) : ℝ) := gaussianMomentValue_third_mem_certified_box i
  have hc₀ : 0 ≤ c := hcL.trans hc.1
  have hm₀ : 0 < m := hmL.trans_le hm.1
  have hmU : 0 < (mU : ℝ) := hm₀.trans_le hm.2
  have hlo : (cL : ℝ)/(mU : ℝ) ≤ c/m :=
    (div_le_div_of_nonneg_right hc.1 hmU.le).trans (div_le_div_of_nonneg_left hc₀ hm₀ hm.2)
  have hhi : c/m ≤ (cU : ℝ)/(mL : ℝ) :=
    (div_le_div_of_nonneg_left hc₀ hmL hm.1).trans (div_le_div_of_nonneg_right hc.2 hmL.le)
  have hlow : (gaussianPremiumShownLower i : ℝ) ≤
      100*(((cL : ℝ)/(mU : ℝ))^2-1) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel :
      gaussianPremiumShownLower i ≤ 100*((cL/mU)^2-1))
  have hhigh : 100*(((cU : ℝ)/(mL : ℝ))^2-1) ≤ (gaussianPremiumShownUpper i : ℝ) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel :
      100*((cU/mL)^2-1) ≤ gaussianPremiumShownUpper i)
  have hL := pow_le_pow_left₀ (div_nonneg hcL hmU.le) hlo 2
  have hU := pow_le_pow_left₀ (div_nonneg hc₀ hm₀.le) hhi 2
  exact ⟨by linarith only [hL,hlow],by linarith only [hU,hhigh]⟩

/-- The four frozen C.2 rows, including both adjacent-order identities,
the six-place Gaussian constants, and the outward price intervals. -/
theorem gaussianMomentPriceTable (i : Fin 4) :
    let e : ℝ := gaussianCertEpsilon i
    let M (j : ℕ) := gaussianMomentValue e j
    M 1 = M 2 ∧ M 3 = M 4 ∧
      |M 1-(gaussianFirstShown i : ℝ)| < 1/2000000 ∧
      |M 3-(gaussianThirdShown i : ℝ)| < 1/2000000 ∧
      100*((M 1/M 3)^2-1) ∈ Icc (gaussianPremiumShownLower i : ℝ) (gaussianPremiumShownUpper i : ℝ) := by
  have he : 0 < (gaussianCertEpsilon i : ℝ) := by fin_cases i <;> norm_num [gaussianCertEpsilon]
  have hR := Real.one_lt_exp_iff.mpr he
  have h₁ := (gaussianMomentCapacity_adjacent_orders (k := 1) ⟨0,by decide +kernel⟩ hR).1
  have h₃ := (gaussianMomentCapacity_adjacent_orders (k := 3) ⟨1,by decide +kernel⟩ hR).1
  dsimp only
  refine ⟨?_,?_,gaussianMomentValue_first_rounding i,gaussianMomentValue_third_rounding i,
    gaussianMomentPremium_mem_certified_interval i⟩
  · simpa only [gaussianMomentValue_eq_capacity he.le] using h₁
  · simpa only [gaussianMomentValue_eq_capacity he.le] using h₃

end Paper

