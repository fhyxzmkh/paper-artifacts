import V8Math.WitnessSites

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

def leftMass := 1.5*Q 1.5
def rightMass := 0.5*Q 1.7
def outside := leftMass+rightMass
def inside := 1-Q (1.2/witnessSD)-Q (2/witnessSD)
def factor := (1-outside)/inside
def tailFirst := 0.3*outside-1.5*phi 1.5+0.5*phi 1.7
def tailSecond := (1+0.3^2)*outside+1.5*(1.2-0.3)*phi 1.5+0.5*(2+0.3)*phi 1.7
def normalDiff := phi (1.2/witnessSD)-phi (2/witnessSD)
def bias := tailFirst+factor*witnessSD*normalDiff
def logShape (x : ℝ) := (x-0.3)^2/2-x^2/(2*0.93)
def ratio (x : ℝ) := factor/witnessSD*Real.exp (logShape x)
def divergence :=
  (1-outside)*Real.log factor+leftMass*Real.log 1.5+rightMass*Real.log 0.5+
  (1/2)*outside*(Real.log 0.93-0.3^2)+0.3*tailFirst+(1/2)*(1/0.93-1)*tailSecond-
  bias^2/(2*0.93)

theorem left_bounds : 0.1002108017 < leftMass ∧ leftMass < 0.1002108022 := by
  unfold leftMass
  obtain ⟨hl,hu⟩ := gaussian_site15.2.2
  constructor <;> linarith

theorem right_bounds : 0.0222827313 < rightMass ∧ rightMass < 0.0222827315 := by
  unfold rightMass
  obtain ⟨hl,hu⟩ := gaussian_site17.2.2
  constructor <;> linarith

theorem outside_bounds : 0.1224935330 < outside ∧ outside < 0.1224935337 := by
  unfold outside
  constructor <;> linarith [left_bounds.1,left_bounds.2,right_bounds.1,right_bounds.2]

theorem inside_bounds : 0.8742690041 < inside ∧ inside < 0.8742690047 := by
  unfold inside
  obtain ⟨h₁,h₂⟩ := gaussian_siteA.2.2
  obtain ⟨h₃,h₄⟩ := gaussian_siteB.2.2
  constructor <;> linarith

theorem factor_bounds : 1.003703049 < factor ∧ factor < 1.003703052 := by
  have hi : 0 < inside := by linarith [inside_bounds.1]
  rw [factor,lt_div_iff₀ hi,div_lt_iff₀ hi]
  constructor <;> linarith [inside_bounds.1,inside_bounds.2,outside_bounds.1,outside_bounds.2]

theorem tailFirst_bounds : -0.110503796 < tailFirst ∧ tailFirst < -0.110503794 := by
  unfold tailFirst
  obtain ⟨ha,hb,_⟩ := gaussian_site15
  obtain ⟨hc,hd,_⟩ := gaussian_site17
  constructor <;> linarith [outside_bounds.1,outside_bounds.2]

theorem tailSecond_bounds : 0.4165231 < tailSecond ∧ tailSecond < 0.4165232 := by
  unfold tailSecond
  obtain ⟨ha,hb,_⟩ := gaussian_site15
  obtain ⟨hc,hd,_⟩ := gaussian_site17
  constructor <;> linarith [outside_bounds.1,outside_bounds.2]

theorem normalDiff_bounds : 0.1374970195 < normalDiff ∧ normalDiff < 0.1374970201 := by
  unfold normalDiff
  obtain ⟨ha,hb,_⟩ := gaussian_siteA
  obtain ⟨hc,hd,_⟩ := gaussian_siteB
  constructor <;> linarith

theorem bias_bounds : 0.0225845 < bias ∧ bias < 0.0225846 := by
  obtain ⟨h₁,h₂⟩ := factor_bounds
  obtain ⟨h₃,h₄⟩ := witnessSD_bounds
  obtain ⟨h₅,h₆⟩ := normalDiff_bounds
  have hp : 0 < factor := by linarith
  have hq : 0 < witnessSD := by linarith
  have hr : 0 < normalDiff := by linarith
  have hl : 1.003703049*0.96436507609929*0.1374970195 ≤ factor*witnessSD*normalDiff := by gcongr
  have hu : factor*witnessSD*normalDiff ≤ 1.003703052*0.96436507609930*0.1374970201 := by gcongr
  unfold bias
  constructor <;> linarith [tailFirst_bounds.1,tailFirst_bounds.2]

end ThreePiece

end
end V8.RealModel
