import RawDecision
open MeasureTheory ProbabilityTheory Matrix Real Finset InnerProductSpace Filter Topology
namespace Polar
noncomputable section
variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
local notation "V" => Ambient n
local notation "μG" => stdGaussian (Ambient n)

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem seed_bound (P : Strategy n k Ω) {a : ℝ}
    (h : ∀ w, (∫ x, gain (P.query w) k (P.choice w) x ∂ensemble n) ≤ dim n*a) :
    (∫ x, avg ν P x ∂ensemble n) ≤ a := by
  have hj : Integrable (Function.uncurry (payoff P)) (ν.prod (ensemble n)) :=
    ((sqrt_energy_int n).comp_snd (μ:=ν)).mono' (P.joint.div_const _).aestronglyMeasurable
      (ae_of_all _ fun z => payoff_bound P z.1 z.2)
  unfold avg
  rw [← integral_integral_swap (f:=payoff P) hj]
  have u (w : Ω) : (∫ x, payoff P w x ∂ensemble n) ≤ a := by
    unfold payoff
    rw [integral_div,div_le_iff₀ (dim_pos n),mul_comm]
    exact h w
  simpa using integral_mono hj.integral_prod_left (integrable_const a) u

theorem transfer_seed (P : Strategy n k Ω) (S : Set (Input n))
    {a : ℝ} (ua : (∫ x, avg ν P x ∂ensemble n) ≤ a) {c η : ℝ}
    (hc : c ∈ Set.Icc (0:ℝ) 1) (he : 0 < η) (hs : Exceptional S (η^2))
    (wins : ∀ x ∈ S, c * nucMean x ≤ avg ν P x) :
    c * (∫ x, nucMean x ∂ensemble n) ≤ a + 2*η := by
  obtain ⟨b,ib,hb,fail,small⟩ := hs
  have ia := (avg_ceiling ν P).1
  have h (x) : c*nucMean x ≤ avg ν P x + (η * energySq x + b x / η) := by
    by_cases hx : x ∈ S
    · exact (wins x hx).trans (le_add_of_nonneg_right
        (add_nonneg (mul_nonneg he.le (energy_pos _)) (div_nonneg (hb _) he.le)))
    have hn := (mul_le_of_le_one_left (nuc_bounds x).1 hc.2).trans (nuc_bounds x).2
    have ha := (abs_le.mp (avg_bound ν P x)).1
    have e : 2 * √(energySq x) ≤ η * energySq x + b x / η := by
      rw [← sub_le_iff_le_add',le_div_iff₀ he]
      nlinarith only [fail x hx,sq_nonneg (η*√(energySq x)-1),
        congrArg (fun y => η^2*y) (sq_sqrt (energy_pos x))]
    linarith
  have h1 := (energy_int n).const_mul η
  have h2 := ib.div_const η
  have h3 := integral_mono ((nuc_integrable n).const_mul c) (ia.add (h1.add h2)) h
  simp only [Pi.add_apply] at h3
  have h12 : Integrable (fun x => η*energySq x + b x/η) (ensemble n) := h1.add h2
  rw [integral_const_mul,integral_add ia h12,integral_add h1 h2,
    integral_const_mul,energy_one,integral_div] at h3
  have hb' : (∫ x, b x ∂ensemble n) / η ≤ η := (div_le_iff₀ he).mpr (by simpa [sq] using small)
  linarith only [h3,hb',ua]

end
end Polar

#print axioms Polar.seed_bound
#print axioms Polar.transfer_seed
