import V8Math.ProjectedFixedArithmetic
import V8Math.ProjectedCentralFlux
import V8Math.BridgeTailSpeed
import V8Math.ProjectedMomentEnvelopes
import V8Math.ProjectedVelocityBound


open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 410000

namespace V8.RealModel.TailBridge
noncomputable section

theorem projected_right_mass_eq (b : TailBridge) {x : ℝ} (hx : b.t ≤ x) :
    b.rightMass 1 x = b.c*phi b.t*Q (x-b.h)/phi (b.t-b.h) := by
  have hphi : phi (b.t-b.h) ≠ 0 := (phi_pos _).ne'
  have he := b.tilt_pdf 1 b.t
  rw [one_mul] at he
  rw [b.mass_cut 1 hx,b.weight_right 1 hx,(b.front x hx).D_zero]
  change exp (1*(b.h*(x-b.t)))*
    (b.c*(exp (-(1*b.h)*x+(1*b.h)^2/2)*Q (x-1*b.h))) = _
  simp only [one_mul]
  have hExp : exp (b.h*(x-b.t))*exp (-b.h*x+b.h^2/2) = exp (-b.h*b.t+b.h^2/2) := by
    rw [← exp_add]
    congr 1
    ring
  have hQuot : exp (-b.h*b.t+b.h^2/2) = phi b.t/phi (b.t-b.h) := (eq_div_iff hphi).mpr he
  calc
    _ = b.c*Q (x-b.h)*(exp (b.h*(x-b.t))*exp (-b.h*x+b.h^2/2)) := by ring
    _ = _ := by rw [hExp,hQuot]; ring

private theorem projected_tent_integral_segment (b : TailBridge) (j k : ℕ) (hk : k ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ b.t) :
    (∫ x in Ioi u, x^j*b.tent x^k*phi x) =
      ∫ x in u..b.t, x^j*(1-x/b.t)^k*phi x := by
  let F (x : ℝ) := x^j*b.tent x^k*phi x
  have hi : Integrable F := by
    have h := gaussian_integrable_density (b.tent_integrable j k)
    refine h.mono' (((continuous_id.pow j).mul (b.tent_cont.pow k)).mul phi_cont).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (b.tent_ge x),
        abs_of_nonneg (phi_pos x).le,le_refl]
  have hSplit := setIntegral_union
    (Ioc_disjoint_Ioi le_rfl : Disjoint (Ioc u b.t) (Ioi b.t))
    measurableSet_Ioi hi.integrableOn hi.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hut] at hSplit
  have hZero : (∫ x in Ioi b.t, F x) = 0 := by
    calc
      _ = ∫ x in Ioi b.t, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        have h := (mem_Ioi.mp hx).le.trans (le_abs_self x)
        simp only [F,b.tent_outside h,zero_pow hk,mul_zero,zero_mul]
      _ = _ := by simp
  rw [hZero,add_zero] at hSplit
  rw [hSplit,intervalIntegral.integral_of_le hut]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx₀ := hu.trans hx.1.le
  have hxt : |x| ≤ b.t := by simpa only [abs_of_nonneg hx₀] using hx.2
  simp only [F,b.tent_inside hxt,abs_of_nonneg hx₀]

private theorem projected_central_segment (j : ℕ) (u t : ℝ) :
    (∫ x in u..t, x^j*phi x) = projectedCentralMoment j t-projectedCentralMoment j u := by
  have hC : Continuous (fun x : ℝ => x^j*phi x) := (continuous_id.pow _).mul phi_cont
  exact (intervalIntegral.integral_interval_sub_left (hC.intervalIntegrable 0 t)
    (hC.intervalIntegrable 0 u)).symm

theorem projected_tent_first_segment (b : TailBridge) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ b.t) :
    (∫ x in Ioi u, x^j*b.tent x*phi x) =
      (projectedCentralMoment j b.t-projectedCentralMoment j u) -
        (projectedCentralMoment (j+1) b.t-projectedCentralMoment (j+1) u)/b.t := by
  have h := b.projected_tent_integral_segment j 1 (by decide) hu hut
  simp only [pow_one] at h
  rw [h]
  have he (x : ℝ) : x^j*(1-x/b.t)*phi x =
      x^j*phi x-(1/b.t)*(x^(j+1)*phi x) := by rw [pow_succ]; ring
  simp_rw [he]
  have hC (i : ℕ) : Continuous (fun x : ℝ => x^i*phi x) := (continuous_id.pow _).mul phi_cont
  rw [intervalIntegral.integral_sub ((hC j).intervalIntegrable _ _)
    (((hC (j+1)).const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    projected_central_segment,projected_central_segment]
  ring

theorem projected_J_zero_eq (b : TailBridge) {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ b.t) :
    b.J0 u = (projectedCentralMoment 0 b.t-projectedCentralMoment 0 u) -
      (projectedCentralMoment 1 b.t-projectedCentralMoment 1 u)/b.t := by
  simpa only [J0,pow_zero,one_mul,std_upper] using b.projected_tent_first_segment 0 hu hut

theorem projected_J_one_eq (b : TailBridge) {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ b.t) :
    b.J1 u = (projectedCentralMoment 1 b.t-projectedCentralMoment 1 u) -
      (projectedCentralMoment 2 b.t-projectedCentralMoment 2 u)/b.t := by
  simpa only [J1,pow_one,std_upper] using b.projected_tent_first_segment 1 hu hut

theorem projected_B_eq (b : TailBridge) (j : ℕ) :
    b.B j = 2*b.c*(projectedCentralMoment j b.t-projectedCentralMoment (j+1) b.t/b.t) := by
  let F (x : ℝ) := |x|^j*b.tent x*phi x
  have hF : Integrable F := gaussian_integrable_density (b.tent_int j)
  have hEven (x : ℝ) : F (-x) = F x := by simp only [F,abs_neg,b.tent_neg,phi_eq,neg_sq]
  have hPos : (∫ x in Ioi (0:ℝ), F x) = ∫ x in Ioi (0:ℝ), x^j*b.tent x*phi x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [F,abs_of_pos (mem_Ioi.mp hx)]
  unfold B
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  change b.c*(∫ x, F x) = _
  rw [pair_split hF]
  simp only [hEven]
  rw [hPos,b.projected_tent_first_segment j le_rfl b.tp.le]
  simp only [projectedCentralMoment,intervalIntegral.integral_same,sub_zero]
  ring

theorem projected_C_eq (b : TailBridge) :
    b.C = 2*b.c*(projectedCentralMoment 2 b.t-2*projectedCentralMoment 3 b.t/b.t+
      projectedCentralMoment 4 b.t/b.t^2) := by
  rw [b.projected_tent_square_half,b.projected_tent_integral_segment 2 2 (by decide) le_rfl b.tp.le]
  have he (x : ℝ) : x^2*(1-x/b.t)^2*phi x =
      x^2*phi x-(2/b.t)*(x^3*phi x)+(1/b.t^2)*(x^4*phi x) := by ring
  simp_rw [he]
  have hC (i : ℕ) : Continuous (fun x : ℝ => x^i*phi x) := (continuous_id.pow _).mul phi_cont
  have hX : IntervalIntegrable (fun x : ℝ => x^2*phi x-(2/b.t)*(x^3*phi x)) volume 0 b.t :=
    ((hC 2).sub ((hC 3).const_mul (2/b.t))).intervalIntegrable 0 b.t
  have hY : IntervalIntegrable (fun x : ℝ => (1/b.t^2)*(x^4*phi x)) volume 0 b.t :=
    ((hC 4).const_mul _).intervalIntegrable 0 b.t
  rw [intervalIntegral.integral_add hX hY,
    intervalIntegral.integral_sub ((hC 2).intervalIntegrable _ _) (((hC 3).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold projectedCentralMoment
  ring

end
end V8.RealModel.TailBridge


set_option autoImplicit false
set_option maxRecDepth 50000

namespace V8.RealModel.QuadCheck

def fixedBoxSum (n : ℕ) (f : ℕ → Box) : Box :=
  (List.range n).foldl (fun acc i => acc+f i) 0

def inverseGaussianAt (x : Box) : Box :=
  let u := (x.power 2).divNat 2
  let series := fixedBoxSum 73 fun j => (u.power j).divNat (Nat.factorial j*(2*j+1))
  let p := (x*series).div (pdf 0)
  ⟨p.lo,p.hi+10^72⟩

def fixedCentralFluxAt (t c D K U P x : Box) : Box :=
  let m (j : ℕ) := fixedCentralMoment t j-fixedCentralMoment x j
  let J₀ := m 0-(m 1).div t
  let J₁ := m 1-(m 2).div t
  P.maximum (c*(D*J₀+K*J₁)-U)

def fixedTailMassAt (t c h x : Box) : Box :=
  (c*pdf t*tail (x-h)).div (pdf (t-h))

def fixedSpeedAt (t h x : Box) : Box :=
  h*(1-(t-h)*(tail (x-h)).div (pdf (x-h)))

def fixedVelocityAt (t c h D K U P : Box) : Box :=
  let node (i : ℕ) := if i < 6 then frac i 4 else t
  let tailNode (i : ℕ) := t+frac i 32
  let center := fixedBoxSum 6 fun i =>
    (fixedCentralFluxAt t c D K U P (node i)).power 2*
      (inverseGaussianAt (node (i+1))-inverseGaussianAt (node i))
  let right := fixedBoxSum 96 fun i =>
    (fixedSpeedAt t h (tailNode (i+1))).power 2 *
      (fixedTailMassAt t c h (tailNode i)-fixedTailMassAt t c h (tailNode (i+1)))
  (2:Box).div c*center+2*right+2*h.power 2*fixedTailMassAt t c h (t+3)

structure FixedRowBoxes where
  cutoff : Box
  priorWeight : Box
  centerSlack : Box
  spatialSlack : Box
  fluxSlack : Box
  scoreRadius : Box
  lowerInformation : Box
  curvatureRatio : Box
  curvatureGap : Box
  affinityLower : Box
  coordinateBracket : Box
  bayesLower : Box
  error : Box
  riskLower : Box

/-- The integer evaluator uses the same central cells and tail cells as the F.1 certificate. -/
def fixedRowEvaluate (m H : ℕ) : FixedRowBoxes :=
  let h := frac H 100000
  let t := fixedPriorCutoff h
  let c := fixedPriorWeight h
  let B (j : ℕ) := fixedTentMoment t c j
  let C := fixedTentSquare t c
  let T (j : ℕ) := fixedTiltMoment h t c 0 j
  let P (j : ℕ) := fixedTiltMoment h t c 1 j
  let U (j : ℕ) := fixedTiltMoment h t c (-1) j
  let A := P 0+U 0
  let Bstar := P 1-U 1
  let D := Bstar.div (B 0)
  let d := (1-c*(1-2*tail t)-A).div (B 0)
  let k := (h*A).div (B 2)
  let K := (h*(A+Bstar)).div (B 2)
  let Kmin := (2*h*T 0).div (B 2)
  let eta := (d+D).div t+k
  let z := (k*t).divNat 4
  let q := 1-z.power 2
  let s := D+(K*t).divNat 4
  let e := D+((K-k)*t).divNat 4+z*(D+z)+(z.power 3).div q
  let Imin := 2*T 2
  let Imax := P 2+U 2+D.power 2*B 0+2*D*K*B 1+K.power 2*C
  let I3 := P 3-U 3+s.power 3
  let I4 := P 4+U 4+s.power 4
  let y := Box.whole m*(Bstar+(k.power 2*C).div q)
  let a1 := h*Bstar+eta*(D*B 0+K*B 1)
  let a2 := (t+h)*Imax+(P 3+U 3).div h
  let X := (D*B 2+t.power 2*Bstar+(2*t*(P 2-U 2)).div h+
    (P 3-U 3).div (h.power 2)).divNat 2
  let V := fixedVelocityAt t c h D K (U 1) (P 1)
  let W := (2-c+h.power 2)*V+(h*V.sqrt+X).power 2
  let Z := y+I3.div Imin+frac 3 2*(Box.whole m*Imax+(I4+2*y*I3).div Imin+y.power 2)
  let cExp := (pdf ((2*Z).sqrt)).div (pdf 0)
  let gap := Imin*cExp-frac 32 27*W
  let b0 := frac 64 27*a1+10*a2
  let b1 := 10*a1+46*a2
  let error := b0*(Box.whole m*V).sqrt+
    (b1.power 2*Box.whole m*V*Imax).div (4*gap)+frac 32 27*Box.whole m*e.power 2
  let alpha := 1-A+2*T 0-(k.power 2*C).div (2-z.power 2)
  let z1 := (2*T 2+(k.power 2*C).div (q.power 2)).div alpha
  let z2 := (2*T 4+(z.power 4).div (q.power 4)).div alpha
  let z3 := (2*T 6+(z.power 6).div (q.power 6)).div alpha
  let U₂ := Box.whole m*z1
  let L₄ := 2*Box.whole m*T 4+3*Box.whole m*Box.whole (m-1)*(2*T 2).power 2
  let U₆ := Box.whole m*z3+15*Box.whole m*Box.whole (m-1)*z1*z2+
    15*Box.whole m*Box.whole (m-1)*Box.whole (m-2)*z1.power 3
  let bracket := 1-U₂.divNat 2+(5*L₄.power 2).div (24*L₄+10*U₆)
  let bayesLower := alpha.power m*bracket
  { cutoff := t, priorWeight := c, centerSlack := d-k*t, spatialSlack := h-eta,
    fluxSlack := Kmin*B 1-D*B 0, scoreRadius := z, lowerInformation := Imin,
    curvatureRatio := gap.div Imin, curvatureGap := gap, affinityLower := alpha,
    coordinateBracket := bracket, bayesLower := bayesLower, error := error,
    riskLower := h.power 2*(bayesLower-error) }

end V8.RealModel.QuadCheck

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

namespace V8.RealModel.QuadCheck

theorem fixedBoxSum_holds {F : ℕ → Box} {f : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i < n, (F i).Holds (f i)) : (fixedBoxSum n F).Holds (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero =>
      simp only [fixedBoxSum,List.range_zero,List.foldl_nil,Finset.range_zero,Finset.sum_empty]
      change (Box.whole (0:ℤ)).Holds 0
      norm_num [Box.Holds,Box.whole,Box.point]
  | succ n ih =>
      have h := (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))).add (hf n (Nat.lt_succ_self _))
      simpa only [fixedBoxSum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        Finset.sum_range_succ] using h

theorem fixedTentMoment_holds {b : TailBridge} {t c : Box}
    (ht : t.Holds b.t) (hc : c.Holds b.c) (hT : 0 < t.lo) (j : ℕ) :
    (fixedTentMoment t c j).Holds (b.B j) := by
  rw [b.projected_B_eq]
  have h₂ : (2:Box).Holds (2:ℝ) := by change (Box.whole (2:ℤ)).Holds 2; norm_num [Box.Holds,Box.whole,Box.point]
  exact (h₂.mul hc).mul ((fixedCentralMoment_holds ht j).sub
    ((fixedCentralMoment_holds ht (j+1)).div ht hT))

theorem fixedTentSquare_holds {b : TailBridge} {t c : Box}
    (ht : t.Holds b.t) (hc : c.Holds b.c) (hT : 0 < t.lo) (hT₂ : 0 < (t.power 2).lo) :
    (fixedTentSquare t c).Holds b.C := by
  rw [b.projected_C_eq]
  have h₂ : (2:Box).Holds (2:ℝ) := by change (Box.whole (2:ℤ)).Holds 2; norm_num [Box.Holds,Box.whole,Box.point]
  exact (h₂.mul hc).mul (((fixedCentralMoment_holds ht 2).sub
    ((h₂.mul (fixedCentralMoment_holds ht 3)).div ht hT)).add
    ((fixedCentralMoment_holds ht 4).div (ht.power 2) hT₂))

theorem inverseGaussianAt_holds {a : Box} {x : ℝ} (hx : a.Holds x)
    (hx₀ : 0 ≤ x) (hX : x^2/2 ≤ 10) (hP : 0 < (pdf 0).lo) :
    (inverseGaussianAt a).Holds (∫ u in (0:ℝ)..x, (phi u)⁻¹) := by
  let u := (a.power 2).divNat 2
  let F (j : ℕ) := (u.power j).divNat (Nat.factorial j*(2*j+1))
  let f (j : ℕ) := (x^2/2)^j/((Nat.factorial j:ℝ)*(2*(j:ℝ)+1))
  have hu : u.Holds (x^2/2) := (hx.power 2).divNat (by decide)
  have hF (j : ℕ) : (F j).Holds (f j) := by
    have hNat : 0 < Nat.factorial j*(2*j+1) := mul_pos (Nat.factorial_pos _) (by omega)
    have h := (hu.power j).divNat hNat
    simpa only [F,f,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using h
  have sumH := fixedBoxSum_holds (n := 73) (fun j _ => hF j)
  have hz : (0:Box).Holds 0 := by change (Box.whole (0:ℤ)).Holds 0; norm_num [Box.Holds,Box.whole,Box.point]
  let p := (a*fixedBoxSum 73 F).div (pdf 0)
  have hp₀ := (hx.mul sumH).div hz.pdf hP
  have hp : p.Holds (projectedInverseGaussianApprox x) := by
    convert hp₀ using 1
    unfold projectedInverseGaussianApprox f
    ring
  obtain ⟨h₀,h₁⟩ := projected_inverse_gauss_approx hx₀ hX
  have hS : ((10:ℤ)^72:ℝ) = (1/10^28:ℝ)*S := by norm_num [S]
  change (↑p.lo:ℝ) ≤ (∫ u in (0:ℝ)..x, (phi u)⁻¹)*S ∧
    (∫ u in (0:ℝ)..x, (phi u)⁻¹)*S ≤ (↑(p.hi+10^72 : ℤ):ℝ)
  refine ⟨hp.1.trans (mul_le_mul_of_nonneg_right h₀ grid_pos.le),?_⟩
  rw [Int.cast_add,Int.cast_pow,hS]
  exact (mul_le_mul_of_nonneg_right h₁ grid_pos.le).trans
    (by rw [add_mul]; exact add_le_add hp.2 le_rfl)

theorem fixedTailMassAt_holds {b : TailBridge} {h t c a : Box} {x : ℝ}
    (hh : h.Holds b.h) (ht : t.Holds b.t) (hc : c.Holds b.c) (ha : a.Holds x)
    (hx : b.t ≤ x) (hP : 0 < (pdf (t-h)).lo) : (fixedTailMassAt t c h a).Holds (b.rightMass 1 x) := by
  rw [b.projected_right_mass_eq hx]
  exact ((hc.mul ht.pdf).mul (ha.sub hh).tail).div (ht.sub hh).pdf hP

theorem fixedSpeedAt_holds {b : TailBridge} {h t a : Box} {x : ℝ}
    (hh : h.Holds b.h) (ht : t.Holds b.t) (ha : a.Holds x) (hx : b.t ≤ x)
    (hP : 0 < (pdf (a-h)).lo) : (fixedSpeedAt t h a).Holds (b.speed 1 x) := by
  rw [b.speed_Q 1 hx,one_mul]
  have h := ha.sub hh
  have h₁ : (1:Box).Holds (1:ℝ) := by change (Box.whole (1:ℤ)).Holds 1; norm_num [Box.Holds,Box.whole,Box.point]
  exact hh.mul (h₁.sub ((ht.sub hh).mul (h.tail.div h.pdf hP)))

theorem fixedCentralFluxAt_holds {b : TailBridge} {t c D K U P a : Box} {x : ℝ}
    (ht : t.Holds b.t) (hc : c.Holds b.c) (hD : D.Holds b.dMax) (hK : K.Holds b.kMax)
    (hU : U.Holds (b.D 1 (-1))) (hP : P.Holds (b.D 1 1)) (ha : a.Holds x)
    (hT : 0 < t.lo) (hx₀ : 0 ≤ x) (hxt : x ≤ b.t) :
    (fixedCentralFluxAt t c D K U P a).Holds (b.projectedCentralFluxBound x) := by
  have h (j : ℕ) := (fixedCentralMoment_holds ht j).sub (fixedCentralMoment_holds ha j)
  have hJ₀ := (h 0).sub ((h 1).div ht hT)
  have hJ₁ := (h 1).sub ((h 2).div ht hT)
  rw [← b.projected_J_zero_eq hx₀ hxt] at hJ₀
  rw [← b.projected_J_one_eq hx₀ hxt] at hJ₁
  exact hP.maximum ((hc.mul ((hD.mul hJ₀).add (hK.mul hJ₁))).sub hU)

end V8.RealModel.QuadCheck


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500

namespace V8.RealModel.QuadCheck

/-- The fixed velocity grid encloses the paper's continuous central and tail expression. -/
theorem fixedVelocityAt_holds {b : TailBridge} {t c h D K U P : Box}
    (ht : t.Holds b.t) (hc : c.Holds b.c) (hh : h.Holds b.h)
    (hD : D.Holds b.dMax) (hK : K.Holds b.kMax)
    (hU : U.Holds (b.D 1 (-1))) (hP : P.Holds (b.D 1 1))
    (ht₀ : 0 < t.lo) (hc₀ : 0 < c.lo) (hP₀ : 0 < (pdf 0).lo)
    (hT : (5:ℝ)/4 ≤ b.t) (hT₂ : b.t^2/2 ≤ 10)
    (hM : 0 < (pdf (t-h)).lo)
    (hS : ∀ (i : ℕ), i < 96 → 0 < (pdf ((t+frac (i+1) 32)-h)).lo) :
    (fixedVelocityAt t c h D K U P).Holds b.projectedVelocityBound := by
  let x (i : ℕ) := b.projectedCentralVelocityGrid i
  let y (i : ℕ) := b.projectedTailVelocityGrid i
  let X (i : ℕ) := if i < 6 then frac i 4 else t
  let Y (i : ℕ) := t+frac i 32
  have hX (i : ℕ) : (X i).Holds (x i) := by
    by_cases hi : i < 6
    · simp only [X,x,TailBridge.projectedCentralVelocityGrid,ite_eq_left hi]
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using frac_holds ((i:ℤ)) (by decide : 0 < 4)
    · simpa only [X,x,TailBridge.projectedCentralVelocityGrid,ite_eq_right hi] using ht
  have hY (i : ℕ) : (Y i).Holds (y i) := by
    unfold Y y TailBridge.projectedTailVelocityGrid
    exact ht.add (by simpa only [Int.cast_natCast,Nat.cast_ofNat] using frac_holds ((i:ℤ)) (by decide : 0 < 32))
  have hX₂ (i : ℕ) : 0 ≤ x i ∧ x i ≤ b.t := by
    by_cases hi : i < 6
    · simp only [x,TailBridge.projectedCentralVelocityGrid,ite_eq_left hi]
      have hh₀ : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
      have hh₁ : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
      constructor <;> linarith
    · simpa only [x,TailBridge.projectedCentralVelocityGrid,ite_eq_right hi] using And.intro b.tp.le le_rfl
  have hY₂ (i : ℕ) : b.t ≤ y i := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hI (i : ℕ) : (inverseGaussianAt (X i)).Holds
      (∫ u in (0:ℝ)..x i, (phi u)⁻¹) :=
    inverseGaussianAt_holds (hX i) (hX₂ i).1
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (hX₂ i).1 (hX₂ i).2 2) (by norm_num)).trans hT₂) hP₀
  have hC (i : ℕ) :
      ((fixedCentralFluxAt t c D K U P (X i)).power 2*
        (inverseGaussianAt (X (i+1))-inverseGaussianAt (X i))).Holds
      ((b.projectedCentralFluxBound (x i))^2*∫ u in x i..x (i+1), (phi u)⁻¹) := by
    have hF := fixedCentralFluxAt_holds ht hc hD hK hU hP (hX i) ht₀ (hX₂ i).1 (hX₂ i).2
    have he := (hI (i+1)).sub (hI i)
    have hCont : Continuous (fun u : ℝ => (phi u)⁻¹) := phi_cont.inv₀ fun u => (phi_pos u).ne'
    rw [intervalIntegral.integral_interval_sub_left (hCont.intervalIntegrable 0 (x (i+1)))
      (hCont.intervalIntegrable 0 (x i))] at he
    exact (hF.power 2).mul he
  have hR (i : ℕ) : (fixedTailMassAt t c h (Y i)).Holds (b.rightMass 1 (y i)) :=
    fixedTailMassAt_holds hh ht hc (hY i) (hY₂ i) hM
  have hTail (i : ℕ) (hi : i < 96) :
      ((fixedSpeedAt t h (Y (i+1))).power 2*
        (fixedTailMassAt t c h (Y i)-fixedTailMassAt t c h (Y (i+1)))).Holds
      ((b.speed 1 (y (i+1)))^2*(b.rightMass 1 (y i)-b.rightMass 1 (y (i+1)))) := by
    have hV := fixedSpeedAt_holds hh ht (hY (i+1)) (hY₂ (i+1)) (hS i hi)
    exact (hV.power 2).mul ((hR i).sub (hR (i+1)))
  have hLast : (fixedTailMassAt t c h (t+3)).Holds (b.rightMass 1 (b.t+3)) := by
    have h₃ : (3:Box).Holds (3:ℝ) := by change (Box.whole (3:ℤ)).Holds 3; norm_num [Box.Holds,Box.whole,Box.point]
    exact fixedTailMassAt_holds hh ht hc (ht.add h₃) (by linarith) hM
  have h₀ : (2:Box).Holds (2:ℝ) := by change (Box.whole (2:ℤ)).Holds 2; norm_num [Box.Holds,Box.whole,Box.point]
  have hCentral := fixedBoxSum_holds (n := 6) (fun i _ => hC i)
  have hRight := fixedBoxSum_holds (n := 96) hTail
  exact ((((h₀.div hc hc₀).mul hCentral).add (h₀.mul hRight)).add
    ((h₀.mul (hh.power 2)).mul hLast))

end V8.RealModel.QuadCheck


open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5500

namespace V8.RealModel.QuadCheck

structure FixedPathBoxes where
  d : Box
  k : Box
  dMax : Box
  kMax : Box
  kMin : Box
  spatialRadius : Box
  scoreRadius : Box
  centerSlack : Box
  spatialSlack : Box
  fluxSlack : Box

def fixedPathEvaluate (h t c : Box) : FixedPathBoxes :=
  let B0 := fixedTentMoment t c 0
  let B1 := fixedTentMoment t c 1
  let B2 := fixedTentMoment t c 2
  let T0 := fixedTiltMoment h t c 0 0
  let P0 := fixedTiltMoment h t c 1 0
  let U0 := fixedTiltMoment h t c (-1) 0
  let P1 := fixedTiltMoment h t c 1 1
  let U1 := fixedTiltMoment h t c (-1) 1
  let A := P0+U0
  let odd := P1-U1
  let d := (1-c*(1-2*tail t)-A).div B0
  let k := (h*A).div B2
  let D := odd.div B0
  let K := (h*(A+odd)).div B2
  let Kmin := (2*h*T0).div B2
  let eta := (d+D).div t+k
  ⟨d,k,D,K,Kmin,eta,(k*t).divNat 4,d-k*t,h-eta,Kmin*B1-D*B0⟩

structure FixedPathBoxes.Holds (q : FixedPathBoxes) (b : TailBridge) : Prop where
  d : q.d.Holds (b.d 1)
  k : q.k.Holds (b.k 1)
  dMax : q.dMax.Holds b.dMax
  kMax : q.kMax.Holds b.kMax
  kMin : q.kMin.Holds b.kMin
  spatialRadius : q.spatialRadius.Holds b.projectedSpatialRadius
  scoreRadius : q.scoreRadius.Holds b.projectedScoreCentralRadius
  centerSlack : q.centerSlack.Holds (b.d 1-b.k 1*b.t)
  spatialSlack : q.spatialSlack.Holds (b.h-b.projectedSpatialRadius)
  fluxSlack : q.fluxSlack.Holds (b.kMin*b.B 1-b.dMax*b.B 0)

theorem fixedPathEvaluate_holds {b : TailBridge} {h t c : Box}
    (hh : h.Holds b.h) (ht : t.Holds b.t) (hc : c.Holds b.c)
    (ht₀ : 0 < t.lo) (hB₀ : 0 < (fixedTentMoment t c 0).lo) (hB₂ : 0 < (fixedTentMoment t c 2).lo)
    (hT : 0 < (pdf (t-(0:Box)*h)).lo) (hP : 0 < (pdf (t-(1:Box)*h)).lo)
    (hU : 0 < (pdf (t-(-1:Box)*h)).lo) :
    (fixedPathEvaluate h t c).Holds b := by
  have h₀ : (0:Box).Holds (0:ℝ) := by change (Box.whole (0:ℤ)).Holds 0; norm_num [Box.Holds,Box.whole,Box.point]
  have h₁ : (1:Box).Holds (1:ℝ) := by change (Box.whole (1:ℤ)).Holds 1; norm_num [Box.Holds,Box.whole,Box.point]
  have h₂ : (2:Box).Holds (2:ℝ) := by change (Box.whole (2:ℤ)).Holds 2; norm_num [Box.Holds,Box.whole,Box.point]
  have hB0 := fixedTentMoment_holds ht hc ht₀ 0
  have hB1 := fixedTentMoment_holds ht hc ht₀ 1
  have hB2 := fixedTentMoment_holds ht hc ht₀ 2
  have hA := (fixedTiltMoment_holds hh ht hc h₁ hP 0).add (fixedTiltMoment_holds hh ht hc h₁.neg hU 0)
  have hOdd := (fixedTiltMoment_holds hh ht hc h₁ hP 1).sub (fixedTiltMoment_holds hh ht hc h₁.neg hU 1)
  have hD := hOdd.div hB0 hB₀
  have hk := (hh.mul hA).div hB2 hB₂
  have hd := ((h₁.sub (hc.mul (h₁.sub (h₂.mul ht.tail)))).sub hA).div hB0 hB₀
  have hK := (hh.mul (hA.add hOdd)).div hB2 hB₂
  have hKmin := ((h₂.mul hh).mul (fixedTiltMoment_holds hh ht hc h₀ hT 0)).div hB2 hB₂
  have hD' : (fixedPathEvaluate h t c).dMax.Holds b.dMax := hD
  have hk' : (fixedPathEvaluate h t c).k.Holds (b.k 1) := by simpa only [fixedPathEvaluate,TailBridge.k,TailBridge.evenD,one_mul] using hk
  have hd' : (fixedPathEvaluate h t c).d.Holds (b.d 1) := hd
  have hK' : (fixedPathEvaluate h t c).kMax.Holds b.kMax := hK
  have hKm' : (fixedPathEvaluate h t c).kMin.Holds b.kMin := hKmin
  have hEta : (fixedPathEvaluate h t c).spatialRadius.Holds b.projectedSpatialRadius :=
    (((hd'.add hD').div ht ht₀).add hk')
  exact ⟨hd',hk',hD',hK',hKm',hEta,(hk'.mul ht).divNat (by decide),
    hd'.sub (hk'.mul ht),hh.sub hEta,(hKm'.mul hB1).sub (hD'.mul hB0)⟩

theorem Box.Holds.positive {a : Box} {x : ℝ} (h : a.Holds x) (hp : 0 < a.lo) : 0 < x := by
  have hcast : (0:ℝ) < a.lo := by exact_mod_cast hp
  by_contra! hx
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx grid_pos.le) (hcast.trans_le h.1)

theorem Box.Holds.lt {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) (h : a.hi < b.lo) : x < y := by
  have hc : (a.hi:ℝ) < b.lo := by exact_mod_cast h
  exact lt_of_mul_lt_mul_right (hx.2.trans_lt (hc.trans_le hy.1)) grid_pos.le

theorem FixedPathBoxes.Holds.margin_conditions {q : FixedPathBoxes} {b : TailBridge}
    (h : q.Holds b) (hCenter : 0 < q.centerSlack.lo) (hSpace : 0 < q.spatialSlack.lo)
    (hFlux : 0 < q.fluxSlack.lo) (hZ₀ : 0 < q.scoreRadius.lo) (hZ₁ : q.scoreRadius.hi < S) :
    b.k 1*b.t < b.d 1 ∧ b.projectedSpatialRadius < b.h ∧
      b.dMax*b.B 0 < b.kMin*b.B 1 ∧ 0 < b.projectedScoreCentralRadius ∧ b.projectedScoreCentralRadius < 1 := by
  have hOne : (1:Box).Holds (1:ℝ) := by change (Box.whole (1:ℤ)).Holds 1; norm_num [Box.Holds,Box.whole,Box.point]
  have ht : q.scoreRadius.hi < (1:Box).lo := by
    change q.scoreRadius.hi < (1:ℤ)*S
    simpa only [one_mul] using hZ₁
  exact ⟨sub_pos.mp (h.centerSlack.positive hCenter),sub_pos.mp (h.spatialSlack.positive hSpace),
    sub_pos.mp (h.fluxSlack.positive hFlux),h.scoreRadius.positive hZ₀,h.scoreRadius.lt hOne ht⟩

end V8.RealModel.QuadCheck


open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 30000

namespace V8.RealModel.QuadCheck

abbrev fixedPriorHeightBox (H : ℕ) := frac H 100000
noncomputable abbrev fixedPriorHeight (H : ℕ) : ℝ := (H:ℝ)/100000

abbrev FixedPriorChecks (H : ℕ) : Prop :=
  let h := fixedPriorHeightBox H
  let t := fixedPriorCutoff h
  let c := fixedPriorWeight h
  let p := fixedPathEvaluate h t c
  0 < H ∧ 0 < h.lo ∧ 0 < (pdf 0).lo ∧ 0 < t.lo ∧ 0 < c.lo ∧
    h.hi < t.lo ∧ (frac 5 4).hi < t.lo ∧ t.hi < (Box.whole 4).lo ∧
    0 < (fixedTentMoment t c 0).lo ∧ 0 < (fixedTentMoment t c 2).lo ∧
    0 < (pdf (t-(0:Box)*h)).lo ∧ 0 < (pdf (t-(1:Box)*h)).lo ∧ 0 < (pdf (t-(-1:Box)*h)).lo ∧
    0 < p.centerSlack.lo ∧ 0 < p.spatialSlack.lo ∧ 0 < p.fluxSlack.lo ∧
    0 < p.scoreRadius.lo ∧ p.scoreRadius.hi < S

structure FixedPriorProperties (H : ℕ) (b : TailBridge) : Prop where
  height : b.h = fixedPriorHeight H
  width : b.h*b.t = log 3/2
  scale : b.c = √(3/4)*exp (-b.h^2/2)
  lowCutoff : (5:ℝ)/4 < b.t
  highCutoff : b.t < 4
  belowCutoff : b.h < b.t
  central : b.k 1*b.t < b.d 1
  spatial : b.projectedSpatialRadius < b.h
  flux : b.dMax*b.B 0 < b.kMin*b.B 1
  scorePos : 0 < b.projectedScoreCentralRadius
  scoreSmall : b.projectedScoreCentralRadius < 1

theorem fixedPriorHeightBox_holds (H : ℕ) : (fixedPriorHeightBox H).Holds (fixedPriorHeight H) := by
  simpa only [fixedPriorHeightBox,fixedPriorHeight,Int.cast_natCast,Nat.cast_ofNat] using
    frac_holds ((H:ℤ)) (by decide : 0 < 100000)

theorem fixedPriorProperties_of_checks {H : ℕ} (hC : FixedPriorChecks H) :
    ∃ b : TailBridge, FixedPriorProperties H b := by
  rcases hC with ⟨hH,hh₀,hP0,ht₀,_hc₀,hht,ht₁,ht₂,hB₀,hB₂,hT,hP,hU,hc,hs,hf,hZ₀,hZ₁⟩
  have hReal : 0 < fixedPriorHeight H := div_pos (by exact_mod_cast hH) (by norm_num)
  let b := projectedFixedPrior (fixedPriorHeight H) hReal
  have hh : (fixedPriorHeightBox H).Holds b.h := fixedPriorHeightBox_holds H
  have ht := fixedPriorCutoff_holds hReal hh hh₀
  have hc' := fixedPriorWeight_holds hReal hh hP0
  have hp := (fixedPathEvaluate_holds hh ht hc' ht₀ hB₀ hB₂ hT hP hU).margin_conditions hc hs hf hZ₀ hZ₁
  have hL : (frac 5 4).Holds (5/4:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 5 (by decide : 0 < 4)
  have hU' : (Box.whole 4).Holds (4:ℝ) := by simpa only [Int.cast_ofNat] using whole_holds 4
  have hCal := projectedFixedPrior_calibration (fixedPriorHeight H) hReal
  rcases hp with ⟨hp₁,hp₂,hp₃,hp₄,hp₅⟩
  exact ⟨b,rfl,hCal.1,hCal.2,hL.lt ht ht₁,ht.lt hU' ht₂,hh.lt ht hht,hp₁,hp₂,hp₃,hp₄,hp₅⟩

end V8.RealModel.QuadCheck

