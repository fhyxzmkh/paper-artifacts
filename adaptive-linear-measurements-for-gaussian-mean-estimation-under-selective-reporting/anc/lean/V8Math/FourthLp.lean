import V8Math.PairFourth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure FourthLp {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (P : Measure Ω) : Prop where
  second : MemLp f 2 P
  square : MemLp (fun x => f x^2) 2 P

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {Q : Measure X}
variable {f g : Ω → ℝ}

theorem FourthLp.integrable [IsFiniteMeasure P] (h : FourthLp f P) : Integrable f P := h.second.integrable (by norm_num)

theorem FourthLp.int_cube (h : FourthLp f P) : Integrable (fun x => f x^3) P := by
  simp_rw [pow_succ _ 2]
  exact h.square.integrable_mul h.second

theorem FourthLp.int_four (h : FourthLp f P) : Integrable (fun x => f x^4) P := by
  simp_rw [show ∀ z : ℝ, z^4 = (z^2)^2 from fun z => by ring]
  exact h.square.integrable_sq

theorem FourthLp.comp (h : FourthLp f P) {q : X → Ω} (hq : MeasurePreserving q Q P) :
    FourthLp (fun x => f (q x)) Q :=
  ⟨h.second.comp_measurePreserving hq,h.square.comp_measurePreserving hq⟩

theorem FourthLp.add (h : FourthLp f P) (k : FourthLp g P) :
    FourthLp (fun x => f x + g x) P := by
  have hi : MemLp (fun x => f x+g x) 2 P := h.second.add k.second
  refine ⟨hi,?_⟩
  have hj : MemLp (fun x => 2*(f x^2+g x^2)) 2 P :=
    (h.square.add k.square).const_mul (2:ℝ)
  apply hj.mono (hi.aestronglyMeasurable.pow 2)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
    change (f x+g x)^2 ≤ 2*(f x^2+g x^2)
    nlinarith [sq_nonneg (f x-g x)]

theorem FourthLp.scale (h : FourthLp f P) (a : ℝ) : FourthLp (fun x => a*f x) P := by
  refine ⟨h.second.const_mul _,?_⟩
  simp_rw [mul_pow]
  exact h.square.const_mul _

theorem FourthLp.branch {s : Set Ω} [DecidablePred (fun x => x ∈ s)] (hs : MeasurableSet s)
    (h : FourthLp f P) (k : FourthLp g P) : FourthLp (s.piecewise f g) P := by
  refine ⟨MemLp.piecewise hs.nullMeasurableSet (h.second.restrict _) (k.second.restrict _),?_⟩
  have he : (fun x => (s.piecewise f g x)^2) =
      s.piecewise (fun x => f x^2) (fun x => g x^2) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [he]
  exact MemLp.piecewise hs.nullMeasurableSet (h.square.restrict _) (k.square.restrict _)

theorem FourthLp.const [IsFiniteMeasure P] (a : ℝ) : FourthLp (fun _ => a) P :=
  ⟨memLp_const _,memLp_const _⟩

theorem FourthLp.of_bound [IsFiniteMeasure P] (hf : UniformBound f) (hm : Measurable f) :
    FourthLp f P := by
  obtain ⟨N,_,hn⟩ := hf.sq
  obtain ⟨M,_,hm'⟩ := hf
  exact ⟨MemLp.of_bound hm.aestronglyMeasurable M (ae_of_all _ hm'),
    MemLp.of_bound (hm.pow_const (2:ℕ)).aestronglyMeasurable N (ae_of_all _ hn)⟩

theorem std_fourLp : FourthLp (fun x => x) standardG :=
  ⟨standardG_memLp,standardG_power_lp 2⟩

theorem capScore_fourLp (n : ℕ) : FourthLp (capScore n) standardG := by
  let h := fun x : ℝ => oddGaussianTail (x/√(n-1:ℝ))
  have hf : FourthLp h standardG := FourthLp.of_bound
    ⟨1,zero_le_one,fun _ => oddGaussianTail_bound _⟩
    (oddGaussianTail_meas.comp (show Measurable (fun x : ℝ => x/√(n-1:ℝ)) by fun_prop))
  have he : capScore n = fun x => (capBiasUnit*√n)*x + (-(n:ℝ))*h x := by
    ext x
    rw [capScore_tail]
    unfold h
    ring
  rw [he]
  exact (std_fourLp.scale _).add (hf.scale _)

end
end V8.RealModel
