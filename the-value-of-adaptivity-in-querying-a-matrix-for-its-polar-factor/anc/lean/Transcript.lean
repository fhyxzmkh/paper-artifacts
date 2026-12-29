import Posterior
open ProbabilityTheory MeasureTheory
open InnerProductSpace
open scoped ENNReal
namespace Polar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {H : Type*} [MeasurableSpace H]
/-- State invariant for a scalar transcript. Actual observed numbers, not
the unobserved coefficients, are passed to the next policy. -/
structure State (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [MeasurableSpace H] where
  hist : E → H
  m : H → E
  R : H → E →L[ℝ] E
  mhist : Measurable hist
  mm : Measurable m
  mr : Measurable (fun u : H × E => R u.1 u.2)
  symm : ∀ h x y, ⟪R h x,y⟫_ℝ = ⟪x,R h y⟫_ℝ
  idem : ∀ h x, R h (R h x) = R h x
  res : ∀ x, x-m (hist x) = R (hist x) x
  law : Posterior hist m R

def initial : State E Unit where
  hist := fun _ => ()
  m := fun _ => 0
  R := fun _ => ContinuousLinearMap.id ℝ E
  mhist := measurable_const
  mm := measurable_const
  mr := measurable_snd
  symm := by intros; rfl
  idem := by intros; rfl
  res := by simp
  law := posterior_start

def observe (s : State E H) (a : H → E) (ha : Measurable a) : State E (H × ℝ) := by
  let v := fun t => s.R t (a t)
  have hv : Measurable v := s.mr.comp (measurable_id.prodMk ha)
  let b : H × ℝ → E := fun t =>
    ((t.2 - ⟪a t.1,s.m t.1⟫_ℝ)/‖v t.1‖^2) • v t.1
  have hb : Measurable b := by unfold b; have := s.mm; fun_prop
  have hs := s.symm
  have hi := s.idem
  have hn := fun h => line_nested (s.R h) (a h) (hs h) (hi h)
  have hR := fun h => residual_step (s.R h) (lineProj (v h)) (hs h) (hi h)
    (line_orthogonal _).1 (line_orthogonal _).2 (hn h).1 (hn h).2
  have ht := fun x => scalar_transcript (s.R (s.hist x)) (a (s.hist x)) x
    (s.m (s.hist x)) (hs _) (hi _) (s.res x)
  refine {
    hist := fun x => (s.hist x,⟪a (s.hist x),x⟫_ℝ)
    m := fun t => s.m t.1 + b t
    R := fun t => s.R t.1 - lineProj (v t.1)
    mhist := ?_
    mm := ?_
    mr := ?_
    symm := fun t => (hR t.1).1
    idem := fun t => (hR t.1).2
    res := ?_
    law := ?_ }
  · have := s.mhist; fun_prop
  · exact (s.mm.comp measurable_fst).add hb
  · simp only [diff_apply, line_formula]
    apply Measurable.sub (s.mr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    fun_prop
  · intro x
    change x - (s.m (s.hist x) + b (s.hist x, ⟪a (s.hist x),x⟫_ℝ)) = _
    rw [show b (s.hist x, ⟪a (s.hist x),x⟫_ℝ) =
      lineProj (v (s.hist x)) (x-s.m (s.hist x)) from (ht x).1.symm]
    exact (ht x).2.2
  · intro f hf
    let r : H × E → H × ℝ := fun y =>
      (y.1,⟪a y.1,s.m y.1⟫_ℝ + ⟪v y.1,y.2⟫_ℝ)
    have hr : Measurable r := by unfold r; have := s.mm; fun_prop
    let t := fun x => (s.hist x,lineProj (v (s.hist x)) (x-s.m (s.hist x)))
    have hr' (x) : r (t x) = (s.hist x,⟪a (s.hist x),x⟫_ℝ) :=
      Prod.ext rfl (ht x).2.1.symm
    have hb' (x) : (t x).2 = b (s.hist x,⟪a (s.hist x),x⟫_ℝ) := (ht x).1
    have h := scalar_update s.hist s.m s.R a s.law s.mm s.mr ha hs hi
      (fun z => f (r z.1,z.2)) (hf.comp ((hr.comp measurable_fst).prodMk measurable_snd))
    change (∫⁻ x, f (r (t x),x) ∂stdGaussian E) =
      ∫⁻ x, ∫⁻ z, f (r (t x),s.m (s.hist x) + (t x).2 +
        (s.R (s.hist x) - lineProj (v (s.hist x))) z) ∂stdGaussian E ∂stdGaussian E at h
    simp_rw [hr',hb'] at h
    exact h

/-- A finite list of answers, represented by a nested product. -/
structure Tape where
  carrier : Type
  space : MeasurableSpace carrier

def tape : ℕ → Tape
  | 0 => ⟨Unit,inferInstance⟩
  | n+1 =>
    letI := (tape n).space
    ⟨(tape n).carrier × ℝ,inferInstance⟩

abbrev Answers (n : ℕ) := (tape n).carrier

instance instTape (n : ℕ) : MeasurableSpace (Answers n) := (tape n).space

structure Policy (E : Type*) [MeasurableSpace E] where
  query : ∀ n, Answers n → E
  meas : ∀ n, Measurable (query n)

def play (q : Policy E) : (n : ℕ) → State E (Answers n)
  | 0 => initial
  | n+1 => observe (play q n) (q.query n) (q.meas n)

theorem play_answer (q : Policy E) (n : ℕ) (x : E) :
    (play q (n+1)).hist x =
      ((play q n).hist x, ⟪q.query n ((play q n).hist x),x⟫_ℝ) := by
  rw [play]; rfl

theorem adaptive_posterior (q : Policy E) (n : ℕ) :
    Posterior (play q n).hist (play q n).m (play q n).R :=
  (play q n).law

theorem adaptive_completion (q : Policy E) (n : ℕ) (σ : ℝ)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    let s := play q n
    (∫⁻ x, ∫⁻ z, g (σ • (s.m (s.hist x) + s.R (s.hist x) z))
      ∂stdGaussian E ∂stdGaussian E) =
      ∫⁻ x, g (σ • x) ∂stdGaussian E :=
  restored _ _ _ (adaptive_posterior q n)
    (g:=fun x => g (σ • x)) (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma projection_zero (v y : E) : lineProj v y = 0 ↔ ⟪v,y⟫_ℝ = 0 := by
  by_cases hv : v = 0
  · simp [hv,line_formula]
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [line_formula, smul_eq_zero, or_iff_left hv, div_eq_zero_iff,or_iff_left hn]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma residual_fixed (R : E →L[ℝ] E) (a y : E)
    (rs : ∀ u v, ⟪R u,v⟫_ℝ = ⟪u,R v⟫_ℝ) (ri : ∀ z, R (R z) = R z) :
    (R - lineProj (R a)) y = y ↔ R y = y ∧ ⟪a,y⟫_ℝ = 0 := by
  rw [diff_apply]
  constructor
  · intro h
    have hr := congrArg R h
    rw [map_sub,ri,(line_nested R a rs ri).2,h] at hr
    have hz : lineProj (R a) y = 0 := by
      rw [← hr] at h
      exact sub_eq_self.mp h
    exact ⟨hr.symm,by simpa only [rs,hr.symm] using (projection_zero _ _).mp hz⟩
  · rintro ⟨hy,ha⟩
    have hz := (projection_zero (R a) y).mpr (by rw [rs,hy,ha])
    rw [hy,hz,sub_zero]

theorem residual_geometry (q : Policy E) (n : ℕ) (x y : E) :
    (play q n).R ((play q n).hist x) y = y ↔
      ∀ j < n, ⟪q.query j ((play q j).hist x), y⟫_ℝ = 0 := by
  induction n with
  | zero =>
    rw [play]
    simp [initial]
  | succ n ih =>
    have eq := residual_fixed ((play q n).R ((play q n).hist x))
      (q.query n ((play q n).hist x)) y ((play q n).symm _) ((play q n).idem _)
    rw [play]
    refine eq.trans ?_
    rw [ih]
    constructor
    · rintro ⟨h1,h2⟩ j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
      · exact h2
      · exact h1 _ hj'
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩

end
end Polar

#print axioms Polar.play_answer
#print axioms Polar.adaptive_posterior
#print axioms Polar.adaptive_completion
#print axioms Polar.projection_zero
#print axioms Polar.residual_fixed
#print axioms Polar.residual_geometry
