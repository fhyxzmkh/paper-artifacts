import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
Bit converse for full-radius additive observations.
I indexes symbols, J indexes hypothesis pairs. Mass is the l1 norm.
The ambient topology is the equivalent finite-dimensional sup norm.
The proof uses limits of integer multiples along an ultrafilter.
It never treats the real span as the kernel of the group homomorphism.
-/
noncomputable section
open Filter Topology Module Submodule
namespace Certificate

abbrev Hist (I : Type) := I → ℤ
abbrev Vec (I : Type) := I → ℝ
variable {I : Type} [Fintype I]

def liftZ (I : Type) : Hist I →+ Vec I where
  toFun x := fun i => (x i : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def emp (n : ℕ) (x : Hist I) : Vec I := (n : ℝ)⁻¹ • liftZ I x

omit [Fintype I] in
theorem emp_apply (n : ℕ) (x : Hist I) (i : I) :
    emp n x i = (n : ℝ)⁻¹ * (x i : ℝ) := rfl

def Legal (n : ℕ) (x : Hist I) : Prop :=
  (∑ i, x i) = (n : ℤ) ∧ ∀ i, 0 ≤ x i

def Law (p : Vec I) : Prop := (∑ i, p i) = 1 ∧ ∀ i, 0 < p i

def mass (x : Vec I) : ℝ := ∑ i, |x i|

theorem mass_nn (x : Vec I) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_scale (t : ℝ) (x : Vec I) : mass (t • x) = |t| * mass x := by
  simp [mass, Finset.mul_sum, abs_mul]

theorem mass_add (x y : Vec I) : mass (x+y) ≤ mass x + mass y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

theorem mass_cont : Continuous (mass (I := I)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).abs

def Score (y : Vec I) (f : Vec I →ₗ[ℝ] ℝ) : Prop :=
  (∀ x, f x ≤ mass x) ∧ f y = mass y


theorem support_score (W : Submodule ℝ (Vec I)) (y : Vec I) (hp : 0 < mass y)
    (hmin : ∀ w ∈ W, mass y ≤ mass (y - w)) :
    ∃ g, Score y g ∧ ∀ w ∈ W, g w = 0 := by
  let S := {x : Vec I | mass (y-x) < mass y}
  have ho : IsOpen S :=
    isOpen_lt (mass_cont.comp (continuous_const.sub continuous_id)) continuous_const
  have hc : Convex ℝ S := by
    intro x hx z hz a b ha hb hab
    change mass (y-x) < mass y at hx
    change mass (y-z) < mass y at hz
    change mass (y - (a • x + b • z)) < mass y
    have he : y - (a • x + b • z) = a • (y-x) + b • (y-z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he]
    refine lt_of_le_of_lt (mass_add _ _) ?_
    rw [mass_scale, mass_scale, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ (a+b) * max (mass (y-x)) (mass (y-z)) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ < _ := by rw [hab, one_mul]; exact max_lt hx hz
  have hd : Disjoint S (W : Set (Vec I)) :=
    Set.disjoint_left.mpr fun {x} hx hw => (not_lt.mpr (hmin x hw)) hx
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_open hc ho W.convex hd
  have ht0 := ht 0 W.zero_mem
  rw [map_zero] at ht0
  have hz : ∀ w ∈ W, f w = 0 := by
    intro w hw
    by_contra he
    have hh := ht _ (W.smul_mem ((t-1)/f w) hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he] at hh
    linarith
  have hy : y ∈ S := by
    change mass (y-y) < mass y
    simpa [mass] using hp
  have fy := lt_of_lt_of_le (hf _ hy) ht0
  let g : Vec I →ₗ[ℝ] ℝ := (mass y / f y) • f.toLinearMap
  have gy : g y = mass y := div_mul_cancel₀ _ fy.ne
  refine ⟨g, ⟨?_,gy⟩, ?_⟩
  · intro x
    by_contra! he
    have gx : 0 < g x := lt_of_le_of_lt (mass_nn x) he
    let a := mass y / g x
    have ha : 0 < a := div_pos hp gx
    have hs : y - a • x ∈ S := by
      change mass (y - (y - a • x)) < mass y
      rw [sub_sub_cancel, mass_scale, abs_of_pos ha]
      exact (mul_lt_mul_of_pos_left he ha).trans_eq (div_mul_cancel₀ _ gx.ne')
    have h1 := lt_of_lt_of_le (hf _ hs) ht0
    have h2 : 0 < g (y - a • x) :=
      mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hp fy) h1
    rw [map_sub, map_smul, gy, smul_eq_mul, show a * g x = mass y from
      div_mul_cancel₀ _ gx.ne'] at h2
    linarith
  · intro w hw
    change mass y / f y * f w = 0
    rw [hz w hw, mul_zero]

def tangent (z : Hist I) : Prop := (∑ i, z i) = 0

variable {A : Type} [AddCommGroup A]
def moves (F : Hist I →+ A) : Set (Vec I) :=
  {v | ∃ z : Hist I, tangent z ∧ F z = 0 ∧ liftZ I z = v}

def freeSpace (F : Hist I →+ A) : Submodule ℝ (Vec I) := span ℝ (moves F)

variable {J : Type} [Fintype J]

def RankBound (F : Hist I →+ A) (y : J → Vec I) (r : ℕ) : Prop :=
  ∀ G : Vec I →ₗ[ℝ] Vec J,
    (∀ j, Score (y j) ((LinearMap.proj j).comp G)) →
    r ≤ finrank ℝ ((freeSpace F).map G)

theorem transverse (F : Hist I →+ A) (G : Vec I →ₗ[ℝ] Vec J) {r : ℕ}
    (hr : r ≤ finrank ℝ ((freeSpace F).map G)) :
    ∃ d : Fin r → Hist I, (∀ i, tangent (d i) ∧ F (d i) = 0) ∧
      LinearIndependent ℝ (fun i => G (liftZ I (d i))) := by
  unfold freeSpace at hr
  rw [Submodule.map_span] at hr
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (G '' moves F)
  have hs : ∀ i : Fin r, ∃ z : Hist I, tangent z ∧ F z = 0 ∧
      G (liftZ I z) = f (Fin.castLE hr i) := by
    intro i
    obtain ⟨_, ⟨z,hz,he,rfl⟩, h⟩ := hf (Fin.castLE hr i)
    exact ⟨z,hz,he,h⟩
  choose d hd hd' hd'' using hs
  refine ⟨d, fun i => ⟨hd i,hd' i⟩, ?_⟩
  rw [show (fun i => G (liftZ I (d i))) = f ∘ Fin.castLE hr from funext hd'']
  exact hi.comp _ (Fin.castLE_injective hr)


def base (i₀ : I) (n : ℕ) (p : Vec I) : Hist I := by
  classical
  let t : Hist I := fun i => ⌊(n:ℝ) * p i⌋
  exact t + Pi.single i₀ ((n:ℤ) - ∑ i, t i)

theorem base_sum (i₀ : I) (n : ℕ) (p : Vec I) :
    ∑ i, base i₀ n p i = (n : ℤ) := by
  classical
  simp [base, Pi.single_apply, Finset.sum_add_distrib]

omit [Fintype I] in
theorem emp_add (n : ℕ) (x y : Hist I) :
    emp n (x+y) = emp n x + emp n y := by
  simp [emp, smul_add]

omit [Fintype I] in
theorem emp_sub (n : ℕ) (x y : Hist I) :
    emp n (x-y) = emp n x - emp n y := by
  simp [emp, smul_sub]

theorem sum_emp {n : ℕ} {x : Hist I} (hz : tangent x) :
    ∑ i, emp n x i = 0 := by
  unfold tangent at hz
  simp only [emp_apply, ← Finset.mul_sum, ← Int.cast_sum, hz, Int.cast_zero, mul_zero]

theorem floor_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (⌊(n:ℝ)*x⌋ : ℤ)) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => x - (n:ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hb := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((n:ℝ)*x)) (inv_pos.mpr hp)
    rw [inv_mul_cancel_left₀ hp.ne', mul_add, mul_one] at hb
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hb := mul_le_mul_of_nonneg_left (Int.floor_le ((n:ℝ)*x)) (inv_pos.mpr hp).le
    rw [inv_mul_cancel_left₀ hp.ne'] at hb
    exact hb

theorem base_limit (i₀ : I) {p : Vec I} (hp : Law p) :
    Tendsto (fun n => emp n (base i₀ n p)) atTop (𝓝 p) := by
  classical
  have hsum := tendsto_finsetSum (f := fun i (n : ℕ) =>
    (n:ℝ)⁻¹ * (⌊(n:ℝ)*p i⌋ : ℤ)) Finset.univ (fun i _ => floor_limit (p i))
  rw [hp.1] at hsum
  have hrem : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ *
      (((n:ℤ) - ∑ i, ⌊(n:ℝ)*p i⌋ : ℤ) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hsum
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp' : (0:ℝ)<n := by exact_mod_cast hn
    simp [mul_sub, inv_mul_cancel₀ hp'.ne', Finset.mul_sum]
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i=i₀
  · simpa [emp_apply, base, Pi.single_apply, hi, mul_add] using (floor_limit (p i)).add hrem
  · simpa [emp_apply, base, Pi.single_apply, hi] using floor_limit (p i)

theorem legal_limit {l : Filter ℕ} {n : ℕ → ℕ} {x : ℕ → Hist I} {p : Vec I}
    (hp : Law p) (hs : ∀ᶠ t in l, ∑ i, x t i = (n t : ℤ))
    (h : Tendsto (fun t => emp (n t) (x t)) l (𝓝 p)) :
    ∀ᶠ t in l, Legal (n t) (x t) := by
  have hpos : ∀ᶠ t in l, ∀ i, 0 < emp (n t) (x t) i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp h i).eventually_const_lt (hp.2 i)
  filter_upwards [hs,hpos] with t ht ht'
  refine ⟨ht,fun i => ?_⟩
  have hi := ht' i
  rw [emp_apply] at hi
  by_contra! hb
  have hh : (x t i : ℝ) < 0 := by exact_mod_cast hb
  exact (not_le.mpr hi) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh.le)


variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)]

def nullSteps (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n)
    (n : ℕ) (z : Hist I) : Prop :=
  tangent z ∧ F z = 0 ∧ S n z = 0

def reach (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n)
    (n : ℕ → ℕ) (l : Filter ℕ) (w : Vec I) : Prop :=
  ∃ z : ℕ → Hist I, (∀ᶠ t in l, nullSteps F S (n t) (z t)) ∧
    Tendsto (fun t => emp (n t) (z t)) l (𝓝 w)

/-- A real direction is usable if every scalar multiple is a limit
of actual normalized differences in the exact integer kernel. -/
def directions (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n)
    (n : ℕ → ℕ) (l : Filter ℕ) : Submodule ℝ (Vec I) where
  carrier := {v | ∀ a : ℝ, reach F S n l (a • v)}
  zero_mem' := by
    intro a
    refine ⟨fun _ => 0, ?_, ?_⟩
    · exact Eventually.of_forall fun _ => by simp [nullSteps,tangent]
    · simp [emp, tendsto_const_nhds]
  add_mem' := by
    intro x y hx hy a
    obtain ⟨u,hu,hu'⟩ := hx a
    obtain ⟨v,hv,hv'⟩ := hy a
    refine ⟨fun t => u t+v t, ?_, ?_⟩
    · filter_upwards [hu,hv] with t ht ht'
      obtain ⟨h1,h2,h3⟩ := ht
      obtain ⟨h4,h5,h6⟩ := ht'
      unfold tangent at h1 h4
      simp [nullSteps, tangent, Finset.sum_add_distrib, h1,h2,h3,h4,h5,h6]
    · simpa only [emp_add,smul_add] using hu'.add hv'
  smul_mem' := by
    intro b v hv a
    rw [smul_smul]
    exact hv (a*b)

theorem amplify {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {n : ℕ → ℕ} {l : Filter ℕ} {z : ℕ → Hist I} {v : Vec I}
    (hz : ∀ᶠ t in l, nullSteps F S (n t) (z t))
    (hne : ∀ᶠ t in l, emp (n t) (z t) ≠ 0)
    (hsmall : Tendsto (fun t => emp (n t) (z t)) l (𝓝 0))
    (hv : Tendsto (fun t => ‖emp (n t) (z t)‖⁻¹ • emp (n t) (z t)) l (𝓝 v)) :
    v ∈ directions F S n l := by
  intro a
  let w := fun t => emp (n t) (z t)
  let m := fun t => round (a / ‖w t‖)
  refine ⟨fun t => m t • z t, ?_, ?_⟩
  · filter_upwards [hz] with t ht
    obtain ⟨h1,h2,h3⟩ := ht
    unfold tangent at h1
    simp only [nullSteps, tangent, Pi.smul_apply, ← Finset.smul_sum, map_zsmul, h1,h2,h3, smul_zero, and_self]
  · have hm : Tendsto (fun t => (m t : ℝ) * ‖w t‖) l (𝓝 a) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have h0 : Tendsto (fun t => 1/2 * ‖w t‖) l (𝓝 0) := by
        simpa [w] using (tendsto_const_nhds (x := (1/2:ℝ))).mul hsmall.norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hne] with t ht
      have ht' : ‖w t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hh := mul_le_mul_of_nonneg_right (abs_sub_round (a / ‖w t‖)) (norm_nonneg (w t))
      have he : a - (m t:ℝ) * ‖w t‖ = (a / ‖w t‖ - (m t:ℝ)) * ‖w t‖ := by
        rw [sub_mul,div_mul_cancel₀ _ ht']
      rw [he,abs_mul,abs_of_nonneg (norm_nonneg (w t))]
      exact hh
    refine (hm.smul hv).congr' ?_
    filter_upwards [hne] with t ht
    have ht' : ‖w t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    change ((m t:ℝ) * ‖w t‖) • (‖w t‖⁻¹ • w t) = emp (n t) (m t • z t)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ ht', mul_one]
    simp only [w,emp,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,smul_comm (m t:ℝ)]


/-- Eventual exclusion of collisions strictly inside the two enlarged centers.
The parameter e is an l1 budget, twice the TV budget. -/
def Safe (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (P Q : Vec I) : Prop :=
  ∀ e : ℝ, 0 < e → 2 * e < mass (P-Q) →
    ∀ᶠ n in atTop, ∀ x y : Hist I, Legal n x → Legal n y →
    mass (emp n x - P) < e → mass (emp n y - Q) < e →
    F x = F y → S n x ≠ S n y

theorem no_gain {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {P Q : Vec I} (i₀ : I) (hs : Safe F S P Q)
    {n : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] (hn : Tendsto n l atTop)
    {X Y : Vec I} (hx : Law X) (hy : Law Y) (hw : reach F S n l (X-Y))
    (e : ℝ) (he : 0 < e) (hδ : 2 * e < mass (P-Q))
    (dx : mass (X-P) < e) (dy : mass (Y-Q) < e) : False := by
  obtain ⟨z,hz,hz'⟩ := hw
  let v := fun t => base i₀ (n t) Y
  let u := fun t => v t + z t
  have hv : Tendsto (fun t => emp (n t) (v t)) l (𝓝 Y) := (base_limit i₀ hy).comp hn
  have hu : Tendsto (fun t => emp (n t) (u t)) l (𝓝 X) := by
    have h := hv.add hz'
    rw [show Y + (X - Y) = X by abel] at h
    simpa only [u, emp_add] using h
  have hv' := legal_limit hy (Eventually.of_forall fun t => base_sum i₀ (n t) Y) hv
  have hu' : ∀ᶠ t in l, Legal (n t) (u t) := by
    apply legal_limit hx _ hu
    filter_upwards [hz,hv'] with t ht hvt
    simp only [u, v, Pi.add_apply, Finset.sum_add_distrib, hvt.1, show ∑ i, z t i = 0 from ht.1, add_zero]
  have ax := (mass_cont.continuousAt.tendsto.comp
    (hu.sub (tendsto_const_nhds (x := P)))).eventually_lt_const dx
  have ay := (mass_cont.continuousAt.tendsto.comp
    (hv.sub (tendsto_const_nhds (x := Q)))).eventually_lt_const dy
  obtain ⟨t,ht,h1,h2,h3,h4,h5⟩ :=
    ((hn.eventually (hs e he hδ)).and (hz.and (hu'.and (hv'.and (ax.and ay))))).exists
  apply ht (u t) (v t) h2 h3 h4 h5
  · simp [u,h1.2.1]
  · simp [u,h1.2.2]


theorem reach_sum {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {n : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] {w : Vec I} (hw : reach F S n l w) :
    ∑ i, w i = 0 := by
  obtain ⟨z,hz,hl⟩ := hw
  have h := tendsto_finsetSum (f := fun i t => emp (n t) (z t) i)
    Finset.univ (fun i _ => tendsto_pi_nhds.mp hl i)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (hz.mono fun t ht => (sum_emp (n := n t) ht.1).symm))

theorem shrink (y w : Vec I) {a : ℝ} (ha : 0 < a) (hu : a < 1)
    (hw : mass (y-w) < mass y) : mass (y - a • w) < mass y := by
  rw [show y - a • w = (1-a) • y + a • (y-w) by
    rw [sub_smul,one_smul,smul_sub]; abel]
  refine lt_of_le_of_lt (mass_add _ _) ?_
  rw [mass_scale,mass_scale,abs_of_pos ha,abs_of_pos (sub_pos.mpr hu)]
  nlinarith [mul_lt_mul_of_pos_left hw ha]

theorem feasible {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {P Q : Vec I} (i₀ : I) (hp : Law P) (hq : Law Q) (hs : Safe F S P Q)
    (hd : 0 < mass (P-Q))
    {n : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] (hn : Tendsto n l atTop) :
    ∃ g, Score (P-Q) g ∧ ∀ w ∈ directions F S n l, g w = 0 := by
  apply support_score _ _ hd
  intro w hw
  by_contra! hbad
  have hw0 : ∑ i, w i = 0 := by simpa using reach_sum (hw 1)
  let X := fun a : ℝ => (1/2:ℝ) • ((P+Q) + a • w)
  let Y := fun a : ℝ => (1/2:ℝ) • ((P+Q) - a • w)
  have hxy : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, 0 < X a i ∧ 0 < Y a i := by
    apply eventually_all.mpr
    intro i
    have hh : 0 < X 0 i ∧ 0 < Y 0 i := by
      have hpi := hp.2 i
      have hqi := hq.2 i
      constructor <;> simp [X,Y,smul_eq_mul] <;> positivity
    have hx : Continuous (fun a => X a i) := by
      simp only [X,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      fun_prop
    have hy : Continuous (fun a => Y a i) := by
      simp only [Y,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      fun_prop
    exact (hx.continuousAt.eventually_const_lt hh.1).and
      (hy.continuousAt.eventually_const_lt hh.2)
  obtain ⟨a,ha,hu,hpos⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
    ((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.and
      (hxy.filter_mono nhdsWithin_le_nhds))).exists
  have hx : Law (X a) := by
    refine ⟨?_,fun i => (hpos i).1⟩
    simp only [X,Pi.smul_apply,Pi.add_apply,← Finset.mul_sum,Finset.sum_add_distrib,
      hp.1,hq.1,hw0,smul_eq_mul]
    norm_num
  have hy : Law (Y a) := by
    refine ⟨?_,fun i => (hpos i).2⟩
    simp only [Y,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,hp.1,hq.1,hw0,smul_eq_mul]
    norm_num
  have he : X a - Y a = a • w := by
    ext i
    simp [X,Y,smul_eq_mul]
    ring
  have hw' : reach F S n l (X a - Y a) := by rw [he]; exact hw a
  have hlt := shrink _ _ ha hu hbad
  obtain ⟨e,he1,he2⟩ := exists_between (show mass (P-Q-a • w) / 2 < mass (P-Q) / 2 by linarith)
  apply no_gain i₀ hs hn hx hy hw' e (by linarith [mass_nn (P-Q-a • w)]) (by linarith)
  · rw [show X a - P = (-1/2:ℝ) • (P-Q-a • w) by
          ext i; simp [X,smul_eq_mul]; ring, mass_scale]
    norm_num
    linarith
  · rw [show Y a - Q = (1/2:ℝ) • (P-Q-a • w) by
          ext i; simp [Y,smul_eq_mul]; ring, mass_scale]
    norm_num
    linarith


def grid {r : ℕ} (d : Fin r → Hist I) {m : ℕ} (u : Fin r → Fin m) : Hist I :=
  ∑ j, (u j).val • d j

omit [Fintype I] in
theorem grid_free {r m : ℕ} (d : Fin r → Hist I) (u : Fin r → Fin m)
    {F : Hist I →+ A} (hF : ∀ j, F (d j) = 0) : F (grid d u) = 0 := by
  simp only [grid,map_sum,map_nsmul,hF,smul_zero,Finset.sum_const_zero]

theorem grid_sum {r m : ℕ} (d : Fin r → Hist I) (u : Fin r → Fin m)
    (hs : ∀ j, tangent (d j)) : tangent (grid d u) := by
  unfold tangent at *
  simp only [grid,Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum,hs,smul_zero,Finset.sum_const_zero]

omit [Fintype I] in
theorem grid_lift {r m : ℕ} (d : Fin r → Hist I) (u : Fin r → Fin m) :
    liftZ I (grid d u) = ∑ j, ((u j).val : ℝ) • liftZ I (d j) := by
  simp only [grid,map_sum,map_nsmul,Nat.cast_smul_eq_nsmul]

omit [Fintype I] in
theorem grid_limit {r : ℕ} (d : Fin r → Hist I)
    (n : ℕ → ℕ) (u : ∀ t, Fin r → Fin (n t / (t+1) + 1)) :
    Tendsto (fun t => emp (n t) (grid d (u t))) atTop (𝓝 0) := by
  have hz (j : Fin r) : Tendsto (fun t => (n t : ℝ)⁻¹ * ((u t j).val : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro t
    have h : (u t j).val * (t+1) ≤ n t :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mp (Nat.le_of_lt_succ (u t j).isLt)
    have h' : ((u t j).val:ℝ) * ((t:ℝ)+1) ≤ n t := by exact_mod_cast h
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (t:ℝ)+1)).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ (n t:ℝ)⁻¹)).trans
      inv_mul_le_one
  have h := tendsto_finsetSum (f := fun j t =>
      ((n t:ℝ)⁻¹ * ((u t j).val:ℝ)) • liftZ I (d j)) Finset.univ
      (fun j _ => (hz j).smul (tendsto_const_nhds (x := liftZ I (d j))))
  simpa only [emp,grid_lift,Finset.smul_sum,smul_smul,zero_smul,Finset.sum_const_zero] using h


omit [Fintype J] in
theorem unit_contra {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {n : ℕ → ℕ} (l : Ultrafilter ℕ) (G : Vec I →ₗ[ℝ] Vec J)
    (hk : ∀ v ∈ directions F S n l, G v = 0)
    (U : Submodule ℝ (Vec I)) (hi : ∀ v ∈ U, G v = 0 → v = 0)
    (z : ℕ → Hist I) (hz : ∀ᶠ t in (l : Filter ℕ), nullSteps F S (n t) (z t))
    (hne : ∀ᶠ t in (l : Filter ℕ), emp (n t) (z t) ≠ 0)
    (hu : ∀ t, emp (n t) (z t) ∈ U)
    (hsmall : Tendsto (fun t => emp (n t) (z t)) (l : Filter ℕ) (𝓝 0)) : False := by
  let d t := ‖emp (n t) (z t)‖⁻¹ • emp (n t) (z t)
  have hd : ∀ᶠ t in (l : Filter ℕ), d t ∈ Metric.sphere 0 1 := by
    filter_upwards [hne] with t ht
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) ht
  have hmem : Metric.sphere (0 : Vec I) 1 ∈ (Ultrafilter.map d l) := by
    change Metric.sphere (0 : Vec I) 1 ∈ ((Ultrafilter.map d l) : Filter (Vec I))
    rw [Ultrafilter.coe_map]
    exact hd
  obtain ⟨v,hv,ht⟩ := (isCompact_sphere (0 : Vec I) 1).ultrafilter_le_nhds'
    (Ultrafilter.map d l) hmem
  rw [Ultrafilter.coe_map] at ht
  have ht' : Tendsto d (l : Filter ℕ) (𝓝 v) := ht
  have hW := amplify hz hne hsmall ht'
  have hu' : v ∈ U := U.isClosed_of_finiteDimensional.mem_of_tendsto ht'
    (Eventually.of_forall fun t => U.smul_mem _ (hu t))
  have hzero := hi v hu' (hk v hW)
  simp [hzero] at hv

omit [Fintype I] [Fintype J] in
theorem span_inj {r : ℕ} (d : Fin r → Hist I) (G : Vec I →ₗ[ℝ] Vec J)
    (hi : LinearIndependent ℝ (fun j => G (liftZ I (d j)))) :
    ∀ v ∈ span ℝ (Set.range (fun j => liftZ I (d j))), G v = 0 → v = 0 := by
  intro v hv h0
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [map_sum] at h0
  simp only [map_smul] at h0
  have hc := Fintype.linearIndependent_iff.mp hi c h0
  simp [hc]

omit [Fintype I] [Fintype J] in
theorem grid_distinct {r m : ℕ} {d : Fin r → Hist I} {G : Vec I →ₗ[ℝ] Vec J}
    (hi : LinearIndependent ℝ (fun j => G (liftZ I (d j))))
    (u v : Fin r → Fin m) (hne : u ≠ v) :
    liftZ I (grid d u - grid d v) ≠ 0 := by
  intro h
  apply hne
  rw [map_sub,grid_lift,grid_lift,← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have hg := congrArg G h
  simp only [map_sum,map_smul,map_zero] at hg
  have he := Fintype.linearIndependent_iff.mp hi
    (fun i => ((u i).val:ℝ) - (v i).val) hg
  funext i
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (he i))


/-- A lossless b-bit index conditional on the free table.
It need not be additive. Only S is required to be additive. -/
def Fits (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (b : ℕ → ℕ) : Prop :=
  ∃ enc : ∀ n : ℕ, Hist I → Fin (2 ^ b n), ∀ n x y,
    Legal n x → Legal n y → F x = F y → enc n x = enc n y → S n x = S n y

/-- A non-vanishing grid scale. Failure at all scales produces
an exact collision direction transverse to the limiting kernel. -/
theorem state_bound [Nonempty I] [Nonempty J] {P Q : J → Vec I}
    {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n} {b : ℕ → ℕ} {r : ℕ}
    (hp : ∀ j, Law (P j)) (hq : ∀ j, Law (Q j))
    (hd : ∀ j, 0 < mass (P j - Q j))
    (hs : ∀ j, Safe F S (P j) (Q j))
    (hr : RankBound F (fun j => P j - Q j) r) (hb : Fits F S b) :
    ∃ t : ℕ, ∀ᶠ n in atTop, (n / (t+1) + 1)^r ≤ 2^(b n) := by
  classical
  obtain ⟨enc,henc⟩ := hb
  let i₀ := Classical.arbitrary I
  let j₀ := Classical.arbitrary J
  by_contra hbad

  have hseq : ∀ t : ℕ, ∃ n : ℕ, t ≤ n ∧ 2^(b n) < (n / (t+1) + 1)^r := by
    intro t
    by_contra! h
    exact hbad ⟨t, eventually_atTop.mpr ⟨t,h⟩⟩
  choose n hn hc using hseq
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hsep := fun j => feasible i₀ (hp j) (hq j) (hs j) (hd j) (hn'.mono_left hl)
  choose g hg hker using hsep
  let G : Vec I →ₗ[ℝ] Vec J := LinearMap.pi g
  have hk : ∀ v ∈ directions F S n l, G v = 0 := fun v hv => funext fun j => hker j v hv
  obtain ⟨d,hdF,hi⟩ := transverse F G (hr G hg)
  let p := P j₀
  let m t := n t / (t+1) + 1
  let X (t : ℕ) (u : Fin r → Fin (m t)) : Hist I := base i₀ (n t) p + grid d u
  have he (t : ℕ) : ∃ u v : Fin r → Fin (m t), u ≠ v ∧
      enc (n t) (X t u) = enc (n t) (X t v) := by
    apply Fintype.exists_ne_map_eq_of_card_lt (fun u => enc (n t) (X t u))
    simpa [Fintype.card_fun,m] using hc t
  choose u v huv heq using he
  have leg (a : ∀ t, Fin r → Fin (m t)) : ∀ᶠ t in atTop, Legal (n t) (X t (a t)) := by
    apply legal_limit (hp j₀)
    · apply Eventually.of_forall
      intro t
      simp only [X,Pi.add_apply,Finset.sum_add_distrib,base_sum,
        show ∑ i, grid d (a t) i = 0 from grid_sum _ _ (fun j => (hdF j).1),add_zero]
    · have hh := ((base_limit i₀ (hp j₀)).comp hn').add (grid_limit d n a)
      simpa only [p,X,emp_add,Function.comp_apply,add_zero] using hh
  let z t := grid d (u t) - grid d (v t)
  have hfree := fun {m : ℕ} (a : Fin r → Fin m) => grid_free d a (fun j => (hdF j).2)
  have hz : ∀ᶠ t in (l : Filter ℕ), nullSteps F S (n t) (z t) := by
    apply Eventually.filter_mono hl
    filter_upwards [leg u,leg v] with t hx hy
    have h1 : F (X t (u t)) = F (X t (v t)) := by simp only [X,map_add,hfree]
    have h2 := henc _ _ _ hx hy h1 (heq t)
    have h3 := grid_sum d (u t) (fun j => (hdF j).1)
    have h4 := grid_sum d (v t) (fun j => (hdF j).1)
    unfold tangent at h3 h4
    simp only [X,map_add,add_right_inj] at h2
    simp only [nullSteps,tangent,z,Pi.sub_apply,Finset.sum_sub_distrib,h3,h4,
      map_sub,hfree,h2,sub_self,and_self]
  let U := span ℝ (Set.range (fun j => liftZ I (d j)))
  apply unit_contra l G hk U (span_inj d G hi) z hz
  · apply Eventually.filter_mono hl
    filter_upwards [hn'.eventually (eventually_gt_atTop (0:ℕ))] with t ht
    exact smul_ne_zero (inv_ne_zero (by exact_mod_cast ht.ne' : (n t:ℝ) ≠ 0))
      (grid_distinct hi _ _ (huv t))
  · intro t
    have mem {m : ℕ} (a : Fin r → Fin m) : liftZ I (grid d a) ∈ U := by
      rw [grid_lift]
      exact U.sum_mem fun j _ => U.smul_mem _ (subset_span (Set.mem_range_self j))
    apply U.smul_mem
    rw [show liftZ I (z t) = _ from map_sub (liftZ I) _ _]
    exact U.sub_mem (mem _) (mem _)
  · apply Tendsto.mono_left _ hl
    simpa only [z,emp_sub,sub_zero] using (grid_limit d n u).sub (grid_limit d n v)


theorem from_state_to_bits {b : ℕ → ℕ} {r : ℕ}
    (hc : ∃ t : ℕ, ∀ᶠ n in atTop, (n / (t+1) + 1)^r ≤ 2^(b n)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (r:ℝ) * Real.logb 2 n - C ≤ (b n : ℝ) := by
  obtain ⟨t,ht⟩ := hc
  refine ⟨(r:ℝ) * Real.logb 2 (t+1:ℕ), ?_⟩
  filter_upwards [ht, eventually_gt_atTop (0:ℕ)] with n hn hn0
  have h : n < (n / (t+1)+1) * (t+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp (Nat.lt_succ_self _)
  have hh : n^r ≤ 2^(b n) * (t+1)^r := by
    calc
      _ ≤ ((n / (t+1)+1) * (t+1))^r := Nat.pow_le_pow_left h.le _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hn
  have hreal : (n:ℝ)^r ≤ (2:ℝ)^(b n) * ((t+1:ℕ):ℝ)^r := by exact_mod_cast hh
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  linarith

end Certificate