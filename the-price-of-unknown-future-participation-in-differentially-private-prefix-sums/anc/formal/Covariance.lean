import Scan
open Finset Real
noncomputable section
namespace Roster.Scan
open Transfer
variable {T m w : ℕ} {σ : Type}

abbrev Mat (T : ℕ) := Fin T → Vec T
def applyM (B : Mat T) (v : Vec T) : Vec T := fun i => dot (B i) v
def Positive (B : Mat T) : Prop := ∀ x : Vec T, x ≠ 0 → 0 < dot x (applyM B x)
def Sym (B : Mat T) : Prop := ∀ i j, B i j = B j i
def Lower (H : Mat T) : Prop := (∀ i j, i < j → H i j = 0) ∧ (∀ i, 0 < H i i)

def extendRow (d : ℝ) (x : Vec T) : Vec (T+1) := Fin.cons d x
@[simp] theorem er0 (d : ℝ) (x : Vec T) : extendRow d x 0 = d := by simp [extendRow]
@[simp] theorem ers (d : ℝ) (x : Vec T) (i : Fin T) :
    extendRow d x i.succ = x i := by simp [extendRow]

theorem dot_cons (a b : ℝ) (x y : Vec T) :
    dot (extendRow a x) (extendRow b y) = a*b + dot x y := by
  unfold dot
  rw [Fin.sum_univ_succ]
  simp

theorem corner_pos (B : Mat (T+1)) (pd : Positive B) : 0 < B 0 0 := by
  have h : extendRow (T := T) 1 0 ≠ 0 := by
    intro eq
    have e := congrFun eq 0
    simp at e
  have f := pd _ h
  unfold applyM dot at f
  rw [Fin.sum_univ_succ] at f
  simp only [er0,ers,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,one_mul] at f
  rw [Fin.sum_univ_succ] at f
  simpa using f

theorem schur (B : Mat (T+1)) (d : ℝ) (v : Vec T)
    (sym : Sym B) (pd : Positive B) (diag : B 0 0 = d^2)
    (col : ∀ i : Fin T, B i.succ 0 = d * v i) (hd : 0 < d) :
    Positive (fun i j : Fin T => B i.succ j.succ - v i * v j) := by
  intro x hx
  let a := -(dot v x)/d
  have ha : d*a + dot v x = 0 := by unfold a; field_simp; ring
  have h : extendRow a x ≠ 0 := by
    intro eq
    apply hx
    funext i
    simpa using congrFun eq i.succ
  have h0 : applyM B (extendRow a x) 0 = 0 := by
    unfold applyM dot
    rw [Fin.sum_univ_succ, er0,diag]
    simp_rw [ers,show ∀ i : Fin T, B 0 i.succ = d * v i from
      fun i => (sym _ _).trans (col i),mul_assoc d, ← mul_sum]
    unfold dot at ha
    linarith [congrArg (fun r : ℝ => d*r) ha]
  have hi (i : Fin T) : applyM B (extendRow a x) i.succ =
      applyM (fun j k : Fin T => B j.succ k.succ - v j * v k) x i := by
    unfold applyM dot
    rw [Fin.sum_univ_succ,er0,col]
    simp only [ers,sub_mul,sum_sub_distrib,mul_assoc (v i), ← mul_sum]
    unfold dot at ha
    linarith [congrArg (fun r : ℝ => v i*r) ha]
  have p := pd _ h
  unfold dot at p
  rw [Fin.sum_univ_succ,h0,mul_zero,zero_add] at p
  unfold dot
  simpa only [ers,hi] using p

def join (d : ℝ) (v : Vec T) (G : Mat T) : Mat (T+1) :=
  Fin.cons (extendRow d 0) (fun i => extendRow (v i) (G i))
@[simp] theorem j0 (d : ℝ) (v : Vec T) (G : Mat T) :
    join d v G 0 = extendRow d 0 := by simp [join]
@[simp] theorem js (d : ℝ) (v : Vec T) (G : Mat T) (i : Fin T) :
    join d v G i.succ = extendRow (v i) (G i) := by simp [join]

theorem cholesky (B : Mat T) (sym : Sym B) (pd : Positive B) :
    ∃ H : Mat T, Lower H ∧ cov H = B := by
  induction T with
  | zero =>
    exact ⟨B, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      funext (fun i => Fin.elim0 i)⟩
  | succ N ih =>
    let d := √(B 0 0)
    have hd : 0 < d := sqrt_pos_of_pos (corner_pos B pd)
    have diag : B 0 0 = d^2 := (sq_sqrt (corner_pos B pd).le).symm
    let v : Vec N := fun i => B i.succ 0 / d
    have col (i : Fin N) : B i.succ 0 = d*v i := by unfold v; field_simp
    have sp := schur B d v sym pd diag col hd
    obtain ⟨G,hg,cg⟩ := ih _ (fun i j => by rw [sym i.succ j.succ,mul_comm]) sp
    refine ⟨join d v G,⟨?_,?_⟩,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · simp
      · simp
      · simpa using hg.1 _ _
    · intro i
      cases i using Fin.cases
      · simpa using hd
      · simpa using hg.2 _
    · funext i j
      unfold cov
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [dot,Fin.sum_univ_succ,diag,pow_two]
      · rename_i j
        rw [sym 0 j.succ,col,j0,js,dot_cons]
        simp [dot]
      · rename_i i
        rw [col,j0,js,dot_cons]
        simp [dot,mul_comm]
      · rename_i i j
        rw [js,js,dot_cons]
        have e := congrFun (congrFun cg i) j
        unfold cov at e
        linarith

/-- An exact way to write the scalar Mahalanobis test without inverting B:
    Bz = y, zᵀ y ≤ 1. The noise can have arbitrary temporal correlations. -/
def Covers (B : Mat T) (y : Vec T) : Prop :=
  ∃ z : Vec T, applyM B z = y ∧ dot z y ≤ 1

def adj (H : Mat T) (x : Vec T) : Vec T := fun j => ∑ i, x i * H i j

theorem gram (H : Mat T) (z : Vec T) : applyM (cov H) z = applyM H (adj H z) := by
  funext i
  simp only [applyM,cov,dot,adj,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem pull (H : Mat T) {y : Vec T} (h : Covers (cov H) y) :
    ∃ x : Vec T, applyM H x = y ∧ energy x ≤ 1 := by
  obtain ⟨z,hz,le⟩ := h
  rw [gram] at hz
  refine ⟨adj H z,hz,?_⟩
  have e : energy (adj H z) = dot z (applyM H (adj H z)) := by
    unfold energy
    simp only [dot,applyM,mul_sum,pow_two]
    rw [sum_comm (s := univ) (t := univ) (f := fun i j => z i * (H i j * adj H z j))]
    refine sum_congr rfl fun i _ => ?_
    conv => lhs; lhs; unfold adj
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [e,hz]
  exact le

theorem triangular_unique (H : Mat T) (hl : Lower H) {x y : Vec T}
    (h : applyM H x = applyM H y) : x = y := by
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have f : ∑ j, H t j * (x j - y j) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun h t)
    rw [sum_eq_single t] at f
    · exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (hl.2 t).ne')
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · rw [ih j lt,sub_self,mul_zero]
      · rw [hl.1 _ _ lt,zero_mul]
    · simp

namespace Layout
variable (L : Layout σ T m w) [Fintype σ]

/-- Necessary privacy tests on actual single-user changes. Fresh fillers
    are included in the single-time tests. -/
def Gaussian (B : Mat T) : Prop :=
  Sym B ∧ Positive B ∧
  (∀ i : Fin T, Covers B (fun t => if i ≤ t then 1 else 0)) ∧
  (∀ o : Fin w, ∀ i : Fin (m+1), ∀ z : σ → ℝ, (∀ a, z a = 1 ∨ z a = -1) →
    Covers B (fun t => ∑ a ∈ L.visits o, z a * (if L.hit a o i ≤ t then 1 else 0)))

theorem whiten {B : Mat T} (h : L.Gaussian B) :
    ∃ A : Factor T, cov A.H = B ∧ L.Private A := by
  obtain ⟨sym,pd,events,signed⟩ := h
  obtain ⟨H,hl,rfl⟩ := cholesky B sym pd
  have event (i : Fin T) := pull H (events i)
  let Q i := (event i).choose
  have dec (t i : Fin T) : dot (H t) (Q i) = if i ≤ t then 1 else 0 :=
    congrFun (event i).choose_spec.1 t
  refine ⟨⟨H,Q,hl.1,hl.2,dec⟩, rfl, ?_⟩
  intro o i z hz
  obtain ⟨x,hx,ex⟩ := pull H (signed o i z hz)
  let y := fun j => ∑ a ∈ L.visits o, z a * Q (L.hit a o i) j
  have eq : applyM H y = applyM H x := by
    rw [hx]
    funext t
    simp only [applyM, dot, y, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← dec]
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  change energy y ≤ 1
  rw [triangular_unique H hl eq]
  exact ex
end Layout

#print axioms cholesky
#print axioms triangular_unique
#print axioms Layout.whiten
end Roster.Scan
