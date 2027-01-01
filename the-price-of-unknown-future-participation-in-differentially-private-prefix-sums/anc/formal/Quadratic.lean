import PublicLower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open Finset Real
noncomputable section
namespace Roster.Oracle
open Scan Draw
variable {T n m w r K : ℕ} {σ : Type}

def form (B : Mat T) (x : Vec T) : ℝ := dot x (applyM B x)

structure Noise (T : ℕ) where
  mat : Mat T
  sym : Sym mat
  pos : ∀ x, 0 ≤ form mat x

namespace Noise
def add (A B : Noise T) : Noise T where
  mat i j := A.mat i j + B.mat i j
  sym i j := by dsimp only; rw [A.sym i j,B.sym i j]
  pos x := by
    simpa only [form,dot,applyM,add_mul,mul_add,sum_add_distrib] using
      add_nonneg (A.pos x) (B.pos x)

@[simp] theorem form_add (A B : Noise T) (x : Vec T) :
    form (add A B).mat x = form A.mat x + form B.mat x := by
  simp only [form,dot,applyM,add,add_mul,mul_add,sum_add_distrib]

@[simp] theorem trace_add (A B : Noise T) :
    trace (add A B).mat = trace A.mat + trace B.mat := by
  simp only [add,trace,sum_add_distrib]

theorem scaled (B : Mat T) (x : Vec T) (v : ℝ) :
    form (fun i j => v * B i j) x = v * form B x := by
  simp only [form,dot,applyM,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def times (v : ℝ) (hv : 0 ≤ v) (A : Noise T) : Noise T where
  mat i j := v * A.mat i j
  sym i j := by dsimp only; rw [A.sym i j]
  pos x := (scaled A.mat x v).symm ▸ mul_nonneg hv (A.pos x)

@[simp] theorem form_times (v : ℝ) (hv : 0 ≤ v) (A : Noise T) (x : Vec T) :
    form (times v hv A).mat x = v * form A.mat x := scaled _ _ _

@[simp] theorem trace_times (v : ℝ) (hv : 0 ≤ v) (A : Noise T) :
    trace (times v hv A).mat = v * trace A.mat := by
  simp only [times,trace,mul_sum]

variable {ι : Type} [Fintype ι]
theorem distribute (A : ι → Noise T) (x : Vec T) :
    form (fun i j => ∑ k, (A k).mat i j) x = ∑ k, form (A k).mat x := by
  simp only [form,applyM,dot,sum_mul,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun k i => ∑ j, x i * ((A k).mat i j * x j))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def collect (A : ι → Noise T) : Noise T where
  mat i j := ∑ k, (A k).mat i j
  sym i j := sum_congr rfl fun k _ => (A k).sym i j
  pos x := by rw [distribute]; exact sum_nonneg fun i _ => (A i).pos x

@[simp] theorem form_collect (A : ι → Noise T) (x : Vec T) :
    form (collect A).mat x = ∑ k, form (A k).mat x := distribute _ _

@[simp] theorem trace_collect (A : ι → Noise T) :
    trace (collect A).mat = ∑ k, trace (A k).mat := by
  unfold trace
  exact sum_comm

theorem outer_form (v x : Vec T) :
    form (fun i j => v i * v j) x = (dot v x)^2 := by
  simp only [form,dot,applyM,pow_two,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def outer (v : Vec T) : Noise T where
  mat i j := v i * v j
  sym i j := mul_comm _ _
  pos x := by rw [outer_form]; exact sq_nonneg _

@[simp] theorem form_outer (v x : Vec T) :
    form (outer v).mat x = (dot v x)^2 := outer_form _ _

def eye (T : ℕ) : Noise T where
  mat i j := if i = j then 1 else 0
  sym i j := by simp [eq_comm]
  pos x := by
    simp [form,dot,applyM]
    exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem eye_pd (T : ℕ) : Positive (eye T).mat := by
  intro x hx
  have h : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := h
  simp [eye,dot,applyM]
  exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

@[simp] theorem trace_eye (T : ℕ) : trace (eye T).mat = T := by simp [eye,trace]

theorem regular (B : Noise T) : Positive (add (eye T) B).mat := by
  intro x hx
  change 0 < form _ x
  rw [form_add]
  exact add_pos_of_pos_of_nonneg (eye_pd T x hx) (B.pos x)
end Noise

/-- The dual estimate is turned into the actual inverse-energy witness. -/
theorem recover {B : Mat T} (pd : Positive B) (y : Vec T) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ x : Vec T, (dot y x)^2 ≤ c * form B x) :
    ∃ z : Vec T, applyM B z = y ∧ dot z y ≤ c := by
  let M : Vec T →ₗ[ℝ] Vec T := {
    toFun := applyM B
    map_add' := by
      intro v w
      funext i
      simp [applyM,dot,mul_add,sum_add_distrib]
    map_smul' := by
      intro a v
      funext i
      simp [applyM,dot,mul_sum,mul_left_comm]
  }
  have inj : Function.Injective M := by
    intro v w h
    have eq : M (v-w) = 0 := by rw [map_sub,h,sub_self]
    by_contra ne
    have pos := pd (v-w) (sub_ne_zero.mpr ne)
    change 0 < dot (v-w) (M (v-w)) at pos
    simp [eq,dot] at pos
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj y
  change applyM B z = y at hz
  refine ⟨z,hz,?_⟩
  have b := bound z
  have comm : dot y z = dot z y := sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm,form,hz] at b
  by_cases h : z = 0
  · subst z
    simpa [dot] using hc
  · have p := pd z h
    rw [hz] at p
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using b) p

open Noise

def step (T a : ℕ) : Vec T := fun i => if a ≤ i.val then 1 else 0
def seg (T a b : ℕ) : Vec T := step T a - step T b

theorem split_dot (a b c : ℕ) (x : Vec T) :
    dot (seg T a c) x = dot (seg T a b) x + dot (seg T b c) x := by
  simp only [dot,seg,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

theorem split_step (a b : ℕ) (x : Vec T) :
    dot (step T a) x = dot (seg T a b) x + dot (step T b) x := by
  simp only [dot,seg,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_add_cancel]

theorem tail_trace (T a : ℕ) : trace (outer (step T a)).mat ≤ T := by
  calc
    _ ≤ ∑ _ : Fin T, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      simp only [outer,step]
      split <;> norm_num
    _ = _ := by simp

theorem span_trace (T a b : ℕ) (hab : a ≤ b) :
    trace (outer (seg T a b)).mat ≤ ↑(b-a) := by
  let s := univ.filter fun i : Fin T => a ≤ i.val ∧ i.val < b
  have cap : s.card ≤ b-a := by
    rw [← card_range (b-a)]
    apply card_le_card_of_injOn (fun i => i.val-a)
    · intro i hi
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj eq
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      dsimp at eq
      exact Fin.ext (by omega)
  unfold trace
  rw [← sum_subset (subset_univ s) (by
    intro i _ h
    simp only [s,mem_filter,mem_univ,true_and] at h
    simp only [outer,seg,Pi.sub_apply,step]
    split_ifs <;> first | omega | norm_num)]
  calc
    _ ≤ ∑ _ ∈ s, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨l,u⟩ := (mem_filter.mp hi).2
      simp [outer,seg,step,l,not_le.mpr u]
    _ = ↑s.card := by simp
    _ ≤ _ := by exact_mod_cast cap

private theorem grow {a b u c : ℝ} (hc : 0 < c) (h : a^2 ≤ c*u) :
    (a+b)^2 ≤ (c+1)*(u+b^2) := by
  apply le_of_mul_le_mul_left _ hc
  nlinarith [sq_nonneg (a-c*b),mul_le_mul_of_nonneg_left h (show 0 ≤ c+1 by linarith)]

/-- A suffix beginning on any cell boundary, truncated at the right edge.
    The trace accounts for occupied time only, including at partial nodes. -/
theorem grid (T d h : ℕ) (a n : ℕ) (hn : n ≤ 2^h) :
    ∃ A : Noise T, trace A.mat ≤ (↑h+1) * n * d ∧
      ∀ i ≤ n, ∀ x, (dot (seg T (a+i*d) (a+n*d)) x)^2 ≤ (↑h+1)*form A.mat x := by
  induction h generalizing a n with
  | zero =>
    refine ⟨outer (seg T a (a+n*d)),?_,?_⟩
    · simpa using span_trace T a (a+n*d) (by omega)
    · intro i hi x
      rcases show i = 0 ∨ i = n by norm_num at hn; omega with e|e
      · simp [e]
      · subst i
        simp only [seg,sub_self,dot,Pi.zero_apply,zero_mul,sum_const_zero]
        have p := (outer (seg T a (a+n*d))).pos x
        simpa [seg] using p
  | succ h ih =>
    let b := min n (2^h)
    let c := n-b
    have bc : b+c=n := by unfold c b; omega
    obtain ⟨A,ta,qa⟩ := ih a b (min_le_right _ _)
    obtain ⟨B,tb,qb⟩ := ih (a+b*d) c (by rw [pow_succ] at hn; unfold c b; omega)
    have ed : a+b*d+c*d=a+n*d := by rw [add_assoc,← Nat.add_mul,bc]
    rw [ed] at qb
    let V := seg T (a+b*d) (a+n*d)
    refine ⟨add (add A B) (outer V),?_,?_⟩
    · have u := span_trace T (a+b*d) (a+n*d) (by omega)
      rw [show a+n*d-(a+b*d)=c*d by omega, Nat.cast_mul] at u
      have e : (↑b:ℝ)+c=n := by exact_mod_cast bc
      rw [trace_add,trace_add,Nat.cast_succ,← e]
      unfold V
      nlinarith [show 0 ≤ (↑b:ℝ)*d by positivity]
    · intro i hi x
      rw [form_add,form_add,form_outer,Nat.cast_succ]
      have hp : (0:ℝ)<↑h+1 := by positivity
      by_cases l : i ≤ b
      · rw [split_dot _ (a+b*d)]
        apply (grow (b := dot V x) hp (qa i l x)).trans
        exact mul_le_mul_of_nonneg_left (by linarith [B.pos x]) (by positivity)
      · have t := qb (i-b) (by omega) x
        rw [add_assoc,← Nat.add_mul,show b+(i-b)=i by omega] at t
        apply t.trans
        exact mul_le_mul (by linarith) (by linarith [A.pos x,sq_nonneg (dot V x)])
          (B.pos x) (by positivity)

theorem tree (T d h a n : ℕ) (hn : n ≤ 2^h) :
    ∃ A : Noise T, trace A.mat ≤ (↑h+1)^2 * n * d ∧
      ∀ i ≤ n, ∀ x, (dot (seg T (a+i*d) (a+n*d)) x)^2 ≤ form A.mat x := by
  obtain ⟨A,t,q⟩ := grid T d h a n hn
  refine ⟨times (↑h+1) (by positivity) A,?_,by simp only [form_times]; exact q⟩
  rw [trace_times]
  apply (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ ↑h+1 by positivity)).trans
  exact le_of_eq (by ring)

#print axioms recover
#print axioms tree
end Roster.Oracle
