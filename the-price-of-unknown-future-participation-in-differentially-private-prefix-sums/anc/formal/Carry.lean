import Quadratic
open Finset Real
noncomputable section
namespace Roster.Oracle
open Scan Draw Noise
variable {T n m w r : ℕ}

theorem local_tree (T a N : ℕ) (fit : N ≤ T) :
    ∃ A : Noise T, trace A.mat ≤ 4*(depth T)^2*N ∧
      ∀ t, a ≤ t → t < a+N → ∀ x, (dot (seg T t (a+N)) x)^2 ≤ form A.mat x := by
  obtain ⟨A,t,q⟩ := tree T 1 (Nat.log 2 T + 1) a N
    (fit.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le)
  refine ⟨A,t.trans ?_,?_⟩
  · simp only [Nat.cast_one,mul_one,Nat.cast_add,depth]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [show (0:ℝ) ≤ ↑(Nat.log 2 T) by positivity]
  · intro i l u x
    simpa only [Nat.mul_one,Nat.add_sub_of_le l] using q (i-a) (by omega) x

theorem fresh_tree (T : ℕ) : ∃ A : Noise T, trace A.mat ≤ 4*(depth T)^2*T ∧
    ∀ (i : Fin T) x, (dot (step T i.val) x)^2 ≤ form A.mat x := by
  obtain ⟨A,t,q⟩ := local_tree T 0 T le_rfl
  refine ⟨A,t,?_⟩
  intro i x
  have e : step T T = 0 := funext fun j => by simp [step,not_le.mpr j.isLt]
  simpa only [seg,Nat.zero_add,e,sub_zero] using q i.val (Nat.zero_le _) (by simp) x

def block (a : Stage n) : Fin (2^n) :=
  ⟨a.val / (2^n)^2, (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    convert a.isLt using 1
    ring)⟩

private theorem shallow (n : ℕ) : (2*(n:ℝ)+1)^2 ≤ 9 * (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _|n
    · norm_num
    rcases n with _|n
    · norm_num
    rw [pow_succ (2:ℝ) (n+1+1)]
    push_cast at *
    nlinarith [show (0:ℝ) ≤ n by positivity]

theorem layer_tree (T a N n : ℕ) (fit : (2^n)^3*N ≤ T) :
    ∃ B : Noise T, trace B.mat ≤ 20*T ∧
      ∀ i ≤ (2^n)^2, ∀ x, (dot (step T (a+i*N)) x)^2 ≤ form B.mat x := by
  let M := (2^n)^2
  obtain ⟨C,t,q⟩ := tree T N (2*n) a M (by unfold M; rw [← pow_mul,mul_comm n])
  let v := step T (a+M*N)
  refine ⟨times 2 (by norm_num) (add C (outer v)),?_,?_⟩
  · have ft : (2:ℝ)^n*M*N ≤ T := by
      exact_mod_cast (show 2^n*M*N ≤ T by unfold M; convert fit using 1; ring)
    have u : trace C.mat ≤ 9*T := by
      apply t.trans
      push_cast
      have s := mul_le_mul_of_nonneg_right (shallow n) (show 0 ≤ (↑M:ℝ)*N by positivity)
      linarith
    rw [trace_times,trace_add]
    linarith [show trace (outer v).mat ≤ T from tail_trace T _]
  · intro i hi x
    rw [form_times,form_add,form_outer,split_step _ (a+M*N)]
    nlinarith [q i hi x,sq_nonneg (dot (seg T (a+i*N) (a+M*N)) x - dot v x)]

theorem carries {F : Bundle n T m w r} (hf : Layered F) (p : Fin r) :
    ∃ B : Fin (2^n) → Noise T, (∀ l, trace (B l).mat ≤ 20*T) ∧
      ∀ (a : Stage n) x, (dot (step T ((F.L p).start a + (m+1)*w)) x)^2 ≤
        form (B (block a)).mat x := by
  let N := (m+1)*w
  let M := (2^n)^2
  let pad := T - (2^n)^3*N
  choose B t q using fun l : Fin (2^n) => layer_tree T (pad+l.val*M*N) N n hf.2.1
  refine ⟨B,t,?_⟩
  intro a x
  have l : (block a).val*M ≤ a.val := Nat.div_mul_le_self _ _
  have u : a.val < (block a).val*M+M := by
    have h := Nat.lt_mul_div_succ a.val (show 0 < M by positivity)
    rw [Nat.mul_add,mul_one,mul_comm M] at h
    exact h
  let j := a.val-(block a).val*M+1
  have eq : (F.L p).start a + (m+1)*w = pad+(block a).val*M*N+j*N := by
    rw [hf.2.2.1]
    change pad + a.val*N+N = _
    have e : (block a).val*M + j = a.val+1 := by unfold j; omega
    rw [add_assoc pad ((block a).val*M*N),← Nat.add_mul,e,Nat.succ_mul,add_assoc]
  rw [eq]
  exact q _ j (show j ≤ M by unfold j; omega) x

#print axioms carries
#print axioms fresh_tree
end Roster.Oracle
