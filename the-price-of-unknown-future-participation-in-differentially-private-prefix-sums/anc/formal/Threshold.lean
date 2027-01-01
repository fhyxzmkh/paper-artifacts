import Benchmark
open Finset Real Filter
noncomputable section
namespace Roster.Depth
open Scan Draw Oracle
variable {T K d : ℕ}

theorem score_bound {c : ℝ} (ht : 0 < T) (hd : 0 < d) (hc : 0 < c)
    (alg : ∀ σ, Guarantees σ T K c) (one : Prop) (path : Bool) :
    c ∈ upperBounds (ratios T K d one path) := by
  rintro _ ⟨S,r,F,hr,cap,_,rfl⟩
  have ok := feasible hd cap hc (alg S)
  cases path with
  | false => exact dominates hr hd ht ok
  | true =>
    have low : (0:ℝ) ∈ lowerBounds (factors F d) := fun _ h => h.1.le
    exact csInf_le ⟨0,low⟩ ok

theorem sandwich (hk : 0 < K) (ht : 0 < T) (hd : 0 < d) (one : Prop) (path : Bool) :
    1/278528000 * min (clipped K T) (depth T) ≤ worst T K d one path ∧
    worst T K d one path ≤ 5242881*K ∧
    worst T K d one path ≤ 1310721*√((K:ℝ)*depth T) := by
  obtain ⟨y,hy,l⟩ := lower_witness hk ht hd one path
  have dp := (depth_spec ht).1
  have a := score_bound (K:=K) ht hd (by positivity : (0:ℝ)<5242881*K)
    (fun _ => constant_tree hk ht) one path
  have b := score_bound (K:=K) ht hd (by positivity : (0:ℝ)<1310721*√((K:ℝ)*depth T))
    (fun _ => causal hk ht) one path
  exact ⟨l.trans (le_csSup ⟨_,a⟩ hy),csSup_le ⟨_,hy⟩ a,csSup_le ⟨_,hy⟩ b⟩

/-- True selects one reporter. The Boolean flag selects pathwise normalization.
All rates hold uniformly in the common finite dimension, which may vary with i. -/
theorem exact_threshold (K T d : ℕ → ℕ) (one : Prop) (path : Bool)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop)
    (hk : ∀ i, 0 < K i) (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < d i) :
    (∀ i, worst (T i) (K i) (d i) one path ≤ 5242881 * K i) ∧
    (linear K (fun i => worst (T i) (K i) (d i) one path) ↔
      linear K (fun i => log (T i : ℝ))) := by
  have s := fun i => sandwich (hk i) (ht i) (hd i) one path
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun i => (s i).2.1,?_⟩
  constructor
  · rintro ⟨c,hc,claim⟩
    let v := (c/1310721)^2
    have hv : 0 < v := by unfold v; positivity
    refine ⟨v/2*log 2,by positivity,?_⟩
    filter_upwards [claim,grow.eventually (eventually_ge_atTop (2/v))] with i g big
    have nz : (0:ℝ)<K i := by exact_mod_cast hk i
    have dp := depth_spec (ht i)
    have e : (c/1310721) * K i ≤ √((K i:ℝ)*depth (T i)) := by
      linarith [g.trans (s i).2.2]
    have r := pow_le_pow_left₀ (by positivity) e 2
    rw [sq_sqrt (mul_nonneg nz.le dp.1.le),mul_pow] at r
    have vc : v * K i ≤ depth (T i) := by
      apply le_of_mul_le_mul_right _ nz
      unfold v
      linarith
    have two := (div_le_iff₀ hv).mp big
    apply le_trans _ dp.2.2.1
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  · rintro ⟨c,hc,claim⟩
    refine ⟨1/278528000 * min 1 (c/log 2),mul_pos (by norm_num)
      (lt_min (by norm_num) (by positivity)),?_⟩
    filter_upwards [claim] with i g
    obtain ⟨_,h,_,u⟩ := depth_spec (ht i)
    have t : min 1 (c/log 2) * K i ≤ depth (T i) := by
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hl).mpr (g.trans u)
    have z : min 1 (c/log 2) * K i ≤ (K i:ℝ) :=
      mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_min (le_min z (t.trans h)) t)
      (by norm_num)) (s i).1

#print axioms score_bound
#print axioms sandwich
#print axioms exact_threshold
end Roster.Depth
