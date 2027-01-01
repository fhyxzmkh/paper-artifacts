import PublicRoster

open Finset Filter Real
open scoped Topology
noncomputable section
namespace Roster.Draw
open Scan
variable {n w T K m r : ℕ}

theorem packing {D w : ℕ} (dp : 0 < D)
    (e : w = max 2 (16^(D-1))) :
    D^3*w ≤ 2^(7*D) := by
  have w0 : w ≤ 2^(4*D) := by
    rw [e]
    apply max_le
    · exact le_trans (by decide : 2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have d : D^3 ≤ 2^(3*D) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine (Nat.mul_le_mul d w0).trans_eq ?_
  rw [← pow_add,show 3*D+4*D=7*D by omega]

theorem times {D w N : ℕ} (dp : 0 < D)
    (ew : w = max 2 (16^(D-1))) (en : N = T/(D^3*w))
    (many : 2^(9*D) ≤ N) :
    4 ≤ N-1 ∧ D^3*((N-1+1)*w) ≤ T ∧ T ≤ 2*(D^3*((N-1+1)*w)) ∧
    Nat.log 2 T + 1 ≤ 5*level (N-1) := by
  let q := level (N-1)
  let M := D^3*w
  have wp : 0 < w := by rw [ew]; exact lt_of_lt_of_le (by decide) (le_max_left _ _)
  have mp : 0 < M := by unfold M; positivity
  have b : 2^9 ≤ N := (Nat.pow_le_pow_right (by decide) (show 9 ≤ 9*D by omega)).trans many
  have fit : M*N ≤ T := by rw [en,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have tail : T < M*(N+1) := by rw [en]; exact Nat.lt_mul_div_succ T mp
  have id : D^3*((N-1+1)*w) = M*N := by
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
    unfold M
    ring
  rw [id]
  refine ⟨by omega, fit, ?_, ?_⟩
  · apply le_trans tail.le
    rw [show 2*(M*N)=M*(2*N) by ring]
    exact Nat.mul_le_mul_left M (by omega)
  have tp : 0 < T := lt_of_lt_of_le (Nat.mul_pos mp (by omega)) fit
  have qd : 4*D ≤ q := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    rw [show 4^(4*D) = 2^(8*D) from by
      rw [show 4=(2:ℕ)^2 from rfl,← pow_mul]; congr 1; omega]
    have ll := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 8*D < 9*D by omega)
    omega
  have upper : N ≤ 4^(q+1) := by
    have l : N-1 < 4^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have a : T < 2^(7*D + (2*(q+1)+1)) := by
    apply lt_of_lt_of_le tail
    rw [pow_add, pow_succ (2:ℕ) (2*(q+1)),pow_mul (2:ℕ) 2 (q+1)]
    apply Nat.mul_le_mul (packing dp ew)
    change N+1 ≤ 4^(q+1)*2
    omega
  have z := Nat.log_lt_of_lt_pow tp.ne' a
  change Nat.log 2 T + 1 ≤ 5*q
  omega

theorem normalized {D w N q k L : ℝ}
    (hd : 0 < D) (hw : 0 ≤ w) (hn : 0 ≤ N)
    (hl : 0 ≤ L) (cap : k ≤ 2*D)
    (bound : L ≤ 5*q) (t : ℝ) (ht : 0 ≤ t) (fill : t ≤ 2*(D^3*(N*w))) :
    k*t*L^2 ≤ 100*((N*w*q^2)*D^4) := by
  calc
    _ ≤ (2*D)*(2*(D^3*(N*w)))*(5*q)^2 :=
      mul_le_mul (mul_le_mul cap fill ht (by positivity)) (pow_le_pow_left₀ hl bound 2)
        (by positivity) (by positivity)
    _ = _ := by ring

def exponent (K : ℕ) := Nat.log 2 K
def lastScan (T K : ℕ) := count T (exponent K) - 1
abbrev Sample (T K r : ℕ) := Bundle (exponent K) T (lastScan T K) (width (exponent K)) r

theorem parameters (hk : 0 < K) (big : 2^(16*K) ≤ T) :
    4 ≤ lastScan T K ∧ (2^exponent K)^3 * ((lastScan T K + 1)*width (exponent K)) ≤ T ∧
    T ≤ 2*((2^exponent K)^3 * ((lastScan T K + 1)*width (exponent K))) ∧
    Nat.log 2 T + 1 ≤ 5*level (lastScan T K) := by
  have dp : 0 < (2:ℕ)^exponent K := by positivity
  exact times dp rfl rfl (Horizon.slots dp (Horizon.dyadic hk).1 big)

/-- No allocation adversary, geometric trace bound or spectrum hypothesis
    is required. This is a lower bound on the numerator, not a ratio. -/
theorem public_lower (hk : 0 < K) (big : 2^(16*K) ≤ T) :
    ∃ (r : ℕ) (F : Sample T K r), Layered F ∧ Writes F ∧
      (∀ x u, (support (F.L x) u).card ≤ K) ∧
      (∀ x, ∃ z, Alloc F x z ∧ fee z ≤ 5*((2:ℝ)^exponent K)^3) ∧
      ∀ B, RowPolicy F B → ∃ x,
        (K:ℝ)*T*(depth T)^2 ≤ 102400 * trace (B x) := by
  have ⟨hm,fit,fill,dep⟩ := parameters hk big
  let h := exponent K
  let z := lastScan T K
  have hw : size h ≤ width h := le_max_right _ _
  obtain ⟨r,F,reg,wr,cap,off,lower⟩ := concrete h T z (width h) hw fit hm
  have hd := Horizon.dyadic hk
  refine ⟨r,F,reg,wr,fun p u => (cap p u).trans hd.1,off,?_⟩
  intro B pol
  obtain ⟨p,lo⟩ := lower B pol
  refine ⟨p,?_⟩
  have bound : depth T ≤ 5*(level z:ℝ) := by unfold depth; exact_mod_cast dep
  have fill' : (T:ℝ) ≤ 2*(((2:ℝ)^h)^3*(((z:ℝ)+1)*width h)) := by exact_mod_cast fill
  have cap' : (K:ℝ) ≤ 2*(2:ℝ)^h := by exact_mod_cast hd.2.le
  have e := normalized (by positivity) (by positivity) (by positivity)
    (by unfold depth; positivity) cap' bound _ (by positivity) fill'
  unfold weight at lo
  linarith only [e,lo]

/-- Witness for the benchmark and an upper bound on the offline channels.
    Only the public grid and a pathwise offline allocation may be used.
    No lower certificate is an input. -/
def Channel (F : Sample T K r) (y : ℝ) : Prop :=
  ∃ (B : Fin r → Mat T) (C O : ℝ),
    RowPolicy F B ∧ (∀ x, trace (B x) ≤ C) ∧ 0 < O ∧ C/O ≤ y ∧
    ∀ cost : ℝ, (∀ x, ∃ z, Alloc F x z ∧ fee z ≤ cost) →
      O ≤ volume (exponent K) (lastScan T K) (width (exponent K)) *
      ((√((121/25)*cost/((2:ℝ)^exponent K)^3)+7/5)^2+1)

def Comparison (T K : ℕ) (y : ℝ) :=
  ∀ (r : ℕ) (F : Sample T K r), Layered F → Channel F y

theorem source_of_comparison {y : ℝ} (hk : 0 < K) (big : 2^(16*K) ≤ T)
    (h : Comparison T K y) : Source T K y := by
  have fit := (parameters hk big).2.1
  have hw : size (exponent K) ≤ width (exponent K) := le_max_right _ _
  obtain ⟨r,F,reg,wr,hard⟩ := realize _ _ _ _ hw fit
  obtain ⟨B,C,O,pol,tc,po,rat,upper⟩ := h r F reg
  refine ⟨r,F,B,C,O,hard,policy F B pol,tc,po,rat,?_⟩
  intro g hg
  apply upper
  intro p
  obtain ⟨z,hz,eq⟩ := wr p g hg
  exact ⟨z,hz,eq.le⟩

theorem public_threshold (K T : ℕ → ℕ) (X : ℕ → ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop) (ht : ∀ i, 0 < T i)
    (baseBound : ∀ i, 1 ≤ X i (K i)) (mono : ∀ i, Monotone (X i))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (trees : ∀ i, ∃ S : Set ℝ, IsLUB S (X i (K i)) ∧
      ∀ y ∈ S, TreeBounds (T i) (clipped (K i) (T i)) (depth (T i)) a c y)
    (inputs : ∀ i d : ℕ, 0 < d → 2^(16*d) ≤ T i → Comparison (T i) d (X i d)) :
    (∀ᶠ i in atTop, X i (K i) ≤ c*√(a+1) * (K i : ℝ)) ∧
    (linear K (fun i => X i (K i)) ↔ linear K (fun i => log (T i : ℝ))) := by
  exact covariance_threshold K T X grow ht baseBound mono a c ha hc trees
    (fun i d hd big => source_of_comparison hd big (inputs i d hd big))

#print axioms parameters
#print axioms public_lower
#print axioms source_of_comparison
#print axioms public_threshold
end Roster.Draw


open Finset
noncomputable section
namespace Roster.Draw
open Scan
variable {T m w : ℕ} {σ α : Type}

/-- A simple common covariance ensures the universal lower bound quantifies
    over a nonempty class. The constant here is deliberately loose. -/
def scale (T : ℕ) : ℝ := ((T:ℝ)+1)^3
def white (T : ℕ) : Mat T := fun i j => if i = j then scale T else 0

theorem white_apply (x : Vec T) (i : Fin T) :
    applyM (white T) x i = scale T * x i := by
  simp [white,applyM,dot]

theorem white_pd (T : ℕ) : Positive (white T) := by
  intro x hx
  have hp : 0 < scale T := by unfold scale; positivity
  have h : ∃ i, x i ≠ 0 := by
    by_contra! k
    exact hx (funext k)
  obtain ⟨i,hi⟩ := h
  have eq (j : Fin T) : x j * applyM (white T) x j = scale T * (x j)^2 := by
    rw [white_apply]; ring
  unfold dot
  simp_rw [eq]
  exact sum_pos' (fun _ _ => mul_nonneg hp.le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos hp (sq_pos_of_ne_zero hi)⟩

theorem white_cover (y : Vec T) (h : ∀ i, |y i| ≤ T) : Covers (white T) y := by
  have hp : 0 < scale T := by unfold scale; positivity
  refine ⟨fun i => y i / scale T, ?_, ?_⟩
  · funext i
    rw [white_apply]
    field_simp
  · unfold dot
    have e (i : Fin T) : y i/scale T * y i ≤ (T:ℝ)^2 / scale T := by
      rw [div_mul_eq_mul_div,← pow_two]
      apply div_le_div_of_nonneg_right _ hp.le
      simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    apply (sum_le_sum (s := univ) (fun i _ => e i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    unfold scale
    nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg (T:ℝ)]

theorem policy_exists (F : Family α σ T m w) : ∃ B, RowPolicy F B := by
  refine ⟨fun _ => white T,?_,fun _ _ _ _ _ _ _ _ => rfl⟩
  intro p
  refine ⟨fun i j => by simp [white,eq_comm],white_pd T,?_⟩
  intro u z hz
  apply white_cover
  intro j
  let s := support (F.L p) u
  have le : (s.card : ℝ) ≤ T := by exact_mod_cast (show s.card ≤ T by
    simpa using card_le_card (subset_univ s))
  apply (abs_sum_le_sum_abs _ _).trans
  have m1 (i : Fin T) : |z i * (if i ≤ j then (1:ℝ) else 0)| ≤ 1 := by
    split
    · simpa using hz i
    · simp
  apply (sum_le_sum (s := s) (fun i _ => m1 i)).trans
  simpa using le

#print axioms policy_exists
end Roster.Draw
