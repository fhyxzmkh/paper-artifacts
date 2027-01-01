import VectorEnergy
import Carry
open Finset Real
noncomputable section
namespace Roster.Oracle
open Scan Draw Noise
variable {T n m w r K : ℕ}

private theorem charge {a b u v z d : ℝ} (ha : a^2 ≤ u) (hb : b^2 ≤ v)
    (hz : 0 < z) (hd : 0 < d) :
    (a+b)^2 / ((z+1/d)/2) ≤ 2 * ((1/z)*u + d*v) := by
  apply (div_le_iff₀ (by positivity : 0 < (z+1/d)/2)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ha (show 0 ≤ 1/z by positivity))
        (mul_le_mul_of_nonneg_left hb hd.le)) (show (0:ℝ) ≤ 2 by norm_num)) (by positivity))
  field_simp
  nlinarith [sq_nonneg (a-z*d*b)]

private theorem restrict_sum {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (inj : Set.InjOn f ↑s) (g : κ → ℝ)
    (pos : ∀ i, 0 ≤ g i) : ∑ i ∈ s, g (f i) ≤ ∑ j, g j := by
  rw [← sum_image inj]
  exact sum_le_univ_sum_of_nonneg pos

theorem path_energy {F : Bundle n T m w r} (hf : Layered F) (p : Fin r)
    (z : Stage n → ℝ) (hz : Alloc F p z)
    (A : Stage n → Noise T) (B : Fin (2^n) → Noise T)
    (ha : ∀ a t, (F.L p).start a ≤ t → t < (F.L p).start a+(m+1)*w →
      ∀ x, (dot (seg T t ((F.L p).start a+(m+1)*w)) x)^2 ≤ form (A a).mat x)
    (hb : ∀ a x, (dot (step T ((F.L p).start a+(m+1)*w)) x)^2 ≤ form (B (block a)).mat x)
    (o : Fin w) (i : Fin (m+1)) (x : Vec T) :
    ∑ a ∈ (F.L p).visits o, (dot (step T ((F.L p).hit a o i).val) x)^2 /
      ((z a+1/(2:ℝ)^n)/2) ≤
    2 * ((∑ a, (1/z a)*form (A a).mat x) + (2:ℝ)^n * ∑ l, form (B l).mat x) := by
  let s := (F.L p).visits o
  have inj : Set.InjOn (block (n:=n)) ↑s := by
    intro a u b v e
    exact hf.2.2.2.2 p o a b (mem_filter.mp u).2 (mem_filter.mp v).2 (congrArg Fin.val e)
  have h1 : ∑ a ∈ s, (1/z a)*form (A a).mat x ≤ ∑ a, (1/z a)*form (A a).mat x :=
    sum_le_univ_sum_of_nonneg fun a => mul_nonneg (one_div_pos.mpr (hz.1 a)).le ((A a).pos x)
  have h2 := restrict_sum s block inj (fun l => form (B l).mat x) (fun l => (B l).pos x)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2^n))) (by norm_num))
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro a _
  have b := hit_bounds (F.L p) a o i
  rw [split_step _ ((F.L p).start a+(m+1)*w)]
  exact charge (ha a _ b.1 b.2 x) (hb a x) (hz.1 a) (by positivity)

private theorem bill (N T n : ℕ) (fit : (2^n)^3*N ≤ T) (low : (2:ℝ)^n ≤ depth T)
    (z : Stage n → ℝ) (hz : ∀ a, 0 < z a) (cost : fee z ≤ 5*((2:ℝ)^n)^3)
    (A : Stage n → Noise T) (B : Fin (2^n) → Noise T)
    (ta : ∀ a, trace (A a).mat ≤ 4*(depth T)^2*N)
    (tb : ∀ l, trace (B l).mat ≤ 20*T) :
    (∑ a, (1/z a)*trace (A a).mat) + (2:ℝ)^n * ∑ l, trace (B l).mat ≤
      40*T*(depth T)^2 := by
  have h : ((2:ℝ)^n)^3*N ≤ T := by exact_mod_cast fit
  have localBill : ∑ a, (1/z a)*trace (A a).mat ≤ 20*T*(depth T)^2 := by
    apply (sum_le_sum (s:=univ) (fun a _ =>
      mul_le_mul_of_nonneg_left (ta a) (one_div_pos.mpr (hz a)).le)).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ 4*(depth T)^2*N)).trans
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (depth T))]
  have layerBill : ∑ l, trace (B l).mat ≤ (2:ℝ)^n*(20*T) := by
    simpa using sum_le_sum (s := univ) (fun l _ => tb l)
  have cap := pow_le_pow_left₀ (by positivity) low 2
  linarith [mul_le_mul_of_nonneg_left layerBill (show (0:ℝ) ≤ 2^n by positivity),
    mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ T by positivity)]

/-- A single positive definite matrix for the entire path, simultaneously
    feasible for every finite dimension and all user changes of norm at most one. -/
theorem offline {F : Bundle n T m w r} (hf : Layered F) (p : Fin r)
    (low : (2:ℝ)^n ≤ depth T) (z : Stage n → ℝ) (hz : Alloc F p z)
    (cost : fee z ≤ 5*((2:ℝ)^n)^3) :
    ∃ M : Mat T, PrivateRows (F.L p) M ∧ VectorOK (F.L p) M ∧
      trace M ≤ 85*T*(depth T)^2 := by
  let L := F.L p
  let N := (m+1)*w
  have fit : N ≤ T := (Nat.le_mul_of_pos_left N (by positivity : 0 < (2^n)^3)).trans hf.2.1
  choose A ta ha using fun a => local_tree T (L.start a) N fit
  obtain ⟨B,tb,hb⟩ := carries hf p
  obtain ⟨E,te,he⟩ := fresh_tree T
  let X := collect (fun a => times (1/z a) (one_div_pos.mpr (hz.1 a)).le (A a))
  let Y := times ((2:ℝ)^n) (by positivity) (collect B)
  let Z := times 2 (by norm_num) (add X Y)
  let M := add (eye T) (add E Z)
  have pd : Positive M.mat := regular _
  have valid : VectorOK L M.mat := by
    intro u
    cases u with
    | inl oi =>
      obtain ⟨o,i⟩ := oi
      rw [exact_support]
      apply bundle _ _ (fun _ _ _ _ h => unique_stage L h)
        (fun a => (z a+1/(2:ℝ)^n)/2) (fun a => by have := hz.1 a; positivity) _ pd
      · intro x
        have h := path_energy hf p z hz A B ha hb o i x
        have e : form Z.mat x = 2 * ((∑ a, (1/z a)*form (A a).mat x) +
            (2:ℝ)^n * ∑ l, form (B l).mat x) := by
          simp only [Z,X,Y,form_times,form_add,form_collect]
        rw [← e] at h
        apply h.trans
        unfold M
        rw [form_add,form_add]
        linarith [(eye T).pos x,E.pos x]
      · have count : (↑(L.visits o).card : ℝ) ≤ 2^n := by exact_mod_cast hf.2.2.2.1 p o
        have c : (∑ _ ∈ L.visits o, (1:ℝ)/2^n) ≤ 1 := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
          exact (div_le_one (by positivity)).mpr count
        change ∑ a ∈ L.visits o, (z a + 1/(2:ℝ)^n)/2 ≤ 1
        simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
        simp only [div_eq_mul_inv,← sum_mul] at c
        have h : ∑ a ∈ L.visits o, z a ≤ 1 := hz.2 o
        linarith
    | inr j =>
      apply single pd
      · have sub : support L (Sum.inr j) ⊆ {j} :=
          fun t ht => mem_singleton.mpr (filler _ _ _ (mem_filter.mp ht).2)
        simpa using card_le_card sub
      · intro t x
        unfold M
        rw [form_add,form_add]
        linarith [he t x,(eye T).pos x,Z.pos x]
  refine ⟨M.mat,scalar pd valid,valid,?_⟩
  have h := bill N T n hf.2.1 low z hz.1 cost A B ta tb
  have d : 1 ≤ depth T := by unfold depth; simp
  have c := mul_le_mul_of_nonneg_left (one_le_pow₀ d (n:=2)) (show (0:ℝ) ≤ T by positivity)
  simp only [M,trace_add,trace_eye,Z,X,Y,trace_times,trace_collect]
  linarith

/-- A common family and a fixed offline witness per path. The difficult
    causal path may depend on the policy, and beats every offline trace. -/
theorem separation (hk : 0 < K) (big : 2^(16*K) ≤ T) :
    ∃ (r : ℕ) (F : Sample T K r) (O : Fin r → Mat T),
      Layered F ∧ (∀ p u, (support (F.L p) u).card ≤ K) ∧
      (∀ p, PrivateRows (F.L p) (O p) ∧ VectorOK (F.L p) (O p) ∧
        trace (O p) ≤ 85*T*(depth T)^2) ∧
      ∀ B, RowPolicy F B → ∃ p, ∀ j, (K:ℝ)*trace (O j) ≤ 8704000*trace (B p) := by
  obtain ⟨r,F,hf,_,cap,alloc,h⟩ := public_lower hk big
  have low : (2:ℝ)^exponent K ≤ depth T := by
    have e : 2^exponent K ≤ Nat.log 2 T :=
      (Nat.pow_log_le_self 2 hk.ne').trans
        (le_trans (by omega : K ≤ 16*K) (Nat.le_log_of_pow_le (by decide) big))
    unfold depth
    exact le_trans (by exact_mod_cast e : (2:ℝ)^exponent K ≤ ↑(Nat.log 2 T)) (by linarith)
  choose z hz cost using alloc
  choose O ho using fun p => offline hf p low (z p) (hz p) (cost p)
  refine ⟨r,F,O,hf,cap,ho,?_⟩
  intro B hb
  obtain ⟨p,hp⟩ := h B hb
  refine ⟨p,fun j => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (ho j).2.2 (show (0:ℝ) ≤ K by positivity)]

#print axioms path_energy
#print axioms offline
#print axioms separation
end Roster.Oracle
