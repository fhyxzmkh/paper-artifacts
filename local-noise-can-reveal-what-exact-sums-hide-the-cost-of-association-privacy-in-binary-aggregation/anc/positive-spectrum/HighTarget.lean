import FilteredWalsh
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Paper Sprint Filter Topology
namespace Spectral
namespace Ridge.FilterMap
variable {T : ℕ} {w : Row T → ℝ} {V : Row T → Fin T → ℝ} {τ : ℝ}
    (D : FilterMap w V τ)

def drift (M : Fin T → Fin T → ℝ) (i : Fin T) := ∑ j, dot (M j) (D.C (unit i)) ^ 2

lemma drift_bound (M : Fin T → Fin T → ℝ) :
    ∑ i, D.drift M i ≤ ∑ i, ∑ j, M j i ^ 2 := by
  unfold drift
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun i j => M j i ^2)]
  exact Finset.sum_le_sum fun j _ => by simpa only [dot,sq] using D.first_moment (M j)

def loss (n : ℕ) (ω : ℝ) (M : Fin T → Fin T → ℝ) (i : Fin T) :=
  D.movement i + ((n:ℝ)*T)*D.higher ω i + D.drift M i

lemma loss_nonneg (n : ℕ) {ω : ℝ} (ho : 0 ≤ ω) (M : Fin T → Fin T → ℝ) (i : Fin T) :
    0 ≤ D.loss n ω M i := by
  have hh : 0 ≤ D.higher ω i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold mass;split <;> positivity) (sq_nonneg _)
  have hd : 0 ≤ D.drift M i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg (add_nonneg (dot_pos _) (by positivity)) hd

lemma choose_in {f : Fin T → ℝ} (hf : ∀ i, 0 ≤ f i) {I : Finset (Fin T)}
    {α B : ℝ} (ha : 0 < α) (ht : 0 < T) (hi : α ≤ (I.card:ℝ)/T)
    (hb : (∑ i, f i)/(T:ℝ) ≤ B) : ∃ i ∈ I, f i ≤ B/α := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hc := (le_div_iff₀ ht').mp hi
  have hI : 0 < (I.card:ℝ) := lt_of_lt_of_le (by positivity) hc
  have hp : 0 ≤ B := le_trans (div_nonneg
    (Finset.sum_nonneg fun i _ => hf i) ht'.le) hb
  have h : ∑ i ∈ I, f i ≤ ∑ _i ∈ I, B/α := by
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => hf i)).trans (((div_le_iff₀ ht').mp hb).trans ?_)
    exact (le_of_eq (by field_simp : B*T = α*T*(B/α))).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  have hn : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hI)
  exact Finset.exists_le_of_sum_le hn h

/-- For any band, a single column has small movement, nonlinear cost
and residual first moments. No one-column estimates are assumed. -/
theorem target {Q : Channel T} {n : ℕ} {γ K h ω R B α : ℝ}
    (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h)
    (μ : Fin T → ℝ) (hm : ∑ y, w y = 1) (ht : 0 < T) (hn : 0 < n)
    (ho : 0 ≤ ω) (hu : ω*T ≤ 1) (hr : n*ω ≤ R)
    (hs : ∑ i, inner w (fun y => V y i) (fun y => V y i) ≤ B)
    (hτ : τ = 1/((T:ℝ)*Real.sqrt ((T:ℝ)/n)))
    (I : Finset (Fin T)) (ha : 0 < α) (hi : α ≤ (I.card:ℝ)/T) :
    ∃ i ∈ I, D.loss n ω (mismatch Q K μ h) i ≤
      ((B+R^2*Real.exp 1)*Real.sqrt ((T:ℝ)/n)
        + (2*h^2*K^2/γ)*fraction (q Q K μ) h)/α := by
  refine choose_in (D.loss_nonneg n ho _) ha ht hi ?_
  unfold loss
  rw [Finset.sum_add_distrib,add_div]
  refine add_le_add (D.combined hm ht hn ho hu hr hs hτ) ?_
  have h0 : 0 < γ/2 := by positivity
  have he := (le_div_iff₀' h0).mpr (mismatch_bound hf hg hk hh μ)
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  refine (div_le_div_of_nonneg_right ((D.drift_bound _).trans he) ht'.le).trans_eq ?_
  unfold fraction
  field_simp

/-- When b is zero the comparison score vanishes, and the input columns
are supported on low-gain coordinates. Control the drift BEFORE selection. -/
theorem zero_target {n : ℕ} {ω R B α η : ℝ}
    (hm : ∑ y, w y = 1) (ht : 0 < T) (hn : 0 < n)
    (ho : 0 ≤ ω) (hu : ω*T ≤ 1) (hr : n*ω ≤ R)
    (hs : ∑ i, inner w (fun y => V y i) (fun y => V y i) ≤ B)
    (hτ : τ = 1/((T:ℝ)*Real.sqrt ((T:ℝ)/n)))
    (I : Finset (Fin T)) (ha : 0 < α) (hi : α ≤ (I.card:ℝ)/T)
    (g : Fin T → ℝ) (hg : ∀ j, |g j| ≤ η) :
    ∃ i ∈ I, D.loss n ω (fun j t => g j * unit j t) i ≤
      (B+R^2*Real.exp 1)*Real.sqrt ((T:ℝ)/n)/α + η^2 := by
  have hb : ∀ i, 0 ≤ D.movement i + ((n:ℝ)*T)*D.higher ω i := by
    intro i
    have hh : 0 ≤ D.higher ω i := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by unfold mass;split <;> positivity) (sq_nonneg _)
    exact add_nonneg (dot_pos _) (by positivity)
  obtain ⟨i,hi',hi''⟩ := choose_in hb ha ht hi (D.combined hm ht hn ho hu hr hs hτ)
  refine ⟨i,hi',add_le_add hi'' ?_⟩
  have e (j : Fin T) : dot (fun t => g j * unit j t) (D.C (unit i)) = g j * D.C (unit i) j := by
    simp [dot,unit,mul_ite,ite_mul]
  have e1 : dot (unit i) (unit i) = 1 := by simp [dot,unit]
  have h := (D.basic (unit i)).1.trans_eq e1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg η)).trans_eq (mul_one _))
  unfold drift
  simp only [e,mul_pow]
  change _ ≤ η^2 * (∑ j, D.C (unit i) j * D.C (unit i) j)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hg j).trans (le_abs_self η))) (sq_nonneg _)

end Ridge.FilterMap
#print axioms Ridge.FilterMap.zero_target
#print axioms Ridge.FilterMap.target
end Spectral
