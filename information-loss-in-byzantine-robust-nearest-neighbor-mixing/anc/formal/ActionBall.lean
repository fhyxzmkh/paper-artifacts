import RowModel
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem act_zero : (0 : Rows n E) ∈ actions n E := by
  intro z
  simp only [PiLp.zero_apply,smul_zero,sum_const_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem act_neg (a : Rows n E) (h : a ∈ actions n E) : -a ∈ actions n E := by
  intro z
  simpa only [PiLp.neg_apply,smul_neg,sum_neg_distrib,norm_neg] using h z

theorem act_convex : Convex ℝ (actions n E) := by
  intro a ha b hb s t hs ht total z
  let R := Real.sqrt (∑ i, z i ^ 2)
  have nn : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h (x : Rows n E) (hx : x ∈ actions n E) :
      ‖∑ i, z i • x i‖ ≤ R := by
    unfold R
    exact (Real.le_sqrt (norm_nonneg _) nn).mpr (hx z)
  have e : ∑ i, z i • (s • a + t • b) i =
      s • (∑ i, z i • a i) + t • (∑ i, z i • b i) := by
    rw [Finset.smul_sum,Finset.smul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change z i • (s • a i + t • b i) = _
    rw [smul_add,smul_comm (z i) s,smul_comm (z i) t]
  rw [e]
  have u := norm_add_le (s • (∑ i, z i • a i)) (t • (∑ i, z i • b i))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht] at u
  have bnd := u.trans (add_le_add (mul_le_mul_of_nonneg_left (h a ha) hs)
    (mul_le_mul_of_nonneg_left (h b hb) ht))
  rw [←add_mul,total,one_mul] at bnd
  exact (Real.le_sqrt (norm_nonneg _) nn).mp bnd

theorem act_closed : IsClosed (actions n E) := by
  unfold actions
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_le _ continuous_const
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro i _
  exact continuous_const.smul (PiLp.continuous_apply _ _ i)

variable [FiniteDimensional ℝ E]

theorem act_compact : IsCompact (actions n E) := by
  have h : actions n E ⊆ Metric.closedBall (0:Rows n E) (Real.sqrt n) := by
    intro a ha
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mpr (act_radius ha)
  exact (isCompact_closedBall _ _).of_isClosed_subset act_closed h

def reward (X : Rows n E) := sSup ((fun a => ⟪X,a⟫) '' actions n E)

theorem reward_winner (X : Rows n E) :
    ∃ a ∈ actions n E, ⟪X,a⟫ = reward X ∧ ∀ b ∈ actions n E, ⟪X,b⟫ ≤ ⟪X,a⟫ := by
  obtain ⟨a,ha,h⟩ := act_compact.exists_isMaxOn (f:=fun b => ⟪X,b⟫)
    ⟨0,act_zero⟩ (continuous_const.inner continuous_id).continuousOn
  refine ⟨a,ha,?_,fun b hb => h hb⟩
  have e : IsGreatest ((fun b => ⟪X,b⟫) '' actions n E) ⟪X,a⟫ := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact h hb
  exact e.csSup_eq.symm

theorem reward_cap (X a : Rows n E) (ha : a ∈ actions n E) : ⟪X,a⟫ ≤ reward X := by
  obtain ⟨b,_,e,h⟩ := reward_winner X
  exact (h _ ha).trans e.le

theorem orth_reward (X : Rows n E) (h : orthRows X) :
    reward X = ∑ i, ‖X i‖ := by
  obtain ⟨b,hb,e,_⟩ := reward_winner X
  exact le_antisymm (e.ge.trans (row_cap X b hb)) ((polar_value X).symm.le.trans
    (reward_cap X _ (polar_valid X h)))
end NNM
