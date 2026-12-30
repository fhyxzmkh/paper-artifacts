import Triples
import Faces
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Preprint.Triple
open Paper Sprint
variable {m : ℕ}

def blocks (m : ℕ) : Row (m*3) ≃ (Fin m → X) where
  toFun y := fun i j => y (finProdFinEquiv (i,j))
  invFun y := fun k => y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv y := by funext k; exact congrArg y (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i j; simp

theorem factor (f : Fin m → X → ℝ) :
    (∑ y : Row (m*3), ∏ i, f i (blocks m y i)) = ∏ i, ∑ y, f i y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (blocks m) _ _ (fun _ => rfl)

def rotate (m : ℕ) : Channel (m*3) where
  weight z y := ∏ i, transition.weight (blocks m z i) (blocks m y i)
  nonneg _ _ := Finset.prod_nonneg fun _ _ => transition.nonneg _ _
  mass z := by
    rw [factor (fun i => transition.weight (blocks m z i))]
    simp [transition.mass]

theorem rotateGain : Calibrated (rotate m) (fun _ => 1/9) := by
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  refine ⟨by norm_num,fun z => ?_⟩
  let f := fun l y => transition.weight (blocks m z l) y * if l = i then sign (y j) else 1
  have h (y : Row (m*3)) : (rotate m).weight z y * sign (y (finProdFinEquiv (i,j))) =
      ∏ l, f l (blocks m y l) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    rfl
  simp_rw [h]
  rw [factor,Finset.prod_eq_single i]
  · simp only [f,ite_true]
    exact (gain j).2 (blocks m z i)
  · intro b _ hb
    simp [f,hb,transition.mass]
  · simp

def processed (q : MaskLaw (m*3)) : Channel (m*3) where
  weight x y := ∑ z, q.channel.weight x z * (rotate m).weight z y
  nonneg x y := Finset.sum_nonneg fun z _ => mul_nonneg (q.channel.nonneg x z) ((rotate m).nonneg z y)
  mass x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (rotate m).mass, mul_one]
    exact q.channel.mass x

variable (q : MaskLaw (m*3))

theorem postPrivate {ε : ℝ} (hp : PureLDP q.channel ε) : PureLDP (processed q) ε := by
  intro x x' y
  simp only [processed,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp x x' z) ((rotate m).nonneg _ _)

theorem postGain {μ : Fin (m*3) → ℝ} (hc : Calibrated q.channel μ) :
    Calibrated (processed q) (fun i => μ i / 9) := by
  intro i
  refine ⟨div_pos (hc i).1 (by norm_num),fun x => ?_⟩
  simp only [processed,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum, (rotateGain i).2]
  simp_rw [mul_left_comm (q.channel.weight x _) ((1:ℝ)/9), ← Finset.mul_sum, (hc i).2]
  ring

def prob (y : X) := (allowed y : ℝ)/6

theorem productLaw (y : Row (m*3)) :
    uniformAverage (processed q) y = ∏ i, prob (blocks m y i) := by
  have h (z : Row (m*3)) : ∑ x, q.channel.weight x z = 1 := by
    convert q.channel.mass z using 1
    apply Finset.sum_congr rfl
    intro x _
    have e : maskWith x z = maskWith z x := by
      funext k
      unfold maskWith
      cases x k <;> cases z k <;> rfl
    simp only [MaskLaw.channel,e]
  have hm (u : X) : ∑ z, transition.weight z u = 8 * prob u := by
    have e := marginal u
    rw [uniformAverage,show Fintype.card (Row 3) = 8 by decide +kernel] at e
    unfold prob
    norm_num at e
    linarith
  unfold uniformAverage
  simp only [processed]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h, one_mul]
  change (∑ z, ∏ i, transition.weight (blocks m z i) (blocks m y i)) / _ = _
  rw [factor (fun i z => transition.weight z (blocks m y i))]
  simp_rw [hm]
  rw [Finset.prod_mul_distrib]
  have hc : Fintype.card (Row (m*3)) = 8^m := by
    rw [Fintype.card_congr (blocks m), Fintype.card_fun]
    simp [X]
  simp only [hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  push_cast
  field_simp

end Preprint.Triple
