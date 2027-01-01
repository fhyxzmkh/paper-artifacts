import RowValue
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Coeff (n : ℕ) := Fin n → Fin n → ℝ
def orthoCoeff (b : Coeff n) : Prop :=
  ∀ i j, (∑ k, b i k * b j k) = if i=j then 1 else 0
def flipCoeff (b : Coeff n) : Coeff n := fun i j => b j i
def turn (b : Coeff n) : Rows n E →ₗ[ℝ] Rows n E where
  toFun X := WithLp.toLp 2 (fun i => ∑ j, b i j • X j)
  map_add' X Y := by
    ext i
    change ∑ j, b i j • (X j+Y j) = (∑ j, b i j • X j)+(∑ j, b i j • Y j)
    rw [←sum_add_distrib]
    simp [smul_add]
  map_smul' r X := by
    ext i
    change ∑ j, b i j • (r • X j) = r • (∑ j, b i j • X j)
    rw [Finset.smul_sum]
    exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

lemma turn_inv (b : Coeff n) (h : orthoCoeff b) (X : Rows n E) :
    turn b (turn (flipCoeff b) X) = X := by
  ext i
  change ∑ j, b i j • (∑ l, b l j • X l) = X i
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  unfold orthoCoeff at h
  simp only [←Finset.sum_smul,h]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]

lemma turn_adj (b : Coeff n) (X Y : Rows n E) :
    ⟪turn b X,Y⟫ = ⟪X,turn (flipCoeff b) Y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  change (∑ i, ⟪∑ j, b i j • X j,Y i⟫) = ∑ j, ⟪X j,∑ i, b i j • Y i⟫
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [sum_comm]

def rowIso (b : Coeff n) (h : orthoCoeff b) (h' : orthoCoeff (flipCoeff b)) :
    Rows n E ≃ₗᵢ[ℝ] Rows n E where
  toLinearEquiv := {turn b with
    invFun := turn (flipCoeff b)
    left_inv := turn_inv (flipCoeff b) h'
    right_inv := turn_inv b h}
  norm_map' X := by
    have e : ⟪turn b X,turn b X⟫ = ⟪X,X⟫ := by
      rw [turn_adj,show turn (flipCoeff b) (turn b X) = X from turn_inv (flipCoeff b) h' X]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    change ‖turn b X‖ = ‖X‖
    nlinarith [norm_nonneg (turn b X),norm_nonneg X]

lemma turn_act (b : Coeff n) (h : orthoCoeff b) (X : Rows n E) (hx : X ∈ actions n E) :
    turn b X ∈ actions n E := by
  intro z
  let v j := ∑ i, z i*b i j
  have eq : (∑ i, z i • (turn b X) i) = ∑ j, v j • X j := by
    change (∑ i, z i • ∑ j, b i j • X j) = _
    simp only [Finset.smul_sum,smul_smul,v,Finset.sum_smul]
    rw [sum_comm]
  rw [eq]
  apply (hx v).trans
  let Z : Rows n ℝ := WithLp.toLp 2 z
  have e : ‖turn (flipCoeff b) Z‖^2 = ‖Z‖^2 := by
    rw [←real_inner_self_eq_norm_sq,turn_adj,show flipCoeff (flipCoeff b) = b from rfl,turn_inv b h Z,real_inner_self_eq_norm_sq]
  rw [row_norm,row_norm] at e
  have vz (j : Fin n) : (turn (flipCoeff b) Z) j = v j := by
    change (∑ i, b i j * z i) = _
    simp only [v,mul_comm]
  simp only [vz,Real.norm_eq_abs,sq_abs] at e
  exact e.le

theorem turn_reward [FiniteDimensional ℝ E] (b : Coeff n)
    (h : orthoCoeff b) (h' : orthoCoeff (flipCoeff b)) (X : Rows n E) :
    reward (rowIso b h h' X) = reward X := by
  change reward (turn b X) = _
  obtain ⟨a,ha,e⟩ := reward_attain (turn b X)
  obtain ⟨c,hc,f⟩ := reward_attain X
  apply le_antisymm
  · rw [←e,turn_adj]
    exact reward_cap _ _ (turn_act _ h' _ ha)
  · have g := reward_cap (turn b X) _ (turn_act b h c hc)
    rw [turn_adj,show turn (flipCoeff b) (turn b c) = c from turn_inv (flipCoeff b) h' c,f] at g
    exact g
end NNM
