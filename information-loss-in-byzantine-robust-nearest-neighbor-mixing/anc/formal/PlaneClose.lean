import PlaneChain
import GraphReport
open Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def honestW (H : Finset ι) (i : ι) : ℝ := if i ∈ H then (H.card : ℝ)⁻¹ else 0

lemma honest_dot (H : Finset ι) (x : ι → ℝ) :
    dotW (honestW H) x = (H.card : ℝ)⁻¹ * ∑ i ∈ H, x i := by
  simp [dotW,honestW,ite_mul,mul_sum]

theorem plane_close (H : Finset ι) (size : 3 ≤ H.card)
    (z : ι → ℝ) (small : ∀ i, z i ^ 2 ≤ 1/4) :
    ∃ x y : ι → ℝ, (∀ i, z i ^ 2 + x i ^ 2 + y i ^ 2 = 1) ∧
      dotW (honestW H) x = 0 ∧ dotW (honestW H) y = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < H.card by omega)
  let L (l : ι) := 1 - z l ^ 2
  have b (l : ι) : 3/4 ≤ L l ∧ L l ≤ 1 := by
    unfold L
    constructor <;> nlinarith [small l]
  let r := Real.sqrt (L i)
  have e : r^2 = L i := Real.sq_sqrt (by linarith [(b i).1])
  obtain ⟨x,y,q,v,w⟩ := plane_chain L b (H.erase i) r 0
    (by rw [card_erase_of_mem hi]; omega)
    (by rw [e]; linarith [(b i).1]) (by rw [e]; linarith [(b i).2])
  refine ⟨fun l => if l=i then -r else x l,fun l => if l=i then 0 else y l,?_,?_,?_⟩
  · intro l
    by_cases g : l=i
    · simp [g,e,L]
    simp only [ite_eq_right g]
    have j := q l
    unfold L at j
    linarith
  · rw [honest_dot,←add_sum_erase _ _ hi,ite_eq_left rfl,
      sum_congr rfl (g := x) (fun l hl => ite_eq_right (mem_erase.mp hl).1),v]
    ring
  · rw [honest_dot,←add_sum_erase _ _ hi,ite_eq_left rfl,
      sum_congr rfl (g := y) (fun l hl => ite_eq_right (mem_erase.mp hl).1),w]
    ring
end NNM
