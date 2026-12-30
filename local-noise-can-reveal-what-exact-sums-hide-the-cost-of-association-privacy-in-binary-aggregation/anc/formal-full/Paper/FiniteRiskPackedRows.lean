import Paper.FiniteRiskChunkedRows
import Paper.LatticePackedConvolution

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

namespace Paper.ScalarRisk

/-- The evaluated generating polynomial fits one count coefficient per width-w digit. -/
def packedCountRow (n a b w r : ℕ) : ℕ :=
  let B := (2 : ℕ)^w
  (b+a*B)^r * (a+b*B)^(n-r)

theorem packedDigit_eq (w : ℕ) (x k : ℕ) :
    (x >>> (w*k)) &&& ((2 : ℕ)^w-1) = (x / ((2 : ℕ)^w)^k) % (2 : ℕ)^w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem packedFiniteDigit_eq {n : ℕ} (w : ℕ) (d : Fin (n+1) → ℕ)
    (hMass : ∑ k, d k < (2 : ℕ)^w) (hW : 0 < w) (k : Fin (n+1)) :
    ((∑ i, d i * ((2 : ℕ)^w)^i.val) / ((2 : ℕ)^w)^k.val) % (2 : ℕ)^w = d k := by
  let e := (ZMod.finEquiv (n+1)).toEquiv
  let z : ZMod (n+1) → ℕ := fun j => d (e.symm j)
  have hSum : (∑ i : Fin (n+1), d i) = ∑ j, z j :=
    Fintype.sum_equiv e _ _ (fun i => by simp [z])
  have hDigit : (e k).val = k.val := rfl
  have hE : (∑ i : Fin (n+1), d i * ((2 : ℕ)^w)^i.val) =
      packCyclicDigits ((2 : ℕ)^w) z := by
    unfold packCyclicDigits
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hi : (e i).val = i.val := rfl
    simp [z,hi]
  rw [hE, ← hDigit]
  have h := packCyclicDigits_div_mod ((2 : ℕ)^w) (one_lt_pow₀ (by decide) hW.ne') z
    (hSum.symm.trans_lt hMass) (e k)
  simpa only [z, Equiv.symm_apply_apply] using h

theorem packedCountRow_eq (n a b w : ℕ) (hw : (a+b)^n < (2 : ℕ)^w)
    (hw₀ : 0 < w) (r k : Fin (n+1)) :
    (packedCountRow n a b w r.val >>> (w*k.val)) &&& ((2 : ℕ)^w-1) =
      integralCountMass n a b r k := by
  rw [packedDigit_eq]

  change ((b+a*(2 : ℕ)^w)^r.val * (a+b*(2 : ℕ)^w)^(n-r.val) / ((2 : ℕ)^w)^k.val) %
    (2 : ℕ)^w = integralCountMass n a b r k
  rw [countNumerator_eval_eq_sum]
  exact packedFiniteDigit_eq w (integralCountMass n a b r)
    ((integralCountMass_total n a b r).trans_lt hw) hw₀ k

/-- Read a row directly from the packed count polynomial. -/
def unpackCountRow (n a b w : ℕ) (r : Fin (n+1)) : List ℕ :=
  let v := packedCountRow n a b w r.val
  let bitmask := (2 : ℕ)^w-1
  List.ofFn fun k : Fin (n+1) => (v >>> (w*k.val)) &&& bitmask

theorem unpackCountRow_eq (n a b w : ℕ) (hw : (a+b)^n < (2 : ℕ)^w)
    (hw₀ : 0 < w) (r : Fin (n+1)) :
    unpackCountRow n a b w r = integralMassRow n a b r := by
  simp only [unpackCountRow, integralMassRow]
  apply congrArg List.ofFn
  funext k
  exact packedCountRow_eq n a b w hw hw₀ r k

def packedEndpointUpperChunk (n a b w s den hi i l : ℕ) : Bool :=
  let grid := roundedEndpointList n a b s
  let bound := (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2)
  checkCountRows a b (rowUpperCheck n s den hi bound grid) l i
    (unpackCountRow n a b w ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem integralEndpointRisk_upper_of_packedChunk {n a b w s den hi i l : ℕ}
    (ha : 0 < a) (hW : (a+b)^n < (2 : ℕ)^w) (hW₀ : 0 < w)
    (hi₀ : i ≤ n) (hil : i+l ≤ n+1)
    (h : packedEndpointUpperChunk n a b w s den hi i l = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralEndpointRisk n a b s r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  unfold packedEndpointUpperChunk at h
  have hi : (⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = ⟨i, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [unpackCountRow_eq _ _ _ _ hW hW₀, hi] at h
  have hc := checkCountRows_sound (n := n) ha _ i l hi₀ hil h r hr₁ hr₂
  unfold rowUpperCheck at hc
  rw [endpointRiskRow_eq] at hc
  exact of_decide_eq_true hc



def packedEndpointUpperChunkGrid (n a b width s den hi i l : ℕ) (grid : List ℕ) : Bool :=
  let bound := (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2)
  checkCountRows a b (rowUpperCheck n s den hi bound grid) l i
    (unpackCountRow n a b width ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem integralEndpointRisk_upper_of_packedChunkGrid {n a b width s den hi i l : ℕ}
    (ha : 0 < a) (hW : (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    {grid : List ℕ} (hGrid : grid = roundedEndpointList n a b s)
    (hi₀ : i ≤ n) (hil : i+l ≤ n+1)
    (h : packedEndpointUpperChunkGrid n a b width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralEndpointRisk n a b s r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  unfold packedEndpointUpperChunkGrid at h
  have hi : (⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = ⟨i, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hGrid, unpackCountRow_eq _ _ _ _ hW hW₀, hi] at h
  have hc := checkCountRows_sound (n := n) ha _ i l hi₀ hil h r hr₁ hr₂
  unfold rowUpperCheck at hc
  rw [endpointRiskRow_eq] at hc
  exact of_decide_eq_true hc


end Paper.ScalarRisk




