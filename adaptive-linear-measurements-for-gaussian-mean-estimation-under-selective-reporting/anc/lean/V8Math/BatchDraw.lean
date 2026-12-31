import V8Math.BatchGeometry
import V8Math.PolicySampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev PairReference (I : Type) [Fintype I] := (gaussianRows I).prod (gaussianRows I)

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}

def splitVector (z : I ⊕ I → ℝ) := ((fun i => z (.inl i)),fun i => z (.inr i))

theorem splitVector_law (I : Type) [Fintype I] :
    MeasurePreserving (splitVector (I := I)) (gaussianRows (I ⊕ I)) (PairReference I) :=
  measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => standardG)

def latentCoord (i : I) (r s : ℝ) (p : (I → ℝ) × (I → ℝ)) := r*p.1 i+s*p.2 i

def batchMean (A : (Fin n → ℝ) → Fin n → I → ℝ) (i : I) (r : ℝ) (a : Fin n → ℝ) :=
  r*rowMix (A a) a i

def batchRemain (A : (Fin n → ℝ) → Fin n → I → ℝ) (i : I) (r : ℝ) (a : Fin n → ℝ) :=
  1-r^2*leverage (A a) i

def batchAmount (B : (Fin n → ℝ) → K → I → ℝ) (i : I) (r : ℝ) (a : Fin n → ℝ) :=
  r^2*leverage (B a) i

def batchGain (B : (Fin n → ℝ) → K → I → ℝ) (i : I) (r : ℝ)
    (a : Fin n → ℝ) (x : I → ℝ) :=
  r*spanPart (B a) x i

variable {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}

omit [Fintype I] in
theorem batchMean_meas (ma : Measurable A) (i : I) (r : ℝ) : Measurable (batchMean A i r) := by
  unfold batchMean rowMix
  fun_prop

omit [Fintype I] in
theorem batchRemain_meas (ma : Measurable A) (i : I) (r : ℝ) : Measurable (batchRemain A i r) := by
  unfold batchRemain leverage
  fun_prop

omit [Fintype I] in
theorem batchAmount_meas (mb : Measurable B) (i : I) (r : ℝ) : Measurable (batchAmount B i r) := by
  unfold batchAmount leverage
  fun_prop

theorem batchGain_meas (mb : Measurable B) (i : I) (r : ℝ) :
    Measurable (Function.uncurry (batchGain B i r)) := by
  simp only [Function.uncurry_def,batchGain,spanPart,rowMix,observeRows,rowRead]
  fun_prop

theorem postRow_read (i : I) (r s : ℝ) (a : Fin n → ℝ) (z : I ⊕ I → ℝ) :
    latentCoord i r s (historyDraw A (a,(splitVector z).1),(splitVector z).2) =
      batchMean A i r a + rowRead (postRow (A a) i r s) z := by
  have h : z = joinVector (splitVector z).1 (splitVector z).2 := by
    funext j
    cases j <;> rfl
  conv_rhs => arg 2;arg 2;rw [h]
  rw [postRow,rowRead_join,rowRead_scale,rowRead_scale,rowRead_unit,leftoverRow,rowRead_sub,
    rowRead_unit,← show projectionRow (A a) i = rowMix (A a) (readColumn (A a) i) from rfl,
    ← spanPart_read]
  simp only [latentCoord,historyDraw,batchMean,Pi.add_apply,Pi.sub_apply]
  ring

theorem gainRow_read (hp : ∀ a, PerpBlocks (A a) (B a)) (i : I) (r : ℝ)
    (a : Fin n → ℝ) (z : I ⊕ I → ℝ) :
    batchGain B i r a (historyDraw A (a,(splitVector z).1)) = rowRead (gainRow (B a) i r) z := by
  have h : z = joinVector (splitVector z).1 (splitVector z).2 := by
    funext j
    cases j <;> rfl
  conv_rhs => arg 2;rw [h]
  simp only [batchGain,spanPart_read,historyDraw,gainRow,rowRead_join,rowRead_scale,
    rowRead_snd_add,rowRead_snd_sub,(hp a).rest]
  have he : rowRead (projectionRow (B a) i) (rowMix (A a) a) = 0 :=
    (hp a).transpose.off _ _
  rw [he]
  simp [rowRead]

end
end V8.RealModel
