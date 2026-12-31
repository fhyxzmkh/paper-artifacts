import V8Math.Regroup

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev TestIndex := Fin 8 × Fin 3 × Bool
abbrev SplitData (n : ℕ) := (Fin n → ℝ) × (Fin 8 → Group3)

def pairRead (x : Bool → ℝ) := rawPair (x true,x false)
def tripleRead (x : Fin 3 × Bool → ℝ) :=
  finTriple fun i => pairRead fun b => x (i,b)
def eightRead (x : TestIndex → ℝ) := fun j : Fin 8 => tripleRead fun u => x (j,u)
def capInputs {n : ℕ} (μ : ℝ) (x : CapSite n → ℝ) : SplitData n :=
  (fun i => x (.inl i)-μ,eightRead fun u => x (.inr u)-μ)

abbrev tripleLaw (P : Measure ℝ) := groupLaw (rawPairLaw P) (rawPairLaw P) (rawPairLaw P)
abbrev splitLaw (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) := (pilotLaw n ε h).prod (eightLaw ε h)

theorem pairRead_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving pairRead (Measure.pi fun _ : Bool => P) (rawPairLaw P) := by
  have hm : MeasurePreserving rawPair (P.prod P) (rawPairLaw P) := ⟨rawPair_meas,rfl⟩
  exact hm.comp (boolPair_law P)

theorem tripleRead_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving tripleRead (Measure.pi fun _ : Fin 3 × Bool => P) (tripleLaw P) := by
  have hv := measurePreserving_pi (fun _ : Fin 3 => Measure.pi fun _ : Bool => P)
    (fun _ => rawPairLaw P) (f := fun _ => pairRead) (fun _ => pairRead_law P)
  exact (finTriple_law _).comp (hv.comp (curry_law (Fin 3) Bool P))

theorem eightRead_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving eightRead (Measure.pi fun _ : TestIndex => P) (copies (tripleLaw P) 8) := by
  have hv := measurePreserving_pi (fun _ : Fin 8 => Measure.pi fun _ : Fin 3 × Bool => P)
    (fun _ => tripleLaw P) (f := fun _ => tripleRead) (fun _ => tripleRead_law P)
  exact hv.comp (curry_law (Fin 8) (Fin 3 × Bool) P)

theorem capInputs_law {P : Measure ℝ} [IsProbabilityMeasure P] {ε μ : ℝ} {h : ℝ → ℝ}
    [IsProbabilityMeasure (shapeLaw ε h)]
    (hm : MeasurePreserving (fun x => x-μ) P (shapeLaw ε h)) (n : ℕ) :
    MeasurePreserving (capInputs μ) (siteLaw n P) (splitLaw n ε h) := by
  let Q := shapeLaw ε h
  have h₁ := measurePreserving_pi (fun _ : CapSite n => P) (fun _ => Q)
    (f := fun _ x => x-μ) (fun _ => hm)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : CapSite n => Q)
  have h₃ := (MeasurePreserving.id (pilotLaw n ε h)).prod (eightRead_law Q)
  exact h₃.comp (h₂.comp h₁)

end
end V8.RealModel
