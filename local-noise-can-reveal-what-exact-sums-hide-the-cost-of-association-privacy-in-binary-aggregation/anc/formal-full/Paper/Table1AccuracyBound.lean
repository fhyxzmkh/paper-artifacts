import Paper.Table1CyclicEnclosure

set_option autoImplicit false

namespace Paper

open scoped BigOperators

noncomputable def originalTable1Accuracy {T : ℕ} (q : MaskLaw T) (m : ℕ)
    (V W : Finset (Fin T)) : ℝ :=
  let p := releaseMass q.channel (blockPopulationA m T)
  let p' := releaseMass q.channel (blockPopulationB m W)
  let test := halfCubeTieRandomizedTest V W
  max (equalPriorAccuracy p p' test) (equalPriorAccuracy p' p test)

theorem table1_accuracy_interval_of_enclosure {target E lo hi τ : ℝ}
    (hLo : lo ≤ E) (hHi : E ≤ hi) (hAlias : |target-(1/2+|E-1/2|)| ≤ τ) :
    max lo (1-hi)-τ ≤ target ∧ target ≤ max hi (1-lo)+τ := by
  have h₁ := le_abs_self (E-1/2)
  have h₂ := neg_le_abs (E-1/2)
  have h₃ : max lo (1-hi) ≤ 1/2+|E-1/2| := by
    exact max_le (by linarith only [h₁,hLo]) (by linarith only [h₂,hHi])
  have h₄ : 1/2+|E-1/2| ≤ max hi (1-lo) := by
    have ha := le_max_left hi (1-lo)
    have hb := le_max_right hi (1-lo)
    have hbound : |E-1/2| ≤ max hi (1-lo)-1/2 := by
      exact abs_le.2 ⟨by linarith only [hb,hLo], by linarith only [ha,hHi]⟩
    linarith only [hbound]
  constructor
  · linarith only [(abs_le.mp hAlias).1,h₃]
  · linarith only [(abs_le.mp hAlias).2,h₄]


theorem table1Accuracy_packed {T P p l n H mass dot : ℕ} [NeZero P]
    (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u))
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ P+1) {r₁ r₂ τ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (c : ℕ → ℕ → ℕ) (hl : 0 < l)
    (hMul : (2^p)^2 < 2^(p+l)-1) (hMask : P*(P+1)*(2^l-1) < 2^(p+l)-1)
    (hSize : (P*(P+1))^2 < 2^(p+l)-1) (hQB : 2^p < 2^(p+l)-1)
    (hBudget : 2^p*(2*(P*(P+1))) < 2^(p+l)-1)
    (hLower : ∀ z : Table1BlockCounts V.card W.card,
      (c z.1.val z.2.val : ℝ)/(2 : ℝ)^p ≤ table1BlockWeight T V.card W.card f z)
    (hData : let z := (packedTable1Power P (P+1) p l n
        (packedBlockRow P (P+1) (p+l) V.card W.card c false)
        (packedBlockRow P (P+1) (p+l) V.card W.card c true));
      (z%(2^(p+l)-1),packedBlockScoreNumerator P (P+1) (p+l) z) = (mass,dot))
    (hAlias : let weight := table1BlockWeight T V.card W.card f
      table1ChernoffBound weight (fun z => z.1.val) r₁ (n/2) H +
        table1ChernoffBound weight (fun z => z.2.val) r₂ (n/2) H ≤ τ) :
    let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
    let hi := lo + (1-(mass : ℝ)/(2 : ℝ)^p)
    max lo (1-hi)-τ ≤ originalTable1Accuracy q (n/2) V W ∧
      originalTable1Accuracy q (n/2) V W ≤ max hi (1-lo)+τ := by
  let e := adjacentBlockEquiv P
  let weight := table1BlockWeight T V.card W.card f
  have hMass : ∑ i, weight i = 1 := table1BlockWeight_sum q f hf hd hc
  have hLow := table1PackedPower_lower P p l n V.card W.card hl hMul hMask weight hMass c hLower
  have hPairMass : ∑ i, table1CyclicPairWeight e weight i = 1 := by
    unfold table1CyclicPairWeight
    rw [sum_cyclicConvolution]
    have hA (i) : table1CyclicRowWeight e weight i =
        cyclicPushforward (table1PackedPoint P false) weight i :=
      table1CyclicRowWeight_eq_pushforward P false weight i
    have hB (i) : table1CyclicRowWeight e weight (-i) =
        cyclicPushforward (table1PackedPoint P true) weight i :=
      table1CyclicRowWeight_eq_pushforward P true weight i
    have hA' : ∑ i, table1CyclicRowWeight e weight i = 1 := by
      simp only [hA, cyclicPushforward_sum, hMass]
    have hB' : ∑ i, table1CyclicRowWeight e weight (-i) = 1 := by
      simp only [hB, cyclicPushforward_sum, hMass]
    rw [hA', hB', mul_one]
  have hF := cyclicConvolutionPower_mass _ hPairMass (n/2)
  obtain ⟨hlo,hgap⟩ := table1CyclicScore_enclosure P p l (by omega) hF hLow hSize hQB hBudget hData
  have hOrig := (table1_originalAccuracy_near_cyclic e q f hf (n/2) H hd hc hP hQ hr₁ hr₂).trans hAlias
  exact table1_accuracy_interval_of_enclosure hlo ((sub_le_iff_le_add).1 hgap |>.trans_eq (add_comm _ _)) hOrig

end Paper

