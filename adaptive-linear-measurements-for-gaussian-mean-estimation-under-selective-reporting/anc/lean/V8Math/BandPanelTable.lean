import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option maxRecDepth 4000

namespace V8.RealModel

/-- Integer columns of the two panels in the finite certificates table in Appendix F.3. Probabilities,
thresholds and risks retain the table's exact units. -/
structure BandTableRow where
  pairThousands : ℕ
  retained : ℕ
  thresholdHundredths : ℕ
  correctionSize : ℕ
  openingHundredThousandths : ℕ
  profileStep : ℕ
  queries : ℕ
  priorHundredThousandths : ℕ
  upperMillionths : ℕ
  lowerMillionths : ℕ
  equalBudgetLowerMillionths : Option ℕ
  deriving DecidableEq

def bandPanelA : List BandTableRow := [
  ⟨497, 28, 220, 200, 21055, 66, 606900, 13982, 17352, 17613, some 18016⟩,
  ⟨440, 28, 220, 200, 21055, 66, 537900, 14076, 17572, 17829, some 18242⟩,
  ⟨390, 28, 215, 200, 22291, 66, 482200, 14162, 17781, 18029, some 18450⟩,
  ⟨350, 28, 215, 200, 22291, 66, 433200, 14247, 17987, 18229, some 18659⟩,
  ⟨310, 27, 210, 150, 23565, 88, 387000, 14339, 18211, 18444, some 18884⟩,
  ⟨280, 26, 205, 150, 24875, 89, 353500, 14414, 18397, 18620, some 19068⟩,
  ⟨255, 26, 205, 150, 24875, 90, 322300, 14491, 18584, 18803, some 19259⟩,
  ⟨230, 26, 200, 150, 26218, 90, 294200, 14569, 18781, 18987, some 19451⟩,
  ⟨210, 26, 200, 150, 26218, 90, 268900, 14646, 18970, 19171, some 19644⟩,
  ⟨193, 26, 200, 150, 26218, 91, 247400, 14719, 19151, 19345, some 19826⟩,
  ⟨178, 25, 195, 125, 27592, 108, 230300, 14782, 19314, 19497, some 19985⟩,
  ⟨165, 25, 195, 125, 27592, 108, 213700, 14849, 19480, 19658, some 20153⟩,
  ⟨153, 25, 195, 125, 27592, 110, 198400, 14916, 19651, 19821, some 20323⟩,
  ⟨142, 24, 190, 100, 28994, 135, 185700, 14977, 19810, 19967, some 20476⟩,
  ⟨134, 24, 190, 100, 28994, 136, 175400, 15030, 19943, 20095, some 20610⟩,
  ⟨126, 24, 190, 100, 28994, 135, 165100, 15086, 20088, 20233, some 20754⟩,
  ⟨119, 24, 190, 100, 28994, 136, 156000, 15139, 20225, 20363, some 20891⟩,
  ⟨113, 24, 190, 100, 28994, 136, 148300, 15187, 20351, 20481, some 21014⟩,
  ⟨107, 23, 185, 100, 30423, 137, 142000, 15229, 20459, 20583, some 21121⟩,
  ⟨102, 23, 185, 100, 30423, 139, 135500, 15274, 20577, 20694, some 21237⟩,
  ⟨98, 23, 185, 100, 30423, 139, 130300, 15312, 20676, 20787, some 21336⟩,
  ⟨94, 23, 185, 100, 30423, 140, 125000, 15353, 20781, 20887, some 21441⟩,
  ⟨91, 23, 185, 100, 30423, 140, 121100, 15384, 20864, 20965, some 21521⟩,
  ⟨88, 23, 180, 100, 31874, 140, 118500, 15405, 20924, 21018, some 21577⟩,
  ⟨85, 23, 180, 100, 31874, 138, 114500, 15440, 21013, 21102, some 21666⟩,
  ⟨83, 23, 180, 100, 31874, 139, 111900, 15462, 21075, 21159, some 21725⟩,
  ⟨81, 23, 180, 100, 31874, 139, 109300, 15486, 21138, 21217, some 21786⟩,
  ⟨79, 23, 180, 100, 31874, 139, 106600, 15511, 21204, 21280, some 21852⟩,
  ⟨77, 23, 180, 100, 31874, 139, 104000, 15536, 21272, 21342, some 21917⟩,
  ⟨76, 23, 180, 100, 31874, 140, 102700, 15549, 21307, 21374, some 21951⟩,
  ⟨75, 23, 180, 100, 31874, 140, 101300, 15563, 21342, 21408, some 21987⟩,
  ⟨74, 23, 180, 100, 31874, 139, 100000, 15576, 21378, 21441, some 22021⟩]

def bandPanelB : List BandTableRow := [
  ⟨497, 28, 220, 200, 21055, 66, 606900, 13881, 17352, 17380, none⟩,
  ⟨491, 28, 220, 200, 21055, 66, 599700, 13890, 17373, 17401, none⟩,
  ⟨485, 28, 220, 200, 21055, 66, 592400, 13899, 17395, 17422, none⟩,
  ⟨479, 28, 220, 200, 21055, 66, 585100, 13908, 17418, 17443, none⟩,
  ⟨473, 28, 220, 200, 21055, 66, 577900, 13918, 17440, 17465, none⟩,
  ⟨467, 28, 220, 200, 21055, 66, 570600, 13927, 17463, 17487, none⟩,
  ⟨462, 28, 220, 200, 21055, 66, 564600, 13935, 17483, 17506, none⟩,
  ⟨457, 28, 220, 200, 21055, 66, 558500, 13944, 17503, 17525, none⟩,
  ⟨452, 28, 220, 200, 21055, 66, 552400, 13952, 17523, 17544, none⟩,
  ⟨447, 28, 220, 200, 21055, 66, 546400, 13960, 17543, 17563, none⟩,
  ⟨443, 28, 220, 200, 21055, 66, 541500, 13967, 17560, 17579, none⟩,
  ⟨439, 28, 220, 200, 21055, 66, 536700, 13974, 17577, 17595, none⟩,
  ⟨435, 28, 220, 200, 21055, 66, 531900, 13981, 17594, 17611, none⟩]

/-- Exact integer expression for the ceiling used in each table row. -/
def bandExpandedQueries (numerator denominator m : ℕ) : ℕ :=
  (numerator*m+denominator-1)/denominator

abbrev BandTableRow.Valid (numerator denominator : ℕ) (r : BandTableRow) : Prop :=
  r.upperMillionths < r.lowerMillionths ∧
  r.retained ≤ 28 ∧ 1 < r.correctionSize ∧
  r.pairThousands*1000 ≤ r.queries ∧
  2*(r.pairThousands*1000)+28*(r.correctionSize-1) ≤ 999572 ∧
  bandExpandedQueries numerator denominator r.queries ≤ 1000000

abbrev BandTableRow.Adjacent (r s : BandTableRow) : Prop :=
  s.queries < r.queries ∧ r.upperMillionths ≤ s.upperMillionths ∧
  r.lowerMillionths ≤ s.lowerMillionths ∧ s.upperMillionths ≤ r.lowerMillionths

abbrev BandTableRow.EqualBudgetAdjacent (r s : BandTableRow) : Prop :=
  125*s.upperMillionths < 122*r.equalBudgetLowerMillionths.getD 0

theorem band_panel_dimensions : bandPanelA.length = 32 ∧ bandPanelB.length = 13 := by decide

theorem band_panel_A_rows : ∀ r ∈ bandPanelA, r.Valid 5 4 := by
  have h : bandPanelA.all (fun r => decide (r.Valid 5 4)) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem band_panel_B_rows : ∀ r ∈ bandPanelB, r.Valid 10 7 := by
  have h : bandPanelB.all (fun r => decide (r.Valid 10 7)) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem band_panel_A_adjacent :
    bandPanelA.IsChain BandTableRow.Adjacent ∧ bandPanelA.IsChain BandTableRow.EqualBudgetAdjacent := by decide

theorem band_panel_B_adjacent : bandPanelB.IsChain BandTableRow.Adjacent := by decide

theorem band_panel_A_endpoints :
    (bandPanelA.head?.map fun r => (r.queries,r.upperMillionths)) = some (606900,17352) ∧
    (bandPanelA.getLast?.map fun r => (r.queries,r.lowerMillionths)) = some (100000,21441) := by decide

theorem band_panel_B_endpoints :
    (bandPanelB.head?.map fun r => (r.queries,r.upperMillionths)) = some (606900,17352) ∧
    (bandPanelB.getLast?.map fun r => (r.queries,r.lowerMillionths)) = some (531900,17611) := by decide

theorem band_summary_row_values :
    ((bandPanelA.find? fun r => r.queries == 268900).map BandTableRow.upperMillionths) = some 18970 ∧
    ((bandPanelA.find? fun r => r.queries == 353500).bind BandTableRow.equalBudgetLowerMillionths) =
      some 19068 := by decide

end V8.RealModel

#print axioms V8.RealModel.band_panel_dimensions
#print axioms V8.RealModel.band_panel_A_rows
#print axioms V8.RealModel.band_panel_B_rows
#print axioms V8.RealModel.band_panel_A_adjacent
#print axioms V8.RealModel.band_panel_B_adjacent
#print axioms V8.RealModel.band_panel_A_endpoints
#print axioms V8.RealModel.band_panel_B_endpoints
#print axioms V8.RealModel.band_summary_row_values
