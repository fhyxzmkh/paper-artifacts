import Paper.IntegerThresholdRisk
import Paper.ApproxCurveRun

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

namespace Paper

private theorem thresholdChoose_0 : (256 : ℕ).choose 0 = 1 := Nat.choose_zero_right _

private theorem thresholdChoose_16 : (256 : ℕ).choose 16 = 10078751602022313874633200 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_0 (by decide +kernel)

private theorem thresholdChoose_32 : (256 : ℕ).choose 32 = 58244594029230756747090036884923424763000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_16 (by decide +kernel)

private theorem thresholdChoose_48 : (256 : ℕ).choose 48 = 28659540237192474209956395339158095060399342502274000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_32 (by decide +kernel)

private theorem thresholdChoose_64 : (256 : ℕ).choose 64 = 19043804482465115087135154178239332442459580600054810211401500 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_48 (by decide +kernel)

private theorem thresholdChoose_80 : (256 : ℕ).choose 80 = 60564020631489532611641123158378267121819354736112853154701699911920 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_64 (by decide +kernel)

private theorem thresholdChoose_96 : (256 : ℕ).choose 96 = 1834713051644404498722722269965179471792506356292179486992123943378678600 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_80 (by decide +kernel)

private theorem thresholdChoose_112 : (256 : ℕ).choose 112 = 782745211813500684343385467261873013061697734168630839689602129967989234000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_96 (by decide +kernel)

private theorem thresholdChoose_128 : (256 : ℕ).choose 128 = 5768658823449206338089748357862286887740211701975162032608436567264518750790 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_112 (by decide +kernel)

private theorem thresholdChoose_129 : (256 : ℕ).choose 129 = 5723940537996111715313858835708315671556179053122641396696743260541537985280 := by
  exact choose_eq_of_block (len := 1) thresholdChoose_128 (by decide +kernel)

private theorem thresholdChoose_132 : (256 : ℕ).choose 132 = 5093200973828147501982484624337425230889449612541399070153677426154473992000 := by
  exact choose_eq_of_block (len := 3) thresholdChoose_129 (by decide +kernel)

private theorem thresholdChoose_135 : (256 : ℕ).choose 135 = 3939011356269979465840761260459655762052792856868012930915196094985548678400 := by
  exact choose_eq_of_block (len := 3) thresholdChoose_132 (by decide +kernel)

private theorem thresholdChoose_141 : (256 : ℕ).choose 141 = 1544991727611991160610934760969888182408375774328900702447052349798990483200 := by
  exact choose_eq_of_block (len := 6) thresholdChoose_135 (by decide +kernel)

private theorem thresholdTail_132 : thresholdTailCount 256 132 = 38317504838070965312680485940750665380561489101354223285718728681696140430429 := by
  have hc := thresholdTailCount_compressed (m := 128) (k := 132) (by decide) (by decide)
  change thresholdTailCount 256 132 = (2^256 - (256 : ℕ).choose 128)/2 -
    ∑ j ∈ Finset.Ico 129 132, (256 : ℕ).choose j at hc
  rw [hc, ← thresholdTailBlock_eq 256 129 3,
    thresholdChoose_128, thresholdChoose_129]
  decide +kernel

private theorem thresholdTail_135 : thresholdTailCount 256 135 = 24117013513330720145274489925526411103662333493275325305922059884388553590429 := by
  have hc := thresholdTailCount_compressed (m := 128) (k := 135) (by decide) (by decide)
  change thresholdTailCount 256 135 = (2^256 - (256 : ℕ).choose 128)/2 -
    ∑ j ∈ Finset.Ico 129 135, (256 : ℕ).choose j at hc
  rw [hc, ← thresholdTailBlock_eq 256 129 6,
    thresholdChoose_128, thresholdChoose_129]
  decide +kernel

private theorem thresholdTail_141 : thresholdTailCount 256 141 = 6831600386866363691587155310903839173515032333141164934917540588393996906429 := by
  have hc := thresholdTailCount_compressed (m := 128) (k := 141) (by decide) (by decide)
  change thresholdTailCount 256 141 = (2^256 - (256 : ℕ).choose 128)/2 -
    ∑ j ∈ Finset.Ico 129 141, (256 : ℕ).choose j at hc
  rw [hc, ← thresholdTailBlock_eq 256 129 12,
    thresholdChoose_128, thresholdChoose_129]
  decide +kernel

/-- The original integer threshold and displayed MSE upper bound for this Table 2 row. -/
theorem table2IntegerThreshold_256_4_65536 :
    Table2ThresholdCertificate 65536 256 4 141 (423 / 10^6) := by
  apply table2ThresholdCertificate_of_counts (M := 6831600386866363691587155310903839173515032333141164934917540588393996906429) (A := 217843833593290753646141801296754233719580984180374999045034381321657658131200)
    (gFloor := 9463465 / 10^8) (by decide) (by decide) (by decide) thresholdTail_141
    (by rw [thresholdChoose_141])
  · norm_num
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num
  · norm_num [directInversionErrorFactor]

/-- The original integer threshold and displayed MSE upper bound for this Table 2 row. -/
theorem table2IntegerThreshold_256_1_1048576 :
    Table2ThresholdCertificate 1048576 256 1 132 (387 / 10^6) := by
  apply table2ThresholdCertificate_of_counts (M := 38317504838070965312680485940750665380561489101354223285718728681696140430429) (A := 672302528545315470261687970412540130477407348855464677260285420252390566944000)
    (gFloor := 2484425 / 10^8) (by decide) (by decide) (by decide) thresholdTail_132
    (by rw [thresholdChoose_132])
  · norm_num
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num
  · norm_num [directInversionErrorFactor]

/-- The original integer threshold and displayed MSE upper bound for this Table 2 row. -/
theorem table2IntegerThreshold_256_2_1048576 :
    Table2ThresholdCertificate 1048576 256 2 135 (99 / 10^6) := by
  apply table2ThresholdCertificate_of_counts (M := 24117013513330720145274489925526411103662333493275325305922059884388553590429) (A := 531766533096447227888502770162053527877127035677181745673551472823049071584000)
    (gFloor := 4917584 / 10^8) (by decide) (by decide) (by decide) thresholdTail_135
    (by rw [thresholdChoose_135])
  · norm_num
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num
  · norm_num [directInversionErrorFactor]

/-- The original integer threshold and displayed MSE upper bound for this Table 2 row. -/
theorem table2IntegerThreshold_256_4_1048576 :
    Table2ThresholdCertificate 1048576 256 4 141 (27 / 10^6) := by
  apply table2ThresholdCertificate_of_counts (M := 6831600386866363691587155310903839173515032333141164934917540588393996906429) (A := 217843833593290753646141801296754233719580984180374999045034381321657658131200)
    (gFloor := 9463465 / 10^8) (by decide) (by decide) (by decide) thresholdTail_141
    (by rw [thresholdChoose_141])
  · norm_num
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num
  · norm_num [directInversionErrorFactor]

end Paper
