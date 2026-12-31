import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows12800_12832 : List CellEndpoint := [
  ⟨3412484,3705938⟩,
  ⟨3412440,3705898⟩,
  ⟨3412396,3705859⟩,
  ⟨3412352,3705819⟩,
  ⟨3412308,3705779⟩,
  ⟨3412264,3705740⟩,
  ⟨3412220,3705700⟩,
  ⟨3412176,3705661⟩,
  ⟨3412132,3705621⟩,
  ⟨3412088,3705581⟩,
  ⟨3412044,3705542⟩,
  ⟨3412000,3705502⟩,
  ⟨3411956,3705463⟩,
  ⟨3411912,3705423⟩,
  ⟨3411868,3705384⟩,
  ⟨3411824,3705344⟩,
  ⟨3411780,3705305⟩,
  ⟨3411736,3705265⟩,
  ⟨3411692,3705225⟩,
  ⟨3411648,3705186⟩,
  ⟨3411604,3705146⟩,
  ⟨3411560,3705107⟩,
  ⟨3411516,3705067⟩,
  ⟨3411472,3705028⟩,
  ⟨3411428,3704988⟩,
  ⟨3411384,3704949⟩,
  ⟨3411340,3704909⟩,
  ⟨3411296,3704870⟩,
  ⟨3411252,3704830⟩,
  ⟨3411208,3704791⟩,
  ⟨3411164,3704751⟩,
  ⟨3411120,3704712⟩
]

theorem screenA268900Block12800_12832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12800 screenA268900Boundary12832 screenA268900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12800 screenA268900Rows12800_12832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12832_12864 : List CellEndpoint := [
  ⟨3411076,3704672⟩,
  ⟨3411032,3704633⟩,
  ⟨3410988,3704593⟩,
  ⟨3410944,3704554⟩,
  ⟨3410900,3704514⟩,
  ⟨3410856,3704475⟩,
  ⟨3410812,3704435⟩,
  ⟨3410768,3704396⟩,
  ⟨3410724,3704356⟩,
  ⟨3410680,3704317⟩,
  ⟨3410636,3704277⟩,
  ⟨3410592,3704238⟩,
  ⟨3410548,3704198⟩,
  ⟨3410504,3704159⟩,
  ⟨3410460,3704119⟩,
  ⟨3410416,3704080⟩,
  ⟨3410372,3704040⟩,
  ⟨3410328,3704001⟩,
  ⟨3410284,3703961⟩,
  ⟨3410241,3703922⟩,
  ⟨3410197,3703882⟩,
  ⟨3410153,3703843⟩,
  ⟨3410109,3703803⟩,
  ⟨3410065,3703764⟩,
  ⟨3410021,3703725⟩,
  ⟨3409977,3703685⟩,
  ⟨3409933,3703646⟩,
  ⟨3409889,3703606⟩,
  ⟨3409845,3703567⟩,
  ⟨3409801,3703527⟩,
  ⟨3409757,3703488⟩,
  ⟨3409713,3703449⟩
]

theorem screenA268900Block12832_12864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12832 screenA268900Boundary12864 screenA268900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12832 screenA268900Rows12832_12864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12864_12896 : List CellEndpoint := [
  ⟨3409670,3703409⟩,
  ⟨3409626,3703370⟩,
  ⟨3409582,3703330⟩,
  ⟨3409538,3703291⟩,
  ⟨3409494,3703251⟩,
  ⟨3409450,3703212⟩,
  ⟨3409406,3703173⟩,
  ⟨3409362,3703133⟩,
  ⟨3409318,3703094⟩,
  ⟨3409275,3703054⟩,
  ⟨3409231,3703015⟩,
  ⟨3409187,3702976⟩,
  ⟨3409143,3702936⟩,
  ⟨3409099,3702897⟩,
  ⟨3409055,3702857⟩,
  ⟨3409011,3702818⟩,
  ⟨3408967,3702779⟩,
  ⟨3408924,3702739⟩,
  ⟨3408880,3702700⟩,
  ⟨3408836,3702661⟩,
  ⟨3408792,3702621⟩,
  ⟨3408748,3702582⟩,
  ⟨3408704,3702542⟩,
  ⟨3408661,3702503⟩,
  ⟨3408617,3702464⟩,
  ⟨3408573,3702424⟩,
  ⟨3408529,3702385⟩,
  ⟨3408485,3702346⟩,
  ⟨3408441,3702306⟩,
  ⟨3408398,3702267⟩,
  ⟨3408354,3702228⟩,
  ⟨3408310,3702188⟩
]

theorem screenA268900Block12864_12896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12864 screenA268900Boundary12896 screenA268900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12864 screenA268900Rows12864_12896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12896_12928 : List CellEndpoint := [
  ⟨3408266,3702149⟩,
  ⟨3408222,3702110⟩,
  ⟨3408179,3702070⟩,
  ⟨3408135,3702031⟩,
  ⟨3408091,3701992⟩,
  ⟨3408047,3701952⟩,
  ⟨3408003,3701913⟩,
  ⟨3407960,3701874⟩,
  ⟨3407916,3701834⟩,
  ⟨3407872,3701795⟩,
  ⟨3407828,3701756⟩,
  ⟨3407784,3701716⟩,
  ⟨3407741,3701677⟩,
  ⟨3407697,3701638⟩,
  ⟨3407653,3701598⟩,
  ⟨3407609,3701559⟩,
  ⟨3407565,3701520⟩,
  ⟨3407522,3701481⟩,
  ⟨3407478,3701441⟩,
  ⟨3407434,3701402⟩,
  ⟨3407390,3701363⟩,
  ⟨3407347,3701323⟩,
  ⟨3407303,3701284⟩,
  ⟨3407259,3701245⟩,
  ⟨3407215,3701206⟩,
  ⟨3407172,3701166⟩,
  ⟨3407128,3701127⟩,
  ⟨3407084,3701088⟩,
  ⟨3407040,3701049⟩,
  ⟨3406997,3701009⟩,
  ⟨3406953,3700970⟩,
  ⟨3406909,3700931⟩
]

theorem screenA268900Block12896_12928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12896 screenA268900Boundary12928 screenA268900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12896 screenA268900Rows12896_12928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12928_12960 : List CellEndpoint := [
  ⟨3406866,3700892⟩,
  ⟨3406822,3700852⟩,
  ⟨3406778,3700813⟩,
  ⟨3406734,3700774⟩,
  ⟨3406691,3700735⟩,
  ⟨3406647,3700695⟩,
  ⟨3406603,3700656⟩,
  ⟨3406560,3700617⟩,
  ⟨3406516,3700578⟩,
  ⟨3406472,3700538⟩,
  ⟨3406428,3700499⟩,
  ⟨3406385,3700460⟩,
  ⟨3406341,3700421⟩,
  ⟨3406297,3700381⟩,
  ⟨3406254,3700342⟩,
  ⟨3406210,3700303⟩,
  ⟨3406166,3700264⟩,
  ⟨3406123,3700225⟩,
  ⟨3406079,3700185⟩,
  ⟨3406035,3700146⟩,
  ⟨3405992,3700107⟩,
  ⟨3405948,3700068⟩,
  ⟨3405904,3700029⟩,
  ⟨3405861,3699989⟩,
  ⟨3405817,3699950⟩,
  ⟨3405773,3699911⟩,
  ⟨3405730,3699872⟩,
  ⟨3405686,3699833⟩,
  ⟨3405642,3699794⟩,
  ⟨3405599,3699754⟩,
  ⟨3405555,3699715⟩,
  ⟨3405511,3699676⟩
]

theorem screenA268900Block12928_12960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12928 screenA268900Boundary12960 screenA268900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12928 screenA268900Rows12928_12960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12960_12992 : List CellEndpoint := [
  ⟨3405468,3699637⟩,
  ⟨3405424,3699598⟩,
  ⟨3405380,3699558⟩,
  ⟨3405337,3699519⟩,
  ⟨3405293,3699480⟩,
  ⟨3405249,3699441⟩,
  ⟨3405206,3699402⟩,
  ⟨3405162,3699363⟩,
  ⟨3405119,3699324⟩,
  ⟨3405075,3699284⟩,
  ⟨3405031,3699245⟩,
  ⟨3404988,3699206⟩,
  ⟨3404944,3699167⟩,
  ⟨3404900,3699128⟩,
  ⟨3404857,3699089⟩,
  ⟨3404813,3699050⟩,
  ⟨3404770,3699010⟩,
  ⟨3404726,3698971⟩,
  ⟨3404682,3698932⟩,
  ⟨3404639,3698893⟩,
  ⟨3404595,3698854⟩,
  ⟨3404552,3698815⟩,
  ⟨3404508,3698776⟩,
  ⟨3404464,3698737⟩,
  ⟨3404421,3698698⟩,
  ⟨3404377,3698658⟩,
  ⟨3404334,3698619⟩,
  ⟨3404290,3698580⟩,
  ⟨3404246,3698541⟩,
  ⟨3404203,3698502⟩,
  ⟨3404159,3698463⟩,
  ⟨3404116,3698424⟩
]

theorem screenA268900Block12960_12992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12960 screenA268900Boundary12992 screenA268900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12960 screenA268900Rows12960_12992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12992_13024 : List CellEndpoint := [
  ⟨3404072,3698385⟩,
  ⟨3404029,3698346⟩,
  ⟨3403985,3698307⟩,
  ⟨3403941,3698268⟩,
  ⟨3403898,3698229⟩,
  ⟨3403854,3698189⟩,
  ⟨3403811,3698150⟩,
  ⟨3403767,3698111⟩,
  ⟨3403724,3698072⟩,
  ⟨3403680,3698033⟩,
  ⟨3403637,3697994⟩,
  ⟨3403593,3697955⟩,
  ⟨3403550,3697916⟩,
  ⟨3403506,3697877⟩,
  ⟨3403462,3697838⟩,
  ⟨3403419,3697799⟩,
  ⟨3403375,3697760⟩,
  ⟨3403332,3697721⟩,
  ⟨3403288,3697682⟩,
  ⟨3403245,3697643⟩,
  ⟨3403201,3697604⟩,
  ⟨3403158,3697565⟩,
  ⟨3403114,3697526⟩,
  ⟨3403071,3697487⟩,
  ⟨3403027,3697448⟩,
  ⟨3402984,3697409⟩,
  ⟨3402940,3697370⟩,
  ⟨3402897,3697331⟩,
  ⟨3402853,3697292⟩,
  ⟨3402810,3697253⟩,
  ⟨3402766,3697214⟩,
  ⟨3402723,3697175⟩
]

theorem screenA268900Block12992_13024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12992 screenA268900Boundary13024 screenA268900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12992 screenA268900Rows12992_13024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13024_13056 : List CellEndpoint := [
  ⟨3402679,3697136⟩,
  ⟨3402636,3697097⟩,
  ⟨3402592,3697058⟩,
  ⟨3402549,3697019⟩,
  ⟨3402505,3696980⟩,
  ⟨3402462,3696941⟩,
  ⟨3402419,3696902⟩,
  ⟨3402375,3696863⟩,
  ⟨3402332,3696824⟩,
  ⟨3402288,3696785⟩,
  ⟨3402245,3696746⟩,
  ⟨3402201,3696707⟩,
  ⟨3402158,3696668⟩,
  ⟨3402114,3696629⟩,
  ⟨3402071,3696590⟩,
  ⟨3402027,3696551⟩,
  ⟨3401984,3696512⟩,
  ⟨3401941,3696473⟩,
  ⟨3401897,3696434⟩,
  ⟨3401854,3696395⟩,
  ⟨3401810,3696356⟩,
  ⟨3401767,3696317⟩,
  ⟨3401723,3696278⟩,
  ⟨3401680,3696239⟩,
  ⟨3401637,3696200⟩,
  ⟨3401593,3696161⟩,
  ⟨3401550,3696123⟩,
  ⟨3401506,3696084⟩,
  ⟨3401463,3696045⟩,
  ⟨3401419,3696006⟩,
  ⟨3401376,3695967⟩,
  ⟨3401333,3695928⟩
]

theorem screenA268900Block13024_13056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13024 screenA268900Boundary13056 screenA268900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13024 screenA268900Rows13024_13056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12800_12864 : List CellEndpoint := screenA268900Rows12800_12832++screenA268900Rows12832_12864
theorem screenA268900Block12800_12864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12800 screenA268900Boundary12864 screenA268900Rows12800_12864 :=
  screenA268900Block12800_12832.append screenA268900Block12832_12864

def screenA268900Rows12864_12928 : List CellEndpoint := screenA268900Rows12864_12896++screenA268900Rows12896_12928
theorem screenA268900Block12864_12928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12864 screenA268900Boundary12928 screenA268900Rows12864_12928 :=
  screenA268900Block12864_12896.append screenA268900Block12896_12928

def screenA268900Rows12800_12928 : List CellEndpoint := screenA268900Rows12800_12864++screenA268900Rows12864_12928
theorem screenA268900Block12800_12928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12800 screenA268900Boundary12928 screenA268900Rows12800_12928 :=
  screenA268900Block12800_12864.append screenA268900Block12864_12928

def screenA268900Rows12928_12992 : List CellEndpoint := screenA268900Rows12928_12960++screenA268900Rows12960_12992
theorem screenA268900Block12928_12992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12928 screenA268900Boundary12992 screenA268900Rows12928_12992 :=
  screenA268900Block12928_12960.append screenA268900Block12960_12992

def screenA268900Rows12992_13056 : List CellEndpoint := screenA268900Rows12992_13024++screenA268900Rows13024_13056
theorem screenA268900Block12992_13056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12992 screenA268900Boundary13056 screenA268900Rows12992_13056 :=
  screenA268900Block12992_13024.append screenA268900Block13024_13056

def screenA268900Rows12928_13056 : List CellEndpoint := screenA268900Rows12928_12992++screenA268900Rows12992_13056
theorem screenA268900Block12928_13056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12928 screenA268900Boundary13056 screenA268900Rows12928_13056 :=
  screenA268900Block12928_12992.append screenA268900Block12992_13056

def screenA268900Rows12800_13056 : List CellEndpoint := screenA268900Rows12800_12928++screenA268900Rows12928_13056
theorem screenA268900Block12800_13056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12800 screenA268900Boundary13056 screenA268900Rows12800_13056 :=
  screenA268900Block12800_12928.append screenA268900Block12928_13056

end V8.RealModel.ScreenGrid
