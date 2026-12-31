import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows12288_12320 : List CellEndpoint := [
  ⟨3571119,3853463⟩,
  ⟨3571075,3853423⟩,
  ⟨3571031,3853383⟩,
  ⟨3570987,3853343⟩,
  ⟨3570943,3853304⟩,
  ⟨3570899,3853264⟩,
  ⟨3570855,3853224⟩,
  ⟨3570811,3853184⟩,
  ⟨3570767,3853144⟩,
  ⟨3570723,3853105⟩,
  ⟨3570679,3853065⟩,
  ⟨3570635,3853025⟩,
  ⟨3570591,3852985⟩,
  ⟨3570547,3852945⟩,
  ⟨3570503,3852906⟩,
  ⟨3570459,3852866⟩,
  ⟨3570415,3852826⟩,
  ⟨3570371,3852786⟩,
  ⟨3570327,3852746⟩,
  ⟨3570283,3852707⟩,
  ⟨3570239,3852667⟩,
  ⟨3570195,3852627⟩,
  ⟨3570151,3852587⟩,
  ⟨3570107,3852548⟩,
  ⟨3570063,3852508⟩,
  ⟨3570019,3852468⟩,
  ⟨3569975,3852428⟩,
  ⟨3569931,3852388⟩,
  ⟨3569887,3852349⟩,
  ⟨3569843,3852309⟩,
  ⟨3569799,3852269⟩,
  ⟨3569755,3852229⟩
]

theorem screenA433200Block12288_12320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary12320 screenA433200Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12288 screenA433200Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12320_12352 : List CellEndpoint := [
  ⟨3569711,3852190⟩,
  ⟨3569667,3852150⟩,
  ⟨3569623,3852110⟩,
  ⟨3569579,3852071⟩,
  ⟨3569535,3852031⟩,
  ⟨3569492,3851991⟩,
  ⟨3569448,3851951⟩,
  ⟨3569404,3851912⟩,
  ⟨3569360,3851872⟩,
  ⟨3569316,3851832⟩,
  ⟨3569272,3851792⟩,
  ⟨3569228,3851753⟩,
  ⟨3569184,3851713⟩,
  ⟨3569140,3851673⟩,
  ⟨3569096,3851634⟩,
  ⟨3569052,3851594⟩,
  ⟨3569008,3851554⟩,
  ⟨3568965,3851515⟩,
  ⟨3568921,3851475⟩,
  ⟨3568877,3851435⟩,
  ⟨3568833,3851395⟩,
  ⟨3568789,3851356⟩,
  ⟨3568745,3851316⟩,
  ⟨3568701,3851276⟩,
  ⟨3568657,3851237⟩,
  ⟨3568613,3851197⟩,
  ⟨3568570,3851157⟩,
  ⟨3568526,3851118⟩,
  ⟨3568482,3851078⟩,
  ⟨3568438,3851038⟩,
  ⟨3568394,3850999⟩,
  ⟨3568350,3850959⟩
]

theorem screenA433200Block12320_12352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12320 screenA433200Boundary12352 screenA433200Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12320 screenA433200Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12352_12384 : List CellEndpoint := [
  ⟨3568306,3850919⟩,
  ⟨3568262,3850880⟩,
  ⟨3568219,3850840⟩,
  ⟨3568175,3850801⟩,
  ⟨3568131,3850761⟩,
  ⟨3568087,3850721⟩,
  ⟨3568043,3850682⟩,
  ⟨3567999,3850642⟩,
  ⟨3567956,3850602⟩,
  ⟨3567912,3850563⟩,
  ⟨3567868,3850523⟩,
  ⟨3567824,3850484⟩,
  ⟨3567780,3850444⟩,
  ⟨3567736,3850404⟩,
  ⟨3567693,3850365⟩,
  ⟨3567649,3850325⟩,
  ⟨3567605,3850285⟩,
  ⟨3567561,3850246⟩,
  ⟨3567517,3850206⟩,
  ⟨3567474,3850167⟩,
  ⟨3567430,3850127⟩,
  ⟨3567386,3850087⟩,
  ⟨3567342,3850048⟩,
  ⟨3567298,3850008⟩,
  ⟨3567254,3849969⟩,
  ⟨3567211,3849929⟩,
  ⟨3567167,3849890⟩,
  ⟨3567123,3849850⟩,
  ⟨3567079,3849810⟩,
  ⟨3567036,3849771⟩,
  ⟨3566992,3849731⟩,
  ⟨3566948,3849692⟩
]

theorem screenA433200Block12352_12384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12352 screenA433200Boundary12384 screenA433200Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12352 screenA433200Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12384_12416 : List CellEndpoint := [
  ⟨3566904,3849652⟩,
  ⟨3566860,3849613⟩,
  ⟨3566817,3849573⟩,
  ⟨3566773,3849533⟩,
  ⟨3566729,3849494⟩,
  ⟨3566685,3849454⟩,
  ⟨3566642,3849415⟩,
  ⟨3566598,3849375⟩,
  ⟨3566554,3849336⟩,
  ⟨3566510,3849296⟩,
  ⟨3566467,3849257⟩,
  ⟨3566423,3849217⟩,
  ⟨3566379,3849178⟩,
  ⟨3566335,3849138⟩,
  ⟨3566292,3849099⟩,
  ⟨3566248,3849059⟩,
  ⟨3566204,3849020⟩,
  ⟨3566160,3848980⟩,
  ⟨3566117,3848941⟩,
  ⟨3566073,3848901⟩,
  ⟨3566029,3848862⟩,
  ⟨3565986,3848822⟩,
  ⟨3565942,3848783⟩,
  ⟨3565898,3848743⟩,
  ⟨3565854,3848704⟩,
  ⟨3565811,3848664⟩,
  ⟨3565767,3848625⟩,
  ⟨3565723,3848585⟩,
  ⟨3565680,3848546⟩,
  ⟨3565636,3848506⟩,
  ⟨3565592,3848467⟩,
  ⟨3565548,3848427⟩
]

theorem screenA433200Block12384_12416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12384 screenA433200Boundary12416 screenA433200Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12384 screenA433200Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12416_12448 : List CellEndpoint := [
  ⟨3565505,3848388⟩,
  ⟨3565461,3848348⟩,
  ⟨3565417,3848309⟩,
  ⟨3565374,3848269⟩,
  ⟨3565330,3848230⟩,
  ⟨3565286,3848190⟩,
  ⟨3565243,3848151⟩,
  ⟨3565199,3848111⟩,
  ⟨3565155,3848072⟩,
  ⟨3565112,3848033⟩,
  ⟨3565068,3847993⟩,
  ⟨3565024,3847954⟩,
  ⟨3564981,3847914⟩,
  ⟨3564937,3847875⟩,
  ⟨3564893,3847835⟩,
  ⟨3564850,3847796⟩,
  ⟨3564806,3847757⟩,
  ⟨3564762,3847717⟩,
  ⟨3564719,3847678⟩,
  ⟨3564675,3847638⟩,
  ⟨3564632,3847599⟩,
  ⟨3564588,3847559⟩,
  ⟨3564544,3847520⟩,
  ⟨3564501,3847481⟩,
  ⟨3564457,3847441⟩,
  ⟨3564413,3847402⟩,
  ⟨3564370,3847362⟩,
  ⟨3564326,3847323⟩,
  ⟨3564283,3847284⟩,
  ⟨3564239,3847244⟩,
  ⟨3564195,3847205⟩,
  ⟨3564152,3847166⟩
]

theorem screenA433200Block12416_12448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12416 screenA433200Boundary12448 screenA433200Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12416 screenA433200Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12448_12480 : List CellEndpoint := [
  ⟨3564108,3847126⟩,
  ⟨3564065,3847087⟩,
  ⟨3564021,3847047⟩,
  ⟨3563977,3847008⟩,
  ⟨3563934,3846969⟩,
  ⟨3563890,3846929⟩,
  ⟨3563847,3846890⟩,
  ⟨3563803,3846851⟩,
  ⟨3563760,3846811⟩,
  ⟨3563716,3846772⟩,
  ⟨3563672,3846732⟩,
  ⟨3563629,3846693⟩,
  ⟨3563585,3846654⟩,
  ⟨3563542,3846614⟩,
  ⟨3563498,3846575⟩,
  ⟨3563455,3846536⟩,
  ⟨3563411,3846496⟩,
  ⟨3563368,3846457⟩,
  ⟨3563324,3846418⟩,
  ⟨3563280,3846378⟩,
  ⟨3563237,3846339⟩,
  ⟨3563193,3846300⟩,
  ⟨3563150,3846260⟩,
  ⟨3563106,3846221⟩,
  ⟨3563063,3846182⟩,
  ⟨3563019,3846143⟩,
  ⟨3562976,3846103⟩,
  ⟨3562932,3846064⟩,
  ⟨3562889,3846025⟩,
  ⟨3562845,3845985⟩,
  ⟨3562802,3845946⟩,
  ⟨3562758,3845907⟩
]

theorem screenA433200Block12448_12480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12448 screenA433200Boundary12480 screenA433200Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12448 screenA433200Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12480_12512 : List CellEndpoint := [
  ⟨3562715,3845867⟩,
  ⟨3562671,3845828⟩,
  ⟨3562628,3845789⟩,
  ⟨3562584,3845750⟩,
  ⟨3562541,3845710⟩,
  ⟨3562497,3845671⟩,
  ⟨3562454,3845632⟩,
  ⟨3562410,3845593⟩,
  ⟨3562367,3845553⟩,
  ⟨3562323,3845514⟩,
  ⟨3562280,3845475⟩,
  ⟨3562236,3845435⟩,
  ⟨3562193,3845396⟩,
  ⟨3562149,3845357⟩,
  ⟨3562106,3845318⟩,
  ⟨3562062,3845278⟩,
  ⟨3562019,3845239⟩,
  ⟨3561976,3845200⟩,
  ⟨3561932,3845161⟩,
  ⟨3561889,3845121⟩,
  ⟨3561845,3845082⟩,
  ⟨3561802,3845043⟩,
  ⟨3561758,3845004⟩,
  ⟨3561715,3844965⟩,
  ⟨3561671,3844925⟩,
  ⟨3561628,3844886⟩,
  ⟨3561585,3844847⟩,
  ⟨3561541,3844808⟩,
  ⟨3561498,3844768⟩,
  ⟨3561454,3844729⟩,
  ⟨3561411,3844690⟩,
  ⟨3561367,3844651⟩
]

theorem screenA433200Block12480_12512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12480 screenA433200Boundary12512 screenA433200Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12480 screenA433200Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12512_12544 : List CellEndpoint := [
  ⟨3561324,3844612⟩,
  ⟨3561281,3844572⟩,
  ⟨3561237,3844533⟩,
  ⟨3561194,3844494⟩,
  ⟨3561150,3844455⟩,
  ⟨3561107,3844416⟩,
  ⟨3561063,3844376⟩,
  ⟨3561020,3844337⟩,
  ⟨3560977,3844298⟩,
  ⟨3560933,3844259⟩,
  ⟨3560890,3844220⟩,
  ⟨3560846,3844181⟩,
  ⟨3560803,3844141⟩,
  ⟨3560760,3844102⟩,
  ⟨3560716,3844063⟩,
  ⟨3560673,3844024⟩,
  ⟨3560629,3843985⟩,
  ⟨3560586,3843946⟩,
  ⟨3560543,3843906⟩,
  ⟨3560499,3843867⟩,
  ⟨3560456,3843828⟩,
  ⟨3560413,3843789⟩,
  ⟨3560369,3843750⟩,
  ⟨3560326,3843711⟩,
  ⟨3560282,3843672⟩,
  ⟨3560239,3843632⟩,
  ⟨3560196,3843593⟩,
  ⟨3560152,3843554⟩,
  ⟨3560109,3843515⟩,
  ⟨3560066,3843476⟩,
  ⟨3560022,3843437⟩,
  ⟨3559979,3843398⟩
]

theorem screenA433200Block12512_12544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12512 screenA433200Boundary12544 screenA433200Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12512 screenA433200Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12544_12576 : List CellEndpoint := [
  ⟨3559936,3843359⟩,
  ⟨3559892,3843320⟩,
  ⟨3559849,3843280⟩,
  ⟨3559806,3843241⟩,
  ⟨3559762,3843202⟩,
  ⟨3559719,3843163⟩,
  ⟨3559676,3843124⟩,
  ⟨3559632,3843085⟩,
  ⟨3559589,3843046⟩,
  ⟨3559546,3843007⟩,
  ⟨3559502,3842968⟩,
  ⟨3559459,3842929⟩,
  ⟨3559416,3842889⟩,
  ⟨3559372,3842850⟩,
  ⟨3559329,3842811⟩,
  ⟨3559286,3842772⟩,
  ⟨3559243,3842733⟩,
  ⟨3559199,3842694⟩,
  ⟨3559156,3842655⟩,
  ⟨3559113,3842616⟩,
  ⟨3559069,3842577⟩,
  ⟨3559026,3842538⟩,
  ⟨3558983,3842499⟩,
  ⟨3558940,3842460⟩,
  ⟨3558896,3842421⟩,
  ⟨3558853,3842382⟩,
  ⟨3558810,3842343⟩,
  ⟨3558766,3842304⟩,
  ⟨3558723,3842265⟩,
  ⟨3558680,3842226⟩,
  ⟨3558637,3842187⟩,
  ⟨3558593,3842148⟩
]

theorem screenA433200Block12544_12576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12544 screenA433200Boundary12576 screenA433200Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12544 screenA433200Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12576_12608 : List CellEndpoint := [
  ⟨3558550,3842108⟩,
  ⟨3558507,3842069⟩,
  ⟨3558464,3842030⟩,
  ⟨3558420,3841991⟩,
  ⟨3558377,3841952⟩,
  ⟨3558334,3841913⟩,
  ⟨3558291,3841874⟩,
  ⟨3558248,3841835⟩,
  ⟨3558204,3841796⟩,
  ⟨3558161,3841757⟩,
  ⟨3558118,3841718⟩,
  ⟨3558075,3841679⟩,
  ⟨3558031,3841640⟩,
  ⟨3557988,3841601⟩,
  ⟨3557945,3841562⟩,
  ⟨3557902,3841523⟩,
  ⟨3557859,3841484⟩,
  ⟨3557815,3841445⟩,
  ⟨3557772,3841406⟩,
  ⟨3557729,3841368⟩,
  ⟨3557686,3841329⟩,
  ⟨3557643,3841290⟩,
  ⟨3557599,3841251⟩,
  ⟨3557556,3841212⟩,
  ⟨3557513,3841173⟩,
  ⟨3557470,3841134⟩,
  ⟨3557427,3841095⟩,
  ⟨3557384,3841056⟩,
  ⟨3557340,3841017⟩,
  ⟨3557297,3840978⟩,
  ⟨3557254,3840939⟩,
  ⟨3557211,3840900⟩
]

theorem screenA433200Block12576_12608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12576 screenA433200Boundary12608 screenA433200Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12576 screenA433200Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12608_12640 : List CellEndpoint := [
  ⟨3557168,3840861⟩,
  ⟨3557125,3840822⟩,
  ⟨3557081,3840783⟩,
  ⟨3557038,3840744⟩,
  ⟨3556995,3840705⟩,
  ⟨3556952,3840666⟩,
  ⟨3556909,3840628⟩,
  ⟨3556866,3840589⟩,
  ⟨3556823,3840550⟩,
  ⟨3556779,3840511⟩,
  ⟨3556736,3840472⟩,
  ⟨3556693,3840433⟩,
  ⟨3556650,3840394⟩,
  ⟨3556607,3840355⟩,
  ⟨3556564,3840316⟩,
  ⟨3556521,3840277⟩,
  ⟨3556478,3840239⟩,
  ⟨3556434,3840200⟩,
  ⟨3556391,3840161⟩,
  ⟨3556348,3840122⟩,
  ⟨3556305,3840083⟩,
  ⟨3556262,3840044⟩,
  ⟨3556219,3840005⟩,
  ⟨3556176,3839966⟩,
  ⟨3556133,3839927⟩,
  ⟨3556090,3839889⟩,
  ⟨3556047,3839850⟩,
  ⟨3556003,3839811⟩,
  ⟨3555960,3839772⟩,
  ⟨3555917,3839733⟩,
  ⟨3555874,3839694⟩,
  ⟨3555831,3839655⟩
]

theorem screenA433200Block12608_12640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12608 screenA433200Boundary12640 screenA433200Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12608 screenA433200Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12640_12672 : List CellEndpoint := [
  ⟨3555788,3839617⟩,
  ⟨3555745,3839578⟩,
  ⟨3555702,3839539⟩,
  ⟨3555659,3839500⟩,
  ⟨3555616,3839461⟩,
  ⟨3555573,3839422⟩,
  ⟨3555530,3839384⟩,
  ⟨3555486,3839345⟩,
  ⟨3555443,3839306⟩,
  ⟨3555400,3839267⟩,
  ⟨3555357,3839228⟩,
  ⟨3555314,3839189⟩,
  ⟨3555271,3839151⟩,
  ⟨3555228,3839112⟩,
  ⟨3555185,3839073⟩,
  ⟨3555142,3839034⟩,
  ⟨3555099,3838995⟩,
  ⟨3555056,3838957⟩,
  ⟨3555013,3838918⟩,
  ⟨3554970,3838879⟩,
  ⟨3554927,3838840⟩,
  ⟨3554884,3838801⟩,
  ⟨3554841,3838763⟩,
  ⟨3554798,3838724⟩,
  ⟨3554755,3838685⟩,
  ⟨3554712,3838646⟩,
  ⟨3554669,3838607⟩,
  ⟨3554626,3838569⟩,
  ⟨3554583,3838530⟩,
  ⟨3554540,3838491⟩,
  ⟨3554497,3838452⟩,
  ⟨3554454,3838414⟩
]

theorem screenA433200Block12640_12672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12640 screenA433200Boundary12672 screenA433200Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12640 screenA433200Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12672_12704 : List CellEndpoint := [
  ⟨3554411,3838375⟩,
  ⟨3554368,3838336⟩,
  ⟨3554325,3838297⟩,
  ⟨3554282,3838259⟩,
  ⟨3554239,3838220⟩,
  ⟨3554196,3838181⟩,
  ⟨3554153,3838142⟩,
  ⟨3554110,3838104⟩,
  ⟨3554067,3838065⟩,
  ⟨3554024,3838026⟩,
  ⟨3553981,3837987⟩,
  ⟨3553938,3837949⟩,
  ⟨3553895,3837910⟩,
  ⟨3553852,3837871⟩,
  ⟨3553809,3837832⟩,
  ⟨3553766,3837794⟩,
  ⟨3553723,3837755⟩,
  ⟨3553680,3837716⟩,
  ⟨3553637,3837678⟩,
  ⟨3553594,3837639⟩,
  ⟨3553551,3837600⟩,
  ⟨3553508,3837561⟩,
  ⟨3553466,3837523⟩,
  ⟨3553423,3837484⟩,
  ⟨3553380,3837445⟩,
  ⟨3553337,3837407⟩,
  ⟨3553294,3837368⟩,
  ⟨3553251,3837329⟩,
  ⟨3553208,3837291⟩,
  ⟨3553165,3837252⟩,
  ⟨3553122,3837213⟩,
  ⟨3553079,3837175⟩
]

theorem screenA433200Block12672_12704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12672 screenA433200Boundary12704 screenA433200Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12672 screenA433200Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12704_12736 : List CellEndpoint := [
  ⟨3553036,3837136⟩,
  ⟨3552993,3837097⟩,
  ⟨3552951,3837058⟩,
  ⟨3552908,3837020⟩,
  ⟨3552865,3836981⟩,
  ⟨3552822,3836942⟩,
  ⟨3552779,3836904⟩,
  ⟨3552736,3836865⟩,
  ⟨3552693,3836827⟩,
  ⟨3552650,3836788⟩,
  ⟨3552607,3836749⟩,
  ⟨3552564,3836711⟩,
  ⟨3552522,3836672⟩,
  ⟨3552479,3836633⟩,
  ⟨3552436,3836595⟩,
  ⟨3552393,3836556⟩,
  ⟨3552350,3836517⟩,
  ⟨3552307,3836479⟩,
  ⟨3552264,3836440⟩,
  ⟨3552222,3836401⟩,
  ⟨3552179,3836363⟩,
  ⟨3552136,3836324⟩,
  ⟨3552093,3836286⟩,
  ⟨3552050,3836247⟩,
  ⟨3552007,3836208⟩,
  ⟨3551964,3836170⟩,
  ⟨3551922,3836131⟩,
  ⟨3551879,3836093⟩,
  ⟨3551836,3836054⟩,
  ⟨3551793,3836015⟩,
  ⟨3551750,3835977⟩,
  ⟨3551707,3835938⟩
]

theorem screenA433200Block12704_12736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12704 screenA433200Boundary12736 screenA433200Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12704 screenA433200Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12736_12768 : List CellEndpoint := [
  ⟨3551665,3835900⟩,
  ⟨3551622,3835861⟩,
  ⟨3551579,3835822⟩,
  ⟨3551536,3835784⟩,
  ⟨3551493,3835745⟩,
  ⟨3551451,3835707⟩,
  ⟨3551408,3835668⟩,
  ⟨3551365,3835630⟩,
  ⟨3551322,3835591⟩,
  ⟨3551279,3835552⟩,
  ⟨3551237,3835514⟩,
  ⟨3551194,3835475⟩,
  ⟨3551151,3835437⟩,
  ⟨3551108,3835398⟩,
  ⟨3551065,3835360⟩,
  ⟨3551023,3835321⟩,
  ⟨3550980,3835283⟩,
  ⟨3550937,3835244⟩,
  ⟨3550894,3835205⟩,
  ⟨3550852,3835167⟩,
  ⟨3550809,3835128⟩,
  ⟨3550766,3835090⟩,
  ⟨3550723,3835051⟩,
  ⟨3550680,3835013⟩,
  ⟨3550638,3834974⟩,
  ⟨3550595,3834936⟩,
  ⟨3550552,3834897⟩,
  ⟨3550509,3834859⟩,
  ⟨3550467,3834820⟩,
  ⟨3550424,3834782⟩,
  ⟨3550381,3834743⟩,
  ⟨3550338,3834705⟩
]

theorem screenA433200Block12736_12768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12736 screenA433200Boundary12768 screenA433200Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12736 screenA433200Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12768_12800 : List CellEndpoint := [
  ⟨3550296,3834666⟩,
  ⟨3550253,3834628⟩,
  ⟨3550210,3834589⟩,
  ⟨3550167,3834551⟩,
  ⟨3550125,3834512⟩,
  ⟨3550082,3834474⟩,
  ⟨3550039,3834435⟩,
  ⟨3549997,3834397⟩,
  ⟨3549954,3834358⟩,
  ⟨3549911,3834320⟩,
  ⟨3549868,3834281⟩,
  ⟨3549826,3834243⟩,
  ⟨3549783,3834204⟩,
  ⟨3549740,3834166⟩,
  ⟨3549698,3834127⟩,
  ⟨3549655,3834089⟩,
  ⟨3549612,3834050⟩,
  ⟨3549569,3834012⟩,
  ⟨3549527,3833973⟩,
  ⟨3549484,3833935⟩,
  ⟨3549441,3833897⟩,
  ⟨3549399,3833858⟩,
  ⟨3549356,3833820⟩,
  ⟨3549313,3833781⟩,
  ⟨3549271,3833743⟩,
  ⟨3549228,3833704⟩,
  ⟨3549185,3833666⟩,
  ⟨3549143,3833627⟩,
  ⟨3549100,3833589⟩,
  ⟨3549057,3833551⟩,
  ⟨3549015,3833512⟩,
  ⟨3548972,3833474⟩
]

theorem screenA433200Block12768_12800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12768 screenA433200Boundary12800 screenA433200Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12768 screenA433200Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12288_12352 : List CellEndpoint := screenA433200Rows12288_12320++screenA433200Rows12320_12352
theorem screenA433200Block12288_12352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary12352 screenA433200Rows12288_12352 :=
  screenA433200Block12288_12320.append screenA433200Block12320_12352

def screenA433200Rows12352_12416 : List CellEndpoint := screenA433200Rows12352_12384++screenA433200Rows12384_12416
theorem screenA433200Block12352_12416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12352 screenA433200Boundary12416 screenA433200Rows12352_12416 :=
  screenA433200Block12352_12384.append screenA433200Block12384_12416

def screenA433200Rows12288_12416 : List CellEndpoint := screenA433200Rows12288_12352++screenA433200Rows12352_12416
theorem screenA433200Block12288_12416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary12416 screenA433200Rows12288_12416 :=
  screenA433200Block12288_12352.append screenA433200Block12352_12416

def screenA433200Rows12416_12480 : List CellEndpoint := screenA433200Rows12416_12448++screenA433200Rows12448_12480
theorem screenA433200Block12416_12480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12416 screenA433200Boundary12480 screenA433200Rows12416_12480 :=
  screenA433200Block12416_12448.append screenA433200Block12448_12480

def screenA433200Rows12480_12544 : List CellEndpoint := screenA433200Rows12480_12512++screenA433200Rows12512_12544
theorem screenA433200Block12480_12544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12480 screenA433200Boundary12544 screenA433200Rows12480_12544 :=
  screenA433200Block12480_12512.append screenA433200Block12512_12544

def screenA433200Rows12416_12544 : List CellEndpoint := screenA433200Rows12416_12480++screenA433200Rows12480_12544
theorem screenA433200Block12416_12544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12416 screenA433200Boundary12544 screenA433200Rows12416_12544 :=
  screenA433200Block12416_12480.append screenA433200Block12480_12544

def screenA433200Rows12288_12544 : List CellEndpoint := screenA433200Rows12288_12416++screenA433200Rows12416_12544
theorem screenA433200Block12288_12544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary12544 screenA433200Rows12288_12544 :=
  screenA433200Block12288_12416.append screenA433200Block12416_12544

def screenA433200Rows12544_12608 : List CellEndpoint := screenA433200Rows12544_12576++screenA433200Rows12576_12608
theorem screenA433200Block12544_12608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12544 screenA433200Boundary12608 screenA433200Rows12544_12608 :=
  screenA433200Block12544_12576.append screenA433200Block12576_12608

def screenA433200Rows12608_12672 : List CellEndpoint := screenA433200Rows12608_12640++screenA433200Rows12640_12672
theorem screenA433200Block12608_12672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12608 screenA433200Boundary12672 screenA433200Rows12608_12672 :=
  screenA433200Block12608_12640.append screenA433200Block12640_12672

def screenA433200Rows12544_12672 : List CellEndpoint := screenA433200Rows12544_12608++screenA433200Rows12608_12672
theorem screenA433200Block12544_12672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12544 screenA433200Boundary12672 screenA433200Rows12544_12672 :=
  screenA433200Block12544_12608.append screenA433200Block12608_12672

def screenA433200Rows12672_12736 : List CellEndpoint := screenA433200Rows12672_12704++screenA433200Rows12704_12736
theorem screenA433200Block12672_12736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12672 screenA433200Boundary12736 screenA433200Rows12672_12736 :=
  screenA433200Block12672_12704.append screenA433200Block12704_12736

def screenA433200Rows12736_12800 : List CellEndpoint := screenA433200Rows12736_12768++screenA433200Rows12768_12800
theorem screenA433200Block12736_12800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12736 screenA433200Boundary12800 screenA433200Rows12736_12800 :=
  screenA433200Block12736_12768.append screenA433200Block12768_12800

def screenA433200Rows12672_12800 : List CellEndpoint := screenA433200Rows12672_12736++screenA433200Rows12736_12800
theorem screenA433200Block12672_12800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12672 screenA433200Boundary12800 screenA433200Rows12672_12800 :=
  screenA433200Block12672_12736.append screenA433200Block12736_12800

def screenA433200Rows12544_12800 : List CellEndpoint := screenA433200Rows12544_12672++screenA433200Rows12672_12800
theorem screenA433200Block12544_12800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12544 screenA433200Boundary12800 screenA433200Rows12544_12800 :=
  screenA433200Block12544_12672.append screenA433200Block12672_12800

def screenA433200Rows12288_12800 : List CellEndpoint := screenA433200Rows12288_12544++screenA433200Rows12544_12800
theorem screenA433200Block12288_12800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary12800 screenA433200Rows12288_12800 :=
  screenA433200Block12288_12544.append screenA433200Block12544_12800

end V8.RealModel.ScreenGrid
