import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows10752_10784 : List CellEndpoint := [
  ⟨3252169,3556385⟩,
  ⟨3252115,3556337⟩,
  ⟨3252060,3556288⟩,
  ⟨3252006,3556239⟩,
  ⟨3251952,3556190⟩,
  ⟨3251897,3556141⟩,
  ⟨3251843,3556092⟩,
  ⟨3251788,3556043⟩,
  ⟨3251734,3555994⟩,
  ⟨3251680,3555946⟩,
  ⟨3251625,3555897⟩,
  ⟨3251571,3555848⟩,
  ⟨3251517,3555799⟩,
  ⟨3251462,3555750⟩,
  ⟨3251408,3555701⟩,
  ⟨3251354,3555653⟩,
  ⟨3251299,3555604⟩,
  ⟨3251245,3555555⟩,
  ⟨3251191,3555506⟩,
  ⟨3251136,3555457⟩,
  ⟨3251082,3555408⟩,
  ⟨3251028,3555360⟩,
  ⟨3250973,3555311⟩,
  ⟨3250919,3555262⟩,
  ⟨3250865,3555213⟩,
  ⟨3250810,3555164⟩,
  ⟨3250756,3555116⟩,
  ⟨3250702,3555067⟩,
  ⟨3250647,3555018⟩,
  ⟨3250593,3554969⟩,
  ⟨3250539,3554920⟩,
  ⟨3250485,3554872⟩
]

theorem screenA111900Block10752_10784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10752 screenA111900Boundary10784 screenA111900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10752 screenA111900Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10784_10816 : List CellEndpoint := [
  ⟨3250430,3554823⟩,
  ⟨3250376,3554774⟩,
  ⟨3250322,3554725⟩,
  ⟨3250267,3554677⟩,
  ⟨3250213,3554628⟩,
  ⟨3250159,3554579⟩,
  ⟨3250105,3554530⟩,
  ⟨3250050,3554482⟩,
  ⟨3249996,3554433⟩,
  ⟨3249942,3554384⟩,
  ⟨3249888,3554335⟩,
  ⟨3249833,3554287⟩,
  ⟨3249779,3554238⟩,
  ⟨3249725,3554189⟩,
  ⟨3249671,3554141⟩,
  ⟨3249616,3554092⟩,
  ⟨3249562,3554043⟩,
  ⟨3249508,3553995⟩,
  ⟨3249454,3553946⟩,
  ⟨3249400,3553897⟩,
  ⟨3249345,3553848⟩,
  ⟨3249291,3553800⟩,
  ⟨3249237,3553751⟩,
  ⟨3249183,3553702⟩,
  ⟨3249129,3553654⟩,
  ⟨3249074,3553605⟩,
  ⟨3249020,3553556⟩,
  ⟨3248966,3553508⟩,
  ⟨3248912,3553459⟩,
  ⟨3248858,3553410⟩,
  ⟨3248804,3553362⟩,
  ⟨3248749,3553313⟩
]

theorem screenA111900Block10784_10816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10784 screenA111900Boundary10816 screenA111900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10784 screenA111900Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10816_10848 : List CellEndpoint := [
  ⟨3248695,3553264⟩,
  ⟨3248641,3553216⟩,
  ⟨3248587,3553167⟩,
  ⟨3248533,3553119⟩,
  ⟨3248479,3553070⟩,
  ⟨3248425,3553021⟩,
  ⟨3248370,3552973⟩,
  ⟨3248316,3552924⟩,
  ⟨3248262,3552875⟩,
  ⟨3248208,3552827⟩,
  ⟨3248154,3552778⟩,
  ⟨3248100,3552730⟩,
  ⟨3248046,3552681⟩,
  ⟨3247992,3552632⟩,
  ⟨3247938,3552584⟩,
  ⟨3247883,3552535⟩,
  ⟨3247829,3552487⟩,
  ⟨3247775,3552438⟩,
  ⟨3247721,3552390⟩,
  ⟨3247667,3552341⟩,
  ⟨3247613,3552292⟩,
  ⟨3247559,3552244⟩,
  ⟨3247505,3552195⟩,
  ⟨3247451,3552147⟩,
  ⟨3247397,3552098⟩,
  ⟨3247343,3552050⟩,
  ⟨3247289,3552001⟩,
  ⟨3247235,3551953⟩,
  ⟨3247181,3551904⟩,
  ⟨3247126,3551856⟩,
  ⟨3247072,3551807⟩,
  ⟨3247018,3551759⟩
]

theorem screenA111900Block10816_10848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10816 screenA111900Boundary10848 screenA111900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10816 screenA111900Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10848_10880 : List CellEndpoint := [
  ⟨3246964,3551710⟩,
  ⟨3246910,3551661⟩,
  ⟨3246856,3551613⟩,
  ⟨3246802,3551564⟩,
  ⟨3246748,3551516⟩,
  ⟨3246694,3551467⟩,
  ⟨3246640,3551419⟩,
  ⟨3246586,3551370⟩,
  ⟨3246532,3551322⟩,
  ⟨3246478,3551274⟩,
  ⟨3246424,3551225⟩,
  ⟨3246370,3551177⟩,
  ⟨3246316,3551128⟩,
  ⟨3246262,3551080⟩,
  ⟨3246208,3551031⟩,
  ⟨3246154,3550983⟩,
  ⟨3246100,3550934⟩,
  ⟨3246046,3550886⟩,
  ⟨3245992,3550837⟩,
  ⟨3245938,3550789⟩,
  ⟨3245884,3550740⟩,
  ⟨3245830,3550692⟩,
  ⟨3245777,3550644⟩,
  ⟨3245723,3550595⟩,
  ⟨3245669,3550547⟩,
  ⟨3245615,3550498⟩,
  ⟨3245561,3550450⟩,
  ⟨3245507,3550402⟩,
  ⟨3245453,3550353⟩,
  ⟨3245399,3550305⟩,
  ⟨3245345,3550256⟩,
  ⟨3245291,3550208⟩
]

theorem screenA111900Block10848_10880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10848 screenA111900Boundary10880 screenA111900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10848 screenA111900Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10880_10912 : List CellEndpoint := [
  ⟨3245237,3550160⟩,
  ⟨3245183,3550111⟩,
  ⟨3245129,3550063⟩,
  ⟨3245075,3550014⟩,
  ⟨3245021,3549966⟩,
  ⟨3244968,3549918⟩,
  ⟨3244914,3549869⟩,
  ⟨3244860,3549821⟩,
  ⟨3244806,3549773⟩,
  ⟨3244752,3549724⟩,
  ⟨3244698,3549676⟩,
  ⟨3244644,3549627⟩,
  ⟨3244590,3549579⟩,
  ⟨3244536,3549531⟩,
  ⟨3244483,3549482⟩,
  ⟨3244429,3549434⟩,
  ⟨3244375,3549386⟩,
  ⟨3244321,3549337⟩,
  ⟨3244267,3549289⟩,
  ⟨3244213,3549241⟩,
  ⟨3244160,3549192⟩,
  ⟨3244106,3549144⟩,
  ⟨3244052,3549096⟩,
  ⟨3243998,3549048⟩,
  ⟨3243944,3548999⟩,
  ⟨3243890,3548951⟩,
  ⟨3243837,3548903⟩,
  ⟨3243783,3548854⟩,
  ⟨3243729,3548806⟩,
  ⟨3243675,3548758⟩,
  ⟨3243621,3548710⟩,
  ⟨3243568,3548661⟩
]

theorem screenA111900Block10880_10912 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10880 screenA111900Boundary10912 screenA111900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10880 screenA111900Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10912_10944 : List CellEndpoint := [
  ⟨3243514,3548613⟩,
  ⟨3243460,3548565⟩,
  ⟨3243406,3548516⟩,
  ⟨3243352,3548468⟩,
  ⟨3243299,3548420⟩,
  ⟨3243245,3548372⟩,
  ⟨3243191,3548323⟩,
  ⟨3243137,3548275⟩,
  ⟨3243084,3548227⟩,
  ⟨3243030,3548179⟩,
  ⟨3242976,3548130⟩,
  ⟨3242922,3548082⟩,
  ⟨3242869,3548034⟩,
  ⟨3242815,3547986⟩,
  ⟨3242761,3547938⟩,
  ⟨3242707,3547889⟩,
  ⟨3242654,3547841⟩,
  ⟨3242600,3547793⟩,
  ⟨3242546,3547745⟩,
  ⟨3242492,3547697⟩,
  ⟨3242439,3547648⟩,
  ⟨3242385,3547600⟩,
  ⟨3242331,3547552⟩,
  ⟨3242278,3547504⟩,
  ⟨3242224,3547456⟩,
  ⟨3242170,3547407⟩,
  ⟨3242116,3547359⟩,
  ⟨3242063,3547311⟩,
  ⟨3242009,3547263⟩,
  ⟨3241955,3547215⟩,
  ⟨3241902,3547167⟩,
  ⟨3241848,3547119⟩
]

theorem screenA111900Block10912_10944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10912 screenA111900Boundary10944 screenA111900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10912 screenA111900Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10944_10976 : List CellEndpoint := [
  ⟨3241794,3547070⟩,
  ⟨3241741,3547022⟩,
  ⟨3241687,3546974⟩,
  ⟨3241633,3546926⟩,
  ⟨3241580,3546878⟩,
  ⟨3241526,3546830⟩,
  ⟨3241472,3546782⟩,
  ⟨3241419,3546733⟩,
  ⟨3241365,3546685⟩,
  ⟨3241312,3546637⟩,
  ⟨3241258,3546589⟩,
  ⟨3241204,3546541⟩,
  ⟨3241151,3546493⟩,
  ⟨3241097,3546445⟩,
  ⟨3241043,3546397⟩,
  ⟨3240990,3546349⟩,
  ⟨3240936,3546301⟩,
  ⟨3240883,3546252⟩,
  ⟨3240829,3546204⟩,
  ⟨3240775,3546156⟩,
  ⟨3240722,3546108⟩,
  ⟨3240668,3546060⟩,
  ⟨3240614,3546012⟩,
  ⟨3240561,3545964⟩,
  ⟨3240507,3545916⟩,
  ⟨3240454,3545868⟩,
  ⟨3240400,3545820⟩,
  ⟨3240347,3545772⟩,
  ⟨3240293,3545724⟩,
  ⟨3240239,3545676⟩,
  ⟨3240186,3545628⟩,
  ⟨3240132,3545580⟩
]

theorem screenA111900Block10944_10976 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10944 screenA111900Boundary10976 screenA111900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10944 screenA111900Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10976_11008 : List CellEndpoint := [
  ⟨3240079,3545532⟩,
  ⟨3240025,3545484⟩,
  ⟨3239972,3545436⟩,
  ⟨3239918,3545388⟩,
  ⟨3239864,3545340⟩,
  ⟨3239811,3545292⟩,
  ⟨3239757,3545244⟩,
  ⟨3239704,3545196⟩,
  ⟨3239650,3545148⟩,
  ⟨3239597,3545100⟩,
  ⟨3239543,3545052⟩,
  ⟨3239490,3545004⟩,
  ⟨3239436,3544956⟩,
  ⟨3239383,3544908⟩,
  ⟨3239329,3544860⟩,
  ⟨3239276,3544812⟩,
  ⟨3239222,3544764⟩,
  ⟨3239169,3544716⟩,
  ⟨3239115,3544668⟩,
  ⟨3239062,3544620⟩,
  ⟨3239008,3544572⟩,
  ⟨3238955,3544524⟩,
  ⟨3238901,3544476⟩,
  ⟨3238848,3544428⟩,
  ⟨3238794,3544380⟩,
  ⟨3238741,3544332⟩,
  ⟨3238687,3544284⟩,
  ⟨3238634,3544236⟩,
  ⟨3238581,3544189⟩,
  ⟨3238527,3544141⟩,
  ⟨3238474,3544093⟩,
  ⟨3238420,3544045⟩
]

theorem screenA111900Block10976_11008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10976 screenA111900Boundary11008 screenA111900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10976 screenA111900Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11008_11040 : List CellEndpoint := [
  ⟨3238367,3543997⟩,
  ⟨3238313,3543949⟩,
  ⟨3238260,3543901⟩,
  ⟨3238206,3543853⟩,
  ⟨3238153,3543805⟩,
  ⟨3238100,3543757⟩,
  ⟨3238046,3543710⟩,
  ⟨3237993,3543662⟩,
  ⟨3237939,3543614⟩,
  ⟨3237886,3543566⟩,
  ⟨3237833,3543518⟩,
  ⟨3237779,3543470⟩,
  ⟨3237726,3543422⟩,
  ⟨3237672,3543375⟩,
  ⟨3237619,3543327⟩,
  ⟨3237566,3543279⟩,
  ⟨3237512,3543231⟩,
  ⟨3237459,3543183⟩,
  ⟨3237406,3543135⟩,
  ⟨3237352,3543087⟩,
  ⟨3237299,3543040⟩,
  ⟨3237245,3542992⟩,
  ⟨3237192,3542944⟩,
  ⟨3237139,3542896⟩,
  ⟨3237085,3542848⟩,
  ⟨3237032,3542801⟩,
  ⟨3236979,3542753⟩,
  ⟨3236925,3542705⟩,
  ⟨3236872,3542657⟩,
  ⟨3236819,3542609⟩,
  ⟨3236765,3542562⟩,
  ⟨3236712,3542514⟩
]

theorem screenA111900Block11008_11040 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11008 screenA111900Boundary11040 screenA111900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11008 screenA111900Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11040_11072 : List CellEndpoint := [
  ⟨3236659,3542466⟩,
  ⟨3236605,3542418⟩,
  ⟨3236552,3542370⟩,
  ⟨3236499,3542323⟩,
  ⟨3236445,3542275⟩,
  ⟨3236392,3542227⟩,
  ⟨3236339,3542179⟩,
  ⟨3236286,3542132⟩,
  ⟨3236232,3542084⟩,
  ⟨3236179,3542036⟩,
  ⟨3236126,3541988⟩,
  ⟨3236072,3541941⟩,
  ⟨3236019,3541893⟩,
  ⟨3235966,3541845⟩,
  ⟨3235913,3541797⟩,
  ⟨3235859,3541750⟩,
  ⟨3235806,3541702⟩,
  ⟨3235753,3541654⟩,
  ⟨3235700,3541607⟩,
  ⟨3235646,3541559⟩,
  ⟨3235593,3541511⟩,
  ⟨3235540,3541463⟩,
  ⟨3235487,3541416⟩,
  ⟨3235433,3541368⟩,
  ⟨3235380,3541320⟩,
  ⟨3235327,3541273⟩,
  ⟨3235274,3541225⟩,
  ⟨3235220,3541177⟩,
  ⟨3235167,3541130⟩,
  ⟨3235114,3541082⟩,
  ⟨3235061,3541034⟩,
  ⟨3235007,3540987⟩
]

theorem screenA111900Block11040_11072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11040 screenA111900Boundary11072 screenA111900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11040 screenA111900Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11072_11104 : List CellEndpoint := [
  ⟨3234954,3540939⟩,
  ⟨3234901,3540891⟩,
  ⟨3234848,3540844⟩,
  ⟨3234795,3540796⟩,
  ⟨3234741,3540748⟩,
  ⟨3234688,3540701⟩,
  ⟨3234635,3540653⟩,
  ⟨3234582,3540605⟩,
  ⟨3234529,3540558⟩,
  ⟨3234476,3540510⟩,
  ⟨3234422,3540462⟩,
  ⟨3234369,3540415⟩,
  ⟨3234316,3540367⟩,
  ⟨3234263,3540320⟩,
  ⟨3234210,3540272⟩,
  ⟨3234157,3540224⟩,
  ⟨3234103,3540177⟩,
  ⟨3234050,3540129⟩,
  ⟨3233997,3540082⟩,
  ⟨3233944,3540034⟩,
  ⟨3233891,3539986⟩,
  ⟨3233838,3539939⟩,
  ⟨3233785,3539891⟩,
  ⟨3233732,3539844⟩,
  ⟨3233678,3539796⟩,
  ⟨3233625,3539749⟩,
  ⟨3233572,3539701⟩,
  ⟨3233519,3539653⟩,
  ⟨3233466,3539606⟩,
  ⟨3233413,3539558⟩,
  ⟨3233360,3539511⟩,
  ⟨3233307,3539463⟩
]

theorem screenA111900Block11072_11104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11072 screenA111900Boundary11104 screenA111900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11072 screenA111900Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11104_11136 : List CellEndpoint := [
  ⟨3233254,3539416⟩,
  ⟨3233201,3539368⟩,
  ⟨3233147,3539321⟩,
  ⟨3233094,3539273⟩,
  ⟨3233041,3539226⟩,
  ⟨3232988,3539178⟩,
  ⟨3232935,3539130⟩,
  ⟨3232882,3539083⟩,
  ⟨3232829,3539035⟩,
  ⟨3232776,3538988⟩,
  ⟨3232723,3538940⟩,
  ⟨3232670,3538893⟩,
  ⟨3232617,3538845⟩,
  ⟨3232564,3538798⟩,
  ⟨3232511,3538750⟩,
  ⟨3232458,3538703⟩,
  ⟨3232405,3538655⟩,
  ⟨3232352,3538608⟩,
  ⟨3232299,3538561⟩,
  ⟨3232246,3538513⟩,
  ⟨3232193,3538466⟩,
  ⟨3232140,3538418⟩,
  ⟨3232087,3538371⟩,
  ⟨3232034,3538323⟩,
  ⟨3231981,3538276⟩,
  ⟨3231928,3538228⟩,
  ⟨3231875,3538181⟩,
  ⟨3231822,3538133⟩,
  ⟨3231769,3538086⟩,
  ⟨3231716,3538039⟩,
  ⟨3231663,3537991⟩,
  ⟨3231610,3537944⟩
]

theorem screenA111900Block11104_11136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11104 screenA111900Boundary11136 screenA111900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11104 screenA111900Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11136_11168 : List CellEndpoint := [
  ⟨3231557,3537896⟩,
  ⟨3231504,3537849⟩,
  ⟨3231451,3537801⟩,
  ⟨3231398,3537754⟩,
  ⟨3231345,3537707⟩,
  ⟨3231292,3537659⟩,
  ⟨3231239,3537612⟩,
  ⟨3231186,3537564⟩,
  ⟨3231133,3537517⟩,
  ⟨3231080,3537470⟩,
  ⟨3231027,3537422⟩,
  ⟨3230974,3537375⟩,
  ⟨3230921,3537327⟩,
  ⟨3230868,3537280⟩,
  ⟨3230816,3537233⟩,
  ⟨3230763,3537185⟩,
  ⟨3230710,3537138⟩,
  ⟨3230657,3537091⟩,
  ⟨3230604,3537043⟩,
  ⟨3230551,3536996⟩,
  ⟨3230498,3536949⟩,
  ⟨3230445,3536901⟩,
  ⟨3230392,3536854⟩,
  ⟨3230339,3536806⟩,
  ⟨3230286,3536759⟩,
  ⟨3230234,3536712⟩,
  ⟨3230181,3536664⟩,
  ⟨3230128,3536617⟩,
  ⟨3230075,3536570⟩,
  ⟨3230022,3536523⟩,
  ⟨3229969,3536475⟩,
  ⟨3229916,3536428⟩
]

theorem screenA111900Block11136_11168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11136 screenA111900Boundary11168 screenA111900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11136 screenA111900Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11168_11200 : List CellEndpoint := [
  ⟨3229863,3536381⟩,
  ⟨3229811,3536333⟩,
  ⟨3229758,3536286⟩,
  ⟨3229705,3536239⟩,
  ⟨3229652,3536191⟩,
  ⟨3229599,3536144⟩,
  ⟨3229546,3536097⟩,
  ⟨3229494,3536050⟩,
  ⟨3229441,3536002⟩,
  ⟨3229388,3535955⟩,
  ⟨3229335,3535908⟩,
  ⟨3229282,3535860⟩,
  ⟨3229229,3535813⟩,
  ⟨3229177,3535766⟩,
  ⟨3229124,3535719⟩,
  ⟨3229071,3535671⟩,
  ⟨3229018,3535624⟩,
  ⟨3228965,3535577⟩,
  ⟨3228913,3535530⟩,
  ⟨3228860,3535482⟩,
  ⟨3228807,3535435⟩,
  ⟨3228754,3535388⟩,
  ⟨3228701,3535341⟩,
  ⟨3228649,3535294⟩,
  ⟨3228596,3535246⟩,
  ⟨3228543,3535199⟩,
  ⟨3228490,3535152⟩,
  ⟨3228438,3535105⟩,
  ⟨3228385,3535058⟩,
  ⟨3228332,3535010⟩,
  ⟨3228279,3534963⟩,
  ⟨3228227,3534916⟩
]

theorem screenA111900Block11168_11200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11168 screenA111900Boundary11200 screenA111900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11168 screenA111900Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11200_11232 : List CellEndpoint := [
  ⟨3228174,3534869⟩,
  ⟨3228121,3534822⟩,
  ⟨3228068,3534774⟩,
  ⟨3228016,3534727⟩,
  ⟨3227963,3534680⟩,
  ⟨3227910,3534633⟩,
  ⟨3227857,3534586⟩,
  ⟨3227805,3534538⟩,
  ⟨3227752,3534491⟩,
  ⟨3227699,3534444⟩,
  ⟨3227647,3534397⟩,
  ⟨3227594,3534350⟩,
  ⟨3227541,3534303⟩,
  ⟨3227488,3534256⟩,
  ⟨3227436,3534208⟩,
  ⟨3227383,3534161⟩,
  ⟨3227330,3534114⟩,
  ⟨3227278,3534067⟩,
  ⟨3227225,3534020⟩,
  ⟨3227172,3533973⟩,
  ⟨3227120,3533926⟩,
  ⟨3227067,3533879⟩,
  ⟨3227014,3533831⟩,
  ⟨3226962,3533784⟩,
  ⟨3226909,3533737⟩,
  ⟨3226856,3533690⟩,
  ⟨3226804,3533643⟩,
  ⟨3226751,3533596⟩,
  ⟨3226698,3533549⟩,
  ⟨3226646,3533502⟩,
  ⟨3226593,3533455⟩,
  ⟨3226541,3533408⟩
]

theorem screenA111900Block11200_11232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11200 screenA111900Boundary11232 screenA111900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11200 screenA111900Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11232_11264 : List CellEndpoint := [
  ⟨3226488,3533361⟩,
  ⟨3226435,3533314⟩,
  ⟨3226383,3533266⟩,
  ⟨3226330,3533219⟩,
  ⟨3226277,3533172⟩,
  ⟨3226225,3533125⟩,
  ⟨3226172,3533078⟩,
  ⟨3226120,3533031⟩,
  ⟨3226067,3532984⟩,
  ⟨3226014,3532937⟩,
  ⟨3225962,3532890⟩,
  ⟨3225909,3532843⟩,
  ⟨3225857,3532796⟩,
  ⟨3225804,3532749⟩,
  ⟨3225751,3532702⟩,
  ⟨3225699,3532655⟩,
  ⟨3225646,3532608⟩,
  ⟨3225594,3532561⟩,
  ⟨3225541,3532514⟩,
  ⟨3225489,3532467⟩,
  ⟨3225436,3532420⟩,
  ⟨3225383,3532373⟩,
  ⟨3225331,3532326⟩,
  ⟨3225278,3532279⟩,
  ⟨3225226,3532232⟩,
  ⟨3225173,3532185⟩,
  ⟨3225121,3532138⟩,
  ⟨3225068,3532091⟩,
  ⟨3225016,3532044⟩,
  ⟨3224963,3531997⟩,
  ⟨3224911,3531950⟩,
  ⟨3224858,3531903⟩
]

theorem screenA111900Block11232_11264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11232 screenA111900Boundary11264 screenA111900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11232 screenA111900Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10752_10816 : List CellEndpoint := screenA111900Rows10752_10784++screenA111900Rows10784_10816
theorem screenA111900Block10752_10816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10752 screenA111900Boundary10816 screenA111900Rows10752_10816 :=
  screenA111900Block10752_10784.append screenA111900Block10784_10816

def screenA111900Rows10816_10880 : List CellEndpoint := screenA111900Rows10816_10848++screenA111900Rows10848_10880
theorem screenA111900Block10816_10880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10816 screenA111900Boundary10880 screenA111900Rows10816_10880 :=
  screenA111900Block10816_10848.append screenA111900Block10848_10880

def screenA111900Rows10752_10880 : List CellEndpoint := screenA111900Rows10752_10816++screenA111900Rows10816_10880
theorem screenA111900Block10752_10880 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10752 screenA111900Boundary10880 screenA111900Rows10752_10880 :=
  screenA111900Block10752_10816.append screenA111900Block10816_10880

def screenA111900Rows10880_10944 : List CellEndpoint := screenA111900Rows10880_10912++screenA111900Rows10912_10944
theorem screenA111900Block10880_10944 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10880 screenA111900Boundary10944 screenA111900Rows10880_10944 :=
  screenA111900Block10880_10912.append screenA111900Block10912_10944

def screenA111900Rows10944_11008 : List CellEndpoint := screenA111900Rows10944_10976++screenA111900Rows10976_11008
theorem screenA111900Block10944_11008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10944 screenA111900Boundary11008 screenA111900Rows10944_11008 :=
  screenA111900Block10944_10976.append screenA111900Block10976_11008

def screenA111900Rows10880_11008 : List CellEndpoint := screenA111900Rows10880_10944++screenA111900Rows10944_11008
theorem screenA111900Block10880_11008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10880 screenA111900Boundary11008 screenA111900Rows10880_11008 :=
  screenA111900Block10880_10944.append screenA111900Block10944_11008

def screenA111900Rows10752_11008 : List CellEndpoint := screenA111900Rows10752_10880++screenA111900Rows10880_11008
theorem screenA111900Block10752_11008 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10752 screenA111900Boundary11008 screenA111900Rows10752_11008 :=
  screenA111900Block10752_10880.append screenA111900Block10880_11008

def screenA111900Rows11008_11072 : List CellEndpoint := screenA111900Rows11008_11040++screenA111900Rows11040_11072
theorem screenA111900Block11008_11072 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11008 screenA111900Boundary11072 screenA111900Rows11008_11072 :=
  screenA111900Block11008_11040.append screenA111900Block11040_11072

def screenA111900Rows11072_11136 : List CellEndpoint := screenA111900Rows11072_11104++screenA111900Rows11104_11136
theorem screenA111900Block11072_11136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11072 screenA111900Boundary11136 screenA111900Rows11072_11136 :=
  screenA111900Block11072_11104.append screenA111900Block11104_11136

def screenA111900Rows11008_11136 : List CellEndpoint := screenA111900Rows11008_11072++screenA111900Rows11072_11136
theorem screenA111900Block11008_11136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11008 screenA111900Boundary11136 screenA111900Rows11008_11136 :=
  screenA111900Block11008_11072.append screenA111900Block11072_11136

def screenA111900Rows11136_11200 : List CellEndpoint := screenA111900Rows11136_11168++screenA111900Rows11168_11200
theorem screenA111900Block11136_11200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11136 screenA111900Boundary11200 screenA111900Rows11136_11200 :=
  screenA111900Block11136_11168.append screenA111900Block11168_11200

def screenA111900Rows11200_11264 : List CellEndpoint := screenA111900Rows11200_11232++screenA111900Rows11232_11264
theorem screenA111900Block11200_11264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11200 screenA111900Boundary11264 screenA111900Rows11200_11264 :=
  screenA111900Block11200_11232.append screenA111900Block11232_11264

def screenA111900Rows11136_11264 : List CellEndpoint := screenA111900Rows11136_11200++screenA111900Rows11200_11264
theorem screenA111900Block11136_11264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11136 screenA111900Boundary11264 screenA111900Rows11136_11264 :=
  screenA111900Block11136_11200.append screenA111900Block11200_11264

def screenA111900Rows11008_11264 : List CellEndpoint := screenA111900Rows11008_11136++screenA111900Rows11136_11264
theorem screenA111900Block11008_11264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11008 screenA111900Boundary11264 screenA111900Rows11008_11264 :=
  screenA111900Block11008_11136.append screenA111900Block11136_11264

def screenA111900Rows10752_11264 : List CellEndpoint := screenA111900Rows10752_11008++screenA111900Rows11008_11264
theorem screenA111900Block10752_11264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10752 screenA111900Boundary11264 screenA111900Rows10752_11264 :=
  screenA111900Block10752_11008.append screenA111900Block11008_11264

end V8.RealModel.ScreenGrid
