import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows07680_07712 : List CellEndpoint := [
  ⟨3840827,4102755⟩,
  ⟨3840763,4102695⟩,
  ⟨3840699,4102635⟩,
  ⟨3840635,4102574⟩,
  ⟨3840571,4102514⟩,
  ⟨3840507,4102454⟩,
  ⟨3840443,4102394⟩,
  ⟨3840379,4102334⟩,
  ⟨3840315,4102274⟩,
  ⟨3840251,4102213⟩,
  ⟨3840187,4102153⟩,
  ⟨3840122,4102093⟩,
  ⟨3840058,4102033⟩,
  ⟨3839994,4101973⟩,
  ⟨3839930,4101913⟩,
  ⟨3839866,4101852⟩,
  ⟨3839802,4101792⟩,
  ⟨3839738,4101732⟩,
  ⟨3839674,4101672⟩,
  ⟨3839610,4101612⟩,
  ⟨3839546,4101552⟩,
  ⟨3839482,4101492⟩,
  ⟨3839418,4101432⟩,
  ⟨3839354,4101372⟩,
  ⟨3839290,4101312⟩,
  ⟨3839226,4101252⟩,
  ⟨3839163,4101192⟩,
  ⟨3839099,4101131⟩,
  ⟨3839035,4101071⟩,
  ⟨3838971,4101011⟩,
  ⟨3838907,4100951⟩,
  ⟨3838843,4100891⟩
]

theorem screenA482200Block07680_07712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07680 screenA482200Boundary07712 screenA482200Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7680 screenA482200Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07712_07744 : List CellEndpoint := [
  ⟨3838779,4100831⟩,
  ⟨3838715,4100771⟩,
  ⟨3838651,4100711⟩,
  ⟨3838587,4100651⟩,
  ⟨3838523,4100591⟩,
  ⟨3838460,4100531⟩,
  ⟨3838396,4100471⟩,
  ⟨3838332,4100411⟩,
  ⟨3838268,4100352⟩,
  ⟨3838204,4100292⟩,
  ⟨3838140,4100232⟩,
  ⟨3838077,4100172⟩,
  ⟨3838013,4100112⟩,
  ⟨3837949,4100052⟩,
  ⟨3837885,4099992⟩,
  ⟨3837821,4099932⟩,
  ⟨3837758,4099872⟩,
  ⟨3837694,4099812⟩,
  ⟨3837630,4099752⟩,
  ⟨3837566,4099692⟩,
  ⟨3837502,4099633⟩,
  ⟨3837439,4099573⟩,
  ⟨3837375,4099513⟩,
  ⟨3837311,4099453⟩,
  ⟨3837248,4099393⟩,
  ⟨3837184,4099333⟩,
  ⟨3837120,4099274⟩,
  ⟨3837056,4099214⟩,
  ⟨3836993,4099154⟩,
  ⟨3836929,4099094⟩,
  ⟨3836865,4099034⟩,
  ⟨3836802,4098975⟩
]

theorem screenA482200Block07712_07744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07712 screenA482200Boundary07744 screenA482200Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7712 screenA482200Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07744_07776 : List CellEndpoint := [
  ⟨3836738,4098915⟩,
  ⟨3836674,4098855⟩,
  ⟨3836611,4098795⟩,
  ⟨3836547,4098735⟩,
  ⟨3836483,4098676⟩,
  ⟨3836420,4098616⟩,
  ⟨3836356,4098556⟩,
  ⟨3836292,4098496⟩,
  ⟨3836229,4098437⟩,
  ⟨3836165,4098377⟩,
  ⟨3836102,4098317⟩,
  ⟨3836038,4098258⟩,
  ⟨3835974,4098198⟩,
  ⟨3835911,4098138⟩,
  ⟨3835847,4098078⟩,
  ⟨3835784,4098019⟩,
  ⟨3835720,4097959⟩,
  ⟨3835657,4097899⟩,
  ⟨3835593,4097840⟩,
  ⟨3835529,4097780⟩,
  ⟨3835466,4097720⟩,
  ⟨3835402,4097661⟩,
  ⟨3835339,4097601⟩,
  ⟨3835275,4097542⟩,
  ⟨3835212,4097482⟩,
  ⟨3835148,4097422⟩,
  ⟨3835085,4097363⟩,
  ⟨3835021,4097303⟩,
  ⟨3834958,4097243⟩,
  ⟨3834895,4097184⟩,
  ⟨3834831,4097124⟩,
  ⟨3834768,4097065⟩
]

theorem screenA482200Block07744_07776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07744 screenA482200Boundary07776 screenA482200Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7744 screenA482200Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07776_07808 : List CellEndpoint := [
  ⟨3834704,4097005⟩,
  ⟨3834641,4096946⟩,
  ⟨3834577,4096886⟩,
  ⟨3834514,4096827⟩,
  ⟨3834450,4096767⟩,
  ⟨3834387,4096707⟩,
  ⟨3834324,4096648⟩,
  ⟨3834260,4096588⟩,
  ⟨3834197,4096529⟩,
  ⟨3834133,4096469⟩,
  ⟨3834070,4096410⟩,
  ⟨3834007,4096350⟩,
  ⟨3833943,4096291⟩,
  ⟨3833880,4096231⟩,
  ⟨3833817,4096172⟩,
  ⟨3833753,4096113⟩,
  ⟨3833690,4096053⟩,
  ⟨3833627,4095994⟩,
  ⟨3833563,4095934⟩,
  ⟨3833500,4095875⟩,
  ⟨3833437,4095815⟩,
  ⟨3833373,4095756⟩,
  ⟨3833310,4095696⟩,
  ⟨3833247,4095637⟩,
  ⟨3833183,4095578⟩,
  ⟨3833120,4095518⟩,
  ⟨3833057,4095459⟩,
  ⟨3832994,4095399⟩,
  ⟨3832930,4095340⟩,
  ⟨3832867,4095281⟩,
  ⟨3832804,4095221⟩,
  ⟨3832741,4095162⟩
]

theorem screenA482200Block07776_07808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07776 screenA482200Boundary07808 screenA482200Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7776 screenA482200Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07808_07840 : List CellEndpoint := [
  ⟨3832677,4095103⟩,
  ⟨3832614,4095043⟩,
  ⟨3832551,4094984⟩,
  ⟨3832488,4094925⟩,
  ⟨3832425,4094865⟩,
  ⟨3832361,4094806⟩,
  ⟨3832298,4094747⟩,
  ⟨3832235,4094687⟩,
  ⟨3832172,4094628⟩,
  ⟨3832109,4094569⟩,
  ⟨3832045,4094510⟩,
  ⟨3831982,4094450⟩,
  ⟨3831919,4094391⟩,
  ⟨3831856,4094332⟩,
  ⟨3831793,4094273⟩,
  ⟨3831730,4094213⟩,
  ⟨3831667,4094154⟩,
  ⟨3831604,4094095⟩,
  ⟨3831541,4094036⟩,
  ⟨3831477,4093976⟩,
  ⟨3831414,4093917⟩,
  ⟨3831351,4093858⟩,
  ⟨3831288,4093799⟩,
  ⟨3831225,4093740⟩,
  ⟨3831162,4093680⟩,
  ⟨3831099,4093621⟩,
  ⟨3831036,4093562⟩,
  ⟨3830973,4093503⟩,
  ⟨3830910,4093444⟩,
  ⟨3830847,4093385⟩,
  ⟨3830784,4093325⟩,
  ⟨3830721,4093266⟩
]

theorem screenA482200Block07808_07840 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07808 screenA482200Boundary07840 screenA482200Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7808 screenA482200Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07840_07872 : List CellEndpoint := [
  ⟨3830658,4093207⟩,
  ⟨3830595,4093148⟩,
  ⟨3830532,4093089⟩,
  ⟨3830469,4093030⟩,
  ⟨3830406,4092971⟩,
  ⟨3830343,4092912⟩,
  ⟨3830280,4092853⟩,
  ⟨3830217,4092793⟩,
  ⟨3830154,4092734⟩,
  ⟨3830091,4092675⟩,
  ⟨3830028,4092616⟩,
  ⟨3829965,4092557⟩,
  ⟨3829902,4092498⟩,
  ⟨3829839,4092439⟩,
  ⟨3829777,4092380⟩,
  ⟨3829714,4092321⟩,
  ⟨3829651,4092262⟩,
  ⟨3829588,4092203⟩,
  ⟨3829525,4092144⟩,
  ⟨3829462,4092085⟩,
  ⟨3829399,4092026⟩,
  ⟨3829336,4091967⟩,
  ⟨3829274,4091908⟩,
  ⟨3829211,4091849⟩,
  ⟨3829148,4091790⟩,
  ⟨3829085,4091731⟩,
  ⟨3829022,4091672⟩,
  ⟨3828959,4091613⟩,
  ⟨3828897,4091554⟩,
  ⟨3828834,4091495⟩,
  ⟨3828771,4091436⟩,
  ⟨3828708,4091378⟩
]

theorem screenA482200Block07840_07872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07840 screenA482200Boundary07872 screenA482200Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7840 screenA482200Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07872_07904 : List CellEndpoint := [
  ⟨3828645,4091319⟩,
  ⟨3828583,4091260⟩,
  ⟨3828520,4091201⟩,
  ⟨3828457,4091142⟩,
  ⟨3828394,4091083⟩,
  ⟨3828332,4091024⟩,
  ⟨3828269,4090965⟩,
  ⟨3828206,4090906⟩,
  ⟨3828143,4090848⟩,
  ⟨3828081,4090789⟩,
  ⟨3828018,4090730⟩,
  ⟨3827955,4090671⟩,
  ⟨3827893,4090612⟩,
  ⟨3827830,4090553⟩,
  ⟨3827767,4090495⟩,
  ⟨3827704,4090436⟩,
  ⟨3827642,4090377⟩,
  ⟨3827579,4090318⟩,
  ⟨3827516,4090259⟩,
  ⟨3827454,4090201⟩,
  ⟨3827391,4090142⟩,
  ⟨3827329,4090083⟩,
  ⟨3827266,4090024⟩,
  ⟨3827203,4089965⟩,
  ⟨3827141,4089907⟩,
  ⟨3827078,4089848⟩,
  ⟨3827015,4089789⟩,
  ⟨3826953,4089730⟩,
  ⟨3826890,4089672⟩,
  ⟨3826828,4089613⟩,
  ⟨3826765,4089554⟩,
  ⟨3826703,4089496⟩
]

theorem screenA482200Block07872_07904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07872 screenA482200Boundary07904 screenA482200Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7872 screenA482200Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07904_07936 : List CellEndpoint := [
  ⟨3826640,4089437⟩,
  ⟨3826577,4089378⟩,
  ⟨3826515,4089320⟩,
  ⟨3826452,4089261⟩,
  ⟨3826390,4089202⟩,
  ⟨3826327,4089143⟩,
  ⟨3826265,4089085⟩,
  ⟨3826202,4089026⟩,
  ⟨3826140,4088968⟩,
  ⟨3826077,4088909⟩,
  ⟨3826015,4088850⟩,
  ⟨3825952,4088792⟩,
  ⟨3825890,4088733⟩,
  ⟨3825827,4088674⟩,
  ⟨3825765,4088616⟩,
  ⟨3825702,4088557⟩,
  ⟨3825640,4088499⟩,
  ⟨3825577,4088440⟩,
  ⟨3825515,4088381⟩,
  ⟨3825452,4088323⟩,
  ⟨3825390,4088264⟩,
  ⟨3825328,4088206⟩,
  ⟨3825265,4088147⟩,
  ⟨3825203,4088089⟩,
  ⟨3825140,4088030⟩,
  ⟨3825078,4087972⟩,
  ⟨3825016,4087913⟩,
  ⟨3824953,4087855⟩,
  ⟨3824891,4087796⟩,
  ⟨3824828,4087737⟩,
  ⟨3824766,4087679⟩,
  ⟨3824704,4087620⟩
]

theorem screenA482200Block07904_07936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07904 screenA482200Boundary07936 screenA482200Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7904 screenA482200Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07936_07968 : List CellEndpoint := [
  ⟨3824641,4087562⟩,
  ⟨3824579,4087504⟩,
  ⟨3824517,4087445⟩,
  ⟨3824454,4087387⟩,
  ⟨3824392,4087328⟩,
  ⟨3824330,4087270⟩,
  ⟨3824267,4087211⟩,
  ⟨3824205,4087153⟩,
  ⟨3824143,4087094⟩,
  ⟨3824081,4087036⟩,
  ⟨3824018,4086977⟩,
  ⟨3823956,4086919⟩,
  ⟨3823894,4086861⟩,
  ⟨3823832,4086802⟩,
  ⟨3823769,4086744⟩,
  ⟨3823707,4086685⟩,
  ⟨3823645,4086627⟩,
  ⟨3823583,4086569⟩,
  ⟨3823520,4086510⟩,
  ⟨3823458,4086452⟩,
  ⟨3823396,4086394⟩,
  ⟨3823334,4086335⟩,
  ⟨3823272,4086277⟩,
  ⟨3823209,4086219⟩,
  ⟨3823147,4086160⟩,
  ⟨3823085,4086102⟩,
  ⟨3823023,4086044⟩,
  ⟨3822961,4085985⟩,
  ⟨3822898,4085927⟩,
  ⟨3822836,4085869⟩,
  ⟨3822774,4085810⟩,
  ⟨3822712,4085752⟩
]

theorem screenA482200Block07936_07968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07936 screenA482200Boundary07968 screenA482200Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7936 screenA482200Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07968_08000 : List CellEndpoint := [
  ⟨3822650,4085694⟩,
  ⟨3822588,4085636⟩,
  ⟨3822526,4085577⟩,
  ⟨3822464,4085519⟩,
  ⟨3822401,4085461⟩,
  ⟨3822339,4085403⟩,
  ⟨3822277,4085344⟩,
  ⟨3822215,4085286⟩,
  ⟨3822153,4085228⟩,
  ⟨3822091,4085170⟩,
  ⟨3822029,4085111⟩,
  ⟨3821967,4085053⟩,
  ⟨3821905,4084995⟩,
  ⟨3821843,4084937⟩,
  ⟨3821781,4084879⟩,
  ⟨3821719,4084821⟩,
  ⟨3821657,4084762⟩,
  ⟨3821595,4084704⟩,
  ⟨3821533,4084646⟩,
  ⟨3821471,4084588⟩,
  ⟨3821409,4084530⟩,
  ⟨3821347,4084472⟩,
  ⟨3821285,4084413⟩,
  ⟨3821223,4084355⟩,
  ⟨3821161,4084297⟩,
  ⟨3821099,4084239⟩,
  ⟨3821037,4084181⟩,
  ⟨3820975,4084123⟩,
  ⟨3820913,4084065⟩,
  ⟨3820851,4084007⟩,
  ⟨3820789,4083949⟩,
  ⟨3820727,4083891⟩
]

theorem screenA482200Block07968_08000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07968 screenA482200Boundary08000 screenA482200Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7968 screenA482200Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08000_08032 : List CellEndpoint := [
  ⟨3820665,4083833⟩,
  ⟨3820603,4083774⟩,
  ⟨3820541,4083716⟩,
  ⟨3820479,4083658⟩,
  ⟨3820417,4083600⟩,
  ⟨3820356,4083542⟩,
  ⟨3820294,4083484⟩,
  ⟨3820232,4083426⟩,
  ⟨3820170,4083368⟩,
  ⟨3820108,4083310⟩,
  ⟨3820046,4083252⟩,
  ⟨3819984,4083194⟩,
  ⟨3819923,4083136⟩,
  ⟨3819861,4083078⟩,
  ⟨3819799,4083020⟩,
  ⟨3819737,4082962⟩,
  ⟨3819675,4082904⟩,
  ⟨3819613,4082846⟩,
  ⟨3819552,4082788⟩,
  ⟨3819490,4082730⟩,
  ⟨3819428,4082673⟩,
  ⟨3819366,4082615⟩,
  ⟨3819304,4082557⟩,
  ⟨3819243,4082499⟩,
  ⟨3819181,4082441⟩,
  ⟨3819119,4082383⟩,
  ⟨3819057,4082325⟩,
  ⟨3818996,4082267⟩,
  ⟨3818934,4082209⟩,
  ⟨3818872,4082151⟩,
  ⟨3818811,4082094⟩,
  ⟨3818749,4082036⟩
]

theorem screenA482200Block08000_08032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08000 screenA482200Boundary08032 screenA482200Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8000 screenA482200Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08032_08064 : List CellEndpoint := [
  ⟨3818687,4081978⟩,
  ⟨3818625,4081920⟩,
  ⟨3818564,4081862⟩,
  ⟨3818502,4081804⟩,
  ⟨3818440,4081746⟩,
  ⟨3818379,4081689⟩,
  ⟨3818317,4081631⟩,
  ⟨3818255,4081573⟩,
  ⟨3818194,4081515⟩,
  ⟨3818132,4081457⟩,
  ⟨3818070,4081400⟩,
  ⟨3818009,4081342⟩,
  ⟨3817947,4081284⟩,
  ⟨3817886,4081226⟩,
  ⟨3817824,4081168⟩,
  ⟨3817762,4081111⟩,
  ⟨3817701,4081053⟩,
  ⟨3817639,4080995⟩,
  ⟨3817577,4080937⟩,
  ⟨3817516,4080880⟩,
  ⟨3817454,4080822⟩,
  ⟨3817393,4080764⟩,
  ⟨3817331,4080706⟩,
  ⟨3817270,4080649⟩,
  ⟨3817208,4080591⟩,
  ⟨3817147,4080533⟩,
  ⟨3817085,4080476⟩,
  ⟨3817023,4080418⟩,
  ⟨3816962,4080360⟩,
  ⟨3816900,4080303⟩,
  ⟨3816839,4080245⟩,
  ⟨3816777,4080187⟩
]

theorem screenA482200Block08032_08064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08032 screenA482200Boundary08064 screenA482200Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8032 screenA482200Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08064_08096 : List CellEndpoint := [
  ⟨3816716,4080130⟩,
  ⟨3816654,4080072⟩,
  ⟨3816593,4080014⟩,
  ⟨3816531,4079957⟩,
  ⟨3816470,4079899⟩,
  ⟨3816409,4079841⟩,
  ⟨3816347,4079784⟩,
  ⟨3816286,4079726⟩,
  ⟨3816224,4079669⟩,
  ⟨3816163,4079611⟩,
  ⟨3816101,4079553⟩,
  ⟨3816040,4079496⟩,
  ⟨3815979,4079438⟩,
  ⟨3815917,4079381⟩,
  ⟨3815856,4079323⟩,
  ⟨3815794,4079266⟩,
  ⟨3815733,4079208⟩,
  ⟨3815671,4079151⟩,
  ⟨3815610,4079093⟩,
  ⟨3815549,4079035⟩,
  ⟨3815487,4078978⟩,
  ⟨3815426,4078920⟩,
  ⟨3815365,4078863⟩,
  ⟨3815303,4078805⟩,
  ⟨3815242,4078748⟩,
  ⟨3815181,4078690⟩,
  ⟨3815119,4078633⟩,
  ⟨3815058,4078575⟩,
  ⟨3814997,4078518⟩,
  ⟨3814935,4078460⟩,
  ⟨3814874,4078403⟩,
  ⟨3814813,4078346⟩
]

theorem screenA482200Block08064_08096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08064 screenA482200Boundary08096 screenA482200Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8064 screenA482200Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08096_08128 : List CellEndpoint := [
  ⟨3814751,4078288⟩,
  ⟨3814690,4078231⟩,
  ⟨3814629,4078173⟩,
  ⟨3814568,4078116⟩,
  ⟨3814506,4078058⟩,
  ⟨3814445,4078001⟩,
  ⟨3814384,4077944⟩,
  ⟨3814323,4077886⟩,
  ⟨3814261,4077829⟩,
  ⟨3814200,4077771⟩,
  ⟨3814139,4077714⟩,
  ⟨3814078,4077657⟩,
  ⟨3814016,4077599⟩,
  ⟨3813955,4077542⟩,
  ⟨3813894,4077484⟩,
  ⟨3813833,4077427⟩,
  ⟨3813772,4077370⟩,
  ⟨3813710,4077312⟩,
  ⟨3813649,4077255⟩,
  ⟨3813588,4077198⟩,
  ⟨3813527,4077140⟩,
  ⟨3813466,4077083⟩,
  ⟨3813405,4077026⟩,
  ⟨3813343,4076969⟩,
  ⟨3813282,4076911⟩,
  ⟨3813221,4076854⟩,
  ⟨3813160,4076797⟩,
  ⟨3813099,4076739⟩,
  ⟨3813038,4076682⟩,
  ⟨3812977,4076625⟩,
  ⟨3812916,4076568⟩,
  ⟨3812855,4076510⟩
]

theorem screenA482200Block08096_08128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08096 screenA482200Boundary08128 screenA482200Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8096 screenA482200Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08128_08160 : List CellEndpoint := [
  ⟨3812793,4076453⟩,
  ⟨3812732,4076396⟩,
  ⟨3812671,4076339⟩,
  ⟨3812610,4076281⟩,
  ⟨3812549,4076224⟩,
  ⟨3812488,4076167⟩,
  ⟨3812427,4076110⟩,
  ⟨3812366,4076053⟩,
  ⟨3812305,4075995⟩,
  ⟨3812244,4075938⟩,
  ⟨3812183,4075881⟩,
  ⟨3812122,4075824⟩,
  ⟨3812061,4075767⟩,
  ⟨3812000,4075709⟩,
  ⟨3811939,4075652⟩,
  ⟨3811878,4075595⟩,
  ⟨3811817,4075538⟩,
  ⟨3811756,4075481⟩,
  ⟨3811695,4075424⟩,
  ⟨3811634,4075367⟩,
  ⟨3811573,4075309⟩,
  ⟨3811512,4075252⟩,
  ⟨3811451,4075195⟩,
  ⟨3811390,4075138⟩,
  ⟨3811329,4075081⟩,
  ⟨3811268,4075024⟩,
  ⟨3811207,4074967⟩,
  ⟨3811147,4074910⟩,
  ⟨3811086,4074853⟩,
  ⟨3811025,4074796⟩,
  ⟨3810964,4074739⟩,
  ⟨3810903,4074682⟩
]

theorem screenA482200Block08128_08160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08128 screenA482200Boundary08160 screenA482200Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8128 screenA482200Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows08160_08192 : List CellEndpoint := [
  ⟨3810842,4074625⟩,
  ⟨3810781,4074567⟩,
  ⟨3810720,4074510⟩,
  ⟨3810660,4074453⟩,
  ⟨3810599,4074396⟩,
  ⟨3810538,4074339⟩,
  ⟨3810477,4074282⟩,
  ⟨3810416,4074225⟩,
  ⟨3810355,4074168⟩,
  ⟨3810295,4074111⟩,
  ⟨3810234,4074054⟩,
  ⟨3810173,4073997⟩,
  ⟨3810112,4073940⟩,
  ⟨3810051,4073884⟩,
  ⟨3809990,4073827⟩,
  ⟨3809930,4073770⟩,
  ⟨3809869,4073713⟩,
  ⟨3809808,4073656⟩,
  ⟨3809747,4073599⟩,
  ⟨3809687,4073542⟩,
  ⟨3809626,4073485⟩,
  ⟨3809565,4073428⟩,
  ⟨3809504,4073371⟩,
  ⟨3809444,4073314⟩,
  ⟨3809383,4073257⟩,
  ⟨3809322,4073200⟩,
  ⟨3809262,4073144⟩,
  ⟨3809201,4073087⟩,
  ⟨3809140,4073030⟩,
  ⟨3809079,4072973⟩,
  ⟨3809019,4072916⟩,
  ⟨3808958,4072859⟩
]

theorem screenA482200Block08160_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08160 screenA482200Boundary08192 screenA482200Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 8160 screenA482200Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07680_07744 : List CellEndpoint := screenA482200Rows07680_07712++screenA482200Rows07712_07744
theorem screenA482200Block07680_07744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07680 screenA482200Boundary07744 screenA482200Rows07680_07744 :=
  screenA482200Block07680_07712.append screenA482200Block07712_07744

def screenA482200Rows07744_07808 : List CellEndpoint := screenA482200Rows07744_07776++screenA482200Rows07776_07808
theorem screenA482200Block07744_07808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07744 screenA482200Boundary07808 screenA482200Rows07744_07808 :=
  screenA482200Block07744_07776.append screenA482200Block07776_07808

def screenA482200Rows07680_07808 : List CellEndpoint := screenA482200Rows07680_07744++screenA482200Rows07744_07808
theorem screenA482200Block07680_07808 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07680 screenA482200Boundary07808 screenA482200Rows07680_07808 :=
  screenA482200Block07680_07744.append screenA482200Block07744_07808

def screenA482200Rows07808_07872 : List CellEndpoint := screenA482200Rows07808_07840++screenA482200Rows07840_07872
theorem screenA482200Block07808_07872 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07808 screenA482200Boundary07872 screenA482200Rows07808_07872 :=
  screenA482200Block07808_07840.append screenA482200Block07840_07872

def screenA482200Rows07872_07936 : List CellEndpoint := screenA482200Rows07872_07904++screenA482200Rows07904_07936
theorem screenA482200Block07872_07936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07872 screenA482200Boundary07936 screenA482200Rows07872_07936 :=
  screenA482200Block07872_07904.append screenA482200Block07904_07936

def screenA482200Rows07808_07936 : List CellEndpoint := screenA482200Rows07808_07872++screenA482200Rows07872_07936
theorem screenA482200Block07808_07936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07808 screenA482200Boundary07936 screenA482200Rows07808_07936 :=
  screenA482200Block07808_07872.append screenA482200Block07872_07936

def screenA482200Rows07680_07936 : List CellEndpoint := screenA482200Rows07680_07808++screenA482200Rows07808_07936
theorem screenA482200Block07680_07936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07680 screenA482200Boundary07936 screenA482200Rows07680_07936 :=
  screenA482200Block07680_07808.append screenA482200Block07808_07936

def screenA482200Rows07936_08000 : List CellEndpoint := screenA482200Rows07936_07968++screenA482200Rows07968_08000
theorem screenA482200Block07936_08000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07936 screenA482200Boundary08000 screenA482200Rows07936_08000 :=
  screenA482200Block07936_07968.append screenA482200Block07968_08000

def screenA482200Rows08000_08064 : List CellEndpoint := screenA482200Rows08000_08032++screenA482200Rows08032_08064
theorem screenA482200Block08000_08064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08000 screenA482200Boundary08064 screenA482200Rows08000_08064 :=
  screenA482200Block08000_08032.append screenA482200Block08032_08064

def screenA482200Rows07936_08064 : List CellEndpoint := screenA482200Rows07936_08000++screenA482200Rows08000_08064
theorem screenA482200Block07936_08064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07936 screenA482200Boundary08064 screenA482200Rows07936_08064 :=
  screenA482200Block07936_08000.append screenA482200Block08000_08064

def screenA482200Rows08064_08128 : List CellEndpoint := screenA482200Rows08064_08096++screenA482200Rows08096_08128
theorem screenA482200Block08064_08128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08064 screenA482200Boundary08128 screenA482200Rows08064_08128 :=
  screenA482200Block08064_08096.append screenA482200Block08096_08128

def screenA482200Rows08128_08192 : List CellEndpoint := screenA482200Rows08128_08160++screenA482200Rows08160_08192
theorem screenA482200Block08128_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08128 screenA482200Boundary08192 screenA482200Rows08128_08192 :=
  screenA482200Block08128_08160.append screenA482200Block08160_08192

def screenA482200Rows08064_08192 : List CellEndpoint := screenA482200Rows08064_08128++screenA482200Rows08128_08192
theorem screenA482200Block08064_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08064 screenA482200Boundary08192 screenA482200Rows08064_08192 :=
  screenA482200Block08064_08128.append screenA482200Block08128_08192

def screenA482200Rows07936_08192 : List CellEndpoint := screenA482200Rows07936_08064++screenA482200Rows08064_08192
theorem screenA482200Block07936_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07936 screenA482200Boundary08192 screenA482200Rows07936_08192 :=
  screenA482200Block07936_08064.append screenA482200Block08064_08192

def screenA482200Rows07680_08192 : List CellEndpoint := screenA482200Rows07680_07936++screenA482200Rows07936_08192
theorem screenA482200Block07680_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07680 screenA482200Boundary08192 screenA482200Rows07680_08192 :=
  screenA482200Block07680_07936.append screenA482200Block07936_08192

end V8.RealModel.ScreenGrid
