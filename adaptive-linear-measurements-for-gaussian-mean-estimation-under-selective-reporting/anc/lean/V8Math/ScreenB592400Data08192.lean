import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows08192_08224 : List CellEndpoint := [
  ⟨3862485,4123276⟩,
  ⟨3862426,4123220⟩,
  ⟨3862366,4123163⟩,
  ⟨3862306,4123107⟩,
  ⟨3862246,4123051⟩,
  ⟨3862186,4122995⟩,
  ⟨3862126,4122939⟩,
  ⟨3862066,4122882⟩,
  ⟨3862006,4122826⟩,
  ⟨3861947,4122770⟩,
  ⟨3861887,4122714⟩,
  ⟨3861827,4122658⟩,
  ⟨3861767,4122602⟩,
  ⟨3861707,4122545⟩,
  ⟨3861647,4122489⟩,
  ⟨3861588,4122433⟩,
  ⟨3861528,4122377⟩,
  ⟨3861468,4122321⟩,
  ⟨3861408,4122265⟩,
  ⟨3861348,4122209⟩,
  ⟨3861289,4122153⟩,
  ⟨3861229,4122097⟩,
  ⟨3861169,4122041⟩,
  ⟨3861109,4121984⟩,
  ⟨3861050,4121928⟩,
  ⟨3860990,4121872⟩,
  ⟨3860930,4121816⟩,
  ⟨3860870,4121760⟩,
  ⟨3860811,4121704⟩,
  ⟨3860751,4121648⟩,
  ⟨3860691,4121592⟩,
  ⟨3860631,4121536⟩
]

theorem screenB592400Block08192_08224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary08224 screenB592400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8192 screenB592400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08224_08256 : List CellEndpoint := [
  ⟨3860572,4121480⟩,
  ⟨3860512,4121424⟩,
  ⟨3860452,4121368⟩,
  ⟨3860393,4121312⟩,
  ⟨3860333,4121256⟩,
  ⟨3860273,4121200⟩,
  ⟨3860214,4121144⟩,
  ⟨3860154,4121088⟩,
  ⟨3860094,4121032⟩,
  ⟨3860035,4120976⟩,
  ⟨3859975,4120920⟩,
  ⟨3859915,4120864⟩,
  ⟨3859856,4120808⟩,
  ⟨3859796,4120752⟩,
  ⟨3859736,4120696⟩,
  ⟨3859677,4120641⟩,
  ⟨3859617,4120585⟩,
  ⟨3859558,4120529⟩,
  ⟨3859498,4120473⟩,
  ⟨3859438,4120417⟩,
  ⟨3859379,4120361⟩,
  ⟨3859319,4120305⟩,
  ⟨3859260,4120249⟩,
  ⟨3859200,4120193⟩,
  ⟨3859141,4120138⟩,
  ⟨3859081,4120082⟩,
  ⟨3859021,4120026⟩,
  ⟨3858962,4119970⟩,
  ⟨3858902,4119914⟩,
  ⟨3858843,4119858⟩,
  ⟨3858783,4119802⟩,
  ⟨3858724,4119747⟩
]

theorem screenB592400Block08224_08256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08224 screenB592400Boundary08256 screenB592400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8224 screenB592400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08256_08288 : List CellEndpoint := [
  ⟨3858664,4119691⟩,
  ⟨3858605,4119635⟩,
  ⟨3858545,4119579⟩,
  ⟨3858486,4119523⟩,
  ⟨3858426,4119468⟩,
  ⟨3858367,4119412⟩,
  ⟨3858307,4119356⟩,
  ⟨3858248,4119300⟩,
  ⟨3858188,4119244⟩,
  ⟨3858129,4119189⟩,
  ⟨3858070,4119133⟩,
  ⟨3858010,4119077⟩,
  ⟨3857951,4119021⟩,
  ⟨3857891,4118966⟩,
  ⟨3857832,4118910⟩,
  ⟨3857772,4118854⟩,
  ⟨3857713,4118798⟩,
  ⟨3857654,4118743⟩,
  ⟨3857594,4118687⟩,
  ⟨3857535,4118631⟩,
  ⟨3857475,4118576⟩,
  ⟨3857416,4118520⟩,
  ⟨3857357,4118464⟩,
  ⟨3857297,4118409⟩,
  ⟨3857238,4118353⟩,
  ⟨3857179,4118297⟩,
  ⟨3857119,4118241⟩,
  ⟨3857060,4118186⟩,
  ⟨3857000,4118130⟩,
  ⟨3856941,4118075⟩,
  ⟨3856882,4118019⟩,
  ⟨3856822,4117963⟩
]

theorem screenB592400Block08256_08288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08256 screenB592400Boundary08288 screenB592400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8256 screenB592400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08288_08320 : List CellEndpoint := [
  ⟨3856763,4117908⟩,
  ⟨3856704,4117852⟩,
  ⟨3856645,4117796⟩,
  ⟨3856585,4117741⟩,
  ⟨3856526,4117685⟩,
  ⟨3856467,4117630⟩,
  ⟨3856407,4117574⟩,
  ⟨3856348,4117518⟩,
  ⟨3856289,4117463⟩,
  ⟨3856230,4117407⟩,
  ⟨3856170,4117352⟩,
  ⟨3856111,4117296⟩,
  ⟨3856052,4117241⟩,
  ⟨3855993,4117185⟩,
  ⟨3855933,4117129⟩,
  ⟨3855874,4117074⟩,
  ⟨3855815,4117018⟩,
  ⟨3855756,4116963⟩,
  ⟨3855696,4116907⟩,
  ⟨3855637,4116852⟩,
  ⟨3855578,4116796⟩,
  ⟨3855519,4116741⟩,
  ⟨3855460,4116685⟩,
  ⟨3855401,4116630⟩,
  ⟨3855341,4116574⟩,
  ⟨3855282,4116519⟩,
  ⟨3855223,4116463⟩,
  ⟨3855164,4116408⟩,
  ⟨3855105,4116352⟩,
  ⟨3855046,4116297⟩,
  ⟨3854987,4116242⟩,
  ⟨3854927,4116186⟩
]

theorem screenB592400Block08288_08320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08288 screenB592400Boundary08320 screenB592400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8288 screenB592400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08320_08352 : List CellEndpoint := [
  ⟨3854868,4116131⟩,
  ⟨3854809,4116075⟩,
  ⟨3854750,4116020⟩,
  ⟨3854691,4115964⟩,
  ⟨3854632,4115909⟩,
  ⟨3854573,4115854⟩,
  ⟨3854514,4115798⟩,
  ⟨3854455,4115743⟩,
  ⟨3854396,4115687⟩,
  ⟨3854336,4115632⟩,
  ⟨3854277,4115577⟩,
  ⟨3854218,4115521⟩,
  ⟨3854159,4115466⟩,
  ⟨3854100,4115411⟩,
  ⟨3854041,4115355⟩,
  ⟨3853982,4115300⟩,
  ⟨3853923,4115245⟩,
  ⟨3853864,4115189⟩,
  ⟨3853805,4115134⟩,
  ⟨3853746,4115079⟩,
  ⟨3853687,4115023⟩,
  ⟨3853628,4114968⟩,
  ⟨3853569,4114913⟩,
  ⟨3853510,4114857⟩,
  ⟨3853451,4114802⟩,
  ⟨3853392,4114747⟩,
  ⟨3853333,4114691⟩,
  ⟨3853274,4114636⟩,
  ⟨3853215,4114581⟩,
  ⟨3853157,4114526⟩,
  ⟨3853098,4114470⟩,
  ⟨3853039,4114415⟩
]

theorem screenB592400Block08320_08352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08320 screenB592400Boundary08352 screenB592400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8320 screenB592400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08352_08384 : List CellEndpoint := [
  ⟨3852980,4114360⟩,
  ⟨3852921,4114305⟩,
  ⟨3852862,4114249⟩,
  ⟨3852803,4114194⟩,
  ⟨3852744,4114139⟩,
  ⟨3852685,4114084⟩,
  ⟨3852626,4114029⟩,
  ⟨3852567,4113973⟩,
  ⟨3852509,4113918⟩,
  ⟨3852450,4113863⟩,
  ⟨3852391,4113808⟩,
  ⟨3852332,4113753⟩,
  ⟨3852273,4113697⟩,
  ⟨3852214,4113642⟩,
  ⟨3852155,4113587⟩,
  ⟨3852097,4113532⟩,
  ⟨3852038,4113477⟩,
  ⟨3851979,4113422⟩,
  ⟨3851920,4113366⟩,
  ⟨3851861,4113311⟩,
  ⟨3851803,4113256⟩,
  ⟨3851744,4113201⟩,
  ⟨3851685,4113146⟩,
  ⟨3851626,4113091⟩,
  ⟨3851567,4113036⟩,
  ⟨3851509,4112981⟩,
  ⟨3851450,4112926⟩,
  ⟨3851391,4112870⟩,
  ⟨3851332,4112815⟩,
  ⟨3851274,4112760⟩,
  ⟨3851215,4112705⟩,
  ⟨3851156,4112650⟩
]

theorem screenB592400Block08352_08384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08352 screenB592400Boundary08384 screenB592400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8352 screenB592400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08384_08416 : List CellEndpoint := [
  ⟨3851097,4112595⟩,
  ⟨3851039,4112540⟩,
  ⟨3850980,4112485⟩,
  ⟨3850921,4112430⟩,
  ⟨3850862,4112375⟩,
  ⟨3850804,4112320⟩,
  ⟨3850745,4112265⟩,
  ⟨3850686,4112210⟩,
  ⟨3850628,4112155⟩,
  ⟨3850569,4112100⟩,
  ⟨3850510,4112045⟩,
  ⟨3850452,4111990⟩,
  ⟨3850393,4111935⟩,
  ⟨3850334,4111880⟩,
  ⟨3850276,4111825⟩,
  ⟨3850217,4111770⟩,
  ⟨3850158,4111715⟩,
  ⟨3850100,4111660⟩,
  ⟨3850041,4111605⟩,
  ⟨3849982,4111550⟩,
  ⟨3849924,4111495⟩,
  ⟨3849865,4111440⟩,
  ⟨3849807,4111385⟩,
  ⟨3849748,4111330⟩,
  ⟨3849689,4111276⟩,
  ⟨3849631,4111221⟩,
  ⟨3849572,4111166⟩,
  ⟨3849514,4111111⟩,
  ⟨3849455,4111056⟩,
  ⟨3849397,4111001⟩,
  ⟨3849338,4110946⟩,
  ⟨3849279,4110891⟩
]

theorem screenB592400Block08384_08416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08384 screenB592400Boundary08416 screenB592400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8384 screenB592400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08416_08448 : List CellEndpoint := [
  ⟨3849221,4110836⟩,
  ⟨3849162,4110782⟩,
  ⟨3849104,4110727⟩,
  ⟨3849045,4110672⟩,
  ⟨3848987,4110617⟩,
  ⟨3848928,4110562⟩,
  ⟨3848870,4110507⟩,
  ⟨3848811,4110453⟩,
  ⟨3848753,4110398⟩,
  ⟨3848694,4110343⟩,
  ⟨3848636,4110288⟩,
  ⟨3848577,4110233⟩,
  ⟨3848519,4110178⟩,
  ⟨3848460,4110124⟩,
  ⟨3848402,4110069⟩,
  ⟨3848343,4110014⟩,
  ⟨3848285,4109959⟩,
  ⟨3848227,4109905⟩,
  ⟨3848168,4109850⟩,
  ⟨3848110,4109795⟩,
  ⟨3848051,4109740⟩,
  ⟨3847993,4109686⟩,
  ⟨3847934,4109631⟩,
  ⟨3847876,4109576⟩,
  ⟨3847818,4109521⟩,
  ⟨3847759,4109467⟩,
  ⟨3847701,4109412⟩,
  ⟨3847642,4109357⟩,
  ⟨3847584,4109302⟩,
  ⟨3847526,4109248⟩,
  ⟨3847467,4109193⟩,
  ⟨3847409,4109138⟩
]

theorem screenB592400Block08416_08448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08416 screenB592400Boundary08448 screenB592400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8416 screenB592400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08448_08480 : List CellEndpoint := [
  ⟨3847351,4109084⟩,
  ⟨3847292,4109029⟩,
  ⟨3847234,4108974⟩,
  ⟨3847176,4108920⟩,
  ⟨3847117,4108865⟩,
  ⟨3847059,4108810⟩,
  ⟨3847001,4108756⟩,
  ⟨3846942,4108701⟩,
  ⟨3846884,4108646⟩,
  ⟨3846826,4108592⟩,
  ⟨3846767,4108537⟩,
  ⟨3846709,4108483⟩,
  ⟨3846651,4108428⟩,
  ⟨3846593,4108373⟩,
  ⟨3846534,4108319⟩,
  ⟨3846476,4108264⟩,
  ⟨3846418,4108210⟩,
  ⟨3846360,4108155⟩,
  ⟨3846301,4108100⟩,
  ⟨3846243,4108046⟩,
  ⟨3846185,4107991⟩,
  ⟨3846127,4107937⟩,
  ⟨3846068,4107882⟩,
  ⟨3846010,4107828⟩,
  ⟨3845952,4107773⟩,
  ⟨3845894,4107719⟩,
  ⟨3845836,4107664⟩,
  ⟨3845777,4107610⟩,
  ⟨3845719,4107555⟩,
  ⟨3845661,4107500⟩,
  ⟨3845603,4107446⟩,
  ⟨3845545,4107391⟩
]

theorem screenB592400Block08448_08480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08448 screenB592400Boundary08480 screenB592400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8448 screenB592400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08480_08512 : List CellEndpoint := [
  ⟨3845487,4107337⟩,
  ⟨3845428,4107282⟩,
  ⟨3845370,4107228⟩,
  ⟨3845312,4107174⟩,
  ⟨3845254,4107119⟩,
  ⟨3845196,4107065⟩,
  ⟨3845138,4107010⟩,
  ⟨3845080,4106956⟩,
  ⟨3845021,4106901⟩,
  ⟨3844963,4106847⟩,
  ⟨3844905,4106792⟩,
  ⟨3844847,4106738⟩,
  ⟨3844789,4106683⟩,
  ⟨3844731,4106629⟩,
  ⟨3844673,4106575⟩,
  ⟨3844615,4106520⟩,
  ⟨3844557,4106466⟩,
  ⟨3844499,4106411⟩,
  ⟨3844441,4106357⟩,
  ⟨3844382,4106303⟩,
  ⟨3844324,4106248⟩,
  ⟨3844266,4106194⟩,
  ⟨3844208,4106140⟩,
  ⟨3844150,4106085⟩,
  ⟨3844092,4106031⟩,
  ⟨3844034,4105976⟩,
  ⟨3843976,4105922⟩,
  ⟨3843918,4105868⟩,
  ⟨3843860,4105813⟩,
  ⟨3843802,4105759⟩,
  ⟨3843744,4105705⟩,
  ⟨3843686,4105650⟩
]

theorem screenB592400Block08480_08512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08480 screenB592400Boundary08512 screenB592400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8480 screenB592400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08512_08544 : List CellEndpoint := [
  ⟨3843628,4105596⟩,
  ⟨3843570,4105542⟩,
  ⟨3843512,4105488⟩,
  ⟨3843454,4105433⟩,
  ⟨3843396,4105379⟩,
  ⟨3843338,4105325⟩,
  ⟨3843280,4105270⟩,
  ⟨3843222,4105216⟩,
  ⟨3843165,4105162⟩,
  ⟨3843107,4105108⟩,
  ⟨3843049,4105053⟩,
  ⟨3842991,4104999⟩,
  ⟨3842933,4104945⟩,
  ⟨3842875,4104891⟩,
  ⟨3842817,4104836⟩,
  ⟨3842759,4104782⟩,
  ⟨3842701,4104728⟩,
  ⟨3842643,4104674⟩,
  ⟨3842585,4104619⟩,
  ⟨3842528,4104565⟩,
  ⟨3842470,4104511⟩,
  ⟨3842412,4104457⟩,
  ⟨3842354,4104403⟩,
  ⟨3842296,4104349⟩,
  ⟨3842238,4104294⟩,
  ⟨3842180,4104240⟩,
  ⟨3842123,4104186⟩,
  ⟨3842065,4104132⟩,
  ⟨3842007,4104078⟩,
  ⟨3841949,4104024⟩,
  ⟨3841891,4103969⟩,
  ⟨3841834,4103915⟩
]

theorem screenB592400Block08512_08544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08512 screenB592400Boundary08544 screenB592400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8512 screenB592400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08544_08576 : List CellEndpoint := [
  ⟨3841776,4103861⟩,
  ⟨3841718,4103807⟩,
  ⟨3841660,4103753⟩,
  ⟨3841602,4103699⟩,
  ⟨3841545,4103645⟩,
  ⟨3841487,4103591⟩,
  ⟨3841429,4103537⟩,
  ⟨3841371,4103482⟩,
  ⟨3841314,4103428⟩,
  ⟨3841256,4103374⟩,
  ⟨3841198,4103320⟩,
  ⟨3841140,4103266⟩,
  ⟨3841083,4103212⟩,
  ⟨3841025,4103158⟩,
  ⟨3840967,4103104⟩,
  ⟨3840910,4103050⟩,
  ⟨3840852,4102996⟩,
  ⟨3840794,4102942⟩,
  ⟨3840736,4102888⟩,
  ⟨3840679,4102834⟩,
  ⟨3840621,4102780⟩,
  ⟨3840563,4102726⟩,
  ⟨3840506,4102672⟩,
  ⟨3840448,4102618⟩,
  ⟨3840390,4102564⟩,
  ⟨3840333,4102510⟩,
  ⟨3840275,4102456⟩,
  ⟨3840218,4102402⟩,
  ⟨3840160,4102348⟩,
  ⟨3840102,4102294⟩,
  ⟨3840045,4102240⟩,
  ⟨3839987,4102186⟩
]

theorem screenB592400Block08544_08576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08544 screenB592400Boundary08576 screenB592400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8544 screenB592400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08576_08608 : List CellEndpoint := [
  ⟨3839929,4102132⟩,
  ⟨3839872,4102078⟩,
  ⟨3839814,4102024⟩,
  ⟨3839757,4101970⟩,
  ⟨3839699,4101916⟩,
  ⟨3839642,4101862⟩,
  ⟨3839584,4101808⟩,
  ⟨3839526,4101755⟩,
  ⟨3839469,4101701⟩,
  ⟨3839411,4101647⟩,
  ⟨3839354,4101593⟩,
  ⟨3839296,4101539⟩,
  ⟨3839239,4101485⟩,
  ⟨3839181,4101431⟩,
  ⟨3839124,4101377⟩,
  ⟨3839066,4101323⟩,
  ⟨3839009,4101270⟩,
  ⟨3838951,4101216⟩,
  ⟨3838894,4101162⟩,
  ⟨3838836,4101108⟩,
  ⟨3838779,4101054⟩,
  ⟨3838721,4101000⟩,
  ⟨3838664,4100947⟩,
  ⟨3838606,4100893⟩,
  ⟨3838549,4100839⟩,
  ⟨3838491,4100785⟩,
  ⟨3838434,4100731⟩,
  ⟨3838376,4100678⟩,
  ⟨3838319,4100624⟩,
  ⟨3838261,4100570⟩,
  ⟨3838204,4100516⟩,
  ⟨3838146,4100462⟩
]

theorem screenB592400Block08576_08608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08576 screenB592400Boundary08608 screenB592400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8576 screenB592400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08608_08640 : List CellEndpoint := [
  ⟨3838089,4100409⟩,
  ⟨3838032,4100355⟩,
  ⟨3837974,4100301⟩,
  ⟨3837917,4100247⟩,
  ⟨3837859,4100194⟩,
  ⟨3837802,4100140⟩,
  ⟨3837745,4100086⟩,
  ⟨3837687,4100032⟩,
  ⟨3837630,4099979⟩,
  ⟨3837572,4099925⟩,
  ⟨3837515,4099871⟩,
  ⟨3837458,4099818⟩,
  ⟨3837400,4099764⟩,
  ⟨3837343,4099710⟩,
  ⟨3837286,4099656⟩,
  ⟨3837228,4099603⟩,
  ⟨3837171,4099549⟩,
  ⟨3837113,4099495⟩,
  ⟨3837056,4099442⟩,
  ⟨3836999,4099388⟩,
  ⟨3836941,4099334⟩,
  ⟨3836884,4099281⟩,
  ⟨3836827,4099227⟩,
  ⟨3836770,4099174⟩,
  ⟨3836712,4099120⟩,
  ⟨3836655,4099066⟩,
  ⟨3836598,4099013⟩,
  ⟨3836540,4098959⟩,
  ⟨3836483,4098905⟩,
  ⟨3836426,4098852⟩,
  ⟨3836369,4098798⟩,
  ⟨3836311,4098745⟩
]

theorem screenB592400Block08608_08640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08608 screenB592400Boundary08640 screenB592400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8608 screenB592400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08640_08672 : List CellEndpoint := [
  ⟨3836254,4098691⟩,
  ⟨3836197,4098637⟩,
  ⟨3836140,4098584⟩,
  ⟨3836082,4098530⟩,
  ⟨3836025,4098477⟩,
  ⟨3835968,4098423⟩,
  ⟨3835911,4098370⟩,
  ⟨3835853,4098316⟩,
  ⟨3835796,4098263⟩,
  ⟨3835739,4098209⟩,
  ⟨3835682,4098155⟩,
  ⟨3835625,4098102⟩,
  ⟨3835567,4098048⟩,
  ⟨3835510,4097995⟩,
  ⟨3835453,4097941⟩,
  ⟨3835396,4097888⟩,
  ⟨3835339,4097834⟩,
  ⟨3835282,4097781⟩,
  ⟨3835224,4097727⟩,
  ⟨3835167,4097674⟩,
  ⟨3835110,4097620⟩,
  ⟨3835053,4097567⟩,
  ⟨3834996,4097513⟩,
  ⟨3834939,4097460⟩,
  ⟨3834882,4097407⟩,
  ⟨3834825,4097353⟩,
  ⟨3834767,4097300⟩,
  ⟨3834710,4097246⟩,
  ⟨3834653,4097193⟩,
  ⟨3834596,4097139⟩,
  ⟨3834539,4097086⟩,
  ⟨3834482,4097033⟩
]

theorem screenB592400Block08640_08672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08640 screenB592400Boundary08672 screenB592400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8640 screenB592400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08672_08704 : List CellEndpoint := [
  ⟨3834425,4096979⟩,
  ⟨3834368,4096926⟩,
  ⟨3834311,4096872⟩,
  ⟨3834254,4096819⟩,
  ⟨3834197,4096766⟩,
  ⟨3834140,4096712⟩,
  ⟨3834083,4096659⟩,
  ⟨3834026,4096605⟩,
  ⟨3833969,4096552⟩,
  ⟨3833912,4096499⟩,
  ⟨3833855,4096445⟩,
  ⟨3833798,4096392⟩,
  ⟨3833741,4096339⟩,
  ⟨3833684,4096285⟩,
  ⟨3833627,4096232⟩,
  ⟨3833570,4096179⟩,
  ⟨3833513,4096125⟩,
  ⟨3833456,4096072⟩,
  ⟨3833399,4096019⟩,
  ⟨3833342,4095965⟩,
  ⟨3833285,4095912⟩,
  ⟨3833228,4095859⟩,
  ⟨3833171,4095805⟩,
  ⟨3833114,4095752⟩,
  ⟨3833057,4095699⟩,
  ⟨3833000,4095646⟩,
  ⟨3832943,4095592⟩,
  ⟨3832886,4095539⟩,
  ⟨3832829,4095486⟩,
  ⟨3832772,4095433⟩,
  ⟨3832716,4095379⟩,
  ⟨3832659,4095326⟩
]

theorem screenB592400Block08672_08704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08672 screenB592400Boundary08704 screenB592400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8672 screenB592400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08704_08736 : List CellEndpoint := [
  ⟨3832602,4095273⟩,
  ⟨3832545,4095220⟩,
  ⟨3832488,4095166⟩,
  ⟨3832431,4095113⟩,
  ⟨3832374,4095060⟩,
  ⟨3832317,4095007⟩,
  ⟨3832261,4094954⟩,
  ⟨3832204,4094900⟩,
  ⟨3832147,4094847⟩,
  ⟨3832090,4094794⟩,
  ⟨3832033,4094741⟩,
  ⟨3831976,4094688⟩,
  ⟨3831920,4094634⟩,
  ⟨3831863,4094581⟩,
  ⟨3831806,4094528⟩,
  ⟨3831749,4094475⟩,
  ⟨3831692,4094422⟩,
  ⟨3831636,4094369⟩,
  ⟨3831579,4094316⟩,
  ⟨3831522,4094262⟩,
  ⟨3831465,4094209⟩,
  ⟨3831408,4094156⟩,
  ⟨3831352,4094103⟩,
  ⟨3831295,4094050⟩,
  ⟨3831238,4093997⟩,
  ⟨3831181,4093944⟩,
  ⟨3831125,4093891⟩,
  ⟨3831068,4093838⟩,
  ⟨3831011,4093784⟩,
  ⟨3830954,4093731⟩,
  ⟨3830898,4093678⟩,
  ⟨3830841,4093625⟩
]

theorem screenB592400Block08704_08736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08704 screenB592400Boundary08736 screenB592400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8704 screenB592400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08736_08768 : List CellEndpoint := [
  ⟨3830784,4093572⟩,
  ⟨3830728,4093519⟩,
  ⟨3830671,4093466⟩,
  ⟨3830614,4093413⟩,
  ⟨3830557,4093360⟩,
  ⟨3830501,4093307⟩,
  ⟨3830444,4093254⟩,
  ⟨3830387,4093201⟩,
  ⟨3830331,4093148⟩,
  ⟨3830274,4093095⟩,
  ⟨3830217,4093042⟩,
  ⟨3830161,4092989⟩,
  ⟨3830104,4092936⟩,
  ⟨3830047,4092883⟩,
  ⟨3829991,4092830⟩,
  ⟨3829934,4092777⟩,
  ⟨3829877,4092724⟩,
  ⟨3829821,4092671⟩,
  ⟨3829764,4092618⟩,
  ⟨3829708,4092565⟩,
  ⟨3829651,4092512⟩,
  ⟨3829594,4092459⟩,
  ⟨3829538,4092406⟩,
  ⟨3829481,4092353⟩,
  ⟨3829425,4092300⟩,
  ⟨3829368,4092247⟩,
  ⟨3829311,4092195⟩,
  ⟨3829255,4092142⟩,
  ⟨3829198,4092089⟩,
  ⟨3829142,4092036⟩,
  ⟨3829085,4091983⟩,
  ⟨3829029,4091930⟩
]

theorem screenB592400Block08736_08768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08736 screenB592400Boundary08768 screenB592400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8736 screenB592400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08768_08800 : List CellEndpoint := [
  ⟨3828972,4091877⟩,
  ⟨3828916,4091824⟩,
  ⟨3828859,4091771⟩,
  ⟨3828802,4091719⟩,
  ⟨3828746,4091666⟩,
  ⟨3828689,4091613⟩,
  ⟨3828633,4091560⟩,
  ⟨3828576,4091507⟩,
  ⟨3828520,4091454⟩,
  ⟨3828463,4091401⟩,
  ⟨3828407,4091349⟩,
  ⟨3828350,4091296⟩,
  ⟨3828294,4091243⟩,
  ⟨3828237,4091190⟩,
  ⟨3828181,4091137⟩,
  ⟨3828125,4091084⟩,
  ⟨3828068,4091032⟩,
  ⟨3828012,4090979⟩,
  ⟨3827955,4090926⟩,
  ⟨3827899,4090873⟩,
  ⟨3827842,4090821⟩,
  ⟨3827786,4090768⟩,
  ⟨3827729,4090715⟩,
  ⟨3827673,4090662⟩,
  ⟨3827617,4090609⟩,
  ⟨3827560,4090557⟩,
  ⟨3827504,4090504⟩,
  ⟨3827447,4090451⟩,
  ⟨3827391,4090399⟩,
  ⟨3827335,4090346⟩,
  ⟨3827278,4090293⟩,
  ⟨3827222,4090240⟩
]

theorem screenB592400Block08768_08800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08768 screenB592400Boundary08800 screenB592400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8768 screenB592400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08800_08832 : List CellEndpoint := [
  ⟨3827166,4090188⟩,
  ⟨3827109,4090135⟩,
  ⟨3827053,4090082⟩,
  ⟨3826997,4090030⟩,
  ⟨3826940,4089977⟩,
  ⟨3826884,4089924⟩,
  ⟨3826828,4089871⟩,
  ⟨3826771,4089819⟩,
  ⟨3826715,4089766⟩,
  ⟨3826659,4089713⟩,
  ⟨3826602,4089661⟩,
  ⟨3826546,4089608⟩,
  ⟨3826490,4089555⟩,
  ⟨3826433,4089503⟩,
  ⟨3826377,4089450⟩,
  ⟨3826321,4089398⟩,
  ⟨3826265,4089345⟩,
  ⟨3826208,4089292⟩,
  ⟨3826152,4089240⟩,
  ⟨3826096,4089187⟩,
  ⟨3826039,4089134⟩,
  ⟨3825983,4089082⟩,
  ⟨3825927,4089029⟩,
  ⟨3825871,4088977⟩,
  ⟨3825815,4088924⟩,
  ⟨3825758,4088872⟩,
  ⟨3825702,4088819⟩,
  ⟨3825646,4088766⟩,
  ⟨3825590,4088714⟩,
  ⟨3825533,4088661⟩,
  ⟨3825477,4088609⟩,
  ⟨3825421,4088556⟩
]

theorem screenB592400Block08800_08832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08800 screenB592400Boundary08832 screenB592400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8800 screenB592400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08832_08864 : List CellEndpoint := [
  ⟨3825365,4088504⟩,
  ⟨3825309,4088451⟩,
  ⟨3825252,4088399⟩,
  ⟨3825196,4088346⟩,
  ⟨3825140,4088293⟩,
  ⟨3825084,4088241⟩,
  ⟨3825028,4088188⟩,
  ⟨3824972,4088136⟩,
  ⟨3824916,4088083⟩,
  ⟨3824859,4088031⟩,
  ⟨3824803,4087978⟩,
  ⟨3824747,4087926⟩,
  ⟨3824691,4087874⟩,
  ⟨3824635,4087821⟩,
  ⟨3824579,4087769⟩,
  ⟨3824523,4087716⟩,
  ⟨3824467,4087664⟩,
  ⟨3824410,4087611⟩,
  ⟨3824354,4087559⟩,
  ⟨3824298,4087506⟩,
  ⟨3824242,4087454⟩,
  ⟨3824186,4087401⟩,
  ⟨3824130,4087349⟩,
  ⟨3824074,4087297⟩,
  ⟨3824018,4087244⟩,
  ⟨3823962,4087192⟩,
  ⟨3823906,4087139⟩,
  ⟨3823850,4087087⟩,
  ⟨3823794,4087035⟩,
  ⟨3823738,4086982⟩,
  ⟨3823682,4086930⟩,
  ⟨3823626,4086877⟩
]

theorem screenB592400Block08832_08864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08832 screenB592400Boundary08864 screenB592400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8832 screenB592400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08864_08896 : List CellEndpoint := [
  ⟨3823569,4086825⟩,
  ⟨3823513,4086773⟩,
  ⟨3823457,4086720⟩,
  ⟨3823401,4086668⟩,
  ⟨3823345,4086616⟩,
  ⟨3823289,4086563⟩,
  ⟨3823233,4086511⟩,
  ⟨3823177,4086459⟩,
  ⟨3823121,4086406⟩,
  ⟨3823066,4086354⟩,
  ⟨3823010,4086302⟩,
  ⟨3822954,4086249⟩,
  ⟨3822898,4086197⟩,
  ⟨3822842,4086145⟩,
  ⟨3822786,4086092⟩,
  ⟨3822730,4086040⟩,
  ⟨3822674,4085988⟩,
  ⟨3822618,4085936⟩,
  ⟨3822562,4085883⟩,
  ⟨3822506,4085831⟩,
  ⟨3822450,4085779⟩,
  ⟨3822394,4085726⟩,
  ⟨3822338,4085674⟩,
  ⟨3822282,4085622⟩,
  ⟨3822226,4085570⟩,
  ⟨3822171,4085517⟩,
  ⟨3822115,4085465⟩,
  ⟨3822059,4085413⟩,
  ⟨3822003,4085361⟩,
  ⟨3821947,4085309⟩,
  ⟨3821891,4085256⟩,
  ⟨3821835,4085204⟩
]

theorem screenB592400Block08864_08896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08864 screenB592400Boundary08896 screenB592400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8864 screenB592400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08896_08928 : List CellEndpoint := [
  ⟨3821779,4085152⟩,
  ⟨3821724,4085100⟩,
  ⟨3821668,4085048⟩,
  ⟨3821612,4084995⟩,
  ⟨3821556,4084943⟩,
  ⟨3821500,4084891⟩,
  ⟨3821444,4084839⟩,
  ⟨3821389,4084787⟩,
  ⟨3821333,4084734⟩,
  ⟨3821277,4084682⟩,
  ⟨3821221,4084630⟩,
  ⟨3821165,4084578⟩,
  ⟨3821110,4084526⟩,
  ⟨3821054,4084474⟩,
  ⟨3820998,4084422⟩,
  ⟨3820942,4084370⟩,
  ⟨3820887,4084317⟩,
  ⟨3820831,4084265⟩,
  ⟨3820775,4084213⟩,
  ⟨3820719,4084161⟩,
  ⟨3820664,4084109⟩,
  ⟨3820608,4084057⟩,
  ⟨3820552,4084005⟩,
  ⟨3820496,4083953⟩,
  ⟨3820441,4083901⟩,
  ⟨3820385,4083849⟩,
  ⟨3820329,4083796⟩,
  ⟨3820273,4083744⟩,
  ⟨3820218,4083692⟩,
  ⟨3820162,4083640⟩,
  ⟨3820106,4083588⟩,
  ⟨3820051,4083536⟩
]

theorem screenB592400Block08896_08928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08896 screenB592400Boundary08928 screenB592400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8896 screenB592400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08928_08960 : List CellEndpoint := [
  ⟨3819995,4083484⟩,
  ⟨3819939,4083432⟩,
  ⟨3819884,4083380⟩,
  ⟨3819828,4083328⟩,
  ⟨3819772,4083276⟩,
  ⟨3819717,4083224⟩,
  ⟨3819661,4083172⟩,
  ⟨3819605,4083120⟩,
  ⟨3819550,4083068⟩,
  ⟨3819494,4083016⟩,
  ⟨3819438,4082964⟩,
  ⟨3819383,4082912⟩,
  ⟨3819327,4082860⟩,
  ⟨3819272,4082808⟩,
  ⟨3819216,4082756⟩,
  ⟨3819160,4082704⟩,
  ⟨3819105,4082652⟩,
  ⟨3819049,4082600⟩,
  ⟨3818994,4082548⟩,
  ⟨3818938,4082497⟩,
  ⟨3818882,4082445⟩,
  ⟨3818827,4082393⟩,
  ⟨3818771,4082341⟩,
  ⟨3818716,4082289⟩,
  ⟨3818660,4082237⟩,
  ⟨3818605,4082185⟩,
  ⟨3818549,4082133⟩,
  ⟨3818494,4082081⟩,
  ⟨3818438,4082029⟩,
  ⟨3818382,4081977⟩,
  ⟨3818327,4081926⟩,
  ⟨3818271,4081874⟩
]

theorem screenB592400Block08928_08960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08928 screenB592400Boundary08960 screenB592400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8928 screenB592400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08960_08992 : List CellEndpoint := [
  ⟨3818216,4081822⟩,
  ⟨3818160,4081770⟩,
  ⟨3818105,4081718⟩,
  ⟨3818049,4081666⟩,
  ⟨3817994,4081614⟩,
  ⟨3817938,4081563⟩,
  ⟨3817883,4081511⟩,
  ⟨3817827,4081459⟩,
  ⟨3817772,4081407⟩,
  ⟨3817717,4081355⟩,
  ⟨3817661,4081303⟩,
  ⟨3817606,4081252⟩,
  ⟨3817550,4081200⟩,
  ⟨3817495,4081148⟩,
  ⟨3817439,4081096⟩,
  ⟨3817384,4081044⟩,
  ⟨3817328,4080993⟩,
  ⟨3817273,4080941⟩,
  ⟨3817218,4080889⟩,
  ⟨3817162,4080837⟩,
  ⟨3817107,4080786⟩,
  ⟨3817051,4080734⟩,
  ⟨3816996,4080682⟩,
  ⟨3816940,4080630⟩,
  ⟨3816885,4080579⟩,
  ⟨3816830,4080527⟩,
  ⟨3816774,4080475⟩,
  ⟨3816719,4080423⟩,
  ⟨3816664,4080372⟩,
  ⟨3816608,4080320⟩,
  ⟨3816553,4080268⟩,
  ⟨3816497,4080216⟩
]

theorem screenB592400Block08960_08992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08960 screenB592400Boundary08992 screenB592400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8960 screenB592400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08992_09024 : List CellEndpoint := [
  ⟨3816442,4080165⟩,
  ⟨3816387,4080113⟩,
  ⟨3816331,4080061⟩,
  ⟨3816276,4080010⟩,
  ⟨3816221,4079958⟩,
  ⟨3816165,4079906⟩,
  ⟨3816110,4079855⟩,
  ⟨3816055,4079803⟩,
  ⟨3816000,4079751⟩,
  ⟨3815944,4079700⟩,
  ⟨3815889,4079648⟩,
  ⟨3815834,4079596⟩,
  ⟨3815778,4079545⟩,
  ⟨3815723,4079493⟩,
  ⟨3815668,4079441⟩,
  ⟨3815613,4079390⟩,
  ⟨3815557,4079338⟩,
  ⟨3815502,4079287⟩,
  ⟨3815447,4079235⟩,
  ⟨3815391,4079183⟩,
  ⟨3815336,4079132⟩,
  ⟨3815281,4079080⟩,
  ⟨3815226,4079029⟩,
  ⟨3815171,4078977⟩,
  ⟨3815115,4078925⟩,
  ⟨3815060,4078874⟩,
  ⟨3815005,4078822⟩,
  ⟨3814950,4078771⟩,
  ⟨3814894,4078719⟩,
  ⟨3814839,4078668⟩,
  ⟨3814784,4078616⟩,
  ⟨3814729,4078565⟩
]

theorem screenB592400Block08992_09024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08992 screenB592400Boundary09024 screenB592400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8992 screenB592400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09024_09056 : List CellEndpoint := [
  ⟨3814674,4078513⟩,
  ⟨3814619,4078461⟩,
  ⟨3814563,4078410⟩,
  ⟨3814508,4078358⟩,
  ⟨3814453,4078307⟩,
  ⟨3814398,4078255⟩,
  ⟨3814343,4078204⟩,
  ⟨3814288,4078152⟩,
  ⟨3814232,4078101⟩,
  ⟨3814177,4078049⟩,
  ⟨3814122,4077998⟩,
  ⟨3814067,4077946⟩,
  ⟨3814012,4077895⟩,
  ⟨3813957,4077843⟩,
  ⟨3813902,4077792⟩,
  ⟨3813847,4077741⟩,
  ⟨3813791,4077689⟩,
  ⟨3813736,4077638⟩,
  ⟨3813681,4077586⟩,
  ⟨3813626,4077535⟩,
  ⟨3813571,4077483⟩,
  ⟨3813516,4077432⟩,
  ⟨3813461,4077380⟩,
  ⟨3813406,4077329⟩,
  ⟨3813351,4077278⟩,
  ⟨3813296,4077226⟩,
  ⟨3813241,4077175⟩,
  ⟨3813186,4077123⟩,
  ⟨3813131,4077072⟩,
  ⟨3813076,4077021⟩,
  ⟨3813021,4076969⟩,
  ⟨3812966,4076918⟩
]

theorem screenB592400Block09024_09056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09024 screenB592400Boundary09056 screenB592400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9024 screenB592400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09056_09088 : List CellEndpoint := [
  ⟨3812910,4076866⟩,
  ⟨3812855,4076815⟩,
  ⟨3812800,4076764⟩,
  ⟨3812745,4076712⟩,
  ⟨3812690,4076661⟩,
  ⟨3812635,4076610⟩,
  ⟨3812580,4076558⟩,
  ⟨3812525,4076507⟩,
  ⟨3812470,4076456⟩,
  ⟨3812416,4076404⟩,
  ⟨3812361,4076353⟩,
  ⟨3812306,4076302⟩,
  ⟨3812251,4076250⟩,
  ⟨3812196,4076199⟩,
  ⟨3812141,4076148⟩,
  ⟨3812086,4076096⟩,
  ⟨3812031,4076045⟩,
  ⟨3811976,4075994⟩,
  ⟨3811921,4075943⟩,
  ⟨3811866,4075891⟩,
  ⟨3811811,4075840⟩,
  ⟨3811756,4075789⟩,
  ⟨3811701,4075737⟩,
  ⟨3811646,4075686⟩,
  ⟨3811592,4075635⟩,
  ⟨3811537,4075584⟩,
  ⟨3811482,4075532⟩,
  ⟨3811427,4075481⟩,
  ⟨3811372,4075430⟩,
  ⟨3811317,4075379⟩,
  ⟨3811262,4075328⟩,
  ⟨3811207,4075276⟩
]

theorem screenB592400Block09056_09088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09056 screenB592400Boundary09088 screenB592400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9056 screenB592400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09088_09120 : List CellEndpoint := [
  ⟨3811153,4075225⟩,
  ⟨3811098,4075174⟩,
  ⟨3811043,4075123⟩,
  ⟨3810988,4075072⟩,
  ⟨3810933,4075020⟩,
  ⟨3810878,4074969⟩,
  ⟨3810823,4074918⟩,
  ⟨3810769,4074867⟩,
  ⟨3810714,4074816⟩,
  ⟨3810659,4074764⟩,
  ⟨3810604,4074713⟩,
  ⟨3810549,4074662⟩,
  ⟨3810495,4074611⟩,
  ⟨3810440,4074560⟩,
  ⟨3810385,4074509⟩,
  ⟨3810330,4074458⟩,
  ⟨3810275,4074406⟩,
  ⟨3810221,4074355⟩,
  ⟨3810166,4074304⟩,
  ⟨3810111,4074253⟩,
  ⟨3810056,4074202⟩,
  ⟨3810002,4074151⟩,
  ⟨3809947,4074100⟩,
  ⟨3809892,4074049⟩,
  ⟨3809837,4073998⟩,
  ⟨3809783,4073946⟩,
  ⟨3809728,4073895⟩,
  ⟨3809673,4073844⟩,
  ⟨3809619,4073793⟩,
  ⟨3809564,4073742⟩,
  ⟨3809509,4073691⟩,
  ⟨3809454,4073640⟩
]

theorem screenB592400Block09088_09120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09088 screenB592400Boundary09120 screenB592400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9088 screenB592400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09120_09152 : List CellEndpoint := [
  ⟨3809400,4073589⟩,
  ⟨3809345,4073538⟩,
  ⟨3809290,4073487⟩,
  ⟨3809236,4073436⟩,
  ⟨3809181,4073385⟩,
  ⟨3809126,4073334⟩,
  ⟨3809072,4073283⟩,
  ⟨3809017,4073232⟩,
  ⟨3808962,4073181⟩,
  ⟨3808908,4073130⟩,
  ⟨3808853,4073079⟩,
  ⟨3808798,4073028⟩,
  ⟨3808744,4072977⟩,
  ⟨3808689,4072926⟩,
  ⟨3808635,4072875⟩,
  ⟨3808580,4072824⟩,
  ⟨3808525,4072773⟩,
  ⟨3808471,4072722⟩,
  ⟨3808416,4072671⟩,
  ⟨3808361,4072620⟩,
  ⟨3808307,4072569⟩,
  ⟨3808252,4072518⟩,
  ⟨3808198,4072467⟩,
  ⟨3808143,4072416⟩,
  ⟨3808089,4072365⟩,
  ⟨3808034,4072314⟩,
  ⟨3807979,4072263⟩,
  ⟨3807925,4072212⟩,
  ⟨3807870,4072162⟩,
  ⟨3807816,4072111⟩,
  ⟨3807761,4072060⟩,
  ⟨3807707,4072009⟩
]

theorem screenB592400Block09120_09152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09120 screenB592400Boundary09152 screenB592400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9120 screenB592400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09152_09184 : List CellEndpoint := [
  ⟨3807652,4071958⟩,
  ⟨3807598,4071907⟩,
  ⟨3807543,4071856⟩,
  ⟨3807489,4071805⟩,
  ⟨3807434,4071754⟩,
  ⟨3807380,4071704⟩,
  ⟨3807325,4071653⟩,
  ⟨3807271,4071602⟩,
  ⟨3807216,4071551⟩,
  ⟨3807162,4071500⟩,
  ⟨3807107,4071449⟩,
  ⟨3807053,4071398⟩,
  ⟨3806998,4071348⟩,
  ⟨3806944,4071297⟩,
  ⟨3806889,4071246⟩,
  ⟨3806835,4071195⟩,
  ⟨3806780,4071144⟩,
  ⟨3806726,4071094⟩,
  ⟨3806671,4071043⟩,
  ⟨3806617,4070992⟩,
  ⟨3806562,4070941⟩,
  ⟨3806508,4070890⟩,
  ⟨3806454,4070840⟩,
  ⟨3806399,4070789⟩,
  ⟨3806345,4070738⟩,
  ⟨3806290,4070687⟩,
  ⟨3806236,4070637⟩,
  ⟨3806182,4070586⟩,
  ⟨3806127,4070535⟩,
  ⟨3806073,4070484⟩,
  ⟨3806018,4070434⟩,
  ⟨3805964,4070383⟩
]

theorem screenB592400Block09152_09184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09152 screenB592400Boundary09184 screenB592400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9152 screenB592400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows09184_09216 : List CellEndpoint := [
  ⟨3805910,4070332⟩,
  ⟨3805855,4070281⟩,
  ⟨3805801,4070231⟩,
  ⟨3805747,4070180⟩,
  ⟨3805692,4070129⟩,
  ⟨3805638,4070078⟩,
  ⟨3805583,4070028⟩,
  ⟨3805529,4069977⟩,
  ⟨3805475,4069926⟩,
  ⟨3805420,4069876⟩,
  ⟨3805366,4069825⟩,
  ⟨3805312,4069774⟩,
  ⟨3805257,4069724⟩,
  ⟨3805203,4069673⟩,
  ⟨3805149,4069622⟩,
  ⟨3805095,4069572⟩,
  ⟨3805040,4069521⟩,
  ⟨3804986,4069470⟩,
  ⟨3804932,4069420⟩,
  ⟨3804877,4069369⟩,
  ⟨3804823,4069318⟩,
  ⟨3804769,4069268⟩,
  ⟨3804715,4069217⟩,
  ⟨3804660,4069167⟩,
  ⟨3804606,4069116⟩,
  ⟨3804552,4069065⟩,
  ⟨3804498,4069015⟩,
  ⟨3804443,4068964⟩,
  ⟨3804389,4068914⟩,
  ⟨3804335,4068863⟩,
  ⟨3804281,4068812⟩,
  ⟨3804226,4068762⟩
]

theorem screenB592400Block09184_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09184 screenB592400Boundary09216 screenB592400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 9184 screenB592400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08192_08256 : List CellEndpoint := screenB592400Rows08192_08224++screenB592400Rows08224_08256
theorem screenB592400Block08192_08256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary08256 screenB592400Rows08192_08256 :=
  screenB592400Block08192_08224.append screenB592400Block08224_08256

def screenB592400Rows08256_08320 : List CellEndpoint := screenB592400Rows08256_08288++screenB592400Rows08288_08320
theorem screenB592400Block08256_08320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08256 screenB592400Boundary08320 screenB592400Rows08256_08320 :=
  screenB592400Block08256_08288.append screenB592400Block08288_08320

def screenB592400Rows08192_08320 : List CellEndpoint := screenB592400Rows08192_08256++screenB592400Rows08256_08320
theorem screenB592400Block08192_08320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary08320 screenB592400Rows08192_08320 :=
  screenB592400Block08192_08256.append screenB592400Block08256_08320

def screenB592400Rows08320_08384 : List CellEndpoint := screenB592400Rows08320_08352++screenB592400Rows08352_08384
theorem screenB592400Block08320_08384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08320 screenB592400Boundary08384 screenB592400Rows08320_08384 :=
  screenB592400Block08320_08352.append screenB592400Block08352_08384

def screenB592400Rows08384_08448 : List CellEndpoint := screenB592400Rows08384_08416++screenB592400Rows08416_08448
theorem screenB592400Block08384_08448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08384 screenB592400Boundary08448 screenB592400Rows08384_08448 :=
  screenB592400Block08384_08416.append screenB592400Block08416_08448

def screenB592400Rows08320_08448 : List CellEndpoint := screenB592400Rows08320_08384++screenB592400Rows08384_08448
theorem screenB592400Block08320_08448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08320 screenB592400Boundary08448 screenB592400Rows08320_08448 :=
  screenB592400Block08320_08384.append screenB592400Block08384_08448

def screenB592400Rows08192_08448 : List CellEndpoint := screenB592400Rows08192_08320++screenB592400Rows08320_08448
theorem screenB592400Block08192_08448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary08448 screenB592400Rows08192_08448 :=
  screenB592400Block08192_08320.append screenB592400Block08320_08448

def screenB592400Rows08448_08512 : List CellEndpoint := screenB592400Rows08448_08480++screenB592400Rows08480_08512
theorem screenB592400Block08448_08512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08448 screenB592400Boundary08512 screenB592400Rows08448_08512 :=
  screenB592400Block08448_08480.append screenB592400Block08480_08512

def screenB592400Rows08512_08576 : List CellEndpoint := screenB592400Rows08512_08544++screenB592400Rows08544_08576
theorem screenB592400Block08512_08576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08512 screenB592400Boundary08576 screenB592400Rows08512_08576 :=
  screenB592400Block08512_08544.append screenB592400Block08544_08576

def screenB592400Rows08448_08576 : List CellEndpoint := screenB592400Rows08448_08512++screenB592400Rows08512_08576
theorem screenB592400Block08448_08576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08448 screenB592400Boundary08576 screenB592400Rows08448_08576 :=
  screenB592400Block08448_08512.append screenB592400Block08512_08576

def screenB592400Rows08576_08640 : List CellEndpoint := screenB592400Rows08576_08608++screenB592400Rows08608_08640
theorem screenB592400Block08576_08640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08576 screenB592400Boundary08640 screenB592400Rows08576_08640 :=
  screenB592400Block08576_08608.append screenB592400Block08608_08640

def screenB592400Rows08640_08704 : List CellEndpoint := screenB592400Rows08640_08672++screenB592400Rows08672_08704
theorem screenB592400Block08640_08704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08640 screenB592400Boundary08704 screenB592400Rows08640_08704 :=
  screenB592400Block08640_08672.append screenB592400Block08672_08704

def screenB592400Rows08576_08704 : List CellEndpoint := screenB592400Rows08576_08640++screenB592400Rows08640_08704
theorem screenB592400Block08576_08704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08576 screenB592400Boundary08704 screenB592400Rows08576_08704 :=
  screenB592400Block08576_08640.append screenB592400Block08640_08704

def screenB592400Rows08448_08704 : List CellEndpoint := screenB592400Rows08448_08576++screenB592400Rows08576_08704
theorem screenB592400Block08448_08704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08448 screenB592400Boundary08704 screenB592400Rows08448_08704 :=
  screenB592400Block08448_08576.append screenB592400Block08576_08704

def screenB592400Rows08192_08704 : List CellEndpoint := screenB592400Rows08192_08448++screenB592400Rows08448_08704
theorem screenB592400Block08192_08704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary08704 screenB592400Rows08192_08704 :=
  screenB592400Block08192_08448.append screenB592400Block08448_08704

def screenB592400Rows08704_08768 : List CellEndpoint := screenB592400Rows08704_08736++screenB592400Rows08736_08768
theorem screenB592400Block08704_08768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08704 screenB592400Boundary08768 screenB592400Rows08704_08768 :=
  screenB592400Block08704_08736.append screenB592400Block08736_08768

def screenB592400Rows08768_08832 : List CellEndpoint := screenB592400Rows08768_08800++screenB592400Rows08800_08832
theorem screenB592400Block08768_08832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08768 screenB592400Boundary08832 screenB592400Rows08768_08832 :=
  screenB592400Block08768_08800.append screenB592400Block08800_08832

def screenB592400Rows08704_08832 : List CellEndpoint := screenB592400Rows08704_08768++screenB592400Rows08768_08832
theorem screenB592400Block08704_08832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08704 screenB592400Boundary08832 screenB592400Rows08704_08832 :=
  screenB592400Block08704_08768.append screenB592400Block08768_08832

def screenB592400Rows08832_08896 : List CellEndpoint := screenB592400Rows08832_08864++screenB592400Rows08864_08896
theorem screenB592400Block08832_08896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08832 screenB592400Boundary08896 screenB592400Rows08832_08896 :=
  screenB592400Block08832_08864.append screenB592400Block08864_08896

def screenB592400Rows08896_08960 : List CellEndpoint := screenB592400Rows08896_08928++screenB592400Rows08928_08960
theorem screenB592400Block08896_08960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08896 screenB592400Boundary08960 screenB592400Rows08896_08960 :=
  screenB592400Block08896_08928.append screenB592400Block08928_08960

def screenB592400Rows08832_08960 : List CellEndpoint := screenB592400Rows08832_08896++screenB592400Rows08896_08960
theorem screenB592400Block08832_08960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08832 screenB592400Boundary08960 screenB592400Rows08832_08960 :=
  screenB592400Block08832_08896.append screenB592400Block08896_08960

def screenB592400Rows08704_08960 : List CellEndpoint := screenB592400Rows08704_08832++screenB592400Rows08832_08960
theorem screenB592400Block08704_08960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08704 screenB592400Boundary08960 screenB592400Rows08704_08960 :=
  screenB592400Block08704_08832.append screenB592400Block08832_08960

def screenB592400Rows08960_09024 : List CellEndpoint := screenB592400Rows08960_08992++screenB592400Rows08992_09024
theorem screenB592400Block08960_09024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08960 screenB592400Boundary09024 screenB592400Rows08960_09024 :=
  screenB592400Block08960_08992.append screenB592400Block08992_09024

def screenB592400Rows09024_09088 : List CellEndpoint := screenB592400Rows09024_09056++screenB592400Rows09056_09088
theorem screenB592400Block09024_09088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09024 screenB592400Boundary09088 screenB592400Rows09024_09088 :=
  screenB592400Block09024_09056.append screenB592400Block09056_09088

def screenB592400Rows08960_09088 : List CellEndpoint := screenB592400Rows08960_09024++screenB592400Rows09024_09088
theorem screenB592400Block08960_09088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08960 screenB592400Boundary09088 screenB592400Rows08960_09088 :=
  screenB592400Block08960_09024.append screenB592400Block09024_09088

def screenB592400Rows09088_09152 : List CellEndpoint := screenB592400Rows09088_09120++screenB592400Rows09120_09152
theorem screenB592400Block09088_09152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09088 screenB592400Boundary09152 screenB592400Rows09088_09152 :=
  screenB592400Block09088_09120.append screenB592400Block09120_09152

def screenB592400Rows09152_09216 : List CellEndpoint := screenB592400Rows09152_09184++screenB592400Rows09184_09216
theorem screenB592400Block09152_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09152 screenB592400Boundary09216 screenB592400Rows09152_09216 :=
  screenB592400Block09152_09184.append screenB592400Block09184_09216

def screenB592400Rows09088_09216 : List CellEndpoint := screenB592400Rows09088_09152++screenB592400Rows09152_09216
theorem screenB592400Block09088_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary09088 screenB592400Boundary09216 screenB592400Rows09088_09216 :=
  screenB592400Block09088_09152.append screenB592400Block09152_09216

def screenB592400Rows08960_09216 : List CellEndpoint := screenB592400Rows08960_09088++screenB592400Rows09088_09216
theorem screenB592400Block08960_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08960 screenB592400Boundary09216 screenB592400Rows08960_09216 :=
  screenB592400Block08960_09088.append screenB592400Block09088_09216

def screenB592400Rows08704_09216 : List CellEndpoint := screenB592400Rows08704_08960++screenB592400Rows08960_09216
theorem screenB592400Block08704_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08704 screenB592400Boundary09216 screenB592400Rows08704_09216 :=
  screenB592400Block08704_08960.append screenB592400Block08960_09216

def screenB592400Rows08192_09216 : List CellEndpoint := screenB592400Rows08192_08704++screenB592400Rows08704_09216
theorem screenB592400Block08192_09216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary09216 screenB592400Rows08192_09216 :=
  screenB592400Block08192_08704.append screenB592400Block08704_09216

end V8.RealModel.ScreenGrid
