import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows08192_08224 : List CellEndpoint := [
  ⟨3850542,4112076⟩,
  ⟨3850482,4112020⟩,
  ⟨3850422,4111963⟩,
  ⟨3850362,4111907⟩,
  ⟨3850301,4111851⟩,
  ⟨3850241,4111794⟩,
  ⟨3850181,4111738⟩,
  ⟨3850121,4111682⟩,
  ⟨3850061,4111625⟩,
  ⟨3850001,4111569⟩,
  ⟨3849941,4111513⟩,
  ⟨3849881,4111456⟩,
  ⟨3849821,4111400⟩,
  ⟨3849761,4111344⟩,
  ⟨3849701,4111288⟩,
  ⟨3849641,4111231⟩,
  ⟨3849581,4111175⟩,
  ⟨3849521,4111119⟩,
  ⟨3849461,4111063⟩,
  ⟨3849401,4111006⟩,
  ⟨3849341,4110950⟩,
  ⟨3849281,4110894⟩,
  ⟨3849221,4110838⟩,
  ⟨3849161,4110781⟩,
  ⟨3849101,4110725⟩,
  ⟨3849041,4110669⟩,
  ⟨3848981,4110613⟩,
  ⟨3848921,4110557⟩,
  ⟨3848861,4110500⟩,
  ⟨3848801,4110444⟩,
  ⟨3848741,4110388⟩,
  ⟨3848681,4110332⟩
]

theorem screenB564600Block08192_08224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary08224 screenB564600Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8192 screenB564600Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08224_08256 : List CellEndpoint := [
  ⟨3848621,4110276⟩,
  ⟨3848561,4110220⟩,
  ⟨3848501,4110164⟩,
  ⟨3848441,4110107⟩,
  ⟨3848382,4110051⟩,
  ⟨3848322,4109995⟩,
  ⟨3848262,4109939⟩,
  ⟨3848202,4109883⟩,
  ⟨3848142,4109827⟩,
  ⟨3848082,4109771⟩,
  ⟨3848022,4109715⟩,
  ⟨3847963,4109658⟩,
  ⟨3847903,4109602⟩,
  ⟨3847843,4109546⟩,
  ⟨3847783,4109490⟩,
  ⟨3847723,4109434⟩,
  ⟨3847663,4109378⟩,
  ⟨3847604,4109322⟩,
  ⟨3847544,4109266⟩,
  ⟨3847484,4109210⟩,
  ⟨3847424,4109154⟩,
  ⟨3847364,4109098⟩,
  ⟨3847305,4109042⟩,
  ⟨3847245,4108986⟩,
  ⟨3847185,4108930⟩,
  ⟨3847125,4108874⟩,
  ⟨3847066,4108818⟩,
  ⟨3847006,4108762⟩,
  ⟨3846946,4108706⟩,
  ⟨3846886,4108650⟩,
  ⟨3846827,4108594⟩,
  ⟨3846767,4108538⟩
]

theorem screenB564600Block08224_08256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08224 screenB564600Boundary08256 screenB564600Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8224 screenB564600Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08256_08288 : List CellEndpoint := [
  ⟨3846707,4108482⟩,
  ⟨3846647,4108426⟩,
  ⟨3846588,4108370⟩,
  ⟨3846528,4108314⟩,
  ⟨3846468,4108258⟩,
  ⟨3846409,4108202⟩,
  ⟨3846349,4108146⟩,
  ⟨3846289,4108090⟩,
  ⟨3846230,4108035⟩,
  ⟨3846170,4107979⟩,
  ⟨3846110,4107923⟩,
  ⟨3846051,4107867⟩,
  ⟨3845991,4107811⟩,
  ⟨3845931,4107755⟩,
  ⟨3845872,4107699⟩,
  ⟨3845812,4107643⟩,
  ⟨3845752,4107587⟩,
  ⟨3845693,4107532⟩,
  ⟨3845633,4107476⟩,
  ⟨3845574,4107420⟩,
  ⟨3845514,4107364⟩,
  ⟨3845454,4107308⟩,
  ⟨3845395,4107252⟩,
  ⟨3845335,4107197⟩,
  ⟨3845276,4107141⟩,
  ⟨3845216,4107085⟩,
  ⟨3845157,4107029⟩,
  ⟨3845097,4106973⟩,
  ⟨3845038,4106918⟩,
  ⟨3844978,4106862⟩,
  ⟨3844918,4106806⟩,
  ⟨3844859,4106750⟩
]

theorem screenB564600Block08256_08288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08256 screenB564600Boundary08288 screenB564600Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8256 screenB564600Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08288_08320 : List CellEndpoint := [
  ⟨3844799,4106694⟩,
  ⟨3844740,4106639⟩,
  ⟨3844680,4106583⟩,
  ⟨3844621,4106527⟩,
  ⟨3844561,4106471⟩,
  ⟨3844502,4106416⟩,
  ⟨3844442,4106360⟩,
  ⟨3844383,4106304⟩,
  ⟨3844323,4106249⟩,
  ⟨3844264,4106193⟩,
  ⟨3844204,4106137⟩,
  ⟨3844145,4106081⟩,
  ⟨3844085,4106026⟩,
  ⟨3844026,4105970⟩,
  ⟨3843967,4105914⟩,
  ⟨3843907,4105859⟩,
  ⟨3843848,4105803⟩,
  ⟨3843788,4105747⟩,
  ⟨3843729,4105692⟩,
  ⟨3843669,4105636⟩,
  ⟨3843610,4105580⟩,
  ⟨3843551,4105525⟩,
  ⟨3843491,4105469⟩,
  ⟨3843432,4105414⟩,
  ⟨3843372,4105358⟩,
  ⟨3843313,4105302⟩,
  ⟨3843254,4105247⟩,
  ⟨3843194,4105191⟩,
  ⟨3843135,4105135⟩,
  ⟨3843076,4105080⟩,
  ⟨3843016,4105024⟩,
  ⟨3842957,4104969⟩
]

theorem screenB564600Block08288_08320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08288 screenB564600Boundary08320 screenB564600Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8288 screenB564600Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08320_08352 : List CellEndpoint := [
  ⟨3842898,4104913⟩,
  ⟨3842838,4104858⟩,
  ⟨3842779,4104802⟩,
  ⟨3842720,4104746⟩,
  ⟨3842660,4104691⟩,
  ⟨3842601,4104635⟩,
  ⟨3842542,4104580⟩,
  ⟨3842482,4104524⟩,
  ⟨3842423,4104469⟩,
  ⟨3842364,4104413⟩,
  ⟨3842305,4104358⟩,
  ⟨3842245,4104302⟩,
  ⟨3842186,4104247⟩,
  ⟨3842127,4104191⟩,
  ⟨3842068,4104136⟩,
  ⟨3842008,4104080⟩,
  ⟨3841949,4104025⟩,
  ⟨3841890,4103969⟩,
  ⟨3841831,4103914⟩,
  ⟨3841771,4103858⟩,
  ⟨3841712,4103803⟩,
  ⟨3841653,4103747⟩,
  ⟨3841594,4103692⟩,
  ⟨3841535,4103637⟩,
  ⟨3841475,4103581⟩,
  ⟨3841416,4103526⟩,
  ⟨3841357,4103470⟩,
  ⟨3841298,4103415⟩,
  ⟨3841239,4103360⟩,
  ⟨3841180,4103304⟩,
  ⟨3841120,4103249⟩,
  ⟨3841061,4103193⟩
]

theorem screenB564600Block08320_08352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08320 screenB564600Boundary08352 screenB564600Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8320 screenB564600Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08352_08384 : List CellEndpoint := [
  ⟨3841002,4103138⟩,
  ⟨3840943,4103083⟩,
  ⟨3840884,4103027⟩,
  ⟨3840825,4102972⟩,
  ⟨3840766,4102916⟩,
  ⟨3840707,4102861⟩,
  ⟨3840647,4102806⟩,
  ⟨3840588,4102750⟩,
  ⟨3840529,4102695⟩,
  ⟨3840470,4102640⟩,
  ⟨3840411,4102584⟩,
  ⟨3840352,4102529⟩,
  ⟨3840293,4102474⟩,
  ⟨3840234,4102419⟩,
  ⟨3840175,4102363⟩,
  ⟨3840116,4102308⟩,
  ⟨3840057,4102253⟩,
  ⟨3839998,4102197⟩,
  ⟨3839939,4102142⟩,
  ⟨3839880,4102087⟩,
  ⟨3839821,4102032⟩,
  ⟨3839762,4101976⟩,
  ⟨3839703,4101921⟩,
  ⟨3839644,4101866⟩,
  ⟨3839585,4101811⟩,
  ⟨3839526,4101755⟩,
  ⟨3839467,4101700⟩,
  ⟨3839408,4101645⟩,
  ⟨3839349,4101590⟩,
  ⟨3839290,4101534⟩,
  ⟨3839231,4101479⟩,
  ⟨3839172,4101424⟩
]

theorem screenB564600Block08352_08384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08352 screenB564600Boundary08384 screenB564600Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8352 screenB564600Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08384_08416 : List CellEndpoint := [
  ⟨3839113,4101369⟩,
  ⟨3839054,4101314⟩,
  ⟨3838995,4101258⟩,
  ⟨3838936,4101203⟩,
  ⟨3838877,4101148⟩,
  ⟨3838818,4101093⟩,
  ⟨3838760,4101038⟩,
  ⟨3838701,4100983⟩,
  ⟨3838642,4100927⟩,
  ⟨3838583,4100872⟩,
  ⟨3838524,4100817⟩,
  ⟨3838465,4100762⟩,
  ⟨3838406,4100707⟩,
  ⟨3838347,4100652⟩,
  ⟨3838289,4100597⟩,
  ⟨3838230,4100542⟩,
  ⟨3838171,4100487⟩,
  ⟨3838112,4100431⟩,
  ⟨3838053,4100376⟩,
  ⟨3837994,4100321⟩,
  ⟨3837935,4100266⟩,
  ⟨3837877,4100211⟩,
  ⟨3837818,4100156⟩,
  ⟨3837759,4100101⟩,
  ⟨3837700,4100046⟩,
  ⟨3837641,4099991⟩,
  ⟨3837583,4099936⟩,
  ⟨3837524,4099881⟩,
  ⟨3837465,4099826⟩,
  ⟨3837406,4099771⟩,
  ⟨3837347,4099716⟩,
  ⟨3837289,4099661⟩
]

theorem screenB564600Block08384_08416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08384 screenB564600Boundary08416 screenB564600Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8384 screenB564600Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08416_08448 : List CellEndpoint := [
  ⟨3837230,4099606⟩,
  ⟨3837171,4099551⟩,
  ⟨3837112,4099496⟩,
  ⟨3837054,4099441⟩,
  ⟨3836995,4099386⟩,
  ⟨3836936,4099331⟩,
  ⟨3836877,4099276⟩,
  ⟨3836819,4099221⟩,
  ⟨3836760,4099166⟩,
  ⟨3836701,4099111⟩,
  ⟨3836643,4099056⟩,
  ⟨3836584,4099001⟩,
  ⟨3836525,4098946⟩,
  ⟨3836467,4098891⟩,
  ⟨3836408,4098836⟩,
  ⟨3836349,4098781⟩,
  ⟨3836291,4098726⟩,
  ⟨3836232,4098672⟩,
  ⟨3836173,4098617⟩,
  ⟨3836115,4098562⟩,
  ⟨3836056,4098507⟩,
  ⟨3835997,4098452⟩,
  ⟨3835939,4098397⟩,
  ⟨3835880,4098342⟩,
  ⟨3835821,4098287⟩,
  ⟨3835763,4098233⟩,
  ⟨3835704,4098178⟩,
  ⟨3835646,4098123⟩,
  ⟨3835587,4098068⟩,
  ⟨3835528,4098013⟩,
  ⟨3835470,4097958⟩,
  ⟨3835411,4097904⟩
]

theorem screenB564600Block08416_08448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08416 screenB564600Boundary08448 screenB564600Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8416 screenB564600Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08448_08480 : List CellEndpoint := [
  ⟨3835353,4097849⟩,
  ⟨3835294,4097794⟩,
  ⟨3835236,4097739⟩,
  ⟨3835177,4097684⟩,
  ⟨3835118,4097629⟩,
  ⟨3835060,4097575⟩,
  ⟨3835001,4097520⟩,
  ⟨3834943,4097465⟩,
  ⟨3834884,4097410⟩,
  ⟨3834826,4097356⟩,
  ⟨3834767,4097301⟩,
  ⟨3834709,4097246⟩,
  ⟨3834650,4097191⟩,
  ⟨3834592,4097137⟩,
  ⟨3834533,4097082⟩,
  ⟨3834475,4097027⟩,
  ⟨3834416,4096972⟩,
  ⟨3834358,4096918⟩,
  ⟨3834299,4096863⟩,
  ⟨3834241,4096808⟩,
  ⟨3834183,4096754⟩,
  ⟨3834124,4096699⟩,
  ⟨3834066,4096644⟩,
  ⟨3834007,4096590⟩,
  ⟨3833949,4096535⟩,
  ⟨3833890,4096480⟩,
  ⟨3833832,4096425⟩,
  ⟨3833774,4096371⟩,
  ⟨3833715,4096316⟩,
  ⟨3833657,4096262⟩,
  ⟨3833598,4096207⟩,
  ⟨3833540,4096152⟩
]

theorem screenB564600Block08448_08480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08448 screenB564600Boundary08480 screenB564600Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8448 screenB564600Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08480_08512 : List CellEndpoint := [
  ⟨3833482,4096098⟩,
  ⟨3833423,4096043⟩,
  ⟨3833365,4095988⟩,
  ⟨3833307,4095934⟩,
  ⟨3833248,4095879⟩,
  ⟨3833190,4095825⟩,
  ⟨3833132,4095770⟩,
  ⟨3833073,4095715⟩,
  ⟨3833015,4095661⟩,
  ⟨3832957,4095606⟩,
  ⟨3832898,4095552⟩,
  ⟨3832840,4095497⟩,
  ⟨3832782,4095442⟩,
  ⟨3832723,4095388⟩,
  ⟨3832665,4095333⟩,
  ⟨3832607,4095279⟩,
  ⟨3832549,4095224⟩,
  ⟨3832490,4095170⟩,
  ⟨3832432,4095115⟩,
  ⟨3832374,4095061⟩,
  ⟨3832315,4095006⟩,
  ⟨3832257,4094952⟩,
  ⟨3832199,4094897⟩,
  ⟨3832141,4094843⟩,
  ⟨3832083,4094788⟩,
  ⟨3832024,4094734⟩,
  ⟨3831966,4094679⟩,
  ⟨3831908,4094625⟩,
  ⟨3831850,4094570⟩,
  ⟨3831791,4094516⟩,
  ⟨3831733,4094461⟩,
  ⟨3831675,4094407⟩
]

theorem screenB564600Block08480_08512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08480 screenB564600Boundary08512 screenB564600Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8480 screenB564600Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08512_08544 : List CellEndpoint := [
  ⟨3831617,4094352⟩,
  ⟨3831559,4094298⟩,
  ⟨3831500,4094244⟩,
  ⟨3831442,4094189⟩,
  ⟨3831384,4094135⟩,
  ⟨3831326,4094080⟩,
  ⟨3831268,4094026⟩,
  ⟨3831210,4093971⟩,
  ⟨3831152,4093917⟩,
  ⟨3831093,4093863⟩,
  ⟨3831035,4093808⟩,
  ⟨3830977,4093754⟩,
  ⟨3830919,4093700⟩,
  ⟨3830861,4093645⟩,
  ⟨3830803,4093591⟩,
  ⟨3830745,4093536⟩,
  ⟨3830687,4093482⟩,
  ⟨3830628,4093428⟩,
  ⟨3830570,4093373⟩,
  ⟨3830512,4093319⟩,
  ⟨3830454,4093265⟩,
  ⟨3830396,4093210⟩,
  ⟨3830338,4093156⟩,
  ⟨3830280,4093102⟩,
  ⟨3830222,4093047⟩,
  ⟨3830164,4092993⟩,
  ⟨3830106,4092939⟩,
  ⟨3830048,4092885⟩,
  ⟨3829990,4092830⟩,
  ⟨3829932,4092776⟩,
  ⟨3829874,4092722⟩,
  ⟨3829816,4092667⟩
]

theorem screenB564600Block08512_08544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08512 screenB564600Boundary08544 screenB564600Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8512 screenB564600Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08544_08576 : List CellEndpoint := [
  ⟨3829758,4092613⟩,
  ⟨3829700,4092559⟩,
  ⟨3829642,4092505⟩,
  ⟨3829584,4092450⟩,
  ⟨3829526,4092396⟩,
  ⟨3829468,4092342⟩,
  ⟨3829410,4092288⟩,
  ⟨3829352,4092233⟩,
  ⟨3829294,4092179⟩,
  ⟨3829236,4092125⟩,
  ⟨3829178,4092071⟩,
  ⟨3829120,4092017⟩,
  ⟨3829062,4091962⟩,
  ⟨3829004,4091908⟩,
  ⟨3828946,4091854⟩,
  ⟨3828888,4091800⟩,
  ⟨3828830,4091746⟩,
  ⟨3828772,4091692⟩,
  ⟨3828714,4091637⟩,
  ⟨3828656,4091583⟩,
  ⟨3828599,4091529⟩,
  ⟨3828541,4091475⟩,
  ⟨3828483,4091421⟩,
  ⟨3828425,4091367⟩,
  ⟨3828367,4091313⟩,
  ⟨3828309,4091258⟩,
  ⟨3828251,4091204⟩,
  ⟨3828193,4091150⟩,
  ⟨3828136,4091096⟩,
  ⟨3828078,4091042⟩,
  ⟨3828020,4090988⟩,
  ⟨3827962,4090934⟩
]

theorem screenB564600Block08544_08576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08544 screenB564600Boundary08576 screenB564600Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8544 screenB564600Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08576_08608 : List CellEndpoint := [
  ⟨3827904,4090880⟩,
  ⟨3827846,4090826⟩,
  ⟨3827789,4090772⟩,
  ⟨3827731,4090717⟩,
  ⟨3827673,4090663⟩,
  ⟨3827615,4090609⟩,
  ⟨3827557,4090555⟩,
  ⟨3827500,4090501⟩,
  ⟨3827442,4090447⟩,
  ⟨3827384,4090393⟩,
  ⟨3827326,4090339⟩,
  ⟨3827269,4090285⟩,
  ⟨3827211,4090231⟩,
  ⟨3827153,4090177⟩,
  ⟨3827095,4090123⟩,
  ⟨3827038,4090069⟩,
  ⟨3826980,4090015⟩,
  ⟨3826922,4089961⟩,
  ⟨3826864,4089907⟩,
  ⟨3826807,4089853⟩,
  ⟨3826749,4089799⟩,
  ⟨3826691,4089745⟩,
  ⟨3826634,4089691⟩,
  ⟨3826576,4089637⟩,
  ⟨3826518,4089583⟩,
  ⟨3826460,4089529⟩,
  ⟨3826403,4089476⟩,
  ⟨3826345,4089422⟩,
  ⟨3826287,4089368⟩,
  ⟨3826230,4089314⟩,
  ⟨3826172,4089260⟩,
  ⟨3826115,4089206⟩
]

theorem screenB564600Block08576_08608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08576 screenB564600Boundary08608 screenB564600Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8576 screenB564600Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08608_08640 : List CellEndpoint := [
  ⟨3826057,4089152⟩,
  ⟨3825999,4089098⟩,
  ⟨3825942,4089044⟩,
  ⟨3825884,4088990⟩,
  ⟨3825826,4088936⟩,
  ⟨3825769,4088883⟩,
  ⟨3825711,4088829⟩,
  ⟨3825654,4088775⟩,
  ⟨3825596,4088721⟩,
  ⟨3825538,4088667⟩,
  ⟨3825481,4088613⟩,
  ⟨3825423,4088559⟩,
  ⟨3825366,4088506⟩,
  ⟨3825308,4088452⟩,
  ⟨3825251,4088398⟩,
  ⟨3825193,4088344⟩,
  ⟨3825135,4088290⟩,
  ⟨3825078,4088237⟩,
  ⟨3825020,4088183⟩,
  ⟨3824963,4088129⟩,
  ⟨3824905,4088075⟩,
  ⟨3824848,4088021⟩,
  ⟨3824790,4087968⟩,
  ⟨3824733,4087914⟩,
  ⟨3824675,4087860⟩,
  ⟨3824618,4087806⟩,
  ⟨3824560,4087753⟩,
  ⟨3824503,4087699⟩,
  ⟨3824445,4087645⟩,
  ⟨3824388,4087591⟩,
  ⟨3824330,4087538⟩,
  ⟨3824273,4087484⟩
]

theorem screenB564600Block08608_08640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08608 screenB564600Boundary08640 screenB564600Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8608 screenB564600Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08640_08672 : List CellEndpoint := [
  ⟨3824215,4087430⟩,
  ⟨3824158,4087376⟩,
  ⟨3824100,4087323⟩,
  ⟨3824043,4087269⟩,
  ⟨3823986,4087215⟩,
  ⟨3823928,4087162⟩,
  ⟨3823871,4087108⟩,
  ⟨3823813,4087054⟩,
  ⟨3823756,4087001⟩,
  ⟨3823698,4086947⟩,
  ⟨3823641,4086893⟩,
  ⟨3823584,4086840⟩,
  ⟨3823526,4086786⟩,
  ⟨3823469,4086732⟩,
  ⟨3823411,4086679⟩,
  ⟨3823354,4086625⟩,
  ⟨3823297,4086571⟩,
  ⟨3823239,4086518⟩,
  ⟨3823182,4086464⟩,
  ⟨3823125,4086410⟩,
  ⟨3823067,4086357⟩,
  ⟨3823010,4086303⟩,
  ⟨3822953,4086250⟩,
  ⟨3822895,4086196⟩,
  ⟨3822838,4086142⟩,
  ⟨3822781,4086089⟩,
  ⟨3822723,4086035⟩,
  ⟨3822666,4085982⟩,
  ⟨3822609,4085928⟩,
  ⟨3822551,4085875⟩,
  ⟨3822494,4085821⟩,
  ⟨3822437,4085767⟩
]

theorem screenB564600Block08640_08672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08640 screenB564600Boundary08672 screenB564600Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8640 screenB564600Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08672_08704 : List CellEndpoint := [
  ⟨3822379,4085714⟩,
  ⟨3822322,4085660⟩,
  ⟨3822265,4085607⟩,
  ⟨3822208,4085553⟩,
  ⟨3822150,4085500⟩,
  ⟨3822093,4085446⟩,
  ⟨3822036,4085393⟩,
  ⟨3821979,4085339⟩,
  ⟨3821921,4085286⟩,
  ⟨3821864,4085232⟩,
  ⟨3821807,4085179⟩,
  ⟨3821750,4085125⟩,
  ⟨3821692,4085072⟩,
  ⟨3821635,4085018⟩,
  ⟨3821578,4084965⟩,
  ⟨3821521,4084911⟩,
  ⟨3821464,4084858⟩,
  ⟨3821406,4084805⟩,
  ⟨3821349,4084751⟩,
  ⟨3821292,4084698⟩,
  ⟨3821235,4084644⟩,
  ⟨3821178,4084591⟩,
  ⟨3821121,4084537⟩,
  ⟨3821063,4084484⟩,
  ⟨3821006,4084431⟩,
  ⟨3820949,4084377⟩,
  ⟨3820892,4084324⟩,
  ⟨3820835,4084270⟩,
  ⟨3820778,4084217⟩,
  ⟨3820721,4084164⟩,
  ⟨3820663,4084110⟩,
  ⟨3820606,4084057⟩
]

theorem screenB564600Block08672_08704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08672 screenB564600Boundary08704 screenB564600Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8672 screenB564600Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08704_08736 : List CellEndpoint := [
  ⟨3820549,4084003⟩,
  ⟨3820492,4083950⟩,
  ⟨3820435,4083897⟩,
  ⟨3820378,4083843⟩,
  ⟨3820321,4083790⟩,
  ⟨3820264,4083737⟩,
  ⟨3820207,4083683⟩,
  ⟨3820150,4083630⟩,
  ⟨3820093,4083577⟩,
  ⟨3820036,4083523⟩,
  ⟨3819978,4083470⟩,
  ⟨3819921,4083417⟩,
  ⟨3819864,4083363⟩,
  ⟨3819807,4083310⟩,
  ⟨3819750,4083257⟩,
  ⟨3819693,4083204⟩,
  ⟨3819636,4083150⟩,
  ⟨3819579,4083097⟩,
  ⟨3819522,4083044⟩,
  ⟨3819465,4082990⟩,
  ⟨3819408,4082937⟩,
  ⟨3819351,4082884⟩,
  ⟨3819294,4082831⟩,
  ⟨3819237,4082777⟩,
  ⟨3819180,4082724⟩,
  ⟨3819123,4082671⟩,
  ⟨3819066,4082618⟩,
  ⟨3819009,4082565⟩,
  ⟨3818952,4082511⟩,
  ⟨3818896,4082458⟩,
  ⟨3818839,4082405⟩,
  ⟨3818782,4082352⟩
]

theorem screenB564600Block08704_08736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08704 screenB564600Boundary08736 screenB564600Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8704 screenB564600Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08736_08768 : List CellEndpoint := [
  ⟨3818725,4082299⟩,
  ⟨3818668,4082245⟩,
  ⟨3818611,4082192⟩,
  ⟨3818554,4082139⟩,
  ⟨3818497,4082086⟩,
  ⟨3818440,4082033⟩,
  ⟨3818383,4081979⟩,
  ⟨3818326,4081926⟩,
  ⟨3818270,4081873⟩,
  ⟨3818213,4081820⟩,
  ⟨3818156,4081767⟩,
  ⟨3818099,4081714⟩,
  ⟨3818042,4081661⟩,
  ⟨3817985,4081608⟩,
  ⟨3817928,4081554⟩,
  ⟨3817871,4081501⟩,
  ⟨3817815,4081448⟩,
  ⟨3817758,4081395⟩,
  ⟨3817701,4081342⟩,
  ⟨3817644,4081289⟩,
  ⟨3817587,4081236⟩,
  ⟨3817530,4081183⟩,
  ⟨3817474,4081130⟩,
  ⟨3817417,4081077⟩,
  ⟨3817360,4081024⟩,
  ⟨3817303,4080970⟩,
  ⟨3817246,4080917⟩,
  ⟨3817190,4080864⟩,
  ⟨3817133,4080811⟩,
  ⟨3817076,4080758⟩,
  ⟨3817019,4080705⟩,
  ⟨3816963,4080652⟩
]

theorem screenB564600Block08736_08768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08736 screenB564600Boundary08768 screenB564600Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8736 screenB564600Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08768_08800 : List CellEndpoint := [
  ⟨3816906,4080599⟩,
  ⟨3816849,4080546⟩,
  ⟨3816792,4080493⟩,
  ⟨3816736,4080440⟩,
  ⟨3816679,4080387⟩,
  ⟨3816622,4080334⟩,
  ⟨3816565,4080281⟩,
  ⟨3816509,4080228⟩,
  ⟨3816452,4080175⟩,
  ⟨3816395,4080122⟩,
  ⟨3816339,4080069⟩,
  ⟨3816282,4080016⟩,
  ⟨3816225,4079963⟩,
  ⟨3816169,4079910⟩,
  ⟨3816112,4079858⟩,
  ⟨3816055,4079805⟩,
  ⟨3815999,4079752⟩,
  ⟨3815942,4079699⟩,
  ⟨3815885,4079646⟩,
  ⟨3815829,4079593⟩,
  ⟨3815772,4079540⟩,
  ⟨3815715,4079487⟩,
  ⟨3815659,4079434⟩,
  ⟨3815602,4079381⟩,
  ⟨3815545,4079328⟩,
  ⟨3815489,4079275⟩,
  ⟨3815432,4079223⟩,
  ⟨3815376,4079170⟩,
  ⟨3815319,4079117⟩,
  ⟨3815262,4079064⟩,
  ⟨3815206,4079011⟩,
  ⟨3815149,4078958⟩
]

theorem screenB564600Block08768_08800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08768 screenB564600Boundary08800 screenB564600Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8768 screenB564600Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08800_08832 : List CellEndpoint := [
  ⟨3815093,4078905⟩,
  ⟨3815036,4078853⟩,
  ⟨3814979,4078800⟩,
  ⟨3814923,4078747⟩,
  ⟨3814866,4078694⟩,
  ⟨3814810,4078641⟩,
  ⟨3814753,4078589⟩,
  ⟨3814697,4078536⟩,
  ⟨3814640,4078483⟩,
  ⟨3814584,4078430⟩,
  ⟨3814527,4078377⟩,
  ⟨3814471,4078325⟩,
  ⟨3814414,4078272⟩,
  ⟨3814358,4078219⟩,
  ⟨3814301,4078166⟩,
  ⟨3814244,4078113⟩,
  ⟨3814188,4078061⟩,
  ⟨3814132,4078008⟩,
  ⟨3814075,4077955⟩,
  ⟨3814019,4077902⟩,
  ⟨3813962,4077850⟩,
  ⟨3813906,4077797⟩,
  ⟨3813849,4077744⟩,
  ⟨3813793,4077691⟩,
  ⟨3813736,4077639⟩,
  ⟨3813680,4077586⟩,
  ⟨3813623,4077533⟩,
  ⟨3813567,4077481⟩,
  ⟨3813510,4077428⟩,
  ⟨3813454,4077375⟩,
  ⟨3813398,4077323⟩,
  ⟨3813341,4077270⟩
]

theorem screenB564600Block08800_08832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08800 screenB564600Boundary08832 screenB564600Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8800 screenB564600Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08832_08864 : List CellEndpoint := [
  ⟨3813285,4077217⟩,
  ⟨3813228,4077165⟩,
  ⟨3813172,4077112⟩,
  ⟨3813116,4077059⟩,
  ⟨3813059,4077007⟩,
  ⟨3813003,4076954⟩,
  ⟨3812946,4076901⟩,
  ⟨3812890,4076849⟩,
  ⟨3812834,4076796⟩,
  ⟨3812777,4076743⟩,
  ⟨3812721,4076691⟩,
  ⟨3812665,4076638⟩,
  ⟨3812608,4076586⟩,
  ⟨3812552,4076533⟩,
  ⟨3812496,4076480⟩,
  ⟨3812439,4076428⟩,
  ⟨3812383,4076375⟩,
  ⟨3812327,4076323⟩,
  ⟨3812270,4076270⟩,
  ⟨3812214,4076217⟩,
  ⟨3812158,4076165⟩,
  ⟨3812101,4076112⟩,
  ⟨3812045,4076060⟩,
  ⟨3811989,4076007⟩,
  ⟨3811933,4075955⟩,
  ⟨3811876,4075902⟩,
  ⟨3811820,4075850⟩,
  ⟨3811764,4075797⟩,
  ⟨3811708,4075745⟩,
  ⟨3811651,4075692⟩,
  ⟨3811595,4075639⟩,
  ⟨3811539,4075587⟩
]

theorem screenB564600Block08832_08864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08832 screenB564600Boundary08864 screenB564600Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8832 screenB564600Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08864_08896 : List CellEndpoint := [
  ⟨3811483,4075534⟩,
  ⟨3811426,4075482⟩,
  ⟨3811370,4075429⟩,
  ⟨3811314,4075377⟩,
  ⟨3811258,4075325⟩,
  ⟨3811201,4075272⟩,
  ⟨3811145,4075220⟩,
  ⟨3811089,4075167⟩,
  ⟨3811033,4075115⟩,
  ⟨3810977,4075062⟩,
  ⟨3810920,4075010⟩,
  ⟨3810864,4074957⟩,
  ⟨3810808,4074905⟩,
  ⟨3810752,4074852⟩,
  ⟨3810696,4074800⟩,
  ⟨3810640,4074748⟩,
  ⟨3810583,4074695⟩,
  ⟨3810527,4074643⟩,
  ⟨3810471,4074590⟩,
  ⟨3810415,4074538⟩,
  ⟨3810359,4074486⟩,
  ⟨3810303,4074433⟩,
  ⟨3810247,4074381⟩,
  ⟨3810190,4074328⟩,
  ⟨3810134,4074276⟩,
  ⟨3810078,4074224⟩,
  ⟨3810022,4074171⟩,
  ⟨3809966,4074119⟩,
  ⟨3809910,4074067⟩,
  ⟨3809854,4074014⟩,
  ⟨3809798,4073962⟩,
  ⟨3809742,4073909⟩
]

theorem screenB564600Block08864_08896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08864 screenB564600Boundary08896 screenB564600Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8864 screenB564600Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08896_08928 : List CellEndpoint := [
  ⟨3809686,4073857⟩,
  ⟨3809630,4073805⟩,
  ⟨3809574,4073753⟩,
  ⟨3809518,4073700⟩,
  ⟨3809461,4073648⟩,
  ⟨3809405,4073596⟩,
  ⟨3809349,4073543⟩,
  ⟨3809293,4073491⟩,
  ⟨3809237,4073439⟩,
  ⟨3809181,4073386⟩,
  ⟨3809125,4073334⟩,
  ⟨3809069,4073282⟩,
  ⟨3809013,4073230⟩,
  ⟨3808957,4073177⟩,
  ⟨3808901,4073125⟩,
  ⟨3808845,4073073⟩,
  ⟨3808789,4073021⟩,
  ⟨3808733,4072968⟩,
  ⟨3808677,4072916⟩,
  ⟨3808621,4072864⟩,
  ⟨3808565,4072812⟩,
  ⟨3808510,4072759⟩,
  ⟨3808454,4072707⟩,
  ⟨3808398,4072655⟩,
  ⟨3808342,4072603⟩,
  ⟨3808286,4072551⟩,
  ⟨3808230,4072498⟩,
  ⟨3808174,4072446⟩,
  ⟨3808118,4072394⟩,
  ⟨3808062,4072342⟩,
  ⟨3808006,4072290⟩,
  ⟨3807950,4072237⟩
]

theorem screenB564600Block08896_08928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08896 screenB564600Boundary08928 screenB564600Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8896 screenB564600Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08928_08960 : List CellEndpoint := [
  ⟨3807894,4072185⟩,
  ⟨3807838,4072133⟩,
  ⟨3807783,4072081⟩,
  ⟨3807727,4072029⟩,
  ⟨3807671,4071977⟩,
  ⟨3807615,4071924⟩,
  ⟨3807559,4071872⟩,
  ⟨3807503,4071820⟩,
  ⟨3807447,4071768⟩,
  ⟨3807392,4071716⟩,
  ⟨3807336,4071664⟩,
  ⟨3807280,4071612⟩,
  ⟨3807224,4071560⟩,
  ⟨3807168,4071508⟩,
  ⟨3807112,4071455⟩,
  ⟨3807057,4071403⟩,
  ⟨3807001,4071351⟩,
  ⟨3806945,4071299⟩,
  ⟨3806889,4071247⟩,
  ⟨3806833,4071195⟩,
  ⟨3806777,4071143⟩,
  ⟨3806722,4071091⟩,
  ⟨3806666,4071039⟩,
  ⟨3806610,4070987⟩,
  ⟨3806554,4070935⟩,
  ⟨3806499,4070883⟩,
  ⟨3806443,4070831⟩,
  ⟨3806387,4070779⟩,
  ⟨3806331,4070727⟩,
  ⟨3806276,4070675⟩,
  ⟨3806220,4070623⟩,
  ⟨3806164,4070571⟩
]

theorem screenB564600Block08928_08960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08928 screenB564600Boundary08960 screenB564600Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8928 screenB564600Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08960_08992 : List CellEndpoint := [
  ⟨3806108,4070519⟩,
  ⟨3806053,4070467⟩,
  ⟨3805997,4070415⟩,
  ⟨3805941,4070363⟩,
  ⟨3805885,4070311⟩,
  ⟨3805830,4070259⟩,
  ⟨3805774,4070207⟩,
  ⟨3805718,4070155⟩,
  ⟨3805663,4070103⟩,
  ⟨3805607,4070051⟩,
  ⟨3805551,4069999⟩,
  ⟨3805496,4069947⟩,
  ⟨3805440,4069895⟩,
  ⟨3805384,4069843⟩,
  ⟨3805329,4069791⟩,
  ⟨3805273,4069739⟩,
  ⟨3805217,4069687⟩,
  ⟨3805162,4069635⟩,
  ⟨3805106,4069584⟩,
  ⟨3805050,4069532⟩,
  ⟨3804995,4069480⟩,
  ⟨3804939,4069428⟩,
  ⟨3804884,4069376⟩,
  ⟨3804828,4069324⟩,
  ⟨3804772,4069272⟩,
  ⟨3804717,4069220⟩,
  ⟨3804661,4069169⟩,
  ⟨3804606,4069117⟩,
  ⟨3804550,4069065⟩,
  ⟨3804494,4069013⟩,
  ⟨3804439,4068961⟩,
  ⟨3804383,4068909⟩
]

theorem screenB564600Block08960_08992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08960 screenB564600Boundary08992 screenB564600Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8960 screenB564600Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08992_09024 : List CellEndpoint := [
  ⟨3804328,4068857⟩,
  ⟨3804272,4068806⟩,
  ⟨3804216,4068754⟩,
  ⟨3804161,4068702⟩,
  ⟨3804105,4068650⟩,
  ⟨3804050,4068598⟩,
  ⟨3803994,4068547⟩,
  ⟨3803939,4068495⟩,
  ⟨3803883,4068443⟩,
  ⟨3803828,4068391⟩,
  ⟨3803772,4068339⟩,
  ⟨3803717,4068288⟩,
  ⟨3803661,4068236⟩,
  ⟨3803606,4068184⟩,
  ⟨3803550,4068132⟩,
  ⟨3803495,4068081⟩,
  ⟨3803439,4068029⟩,
  ⟨3803384,4067977⟩,
  ⟨3803328,4067925⟩,
  ⟨3803273,4067874⟩,
  ⟨3803217,4067822⟩,
  ⟨3803162,4067770⟩,
  ⟨3803106,4067718⟩,
  ⟨3803051,4067667⟩,
  ⟨3802996,4067615⟩,
  ⟨3802940,4067563⟩,
  ⟨3802885,4067512⟩,
  ⟨3802829,4067460⟩,
  ⟨3802774,4067408⟩,
  ⟨3802718,4067357⟩,
  ⟨3802663,4067305⟩,
  ⟨3802608,4067253⟩
]

theorem screenB564600Block08992_09024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08992 screenB564600Boundary09024 screenB564600Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8992 screenB564600Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09024_09056 : List CellEndpoint := [
  ⟨3802552,4067202⟩,
  ⟨3802497,4067150⟩,
  ⟨3802441,4067098⟩,
  ⟨3802386,4067047⟩,
  ⟨3802331,4066995⟩,
  ⟨3802275,4066943⟩,
  ⟨3802220,4066892⟩,
  ⟨3802165,4066840⟩,
  ⟨3802109,4066788⟩,
  ⟨3802054,4066737⟩,
  ⟨3801999,4066685⟩,
  ⟨3801943,4066633⟩,
  ⟨3801888,4066582⟩,
  ⟨3801833,4066530⟩,
  ⟨3801777,4066479⟩,
  ⟨3801722,4066427⟩,
  ⟨3801667,4066376⟩,
  ⟨3801611,4066324⟩,
  ⟨3801556,4066272⟩,
  ⟨3801501,4066221⟩,
  ⟨3801445,4066169⟩,
  ⟨3801390,4066118⟩,
  ⟨3801335,4066066⟩,
  ⟨3801280,4066015⟩,
  ⟨3801224,4065963⟩,
  ⟨3801169,4065911⟩,
  ⟨3801114,4065860⟩,
  ⟨3801058,4065808⟩,
  ⟨3801003,4065757⟩,
  ⟨3800948,4065705⟩,
  ⟨3800893,4065654⟩,
  ⟨3800837,4065602⟩
]

theorem screenB564600Block09024_09056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09024 screenB564600Boundary09056 screenB564600Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9024 screenB564600Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09056_09088 : List CellEndpoint := [
  ⟨3800782,4065551⟩,
  ⟨3800727,4065499⟩,
  ⟨3800672,4065448⟩,
  ⟨3800616,4065396⟩,
  ⟨3800561,4065345⟩,
  ⟨3800506,4065293⟩,
  ⟨3800451,4065242⟩,
  ⟨3800396,4065190⟩,
  ⟨3800340,4065139⟩,
  ⟨3800285,4065088⟩,
  ⟨3800230,4065036⟩,
  ⟨3800175,4064985⟩,
  ⟨3800120,4064933⟩,
  ⟨3800065,4064882⟩,
  ⟨3800009,4064830⟩,
  ⟨3799954,4064779⟩,
  ⟨3799899,4064727⟩,
  ⟨3799844,4064676⟩,
  ⟨3799789,4064625⟩,
  ⟨3799734,4064573⟩,
  ⟨3799678,4064522⟩,
  ⟨3799623,4064470⟩,
  ⟨3799568,4064419⟩,
  ⟨3799513,4064368⟩,
  ⟨3799458,4064316⟩,
  ⟨3799403,4064265⟩,
  ⟨3799348,4064213⟩,
  ⟨3799293,4064162⟩,
  ⟨3799238,4064111⟩,
  ⟨3799182,4064059⟩,
  ⟨3799127,4064008⟩,
  ⟨3799072,4063957⟩
]

theorem screenB564600Block09056_09088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09056 screenB564600Boundary09088 screenB564600Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9056 screenB564600Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09088_09120 : List CellEndpoint := [
  ⟨3799017,4063905⟩,
  ⟨3798962,4063854⟩,
  ⟨3798907,4063803⟩,
  ⟨3798852,4063751⟩,
  ⟨3798797,4063700⟩,
  ⟨3798742,4063649⟩,
  ⟨3798687,4063597⟩,
  ⟨3798632,4063546⟩,
  ⟨3798577,4063495⟩,
  ⟨3798522,4063444⟩,
  ⟨3798467,4063392⟩,
  ⟨3798412,4063341⟩,
  ⟨3798357,4063290⟩,
  ⟨3798302,4063238⟩,
  ⟨3798247,4063187⟩,
  ⟨3798192,4063136⟩,
  ⟨3798137,4063085⟩,
  ⟨3798082,4063033⟩,
  ⟨3798027,4062982⟩,
  ⟨3797972,4062931⟩,
  ⟨3797917,4062880⟩,
  ⟨3797862,4062828⟩,
  ⟨3797807,4062777⟩,
  ⟨3797752,4062726⟩,
  ⟨3797697,4062675⟩,
  ⟨3797642,4062623⟩,
  ⟨3797587,4062572⟩,
  ⟨3797532,4062521⟩,
  ⟨3797477,4062470⟩,
  ⟨3797422,4062419⟩,
  ⟨3797367,4062367⟩,
  ⟨3797312,4062316⟩
]

theorem screenB564600Block09088_09120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09088 screenB564600Boundary09120 screenB564600Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9088 screenB564600Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09120_09152 : List CellEndpoint := [
  ⟨3797257,4062265⟩,
  ⟨3797203,4062214⟩,
  ⟨3797148,4062163⟩,
  ⟨3797093,4062112⟩,
  ⟨3797038,4062060⟩,
  ⟨3796983,4062009⟩,
  ⟨3796928,4061958⟩,
  ⟨3796873,4061907⟩,
  ⟨3796818,4061856⟩,
  ⟨3796763,4061805⟩,
  ⟨3796709,4061754⟩,
  ⟨3796654,4061702⟩,
  ⟨3796599,4061651⟩,
  ⟨3796544,4061600⟩,
  ⟨3796489,4061549⟩,
  ⟨3796434,4061498⟩,
  ⟨3796380,4061447⟩,
  ⟨3796325,4061396⟩,
  ⟨3796270,4061345⟩,
  ⟨3796215,4061294⟩,
  ⟨3796160,4061243⟩,
  ⟨3796105,4061191⟩,
  ⟨3796051,4061140⟩,
  ⟨3795996,4061089⟩,
  ⟨3795941,4061038⟩,
  ⟨3795886,4060987⟩,
  ⟨3795832,4060936⟩,
  ⟨3795777,4060885⟩,
  ⟨3795722,4060834⟩,
  ⟨3795667,4060783⟩,
  ⟨3795612,4060732⟩,
  ⟨3795558,4060681⟩
]

theorem screenB564600Block09120_09152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09120 screenB564600Boundary09152 screenB564600Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9120 screenB564600Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09152_09184 : List CellEndpoint := [
  ⟨3795503,4060630⟩,
  ⟨3795448,4060579⟩,
  ⟨3795393,4060528⟩,
  ⟨3795339,4060477⟩,
  ⟨3795284,4060426⟩,
  ⟨3795229,4060375⟩,
  ⟨3795175,4060324⟩,
  ⟨3795120,4060273⟩,
  ⟨3795065,4060222⟩,
  ⟨3795010,4060171⟩,
  ⟨3794956,4060120⟩,
  ⟨3794901,4060069⟩,
  ⟨3794846,4060018⟩,
  ⟨3794792,4059967⟩,
  ⟨3794737,4059916⟩,
  ⟨3794682,4059865⟩,
  ⟨3794628,4059814⟩,
  ⟨3794573,4059763⟩,
  ⟨3794518,4059712⟩,
  ⟨3794464,4059662⟩,
  ⟨3794409,4059611⟩,
  ⟨3794354,4059560⟩,
  ⟨3794300,4059509⟩,
  ⟨3794245,4059458⟩,
  ⟨3794190,4059407⟩,
  ⟨3794136,4059356⟩,
  ⟨3794081,4059305⟩,
  ⟨3794026,4059254⟩,
  ⟨3793972,4059203⟩,
  ⟨3793917,4059153⟩,
  ⟨3793863,4059102⟩,
  ⟨3793808,4059051⟩
]

theorem screenB564600Block09152_09184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09152 screenB564600Boundary09184 screenB564600Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9152 screenB564600Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows09184_09216 : List CellEndpoint := [
  ⟨3793753,4059000⟩,
  ⟨3793699,4058949⟩,
  ⟨3793644,4058898⟩,
  ⟨3793590,4058847⟩,
  ⟨3793535,4058797⟩,
  ⟨3793481,4058746⟩,
  ⟨3793426,4058695⟩,
  ⟨3793371,4058644⟩,
  ⟨3793317,4058593⟩,
  ⟨3793262,4058542⟩,
  ⟨3793208,4058492⟩,
  ⟨3793153,4058441⟩,
  ⟨3793099,4058390⟩,
  ⟨3793044,4058339⟩,
  ⟨3792990,4058288⟩,
  ⟨3792935,4058238⟩,
  ⟨3792881,4058187⟩,
  ⟨3792826,4058136⟩,
  ⟨3792772,4058085⟩,
  ⟨3792717,4058035⟩,
  ⟨3792663,4057984⟩,
  ⟨3792608,4057933⟩,
  ⟨3792554,4057882⟩,
  ⟨3792499,4057832⟩,
  ⟨3792445,4057781⟩,
  ⟨3792390,4057730⟩,
  ⟨3792336,4057679⟩,
  ⟨3792281,4057629⟩,
  ⟨3792227,4057578⟩,
  ⟨3792172,4057527⟩,
  ⟨3792118,4057476⟩,
  ⟨3792064,4057426⟩
]

theorem screenB564600Block09184_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09184 screenB564600Boundary09216 screenB564600Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 9184 screenB564600Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08192_08256 : List CellEndpoint := screenB564600Rows08192_08224++screenB564600Rows08224_08256
theorem screenB564600Block08192_08256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary08256 screenB564600Rows08192_08256 :=
  screenB564600Block08192_08224.append screenB564600Block08224_08256

def screenB564600Rows08256_08320 : List CellEndpoint := screenB564600Rows08256_08288++screenB564600Rows08288_08320
theorem screenB564600Block08256_08320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08256 screenB564600Boundary08320 screenB564600Rows08256_08320 :=
  screenB564600Block08256_08288.append screenB564600Block08288_08320

def screenB564600Rows08192_08320 : List CellEndpoint := screenB564600Rows08192_08256++screenB564600Rows08256_08320
theorem screenB564600Block08192_08320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary08320 screenB564600Rows08192_08320 :=
  screenB564600Block08192_08256.append screenB564600Block08256_08320

def screenB564600Rows08320_08384 : List CellEndpoint := screenB564600Rows08320_08352++screenB564600Rows08352_08384
theorem screenB564600Block08320_08384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08320 screenB564600Boundary08384 screenB564600Rows08320_08384 :=
  screenB564600Block08320_08352.append screenB564600Block08352_08384

def screenB564600Rows08384_08448 : List CellEndpoint := screenB564600Rows08384_08416++screenB564600Rows08416_08448
theorem screenB564600Block08384_08448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08384 screenB564600Boundary08448 screenB564600Rows08384_08448 :=
  screenB564600Block08384_08416.append screenB564600Block08416_08448

def screenB564600Rows08320_08448 : List CellEndpoint := screenB564600Rows08320_08384++screenB564600Rows08384_08448
theorem screenB564600Block08320_08448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08320 screenB564600Boundary08448 screenB564600Rows08320_08448 :=
  screenB564600Block08320_08384.append screenB564600Block08384_08448

def screenB564600Rows08192_08448 : List CellEndpoint := screenB564600Rows08192_08320++screenB564600Rows08320_08448
theorem screenB564600Block08192_08448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary08448 screenB564600Rows08192_08448 :=
  screenB564600Block08192_08320.append screenB564600Block08320_08448

def screenB564600Rows08448_08512 : List CellEndpoint := screenB564600Rows08448_08480++screenB564600Rows08480_08512
theorem screenB564600Block08448_08512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08448 screenB564600Boundary08512 screenB564600Rows08448_08512 :=
  screenB564600Block08448_08480.append screenB564600Block08480_08512

def screenB564600Rows08512_08576 : List CellEndpoint := screenB564600Rows08512_08544++screenB564600Rows08544_08576
theorem screenB564600Block08512_08576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08512 screenB564600Boundary08576 screenB564600Rows08512_08576 :=
  screenB564600Block08512_08544.append screenB564600Block08544_08576

def screenB564600Rows08448_08576 : List CellEndpoint := screenB564600Rows08448_08512++screenB564600Rows08512_08576
theorem screenB564600Block08448_08576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08448 screenB564600Boundary08576 screenB564600Rows08448_08576 :=
  screenB564600Block08448_08512.append screenB564600Block08512_08576

def screenB564600Rows08576_08640 : List CellEndpoint := screenB564600Rows08576_08608++screenB564600Rows08608_08640
theorem screenB564600Block08576_08640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08576 screenB564600Boundary08640 screenB564600Rows08576_08640 :=
  screenB564600Block08576_08608.append screenB564600Block08608_08640

def screenB564600Rows08640_08704 : List CellEndpoint := screenB564600Rows08640_08672++screenB564600Rows08672_08704
theorem screenB564600Block08640_08704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08640 screenB564600Boundary08704 screenB564600Rows08640_08704 :=
  screenB564600Block08640_08672.append screenB564600Block08672_08704

def screenB564600Rows08576_08704 : List CellEndpoint := screenB564600Rows08576_08640++screenB564600Rows08640_08704
theorem screenB564600Block08576_08704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08576 screenB564600Boundary08704 screenB564600Rows08576_08704 :=
  screenB564600Block08576_08640.append screenB564600Block08640_08704

def screenB564600Rows08448_08704 : List CellEndpoint := screenB564600Rows08448_08576++screenB564600Rows08576_08704
theorem screenB564600Block08448_08704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08448 screenB564600Boundary08704 screenB564600Rows08448_08704 :=
  screenB564600Block08448_08576.append screenB564600Block08576_08704

def screenB564600Rows08192_08704 : List CellEndpoint := screenB564600Rows08192_08448++screenB564600Rows08448_08704
theorem screenB564600Block08192_08704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary08704 screenB564600Rows08192_08704 :=
  screenB564600Block08192_08448.append screenB564600Block08448_08704

def screenB564600Rows08704_08768 : List CellEndpoint := screenB564600Rows08704_08736++screenB564600Rows08736_08768
theorem screenB564600Block08704_08768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08704 screenB564600Boundary08768 screenB564600Rows08704_08768 :=
  screenB564600Block08704_08736.append screenB564600Block08736_08768

def screenB564600Rows08768_08832 : List CellEndpoint := screenB564600Rows08768_08800++screenB564600Rows08800_08832
theorem screenB564600Block08768_08832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08768 screenB564600Boundary08832 screenB564600Rows08768_08832 :=
  screenB564600Block08768_08800.append screenB564600Block08800_08832

def screenB564600Rows08704_08832 : List CellEndpoint := screenB564600Rows08704_08768++screenB564600Rows08768_08832
theorem screenB564600Block08704_08832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08704 screenB564600Boundary08832 screenB564600Rows08704_08832 :=
  screenB564600Block08704_08768.append screenB564600Block08768_08832

def screenB564600Rows08832_08896 : List CellEndpoint := screenB564600Rows08832_08864++screenB564600Rows08864_08896
theorem screenB564600Block08832_08896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08832 screenB564600Boundary08896 screenB564600Rows08832_08896 :=
  screenB564600Block08832_08864.append screenB564600Block08864_08896

def screenB564600Rows08896_08960 : List CellEndpoint := screenB564600Rows08896_08928++screenB564600Rows08928_08960
theorem screenB564600Block08896_08960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08896 screenB564600Boundary08960 screenB564600Rows08896_08960 :=
  screenB564600Block08896_08928.append screenB564600Block08928_08960

def screenB564600Rows08832_08960 : List CellEndpoint := screenB564600Rows08832_08896++screenB564600Rows08896_08960
theorem screenB564600Block08832_08960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08832 screenB564600Boundary08960 screenB564600Rows08832_08960 :=
  screenB564600Block08832_08896.append screenB564600Block08896_08960

def screenB564600Rows08704_08960 : List CellEndpoint := screenB564600Rows08704_08832++screenB564600Rows08832_08960
theorem screenB564600Block08704_08960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08704 screenB564600Boundary08960 screenB564600Rows08704_08960 :=
  screenB564600Block08704_08832.append screenB564600Block08832_08960

def screenB564600Rows08960_09024 : List CellEndpoint := screenB564600Rows08960_08992++screenB564600Rows08992_09024
theorem screenB564600Block08960_09024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08960 screenB564600Boundary09024 screenB564600Rows08960_09024 :=
  screenB564600Block08960_08992.append screenB564600Block08992_09024

def screenB564600Rows09024_09088 : List CellEndpoint := screenB564600Rows09024_09056++screenB564600Rows09056_09088
theorem screenB564600Block09024_09088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09024 screenB564600Boundary09088 screenB564600Rows09024_09088 :=
  screenB564600Block09024_09056.append screenB564600Block09056_09088

def screenB564600Rows08960_09088 : List CellEndpoint := screenB564600Rows08960_09024++screenB564600Rows09024_09088
theorem screenB564600Block08960_09088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08960 screenB564600Boundary09088 screenB564600Rows08960_09088 :=
  screenB564600Block08960_09024.append screenB564600Block09024_09088

def screenB564600Rows09088_09152 : List CellEndpoint := screenB564600Rows09088_09120++screenB564600Rows09120_09152
theorem screenB564600Block09088_09152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09088 screenB564600Boundary09152 screenB564600Rows09088_09152 :=
  screenB564600Block09088_09120.append screenB564600Block09120_09152

def screenB564600Rows09152_09216 : List CellEndpoint := screenB564600Rows09152_09184++screenB564600Rows09184_09216
theorem screenB564600Block09152_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09152 screenB564600Boundary09216 screenB564600Rows09152_09216 :=
  screenB564600Block09152_09184.append screenB564600Block09184_09216

def screenB564600Rows09088_09216 : List CellEndpoint := screenB564600Rows09088_09152++screenB564600Rows09152_09216
theorem screenB564600Block09088_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary09088 screenB564600Boundary09216 screenB564600Rows09088_09216 :=
  screenB564600Block09088_09152.append screenB564600Block09152_09216

def screenB564600Rows08960_09216 : List CellEndpoint := screenB564600Rows08960_09088++screenB564600Rows09088_09216
theorem screenB564600Block08960_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08960 screenB564600Boundary09216 screenB564600Rows08960_09216 :=
  screenB564600Block08960_09088.append screenB564600Block09088_09216

def screenB564600Rows08704_09216 : List CellEndpoint := screenB564600Rows08704_08960++screenB564600Rows08960_09216
theorem screenB564600Block08704_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08704 screenB564600Boundary09216 screenB564600Rows08704_09216 :=
  screenB564600Block08704_08960.append screenB564600Block08960_09216

def screenB564600Rows08192_09216 : List CellEndpoint := screenB564600Rows08192_08704++screenB564600Rows08704_09216
theorem screenB564600Block08192_09216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary09216 screenB564600Rows08192_09216 :=
  screenB564600Block08192_08704.append screenB564600Block08704_09216

end V8.RealModel.ScreenGrid
