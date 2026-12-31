import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows12288_12320 : List CellEndpoint := [
  ⟨3643838,3920879⟩,
  ⟨3643795,3920840⟩,
  ⟨3643752,3920801⟩,
  ⟨3643709,3920762⟩,
  ⟨3643665,3920722⟩,
  ⟨3643622,3920683⟩,
  ⟨3643579,3920644⟩,
  ⟨3643536,3920605⟩,
  ⟨3643493,3920566⟩,
  ⟨3643450,3920526⟩,
  ⟨3643407,3920487⟩,
  ⟨3643364,3920448⟩,
  ⟨3643321,3920409⟩,
  ⟨3643278,3920370⟩,
  ⟨3643235,3920331⟩,
  ⟨3643192,3920291⟩,
  ⟨3643149,3920252⟩,
  ⟨3643105,3920213⟩,
  ⟨3643062,3920174⟩,
  ⟨3643019,3920135⟩,
  ⟨3642976,3920096⟩,
  ⟨3642933,3920056⟩,
  ⟨3642890,3920017⟩,
  ⟨3642847,3919978⟩,
  ⟨3642804,3919939⟩,
  ⟨3642761,3919900⟩,
  ⟨3642718,3919861⟩,
  ⟨3642675,3919821⟩,
  ⟨3642632,3919782⟩,
  ⟨3642589,3919743⟩,
  ⟨3642546,3919704⟩,
  ⟨3642503,3919665⟩
]

theorem screenB564600Block12288_12320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary12320 screenB564600Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12288 screenB564600Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12320_12352 : List CellEndpoint := [
  ⟨3642460,3919626⟩,
  ⟨3642417,3919587⟩,
  ⟨3642374,3919548⟩,
  ⟨3642331,3919508⟩,
  ⟨3642288,3919469⟩,
  ⟨3642245,3919430⟩,
  ⟨3642202,3919391⟩,
  ⟨3642159,3919352⟩,
  ⟨3642116,3919313⟩,
  ⟨3642073,3919274⟩,
  ⟨3642030,3919235⟩,
  ⟨3641987,3919196⟩,
  ⟨3641944,3919157⟩,
  ⟨3641901,3919117⟩,
  ⟨3641858,3919078⟩,
  ⟨3641815,3919039⟩,
  ⟨3641772,3919000⟩,
  ⟨3641729,3918961⟩,
  ⟨3641686,3918922⟩,
  ⟨3641643,3918883⟩,
  ⟨3641600,3918844⟩,
  ⟨3641557,3918805⟩,
  ⟨3641514,3918766⟩,
  ⟨3641471,3918727⟩,
  ⟨3641428,3918688⟩,
  ⟨3641385,3918649⟩,
  ⟨3641342,3918609⟩,
  ⟨3641299,3918570⟩,
  ⟨3641257,3918531⟩,
  ⟨3641214,3918492⟩,
  ⟨3641171,3918453⟩,
  ⟨3641128,3918414⟩
]

theorem screenB564600Block12320_12352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12320 screenB564600Boundary12352 screenB564600Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12320 screenB564600Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12352_12384 : List CellEndpoint := [
  ⟨3641085,3918375⟩,
  ⟨3641042,3918336⟩,
  ⟨3640999,3918297⟩,
  ⟨3640956,3918258⟩,
  ⟨3640913,3918219⟩,
  ⟨3640870,3918180⟩,
  ⟨3640827,3918141⟩,
  ⟨3640784,3918102⟩,
  ⟨3640741,3918063⟩,
  ⟨3640699,3918024⟩,
  ⟨3640656,3917985⟩,
  ⟨3640613,3917946⟩,
  ⟨3640570,3917907⟩,
  ⟨3640527,3917868⟩,
  ⟨3640484,3917829⟩,
  ⟨3640441,3917790⟩,
  ⟨3640398,3917751⟩,
  ⟨3640355,3917712⟩,
  ⟨3640312,3917673⟩,
  ⟨3640270,3917634⟩,
  ⟨3640227,3917595⟩,
  ⟨3640184,3917556⟩,
  ⟨3640141,3917517⟩,
  ⟨3640098,3917478⟩,
  ⟨3640055,3917439⟩,
  ⟨3640012,3917400⟩,
  ⟨3639969,3917361⟩,
  ⟨3639927,3917322⟩,
  ⟨3639884,3917283⟩,
  ⟨3639841,3917244⟩,
  ⟨3639798,3917205⟩,
  ⟨3639755,3917166⟩
]

theorem screenB564600Block12352_12384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12352 screenB564600Boundary12384 screenB564600Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12352 screenB564600Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12384_12416 : List CellEndpoint := [
  ⟨3639712,3917127⟩,
  ⟨3639670,3917089⟩,
  ⟨3639627,3917050⟩,
  ⟨3639584,3917011⟩,
  ⟨3639541,3916972⟩,
  ⟨3639498,3916933⟩,
  ⟨3639455,3916894⟩,
  ⟨3639413,3916855⟩,
  ⟨3639370,3916816⟩,
  ⟨3639327,3916777⟩,
  ⟨3639284,3916738⟩,
  ⟨3639241,3916699⟩,
  ⟨3639198,3916660⟩,
  ⟨3639156,3916621⟩,
  ⟨3639113,3916583⟩,
  ⟨3639070,3916544⟩,
  ⟨3639027,3916505⟩,
  ⟨3638984,3916466⟩,
  ⟨3638942,3916427⟩,
  ⟨3638899,3916388⟩,
  ⟨3638856,3916349⟩,
  ⟨3638813,3916310⟩,
  ⟨3638770,3916271⟩,
  ⟨3638728,3916232⟩,
  ⟨3638685,3916194⟩,
  ⟨3638642,3916155⟩,
  ⟨3638599,3916116⟩,
  ⟨3638557,3916077⟩,
  ⟨3638514,3916038⟩,
  ⟨3638471,3915999⟩,
  ⟨3638428,3915960⟩,
  ⟨3638386,3915921⟩
]

theorem screenB564600Block12384_12416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12384 screenB564600Boundary12416 screenB564600Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12384 screenB564600Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12416_12448 : List CellEndpoint := [
  ⟨3638343,3915883⟩,
  ⟨3638300,3915844⟩,
  ⟨3638257,3915805⟩,
  ⟨3638215,3915766⟩,
  ⟨3638172,3915727⟩,
  ⟨3638129,3915688⟩,
  ⟨3638086,3915650⟩,
  ⟨3638044,3915611⟩,
  ⟨3638001,3915572⟩,
  ⟨3637958,3915533⟩,
  ⟨3637915,3915494⟩,
  ⟨3637873,3915455⟩,
  ⟨3637830,3915417⟩,
  ⟨3637787,3915378⟩,
  ⟨3637744,3915339⟩,
  ⟨3637702,3915300⟩,
  ⟨3637659,3915261⟩,
  ⟨3637616,3915222⟩,
  ⟨3637574,3915184⟩,
  ⟨3637531,3915145⟩,
  ⟨3637488,3915106⟩,
  ⟨3637446,3915067⟩,
  ⟨3637403,3915028⟩,
  ⟨3637360,3914990⟩,
  ⟨3637317,3914951⟩,
  ⟨3637275,3914912⟩,
  ⟨3637232,3914873⟩,
  ⟨3637189,3914834⟩,
  ⟨3637147,3914796⟩,
  ⟨3637104,3914757⟩,
  ⟨3637061,3914718⟩,
  ⟨3637019,3914679⟩
]

theorem screenB564600Block12416_12448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12416 screenB564600Boundary12448 screenB564600Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12416 screenB564600Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12448_12480 : List CellEndpoint := [
  ⟨3636976,3914641⟩,
  ⟨3636933,3914602⟩,
  ⟨3636891,3914563⟩,
  ⟨3636848,3914524⟩,
  ⟨3636805,3914486⟩,
  ⟨3636763,3914447⟩,
  ⟨3636720,3914408⟩,
  ⟨3636677,3914369⟩,
  ⟨3636635,3914331⟩,
  ⟨3636592,3914292⟩,
  ⟨3636549,3914253⟩,
  ⟨3636507,3914214⟩,
  ⟨3636464,3914176⟩,
  ⟨3636422,3914137⟩,
  ⟨3636379,3914098⟩,
  ⟨3636336,3914059⟩,
  ⟨3636294,3914021⟩,
  ⟨3636251,3913982⟩,
  ⟨3636208,3913943⟩,
  ⟨3636166,3913905⟩,
  ⟨3636123,3913866⟩,
  ⟨3636081,3913827⟩,
  ⟨3636038,3913788⟩,
  ⟨3635995,3913750⟩,
  ⟨3635953,3913711⟩,
  ⟨3635910,3913672⟩,
  ⟨3635868,3913634⟩,
  ⟨3635825,3913595⟩,
  ⟨3635782,3913556⟩,
  ⟨3635740,3913517⟩,
  ⟨3635697,3913479⟩,
  ⟨3635655,3913440⟩
]

theorem screenB564600Block12448_12480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12448 screenB564600Boundary12480 screenB564600Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12448 screenB564600Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12480_12512 : List CellEndpoint := [
  ⟨3635612,3913401⟩,
  ⟨3635569,3913363⟩,
  ⟨3635527,3913324⟩,
  ⟨3635484,3913285⟩,
  ⟨3635442,3913247⟩,
  ⟨3635399,3913208⟩,
  ⟨3635357,3913169⟩,
  ⟨3635314,3913131⟩,
  ⟨3635271,3913092⟩,
  ⟨3635229,3913053⟩,
  ⟨3635186,3913015⟩,
  ⟨3635144,3912976⟩,
  ⟨3635101,3912937⟩,
  ⟨3635059,3912899⟩,
  ⟨3635016,3912860⟩,
  ⟨3634974,3912822⟩,
  ⟨3634931,3912783⟩,
  ⟨3634888,3912744⟩,
  ⟨3634846,3912706⟩,
  ⟨3634803,3912667⟩,
  ⟨3634761,3912628⟩,
  ⟨3634718,3912590⟩,
  ⟨3634676,3912551⟩,
  ⟨3634633,3912513⟩,
  ⟨3634591,3912474⟩,
  ⟨3634548,3912435⟩,
  ⟨3634506,3912397⟩,
  ⟨3634463,3912358⟩,
  ⟨3634421,3912319⟩,
  ⟨3634378,3912281⟩,
  ⟨3634336,3912242⟩,
  ⟨3634293,3912204⟩
]

theorem screenB564600Block12480_12512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12480 screenB564600Boundary12512 screenB564600Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12480 screenB564600Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12512_12544 : List CellEndpoint := [
  ⟨3634251,3912165⟩,
  ⟨3634208,3912126⟩,
  ⟨3634166,3912088⟩,
  ⟨3634123,3912049⟩,
  ⟨3634081,3912011⟩,
  ⟨3634038,3911972⟩,
  ⟨3633996,3911934⟩,
  ⟨3633953,3911895⟩,
  ⟨3633911,3911856⟩,
  ⟨3633868,3911818⟩,
  ⟨3633826,3911779⟩,
  ⟨3633783,3911741⟩,
  ⟨3633741,3911702⟩,
  ⟨3633699,3911664⟩,
  ⟨3633656,3911625⟩,
  ⟨3633614,3911587⟩,
  ⟨3633571,3911548⟩,
  ⟨3633529,3911509⟩,
  ⟨3633486,3911471⟩,
  ⟨3633444,3911432⟩,
  ⟨3633401,3911394⟩,
  ⟨3633359,3911355⟩,
  ⟨3633316,3911317⟩,
  ⟨3633274,3911278⟩,
  ⟨3633232,3911240⟩,
  ⟨3633189,3911201⟩,
  ⟨3633147,3911163⟩,
  ⟨3633104,3911124⟩,
  ⟨3633062,3911086⟩,
  ⟨3633020,3911047⟩,
  ⟨3632977,3911009⟩,
  ⟨3632935,3910970⟩
]

theorem screenB564600Block12512_12544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12512 screenB564600Boundary12544 screenB564600Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12512 screenB564600Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12544_12576 : List CellEndpoint := [
  ⟨3632892,3910932⟩,
  ⟨3632850,3910893⟩,
  ⟨3632807,3910855⟩,
  ⟨3632765,3910816⟩,
  ⟨3632723,3910778⟩,
  ⟨3632680,3910739⟩,
  ⟨3632638,3910701⟩,
  ⟨3632596,3910662⟩,
  ⟨3632553,3910624⟩,
  ⟨3632511,3910585⟩,
  ⟨3632468,3910547⟩,
  ⟨3632426,3910508⟩,
  ⟨3632384,3910470⟩,
  ⟨3632341,3910431⟩,
  ⟨3632299,3910393⟩,
  ⟨3632257,3910354⟩,
  ⟨3632214,3910316⟩,
  ⟨3632172,3910277⟩,
  ⟨3632129,3910239⟩,
  ⟨3632087,3910200⟩,
  ⟨3632045,3910162⟩,
  ⟨3632002,3910124⟩,
  ⟨3631960,3910085⟩,
  ⟨3631918,3910047⟩,
  ⟨3631875,3910008⟩,
  ⟨3631833,3909970⟩,
  ⟨3631791,3909931⟩,
  ⟨3631748,3909893⟩,
  ⟨3631706,3909854⟩,
  ⟨3631664,3909816⟩,
  ⟨3631621,3909778⟩,
  ⟨3631579,3909739⟩
]

theorem screenB564600Block12544_12576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12544 screenB564600Boundary12576 screenB564600Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12544 screenB564600Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12576_12608 : List CellEndpoint := [
  ⟨3631537,3909701⟩,
  ⟨3631494,3909662⟩,
  ⟨3631452,3909624⟩,
  ⟨3631410,3909586⟩,
  ⟨3631367,3909547⟩,
  ⟨3631325,3909509⟩,
  ⟨3631283,3909470⟩,
  ⟨3631240,3909432⟩,
  ⟨3631198,3909394⟩,
  ⟨3631156,3909355⟩,
  ⟨3631113,3909317⟩,
  ⟨3631071,3909278⟩,
  ⟨3631029,3909240⟩,
  ⟨3630987,3909202⟩,
  ⟨3630944,3909163⟩,
  ⟨3630902,3909125⟩,
  ⟨3630860,3909086⟩,
  ⟨3630817,3909048⟩,
  ⟨3630775,3909010⟩,
  ⟨3630733,3908971⟩,
  ⟨3630691,3908933⟩,
  ⟨3630648,3908895⟩,
  ⟨3630606,3908856⟩,
  ⟨3630564,3908818⟩,
  ⟨3630522,3908780⟩,
  ⟨3630479,3908741⟩,
  ⟨3630437,3908703⟩,
  ⟨3630395,3908664⟩,
  ⟨3630353,3908626⟩,
  ⟨3630310,3908588⟩,
  ⟨3630268,3908549⟩,
  ⟨3630226,3908511⟩
]

theorem screenB564600Block12576_12608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12576 screenB564600Boundary12608 screenB564600Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12576 screenB564600Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12608_12640 : List CellEndpoint := [
  ⟨3630184,3908473⟩,
  ⟨3630141,3908434⟩,
  ⟨3630099,3908396⟩,
  ⟨3630057,3908358⟩,
  ⟨3630015,3908319⟩,
  ⟨3629972,3908281⟩,
  ⟨3629930,3908243⟩,
  ⟨3629888,3908205⟩,
  ⟨3629846,3908166⟩,
  ⟨3629803,3908128⟩,
  ⟨3629761,3908090⟩,
  ⟨3629719,3908051⟩,
  ⟨3629677,3908013⟩,
  ⟨3629635,3907975⟩,
  ⟨3629592,3907936⟩,
  ⟨3629550,3907898⟩,
  ⟨3629508,3907860⟩,
  ⟨3629466,3907822⟩,
  ⟨3629424,3907783⟩,
  ⟨3629381,3907745⟩,
  ⟨3629339,3907707⟩,
  ⟨3629297,3907668⟩,
  ⟨3629255,3907630⟩,
  ⟨3629213,3907592⟩,
  ⟨3629171,3907554⟩,
  ⟨3629128,3907515⟩,
  ⟨3629086,3907477⟩,
  ⟨3629044,3907439⟩,
  ⟨3629002,3907401⟩,
  ⟨3628960,3907362⟩,
  ⟨3628918,3907324⟩,
  ⟨3628875,3907286⟩
]

theorem screenB564600Block12608_12640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12608 screenB564600Boundary12640 screenB564600Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12608 screenB564600Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12640_12672 : List CellEndpoint := [
  ⟨3628833,3907248⟩,
  ⟨3628791,3907209⟩,
  ⟨3628749,3907171⟩,
  ⟨3628707,3907133⟩,
  ⟨3628665,3907095⟩,
  ⟨3628622,3907056⟩,
  ⟨3628580,3907018⟩,
  ⟨3628538,3906980⟩,
  ⟨3628496,3906942⟩,
  ⟨3628454,3906904⟩,
  ⟨3628412,3906865⟩,
  ⟨3628370,3906827⟩,
  ⟨3628327,3906789⟩,
  ⟨3628285,3906751⟩,
  ⟨3628243,3906712⟩,
  ⟨3628201,3906674⟩,
  ⟨3628159,3906636⟩,
  ⟨3628117,3906598⟩,
  ⟨3628075,3906560⟩,
  ⟨3628033,3906521⟩,
  ⟨3627991,3906483⟩,
  ⟨3627948,3906445⟩,
  ⟨3627906,3906407⟩,
  ⟨3627864,3906369⟩,
  ⟨3627822,3906330⟩,
  ⟨3627780,3906292⟩,
  ⟨3627738,3906254⟩,
  ⟨3627696,3906216⟩,
  ⟨3627654,3906178⟩,
  ⟨3627612,3906140⟩,
  ⟨3627570,3906101⟩,
  ⟨3627528,3906063⟩
]

theorem screenB564600Block12640_12672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12640 screenB564600Boundary12672 screenB564600Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12640 screenB564600Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12672_12704 : List CellEndpoint := [
  ⟨3627486,3906025⟩,
  ⟨3627443,3905987⟩,
  ⟨3627401,3905949⟩,
  ⟨3627359,3905911⟩,
  ⟨3627317,3905873⟩,
  ⟨3627275,3905834⟩,
  ⟨3627233,3905796⟩,
  ⟨3627191,3905758⟩,
  ⟨3627149,3905720⟩,
  ⟨3627107,3905682⟩,
  ⟨3627065,3905644⟩,
  ⟨3627023,3905606⟩,
  ⟨3626981,3905567⟩,
  ⟨3626939,3905529⟩,
  ⟨3626897,3905491⟩,
  ⟨3626855,3905453⟩,
  ⟨3626813,3905415⟩,
  ⟨3626771,3905377⟩,
  ⟨3626729,3905339⟩,
  ⟨3626687,3905301⟩,
  ⟨3626645,3905263⟩,
  ⟨3626603,3905224⟩,
  ⟨3626561,3905186⟩,
  ⟨3626519,3905148⟩,
  ⟨3626477,3905110⟩,
  ⟨3626435,3905072⟩,
  ⟨3626393,3905034⟩,
  ⟨3626351,3904996⟩,
  ⟨3626309,3904958⟩,
  ⟨3626267,3904920⟩,
  ⟨3626225,3904882⟩,
  ⟨3626183,3904844⟩
]

theorem screenB564600Block12672_12704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12672 screenB564600Boundary12704 screenB564600Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12672 screenB564600Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12704_12736 : List CellEndpoint := [
  ⟨3626141,3904805⟩,
  ⟨3626099,3904767⟩,
  ⟨3626057,3904729⟩,
  ⟨3626015,3904691⟩,
  ⟨3625973,3904653⟩,
  ⟨3625931,3904615⟩,
  ⟨3625889,3904577⟩,
  ⟨3625847,3904539⟩,
  ⟨3625805,3904501⟩,
  ⟨3625763,3904463⟩,
  ⟨3625721,3904425⟩,
  ⟨3625679,3904387⟩,
  ⟨3625637,3904349⟩,
  ⟨3625595,3904311⟩,
  ⟨3625553,3904273⟩,
  ⟨3625511,3904235⟩,
  ⟨3625469,3904197⟩,
  ⟨3625427,3904159⟩,
  ⟨3625385,3904121⟩,
  ⟨3625343,3904083⟩,
  ⟨3625301,3904044⟩,
  ⟨3625260,3904006⟩,
  ⟨3625218,3903968⟩,
  ⟨3625176,3903930⟩,
  ⟨3625134,3903892⟩,
  ⟨3625092,3903854⟩,
  ⟨3625050,3903816⟩,
  ⟨3625008,3903778⟩,
  ⟨3624966,3903740⟩,
  ⟨3624924,3903702⟩,
  ⟨3624882,3903664⟩,
  ⟨3624840,3903626⟩
]

theorem screenB564600Block12704_12736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12704 screenB564600Boundary12736 screenB564600Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12704 screenB564600Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12736_12768 : List CellEndpoint := [
  ⟨3624798,3903588⟩,
  ⟨3624757,3903550⟩,
  ⟨3624715,3903512⟩,
  ⟨3624673,3903474⟩,
  ⟨3624631,3903437⟩,
  ⟨3624589,3903399⟩,
  ⟨3624547,3903361⟩,
  ⟨3624505,3903323⟩,
  ⟨3624463,3903285⟩,
  ⟨3624421,3903247⟩,
  ⟨3624380,3903209⟩,
  ⟨3624338,3903171⟩,
  ⟨3624296,3903133⟩,
  ⟨3624254,3903095⟩,
  ⟨3624212,3903057⟩,
  ⟨3624170,3903019⟩,
  ⟨3624128,3902981⟩,
  ⟨3624086,3902943⟩,
  ⟨3624045,3902905⟩,
  ⟨3624003,3902867⟩,
  ⟨3623961,3902829⟩,
  ⟨3623919,3902791⟩,
  ⟨3623877,3902753⟩,
  ⟨3623835,3902715⟩,
  ⟨3623794,3902677⟩,
  ⟨3623752,3902640⟩,
  ⟨3623710,3902602⟩,
  ⟨3623668,3902564⟩,
  ⟨3623626,3902526⟩,
  ⟨3623584,3902488⟩,
  ⟨3623543,3902450⟩,
  ⟨3623501,3902412⟩
]

theorem screenB564600Block12736_12768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12736 screenB564600Boundary12768 screenB564600Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12736 screenB564600Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12768_12800 : List CellEndpoint := [
  ⟨3623459,3902374⟩,
  ⟨3623417,3902336⟩,
  ⟨3623375,3902298⟩,
  ⟨3623333,3902260⟩,
  ⟨3623292,3902223⟩,
  ⟨3623250,3902185⟩,
  ⟨3623208,3902147⟩,
  ⟨3623166,3902109⟩,
  ⟨3623124,3902071⟩,
  ⟨3623083,3902033⟩,
  ⟨3623041,3901995⟩,
  ⟨3622999,3901957⟩,
  ⟨3622957,3901920⟩,
  ⟨3622915,3901882⟩,
  ⟨3622874,3901844⟩,
  ⟨3622832,3901806⟩,
  ⟨3622790,3901768⟩,
  ⟨3622748,3901730⟩,
  ⟨3622706,3901692⟩,
  ⟨3622665,3901654⟩,
  ⟨3622623,3901617⟩,
  ⟨3622581,3901579⟩,
  ⟨3622539,3901541⟩,
  ⟨3622498,3901503⟩,
  ⟨3622456,3901465⟩,
  ⟨3622414,3901427⟩,
  ⟨3622372,3901390⟩,
  ⟨3622331,3901352⟩,
  ⟨3622289,3901314⟩,
  ⟨3622247,3901276⟩,
  ⟨3622205,3901238⟩,
  ⟨3622164,3901200⟩
]

theorem screenB564600Block12768_12800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12768 screenB564600Boundary12800 screenB564600Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12768 screenB564600Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12800_12832 : List CellEndpoint := [
  ⟨3622122,3901163⟩,
  ⟨3622080,3901125⟩,
  ⟨3622038,3901087⟩,
  ⟨3621997,3901049⟩,
  ⟨3621955,3901011⟩,
  ⟨3621913,3900974⟩,
  ⟨3621872,3900936⟩,
  ⟨3621830,3900898⟩,
  ⟨3621788,3900860⟩,
  ⟨3621746,3900822⟩,
  ⟨3621705,3900785⟩,
  ⟨3621663,3900747⟩,
  ⟨3621621,3900709⟩,
  ⟨3621580,3900671⟩,
  ⟨3621538,3900633⟩,
  ⟨3621496,3900596⟩,
  ⟨3621454,3900558⟩,
  ⟨3621413,3900520⟩,
  ⟨3621371,3900482⟩,
  ⟨3621329,3900445⟩,
  ⟨3621288,3900407⟩,
  ⟨3621246,3900369⟩,
  ⟨3621204,3900331⟩,
  ⟨3621163,3900293⟩,
  ⟨3621121,3900256⟩,
  ⟨3621079,3900218⟩,
  ⟨3621038,3900180⟩,
  ⟨3620996,3900142⟩,
  ⟨3620954,3900105⟩,
  ⟨3620913,3900067⟩,
  ⟨3620871,3900029⟩,
  ⟨3620829,3899991⟩
]

theorem screenB564600Block12800_12832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12800 screenB564600Boundary12832 screenB564600Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12800 screenB564600Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12832_12864 : List CellEndpoint := [
  ⟨3620788,3899954⟩,
  ⟨3620746,3899916⟩,
  ⟨3620704,3899878⟩,
  ⟨3620663,3899841⟩,
  ⟨3620621,3899803⟩,
  ⟨3620579,3899765⟩,
  ⟨3620538,3899727⟩,
  ⟨3620496,3899690⟩,
  ⟨3620454,3899652⟩,
  ⟨3620413,3899614⟩,
  ⟨3620371,3899576⟩,
  ⟨3620329,3899539⟩,
  ⟨3620288,3899501⟩,
  ⟨3620246,3899463⟩,
  ⟨3620205,3899426⟩,
  ⟨3620163,3899388⟩,
  ⟨3620121,3899350⟩,
  ⟨3620080,3899313⟩,
  ⟨3620038,3899275⟩,
  ⟨3619997,3899237⟩,
  ⟨3619955,3899200⟩,
  ⟨3619913,3899162⟩,
  ⟨3619872,3899124⟩,
  ⟨3619830,3899086⟩,
  ⟨3619789,3899049⟩,
  ⟨3619747,3899011⟩,
  ⟨3619705,3898973⟩,
  ⟨3619664,3898936⟩,
  ⟨3619622,3898898⟩,
  ⟨3619581,3898860⟩,
  ⟨3619539,3898823⟩,
  ⟨3619497,3898785⟩
]

theorem screenB564600Block12832_12864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12832 screenB564600Boundary12864 screenB564600Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12832 screenB564600Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12864_12896 : List CellEndpoint := [
  ⟨3619456,3898748⟩,
  ⟨3619414,3898710⟩,
  ⟨3619373,3898672⟩,
  ⟨3619331,3898635⟩,
  ⟨3619290,3898597⟩,
  ⟨3619248,3898559⟩,
  ⟨3619206,3898522⟩,
  ⟨3619165,3898484⟩,
  ⟨3619123,3898446⟩,
  ⟨3619082,3898409⟩,
  ⟨3619040,3898371⟩,
  ⟨3618999,3898334⟩,
  ⟨3618957,3898296⟩,
  ⟨3618916,3898258⟩,
  ⟨3618874,3898221⟩,
  ⟨3618833,3898183⟩,
  ⟨3618791,3898145⟩,
  ⟨3618750,3898108⟩,
  ⟨3618708,3898070⟩,
  ⟨3618666,3898033⟩,
  ⟨3618625,3897995⟩,
  ⟨3618583,3897957⟩,
  ⟨3618542,3897920⟩,
  ⟨3618500,3897882⟩,
  ⟨3618459,3897845⟩,
  ⟨3618417,3897807⟩,
  ⟨3618376,3897769⟩,
  ⟨3618334,3897732⟩,
  ⟨3618293,3897694⟩,
  ⟨3618251,3897657⟩,
  ⟨3618210,3897619⟩,
  ⟨3618168,3897582⟩
]

theorem screenB564600Block12864_12896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12864 screenB564600Boundary12896 screenB564600Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12864 screenB564600Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12896_12928 : List CellEndpoint := [
  ⟨3618127,3897544⟩,
  ⟨3618085,3897506⟩,
  ⟨3618044,3897469⟩,
  ⟨3618002,3897431⟩,
  ⟨3617961,3897394⟩,
  ⟨3617919,3897356⟩,
  ⟨3617878,3897319⟩,
  ⟨3617837,3897281⟩,
  ⟨3617795,3897244⟩,
  ⟨3617754,3897206⟩,
  ⟨3617712,3897168⟩,
  ⟨3617671,3897131⟩,
  ⟨3617629,3897093⟩,
  ⟨3617588,3897056⟩,
  ⟨3617546,3897018⟩,
  ⟨3617505,3896981⟩,
  ⟨3617463,3896943⟩,
  ⟨3617422,3896906⟩,
  ⟨3617380,3896868⟩,
  ⟨3617339,3896831⟩,
  ⟨3617298,3896793⟩,
  ⟨3617256,3896756⟩,
  ⟨3617215,3896718⟩,
  ⟨3617173,3896681⟩,
  ⟨3617132,3896643⟩,
  ⟨3617090,3896606⟩,
  ⟨3617049,3896568⟩,
  ⟨3617007,3896531⟩,
  ⟨3616966,3896493⟩,
  ⟨3616925,3896456⟩,
  ⟨3616883,3896418⟩,
  ⟨3616842,3896381⟩
]

theorem screenB564600Block12896_12928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12896 screenB564600Boundary12928 screenB564600Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12896 screenB564600Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12928_12960 : List CellEndpoint := [
  ⟨3616800,3896343⟩,
  ⟨3616759,3896306⟩,
  ⟨3616718,3896268⟩,
  ⟨3616676,3896231⟩,
  ⟨3616635,3896193⟩,
  ⟨3616593,3896156⟩,
  ⟨3616552,3896118⟩,
  ⟨3616511,3896081⟩,
  ⟨3616469,3896043⟩,
  ⟨3616428,3896006⟩,
  ⟨3616386,3895968⟩,
  ⟨3616345,3895931⟩,
  ⟨3616304,3895893⟩,
  ⟨3616262,3895856⟩,
  ⟨3616221,3895819⟩,
  ⟨3616179,3895781⟩,
  ⟨3616138,3895744⟩,
  ⟨3616097,3895706⟩,
  ⟨3616055,3895669⟩,
  ⟨3616014,3895631⟩,
  ⟨3615973,3895594⟩,
  ⟨3615931,3895556⟩,
  ⟨3615890,3895519⟩,
  ⟨3615849,3895482⟩,
  ⟨3615807,3895444⟩,
  ⟨3615766,3895407⟩,
  ⟨3615724,3895369⟩,
  ⟨3615683,3895332⟩,
  ⟨3615642,3895294⟩,
  ⟨3615600,3895257⟩,
  ⟨3615559,3895220⟩,
  ⟨3615518,3895182⟩
]

theorem screenB564600Block12928_12960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12928 screenB564600Boundary12960 screenB564600Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12928 screenB564600Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12960_12992 : List CellEndpoint := [
  ⟨3615476,3895145⟩,
  ⟨3615435,3895107⟩,
  ⟨3615394,3895070⟩,
  ⟨3615352,3895033⟩,
  ⟨3615311,3894995⟩,
  ⟨3615270,3894958⟩,
  ⟨3615228,3894920⟩,
  ⟨3615187,3894883⟩,
  ⟨3615146,3894846⟩,
  ⟨3615104,3894808⟩,
  ⟨3615063,3894771⟩,
  ⟨3615022,3894734⟩,
  ⟨3614981,3894696⟩,
  ⟨3614939,3894659⟩,
  ⟨3614898,3894621⟩,
  ⟨3614857,3894584⟩,
  ⟨3614815,3894547⟩,
  ⟨3614774,3894509⟩,
  ⟨3614733,3894472⟩,
  ⟨3614691,3894435⟩,
  ⟨3614650,3894397⟩,
  ⟨3614609,3894360⟩,
  ⟨3614568,3894323⟩,
  ⟨3614526,3894285⟩,
  ⟨3614485,3894248⟩,
  ⟨3614444,3894211⟩,
  ⟨3614403,3894173⟩,
  ⟨3614361,3894136⟩,
  ⟨3614320,3894099⟩,
  ⟨3614279,3894061⟩,
  ⟨3614238,3894024⟩,
  ⟨3614196,3893987⟩
]

theorem screenB564600Block12960_12992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12960 screenB564600Boundary12992 screenB564600Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12960 screenB564600Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12992_13024 : List CellEndpoint := [
  ⟨3614155,3893949⟩,
  ⟨3614114,3893912⟩,
  ⟨3614073,3893875⟩,
  ⟨3614031,3893837⟩,
  ⟨3613990,3893800⟩,
  ⟨3613949,3893763⟩,
  ⟨3613908,3893725⟩,
  ⟨3613866,3893688⟩,
  ⟨3613825,3893651⟩,
  ⟨3613784,3893613⟩,
  ⟨3613743,3893576⟩,
  ⟨3613701,3893539⟩,
  ⟨3613660,3893502⟩,
  ⟨3613619,3893464⟩,
  ⟨3613578,3893427⟩,
  ⟨3613537,3893390⟩,
  ⟨3613495,3893352⟩,
  ⟨3613454,3893315⟩,
  ⟨3613413,3893278⟩,
  ⟨3613372,3893241⟩,
  ⟨3613331,3893203⟩,
  ⟨3613289,3893166⟩,
  ⟨3613248,3893129⟩,
  ⟨3613207,3893091⟩,
  ⟨3613166,3893054⟩,
  ⟨3613125,3893017⟩,
  ⟨3613083,3892980⟩,
  ⟨3613042,3892942⟩,
  ⟨3613001,3892905⟩,
  ⟨3612960,3892868⟩,
  ⟨3612919,3892831⟩,
  ⟨3612878,3892793⟩
]

theorem screenB564600Block12992_13024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12992 screenB564600Boundary13024 screenB564600Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 12992 screenB564600Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13024_13056 : List CellEndpoint := [
  ⟨3612836,3892756⟩,
  ⟨3612795,3892719⟩,
  ⟨3612754,3892682⟩,
  ⟨3612713,3892644⟩,
  ⟨3612672,3892607⟩,
  ⟨3612631,3892570⟩,
  ⟨3612589,3892533⟩,
  ⟨3612548,3892496⟩,
  ⟨3612507,3892458⟩,
  ⟨3612466,3892421⟩,
  ⟨3612425,3892384⟩,
  ⟨3612384,3892347⟩,
  ⟨3612343,3892309⟩,
  ⟨3612301,3892272⟩,
  ⟨3612260,3892235⟩,
  ⟨3612219,3892198⟩,
  ⟨3612178,3892161⟩,
  ⟨3612137,3892123⟩,
  ⟨3612096,3892086⟩,
  ⟨3612055,3892049⟩,
  ⟨3612014,3892012⟩,
  ⟨3611972,3891975⟩,
  ⟨3611931,3891937⟩,
  ⟨3611890,3891900⟩,
  ⟨3611849,3891863⟩,
  ⟨3611808,3891826⟩,
  ⟨3611767,3891789⟩,
  ⟨3611726,3891752⟩,
  ⟨3611685,3891714⟩,
  ⟨3611644,3891677⟩,
  ⟨3611603,3891640⟩,
  ⟨3611561,3891603⟩
]

theorem screenB564600Block13024_13056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13024 screenB564600Boundary13056 screenB564600Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13024 screenB564600Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13056_13088 : List CellEndpoint := [
  ⟨3611520,3891566⟩,
  ⟨3611479,3891529⟩,
  ⟨3611438,3891491⟩,
  ⟨3611397,3891454⟩,
  ⟨3611356,3891417⟩,
  ⟨3611315,3891380⟩,
  ⟨3611274,3891343⟩,
  ⟨3611233,3891306⟩,
  ⟨3611192,3891269⟩,
  ⟨3611151,3891231⟩,
  ⟨3611110,3891194⟩,
  ⟨3611068,3891157⟩,
  ⟨3611027,3891120⟩,
  ⟨3610986,3891083⟩,
  ⟨3610945,3891046⟩,
  ⟨3610904,3891009⟩,
  ⟨3610863,3890972⟩,
  ⟨3610822,3890934⟩,
  ⟨3610781,3890897⟩,
  ⟨3610740,3890860⟩,
  ⟨3610699,3890823⟩,
  ⟨3610658,3890786⟩,
  ⟨3610617,3890749⟩,
  ⟨3610576,3890712⟩,
  ⟨3610535,3890675⟩,
  ⟨3610494,3890638⟩,
  ⟨3610453,3890600⟩,
  ⟨3610412,3890563⟩,
  ⟨3610371,3890526⟩,
  ⟨3610330,3890489⟩,
  ⟨3610289,3890452⟩,
  ⟨3610248,3890415⟩
]

theorem screenB564600Block13056_13088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13056 screenB564600Boundary13088 screenB564600Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13056 screenB564600Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13088_13120 : List CellEndpoint := [
  ⟨3610206,3890378⟩,
  ⟨3610165,3890341⟩,
  ⟨3610124,3890304⟩,
  ⟨3610083,3890267⟩,
  ⟨3610042,3890230⟩,
  ⟨3610001,3890193⟩,
  ⟨3609960,3890156⟩,
  ⟨3609919,3890118⟩,
  ⟨3609878,3890081⟩,
  ⟨3609837,3890044⟩,
  ⟨3609796,3890007⟩,
  ⟨3609755,3889970⟩,
  ⟨3609714,3889933⟩,
  ⟨3609673,3889896⟩,
  ⟨3609632,3889859⟩,
  ⟨3609592,3889822⟩,
  ⟨3609551,3889785⟩,
  ⟨3609510,3889748⟩,
  ⟨3609469,3889711⟩,
  ⟨3609428,3889674⟩,
  ⟨3609387,3889637⟩,
  ⟨3609346,3889600⟩,
  ⟨3609305,3889563⟩,
  ⟨3609264,3889526⟩,
  ⟨3609223,3889489⟩,
  ⟨3609182,3889452⟩,
  ⟨3609141,3889415⟩,
  ⟨3609100,3889378⟩,
  ⟨3609059,3889341⟩,
  ⟨3609018,3889304⟩,
  ⟨3608977,3889267⟩,
  ⟨3608936,3889230⟩
]

theorem screenB564600Block13088_13120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13088 screenB564600Boundary13120 screenB564600Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13088 screenB564600Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13120_13152 : List CellEndpoint := [
  ⟨3608895,3889193⟩,
  ⟨3608854,3889156⟩,
  ⟨3608813,3889119⟩,
  ⟨3608772,3889082⟩,
  ⟨3608731,3889045⟩,
  ⟨3608691,3889008⟩,
  ⟨3608650,3888971⟩,
  ⟨3608609,3888934⟩,
  ⟨3608568,3888897⟩,
  ⟨3608527,3888860⟩,
  ⟨3608486,3888823⟩,
  ⟨3608445,3888786⟩,
  ⟨3608404,3888749⟩,
  ⟨3608363,3888712⟩,
  ⟨3608322,3888675⟩,
  ⟨3608281,3888638⟩,
  ⟨3608241,3888601⟩,
  ⟨3608200,3888564⟩,
  ⟨3608159,3888527⟩,
  ⟨3608118,3888490⟩,
  ⟨3608077,3888453⟩,
  ⟨3608036,3888416⟩,
  ⟨3607995,3888379⟩,
  ⟨3607954,3888342⟩,
  ⟨3607914,3888305⟩,
  ⟨3607873,3888268⟩,
  ⟨3607832,3888232⟩,
  ⟨3607791,3888195⟩,
  ⟨3607750,3888158⟩,
  ⟨3607709,3888121⟩,
  ⟨3607668,3888084⟩,
  ⟨3607627,3888047⟩
]

theorem screenB564600Block13120_13152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13120 screenB564600Boundary13152 screenB564600Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13120 screenB564600Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13152_13184 : List CellEndpoint := [
  ⟨3607587,3888010⟩,
  ⟨3607546,3887973⟩,
  ⟨3607505,3887936⟩,
  ⟨3607464,3887899⟩,
  ⟨3607423,3887862⟩,
  ⟨3607382,3887825⟩,
  ⟨3607342,3887789⟩,
  ⟨3607301,3887752⟩,
  ⟨3607260,3887715⟩,
  ⟨3607219,3887678⟩,
  ⟨3607178,3887641⟩,
  ⟨3607137,3887604⟩,
  ⟨3607097,3887567⟩,
  ⟨3607056,3887530⟩,
  ⟨3607015,3887493⟩,
  ⟨3606974,3887456⟩,
  ⟨3606933,3887420⟩,
  ⟨3606892,3887383⟩,
  ⟨3606852,3887346⟩,
  ⟨3606811,3887309⟩,
  ⟨3606770,3887272⟩,
  ⟨3606729,3887235⟩,
  ⟨3606688,3887198⟩,
  ⟨3606648,3887162⟩,
  ⟨3606607,3887125⟩,
  ⟨3606566,3887088⟩,
  ⟨3606525,3887051⟩,
  ⟨3606485,3887014⟩,
  ⟨3606444,3886977⟩,
  ⟨3606403,3886940⟩,
  ⟨3606362,3886904⟩,
  ⟨3606321,3886867⟩
]

theorem screenB564600Block13152_13184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13152 screenB564600Boundary13184 screenB564600Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13152 screenB564600Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13184_13216 : List CellEndpoint := [
  ⟨3606281,3886830⟩,
  ⟨3606240,3886793⟩,
  ⟨3606199,3886756⟩,
  ⟨3606158,3886719⟩,
  ⟨3606118,3886683⟩,
  ⟨3606077,3886646⟩,
  ⟨3606036,3886609⟩,
  ⟨3605995,3886572⟩,
  ⟨3605955,3886535⟩,
  ⟨3605914,3886498⟩,
  ⟨3605873,3886462⟩,
  ⟨3605832,3886425⟩,
  ⟨3605792,3886388⟩,
  ⟨3605751,3886351⟩,
  ⟨3605710,3886314⟩,
  ⟨3605669,3886278⟩,
  ⟨3605629,3886241⟩,
  ⟨3605588,3886204⟩,
  ⟨3605547,3886167⟩,
  ⟨3605506,3886130⟩,
  ⟨3605466,3886094⟩,
  ⟨3605425,3886057⟩,
  ⟨3605384,3886020⟩,
  ⟨3605343,3885983⟩,
  ⟨3605303,3885946⟩,
  ⟨3605262,3885910⟩,
  ⟨3605221,3885873⟩,
  ⟨3605181,3885836⟩,
  ⟨3605140,3885799⟩,
  ⟨3605099,3885763⟩,
  ⟨3605058,3885726⟩,
  ⟨3605018,3885689⟩
]

theorem screenB564600Block13184_13216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13184 screenB564600Boundary13216 screenB564600Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13184 screenB564600Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13216_13248 : List CellEndpoint := [
  ⟨3604977,3885652⟩,
  ⟨3604936,3885615⟩,
  ⟨3604896,3885579⟩,
  ⟨3604855,3885542⟩,
  ⟨3604814,3885505⟩,
  ⟨3604774,3885468⟩,
  ⟨3604733,3885432⟩,
  ⟨3604692,3885395⟩,
  ⟨3604651,3885358⟩,
  ⟨3604611,3885322⟩,
  ⟨3604570,3885285⟩,
  ⟨3604529,3885248⟩,
  ⟨3604489,3885211⟩,
  ⟨3604448,3885175⟩,
  ⟨3604407,3885138⟩,
  ⟨3604367,3885101⟩,
  ⟨3604326,3885064⟩,
  ⟨3604285,3885028⟩,
  ⟨3604245,3884991⟩,
  ⟨3604204,3884954⟩,
  ⟨3604163,3884918⟩,
  ⟨3604123,3884881⟩,
  ⟨3604082,3884844⟩,
  ⟨3604041,3884807⟩,
  ⟨3604001,3884771⟩,
  ⟨3603960,3884734⟩,
  ⟨3603920,3884697⟩,
  ⟨3603879,3884661⟩,
  ⟨3603838,3884624⟩,
  ⟨3603798,3884587⟩,
  ⟨3603757,3884551⟩,
  ⟨3603716,3884514⟩
]

theorem screenB564600Block13216_13248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13216 screenB564600Boundary13248 screenB564600Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13216 screenB564600Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13248_13280 : List CellEndpoint := [
  ⟨3603676,3884477⟩,
  ⟨3603635,3884441⟩,
  ⟨3603594,3884404⟩,
  ⟨3603554,3884367⟩,
  ⟨3603513,3884330⟩,
  ⟨3603473,3884294⟩,
  ⟨3603432,3884257⟩,
  ⟨3603391,3884220⟩,
  ⟨3603351,3884184⟩,
  ⟨3603310,3884147⟩,
  ⟨3603270,3884110⟩,
  ⟨3603229,3884074⟩,
  ⟨3603188,3884037⟩,
  ⟨3603148,3884001⟩,
  ⟨3603107,3883964⟩,
  ⟨3603067,3883927⟩,
  ⟨3603026,3883891⟩,
  ⟨3602985,3883854⟩,
  ⟨3602945,3883817⟩,
  ⟨3602904,3883781⟩,
  ⟨3602864,3883744⟩,
  ⟨3602823,3883707⟩,
  ⟨3602783,3883671⟩,
  ⟨3602742,3883634⟩,
  ⟨3602701,3883598⟩,
  ⟨3602661,3883561⟩,
  ⟨3602620,3883524⟩,
  ⟨3602580,3883488⟩,
  ⟨3602539,3883451⟩,
  ⟨3602499,3883414⟩,
  ⟨3602458,3883378⟩,
  ⟨3602418,3883341⟩
]

theorem screenB564600Block13248_13280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13248 screenB564600Boundary13280 screenB564600Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13248 screenB564600Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13280_13312 : List CellEndpoint := [
  ⟨3602377,3883305⟩,
  ⟨3602336,3883268⟩,
  ⟨3602296,3883231⟩,
  ⟨3602255,3883195⟩,
  ⟨3602215,3883158⟩,
  ⟨3602174,3883122⟩,
  ⟨3602134,3883085⟩,
  ⟨3602093,3883048⟩,
  ⟨3602053,3883012⟩,
  ⟨3602012,3882975⟩,
  ⟨3601972,3882939⟩,
  ⟨3601931,3882902⟩,
  ⟨3601891,3882866⟩,
  ⟨3601850,3882829⟩,
  ⟨3601810,3882792⟩,
  ⟨3601769,3882756⟩,
  ⟨3601729,3882719⟩,
  ⟨3601688,3882683⟩,
  ⟨3601648,3882646⟩,
  ⟨3601607,3882610⟩,
  ⟨3601567,3882573⟩,
  ⟨3601526,3882537⟩,
  ⟨3601486,3882500⟩,
  ⟨3601445,3882463⟩,
  ⟨3601405,3882427⟩,
  ⟨3601364,3882390⟩,
  ⟨3601324,3882354⟩,
  ⟨3601283,3882317⟩,
  ⟨3601243,3882281⟩,
  ⟨3601202,3882244⟩,
  ⟨3601162,3882208⟩,
  ⟨3601121,3882171⟩
]

theorem screenB564600Block13280_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13280 screenB564600Boundary13312 screenB564600Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13280 screenB564600Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows12288_12352 : List CellEndpoint := screenB564600Rows12288_12320++screenB564600Rows12320_12352
theorem screenB564600Block12288_12352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary12352 screenB564600Rows12288_12352 :=
  screenB564600Block12288_12320.append screenB564600Block12320_12352

def screenB564600Rows12352_12416 : List CellEndpoint := screenB564600Rows12352_12384++screenB564600Rows12384_12416
theorem screenB564600Block12352_12416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12352 screenB564600Boundary12416 screenB564600Rows12352_12416 :=
  screenB564600Block12352_12384.append screenB564600Block12384_12416

def screenB564600Rows12288_12416 : List CellEndpoint := screenB564600Rows12288_12352++screenB564600Rows12352_12416
theorem screenB564600Block12288_12416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary12416 screenB564600Rows12288_12416 :=
  screenB564600Block12288_12352.append screenB564600Block12352_12416

def screenB564600Rows12416_12480 : List CellEndpoint := screenB564600Rows12416_12448++screenB564600Rows12448_12480
theorem screenB564600Block12416_12480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12416 screenB564600Boundary12480 screenB564600Rows12416_12480 :=
  screenB564600Block12416_12448.append screenB564600Block12448_12480

def screenB564600Rows12480_12544 : List CellEndpoint := screenB564600Rows12480_12512++screenB564600Rows12512_12544
theorem screenB564600Block12480_12544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12480 screenB564600Boundary12544 screenB564600Rows12480_12544 :=
  screenB564600Block12480_12512.append screenB564600Block12512_12544

def screenB564600Rows12416_12544 : List CellEndpoint := screenB564600Rows12416_12480++screenB564600Rows12480_12544
theorem screenB564600Block12416_12544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12416 screenB564600Boundary12544 screenB564600Rows12416_12544 :=
  screenB564600Block12416_12480.append screenB564600Block12480_12544

def screenB564600Rows12288_12544 : List CellEndpoint := screenB564600Rows12288_12416++screenB564600Rows12416_12544
theorem screenB564600Block12288_12544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary12544 screenB564600Rows12288_12544 :=
  screenB564600Block12288_12416.append screenB564600Block12416_12544

def screenB564600Rows12544_12608 : List CellEndpoint := screenB564600Rows12544_12576++screenB564600Rows12576_12608
theorem screenB564600Block12544_12608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12544 screenB564600Boundary12608 screenB564600Rows12544_12608 :=
  screenB564600Block12544_12576.append screenB564600Block12576_12608

def screenB564600Rows12608_12672 : List CellEndpoint := screenB564600Rows12608_12640++screenB564600Rows12640_12672
theorem screenB564600Block12608_12672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12608 screenB564600Boundary12672 screenB564600Rows12608_12672 :=
  screenB564600Block12608_12640.append screenB564600Block12640_12672

def screenB564600Rows12544_12672 : List CellEndpoint := screenB564600Rows12544_12608++screenB564600Rows12608_12672
theorem screenB564600Block12544_12672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12544 screenB564600Boundary12672 screenB564600Rows12544_12672 :=
  screenB564600Block12544_12608.append screenB564600Block12608_12672

def screenB564600Rows12672_12736 : List CellEndpoint := screenB564600Rows12672_12704++screenB564600Rows12704_12736
theorem screenB564600Block12672_12736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12672 screenB564600Boundary12736 screenB564600Rows12672_12736 :=
  screenB564600Block12672_12704.append screenB564600Block12704_12736

def screenB564600Rows12736_12800 : List CellEndpoint := screenB564600Rows12736_12768++screenB564600Rows12768_12800
theorem screenB564600Block12736_12800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12736 screenB564600Boundary12800 screenB564600Rows12736_12800 :=
  screenB564600Block12736_12768.append screenB564600Block12768_12800

def screenB564600Rows12672_12800 : List CellEndpoint := screenB564600Rows12672_12736++screenB564600Rows12736_12800
theorem screenB564600Block12672_12800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12672 screenB564600Boundary12800 screenB564600Rows12672_12800 :=
  screenB564600Block12672_12736.append screenB564600Block12736_12800

def screenB564600Rows12544_12800 : List CellEndpoint := screenB564600Rows12544_12672++screenB564600Rows12672_12800
theorem screenB564600Block12544_12800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12544 screenB564600Boundary12800 screenB564600Rows12544_12800 :=
  screenB564600Block12544_12672.append screenB564600Block12672_12800

def screenB564600Rows12288_12800 : List CellEndpoint := screenB564600Rows12288_12544++screenB564600Rows12544_12800
theorem screenB564600Block12288_12800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary12800 screenB564600Rows12288_12800 :=
  screenB564600Block12288_12544.append screenB564600Block12544_12800

def screenB564600Rows12800_12864 : List CellEndpoint := screenB564600Rows12800_12832++screenB564600Rows12832_12864
theorem screenB564600Block12800_12864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12800 screenB564600Boundary12864 screenB564600Rows12800_12864 :=
  screenB564600Block12800_12832.append screenB564600Block12832_12864

def screenB564600Rows12864_12928 : List CellEndpoint := screenB564600Rows12864_12896++screenB564600Rows12896_12928
theorem screenB564600Block12864_12928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12864 screenB564600Boundary12928 screenB564600Rows12864_12928 :=
  screenB564600Block12864_12896.append screenB564600Block12896_12928

def screenB564600Rows12800_12928 : List CellEndpoint := screenB564600Rows12800_12864++screenB564600Rows12864_12928
theorem screenB564600Block12800_12928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12800 screenB564600Boundary12928 screenB564600Rows12800_12928 :=
  screenB564600Block12800_12864.append screenB564600Block12864_12928

def screenB564600Rows12928_12992 : List CellEndpoint := screenB564600Rows12928_12960++screenB564600Rows12960_12992
theorem screenB564600Block12928_12992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12928 screenB564600Boundary12992 screenB564600Rows12928_12992 :=
  screenB564600Block12928_12960.append screenB564600Block12960_12992

def screenB564600Rows12992_13056 : List CellEndpoint := screenB564600Rows12992_13024++screenB564600Rows13024_13056
theorem screenB564600Block12992_13056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12992 screenB564600Boundary13056 screenB564600Rows12992_13056 :=
  screenB564600Block12992_13024.append screenB564600Block13024_13056

def screenB564600Rows12928_13056 : List CellEndpoint := screenB564600Rows12928_12992++screenB564600Rows12992_13056
theorem screenB564600Block12928_13056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12928 screenB564600Boundary13056 screenB564600Rows12928_13056 :=
  screenB564600Block12928_12992.append screenB564600Block12992_13056

def screenB564600Rows12800_13056 : List CellEndpoint := screenB564600Rows12800_12928++screenB564600Rows12928_13056
theorem screenB564600Block12800_13056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12800 screenB564600Boundary13056 screenB564600Rows12800_13056 :=
  screenB564600Block12800_12928.append screenB564600Block12928_13056

def screenB564600Rows13056_13120 : List CellEndpoint := screenB564600Rows13056_13088++screenB564600Rows13088_13120
theorem screenB564600Block13056_13120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13056 screenB564600Boundary13120 screenB564600Rows13056_13120 :=
  screenB564600Block13056_13088.append screenB564600Block13088_13120

def screenB564600Rows13120_13184 : List CellEndpoint := screenB564600Rows13120_13152++screenB564600Rows13152_13184
theorem screenB564600Block13120_13184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13120 screenB564600Boundary13184 screenB564600Rows13120_13184 :=
  screenB564600Block13120_13152.append screenB564600Block13152_13184

def screenB564600Rows13056_13184 : List CellEndpoint := screenB564600Rows13056_13120++screenB564600Rows13120_13184
theorem screenB564600Block13056_13184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13056 screenB564600Boundary13184 screenB564600Rows13056_13184 :=
  screenB564600Block13056_13120.append screenB564600Block13120_13184

def screenB564600Rows13184_13248 : List CellEndpoint := screenB564600Rows13184_13216++screenB564600Rows13216_13248
theorem screenB564600Block13184_13248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13184 screenB564600Boundary13248 screenB564600Rows13184_13248 :=
  screenB564600Block13184_13216.append screenB564600Block13216_13248

def screenB564600Rows13248_13312 : List CellEndpoint := screenB564600Rows13248_13280++screenB564600Rows13280_13312
theorem screenB564600Block13248_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13248 screenB564600Boundary13312 screenB564600Rows13248_13312 :=
  screenB564600Block13248_13280.append screenB564600Block13280_13312

def screenB564600Rows13184_13312 : List CellEndpoint := screenB564600Rows13184_13248++screenB564600Rows13248_13312
theorem screenB564600Block13184_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13184 screenB564600Boundary13312 screenB564600Rows13184_13312 :=
  screenB564600Block13184_13248.append screenB564600Block13248_13312

def screenB564600Rows13056_13312 : List CellEndpoint := screenB564600Rows13056_13184++screenB564600Rows13184_13312
theorem screenB564600Block13056_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13056 screenB564600Boundary13312 screenB564600Rows13056_13312 :=
  screenB564600Block13056_13184.append screenB564600Block13184_13312

def screenB564600Rows12800_13312 : List CellEndpoint := screenB564600Rows12800_13056++screenB564600Rows13056_13312
theorem screenB564600Block12800_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12800 screenB564600Boundary13312 screenB564600Rows12800_13312 :=
  screenB564600Block12800_13056.append screenB564600Block13056_13312

def screenB564600Rows12288_13312 : List CellEndpoint := screenB564600Rows12288_12800++screenB564600Rows12800_13312
theorem screenB564600Block12288_13312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary13312 screenB564600Rows12288_13312 :=
  screenB564600Block12288_12800.append screenB564600Block12800_13312

end V8.RealModel.ScreenGrid
