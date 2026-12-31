import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows10240_10272 : List CellEndpoint := [
  ⟨3727918,3997940⟩,
  ⟨3727867,3997894⟩,
  ⟨3727817,3997848⟩,
  ⟨3727767,3997801⟩,
  ⟨3727717,3997755⟩,
  ⟨3727667,3997709⟩,
  ⟨3727617,3997663⟩,
  ⟨3727567,3997616⟩,
  ⟨3727517,3997570⟩,
  ⟨3727467,3997524⟩,
  ⟨3727417,3997478⟩,
  ⟨3727367,3997432⟩,
  ⟨3727317,3997385⟩,
  ⟨3727267,3997339⟩,
  ⟨3727217,3997293⟩,
  ⟨3727166,3997247⟩,
  ⟨3727116,3997201⟩,
  ⟨3727066,3997155⟩,
  ⟨3727016,3997108⟩,
  ⟨3726966,3997062⟩,
  ⟨3726916,3997016⟩,
  ⟨3726866,3996970⟩,
  ⟨3726816,3996924⟩,
  ⟨3726766,3996878⟩,
  ⟨3726716,3996831⟩,
  ⟨3726666,3996785⟩,
  ⟨3726616,3996739⟩,
  ⟨3726566,3996693⟩,
  ⟨3726516,3996647⟩,
  ⟨3726466,3996601⟩,
  ⟨3726416,3996555⟩,
  ⟨3726366,3996509⟩
]

theorem screenB541500Block10240_10272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary10272 screenB541500Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10240 screenB541500Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10272_10304 : List CellEndpoint := [
  ⟨3726316,3996462⟩,
  ⟨3726266,3996416⟩,
  ⟨3726216,3996370⟩,
  ⟨3726166,3996324⟩,
  ⟨3726117,3996278⟩,
  ⟨3726067,3996232⟩,
  ⟨3726017,3996186⟩,
  ⟨3725967,3996140⟩,
  ⟨3725917,3996094⟩,
  ⟨3725867,3996048⟩,
  ⟨3725817,3996001⟩,
  ⟨3725767,3995955⟩,
  ⟨3725717,3995909⟩,
  ⟨3725667,3995863⟩,
  ⟨3725617,3995817⟩,
  ⟨3725567,3995771⟩,
  ⟨3725517,3995725⟩,
  ⟨3725467,3995679⟩,
  ⟨3725417,3995633⟩,
  ⟨3725368,3995587⟩,
  ⟨3725318,3995541⟩,
  ⟨3725268,3995495⟩,
  ⟨3725218,3995449⟩,
  ⟨3725168,3995403⟩,
  ⟨3725118,3995357⟩,
  ⟨3725068,3995311⟩,
  ⟨3725018,3995265⟩,
  ⟨3724969,3995219⟩,
  ⟨3724919,3995173⟩,
  ⟨3724869,3995127⟩,
  ⟨3724819,3995081⟩,
  ⟨3724769,3995035⟩
]

theorem screenB541500Block10272_10304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10272 screenB541500Boundary10304 screenB541500Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10272 screenB541500Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10304_10336 : List CellEndpoint := [
  ⟨3724719,3994989⟩,
  ⟨3724669,3994943⟩,
  ⟨3724620,3994897⟩,
  ⟨3724570,3994851⟩,
  ⟨3724520,3994805⟩,
  ⟨3724470,3994759⟩,
  ⟨3724420,3994713⟩,
  ⟨3724370,3994667⟩,
  ⟨3724321,3994621⟩,
  ⟨3724271,3994575⟩,
  ⟨3724221,3994529⟩,
  ⟨3724171,3994483⟩,
  ⟨3724121,3994437⟩,
  ⟨3724072,3994391⟩,
  ⟨3724022,3994345⟩,
  ⟨3723972,3994299⟩,
  ⟨3723922,3994254⟩,
  ⟨3723872,3994208⟩,
  ⟨3723823,3994162⟩,
  ⟨3723773,3994116⟩,
  ⟨3723723,3994070⟩,
  ⟨3723673,3994024⟩,
  ⟨3723624,3993978⟩,
  ⟨3723574,3993932⟩,
  ⟨3723524,3993886⟩,
  ⟨3723474,3993840⟩,
  ⟨3723425,3993794⟩,
  ⟨3723375,3993749⟩,
  ⟨3723325,3993703⟩,
  ⟨3723275,3993657⟩,
  ⟨3723226,3993611⟩,
  ⟨3723176,3993565⟩
]

theorem screenB541500Block10304_10336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10304 screenB541500Boundary10336 screenB541500Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10304 screenB541500Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10336_10368 : List CellEndpoint := [
  ⟨3723126,3993519⟩,
  ⟨3723076,3993473⟩,
  ⟨3723027,3993428⟩,
  ⟨3722977,3993382⟩,
  ⟨3722927,3993336⟩,
  ⟨3722878,3993290⟩,
  ⟨3722828,3993244⟩,
  ⟨3722778,3993198⟩,
  ⟨3722728,3993153⟩,
  ⟨3722679,3993107⟩,
  ⟨3722629,3993061⟩,
  ⟨3722579,3993015⟩,
  ⟨3722530,3992969⟩,
  ⟨3722480,3992923⟩,
  ⟨3722430,3992878⟩,
  ⟨3722381,3992832⟩,
  ⟨3722331,3992786⟩,
  ⟨3722281,3992740⟩,
  ⟨3722232,3992694⟩,
  ⟨3722182,3992649⟩,
  ⟨3722132,3992603⟩,
  ⟨3722083,3992557⟩,
  ⟨3722033,3992511⟩,
  ⟨3721983,3992466⟩,
  ⟨3721934,3992420⟩,
  ⟨3721884,3992374⟩,
  ⟨3721835,3992328⟩,
  ⟨3721785,3992283⟩,
  ⟨3721735,3992237⟩,
  ⟨3721686,3992191⟩,
  ⟨3721636,3992145⟩,
  ⟨3721586,3992100⟩
]

theorem screenB541500Block10336_10368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10336 screenB541500Boundary10368 screenB541500Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10336 screenB541500Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10368_10400 : List CellEndpoint := [
  ⟨3721537,3992054⟩,
  ⟨3721487,3992008⟩,
  ⟨3721438,3991962⟩,
  ⟨3721388,3991917⟩,
  ⟨3721339,3991871⟩,
  ⟨3721289,3991825⟩,
  ⟨3721239,3991779⟩,
  ⟨3721190,3991734⟩,
  ⟨3721140,3991688⟩,
  ⟨3721091,3991642⟩,
  ⟨3721041,3991597⟩,
  ⟨3720992,3991551⟩,
  ⟨3720942,3991505⟩,
  ⟨3720892,3991460⟩,
  ⟨3720843,3991414⟩,
  ⟨3720793,3991368⟩,
  ⟨3720744,3991323⟩,
  ⟨3720694,3991277⟩,
  ⟨3720645,3991231⟩,
  ⟨3720595,3991186⟩,
  ⟨3720546,3991140⟩,
  ⟨3720496,3991094⟩,
  ⟨3720447,3991049⟩,
  ⟨3720397,3991003⟩,
  ⟨3720348,3990957⟩,
  ⟨3720298,3990912⟩,
  ⟨3720249,3990866⟩,
  ⟨3720199,3990820⟩,
  ⟨3720150,3990775⟩,
  ⟨3720100,3990729⟩,
  ⟨3720051,3990684⟩,
  ⟨3720001,3990638⟩
]

theorem screenB541500Block10368_10400 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10368 screenB541500Boundary10400 screenB541500Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10368 screenB541500Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10400_10432 : List CellEndpoint := [
  ⟨3719952,3990592⟩,
  ⟨3719902,3990547⟩,
  ⟨3719853,3990501⟩,
  ⟨3719803,3990456⟩,
  ⟨3719754,3990410⟩,
  ⟨3719704,3990364⟩,
  ⟨3719655,3990319⟩,
  ⟨3719605,3990273⟩,
  ⟨3719556,3990228⟩,
  ⟨3719507,3990182⟩,
  ⟨3719457,3990137⟩,
  ⟨3719408,3990091⟩,
  ⟨3719358,3990045⟩,
  ⟨3719309,3990000⟩,
  ⟨3719259,3989954⟩,
  ⟨3719210,3989909⟩,
  ⟨3719161,3989863⟩,
  ⟨3719111,3989818⟩,
  ⟨3719062,3989772⟩,
  ⟨3719012,3989727⟩,
  ⟨3718963,3989681⟩,
  ⟨3718914,3989635⟩,
  ⟨3718864,3989590⟩,
  ⟨3718815,3989544⟩,
  ⟨3718765,3989499⟩,
  ⟨3718716,3989453⟩,
  ⟨3718667,3989408⟩,
  ⟨3718617,3989362⟩,
  ⟨3718568,3989317⟩,
  ⟨3718519,3989271⟩,
  ⟨3718469,3989226⟩,
  ⟨3718420,3989180⟩
]

theorem screenB541500Block10400_10432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10400 screenB541500Boundary10432 screenB541500Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10400 screenB541500Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10432_10464 : List CellEndpoint := [
  ⟨3718371,3989135⟩,
  ⟨3718321,3989089⟩,
  ⟨3718272,3989044⟩,
  ⟨3718222,3988999⟩,
  ⟨3718173,3988953⟩,
  ⟨3718124,3988908⟩,
  ⟨3718074,3988862⟩,
  ⟨3718025,3988817⟩,
  ⟨3717976,3988771⟩,
  ⟨3717927,3988726⟩,
  ⟨3717877,3988680⟩,
  ⟨3717828,3988635⟩,
  ⟨3717779,3988589⟩,
  ⟨3717729,3988544⟩,
  ⟨3717680,3988499⟩,
  ⟨3717631,3988453⟩,
  ⟨3717581,3988408⟩,
  ⟨3717532,3988362⟩,
  ⟨3717483,3988317⟩,
  ⟨3717434,3988272⟩,
  ⟨3717384,3988226⟩,
  ⟨3717335,3988181⟩,
  ⟨3717286,3988135⟩,
  ⟨3717236,3988090⟩,
  ⟨3717187,3988045⟩,
  ⟨3717138,3987999⟩,
  ⟨3717089,3987954⟩,
  ⟨3717039,3987908⟩,
  ⟨3716990,3987863⟩,
  ⟨3716941,3987818⟩,
  ⟨3716892,3987772⟩,
  ⟨3716842,3987727⟩
]

theorem screenB541500Block10432_10464 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10432 screenB541500Boundary10464 screenB541500Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10432 screenB541500Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10464_10496 : List CellEndpoint := [
  ⟨3716793,3987682⟩,
  ⟨3716744,3987636⟩,
  ⟨3716695,3987591⟩,
  ⟨3716646,3987545⟩,
  ⟨3716596,3987500⟩,
  ⟨3716547,3987455⟩,
  ⟨3716498,3987409⟩,
  ⟨3716449,3987364⟩,
  ⟨3716399,3987319⟩,
  ⟨3716350,3987273⟩,
  ⟨3716301,3987228⟩,
  ⟨3716252,3987183⟩,
  ⟨3716203,3987138⟩,
  ⟨3716154,3987092⟩,
  ⟨3716104,3987047⟩,
  ⟨3716055,3987002⟩,
  ⟨3716006,3986956⟩,
  ⟨3715957,3986911⟩,
  ⟨3715908,3986866⟩,
  ⟨3715858,3986820⟩,
  ⟨3715809,3986775⟩,
  ⟨3715760,3986730⟩,
  ⟨3715711,3986685⟩,
  ⟨3715662,3986639⟩,
  ⟨3715613,3986594⟩,
  ⟨3715564,3986549⟩,
  ⟨3715514,3986504⟩,
  ⟨3715465,3986458⟩,
  ⟨3715416,3986413⟩,
  ⟨3715367,3986368⟩,
  ⟨3715318,3986323⟩,
  ⟨3715269,3986277⟩
]

theorem screenB541500Block10464_10496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10464 screenB541500Boundary10496 screenB541500Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10464 screenB541500Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10496_10528 : List CellEndpoint := [
  ⟨3715220,3986232⟩,
  ⟨3715171,3986187⟩,
  ⟨3715122,3986142⟩,
  ⟨3715072,3986096⟩,
  ⟨3715023,3986051⟩,
  ⟨3714974,3986006⟩,
  ⟨3714925,3985961⟩,
  ⟨3714876,3985916⟩,
  ⟨3714827,3985870⟩,
  ⟨3714778,3985825⟩,
  ⟨3714729,3985780⟩,
  ⟨3714680,3985735⟩,
  ⟨3714631,3985690⟩,
  ⟨3714582,3985644⟩,
  ⟨3714533,3985599⟩,
  ⟨3714484,3985554⟩,
  ⟨3714435,3985509⟩,
  ⟨3714385,3985464⟩,
  ⟨3714336,3985418⟩,
  ⟨3714287,3985373⟩,
  ⟨3714238,3985328⟩,
  ⟨3714189,3985283⟩,
  ⟨3714140,3985238⟩,
  ⟨3714091,3985193⟩,
  ⟨3714042,3985148⟩,
  ⟨3713993,3985102⟩,
  ⟨3713944,3985057⟩,
  ⟨3713895,3985012⟩,
  ⟨3713846,3984967⟩,
  ⟨3713797,3984922⟩,
  ⟨3713748,3984877⟩,
  ⟨3713699,3984832⟩
]

theorem screenB541500Block10496_10528 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10496 screenB541500Boundary10528 screenB541500Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10496 screenB541500Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10528_10560 : List CellEndpoint := [
  ⟨3713650,3984787⟩,
  ⟨3713601,3984741⟩,
  ⟨3713552,3984696⟩,
  ⟨3713503,3984651⟩,
  ⟨3713454,3984606⟩,
  ⟨3713405,3984561⟩,
  ⟨3713356,3984516⟩,
  ⟨3713307,3984471⟩,
  ⟨3713258,3984426⟩,
  ⟨3713209,3984381⟩,
  ⟨3713160,3984336⟩,
  ⟨3713112,3984291⟩,
  ⟨3713063,3984245⟩,
  ⟨3713014,3984200⟩,
  ⟨3712965,3984155⟩,
  ⟨3712916,3984110⟩,
  ⟨3712867,3984065⟩,
  ⟨3712818,3984020⟩,
  ⟨3712769,3983975⟩,
  ⟨3712720,3983930⟩,
  ⟨3712671,3983885⟩,
  ⟨3712622,3983840⟩,
  ⟨3712573,3983795⟩,
  ⟨3712524,3983750⟩,
  ⟨3712476,3983705⟩,
  ⟨3712427,3983660⟩,
  ⟨3712378,3983615⟩,
  ⟨3712329,3983570⟩,
  ⟨3712280,3983525⟩,
  ⟨3712231,3983480⟩,
  ⟨3712182,3983435⟩,
  ⟨3712133,3983390⟩
]

theorem screenB541500Block10528_10560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10528 screenB541500Boundary10560 screenB541500Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10528 screenB541500Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10560_10592 : List CellEndpoint := [
  ⟨3712085,3983345⟩,
  ⟨3712036,3983300⟩,
  ⟨3711987,3983255⟩,
  ⟨3711938,3983210⟩,
  ⟨3711889,3983165⟩,
  ⟨3711840,3983120⟩,
  ⟨3711791,3983075⟩,
  ⟨3711743,3983030⟩,
  ⟨3711694,3982985⟩,
  ⟨3711645,3982940⟩,
  ⟨3711596,3982895⟩,
  ⟨3711547,3982850⟩,
  ⟨3711499,3982805⟩,
  ⟨3711450,3982760⟩,
  ⟨3711401,3982715⟩,
  ⟨3711352,3982670⟩,
  ⟨3711303,3982626⟩,
  ⟨3711254,3982581⟩,
  ⟨3711206,3982536⟩,
  ⟨3711157,3982491⟩,
  ⟨3711108,3982446⟩,
  ⟨3711059,3982401⟩,
  ⟨3711010,3982356⟩,
  ⟨3710962,3982311⟩,
  ⟨3710913,3982266⟩,
  ⟨3710864,3982221⟩,
  ⟨3710815,3982176⟩,
  ⟨3710767,3982132⟩,
  ⟨3710718,3982087⟩,
  ⟨3710669,3982042⟩,
  ⟨3710620,3981997⟩,
  ⟨3710571,3981952⟩
]

theorem screenB541500Block10560_10592 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10560 screenB541500Boundary10592 screenB541500Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10560 screenB541500Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10592_10624 : List CellEndpoint := [
  ⟨3710523,3981907⟩,
  ⟨3710474,3981862⟩,
  ⟨3710425,3981817⟩,
  ⟨3710376,3981773⟩,
  ⟨3710328,3981728⟩,
  ⟨3710279,3981683⟩,
  ⟨3710230,3981638⟩,
  ⟨3710182,3981593⟩,
  ⟨3710133,3981548⟩,
  ⟨3710084,3981504⟩,
  ⟨3710035,3981459⟩,
  ⟨3709987,3981414⟩,
  ⟨3709938,3981369⟩,
  ⟨3709889,3981324⟩,
  ⟨3709841,3981279⟩,
  ⟨3709792,3981235⟩,
  ⟨3709743,3981190⟩,
  ⟨3709694,3981145⟩,
  ⟨3709646,3981100⟩,
  ⟨3709597,3981055⟩,
  ⟨3709548,3981011⟩,
  ⟨3709500,3980966⟩,
  ⟨3709451,3980921⟩,
  ⟨3709402,3980876⟩,
  ⟨3709354,3980831⟩,
  ⟨3709305,3980787⟩,
  ⟨3709256,3980742⟩,
  ⟨3709208,3980697⟩,
  ⟨3709159,3980652⟩,
  ⟨3709110,3980608⟩,
  ⟨3709062,3980563⟩,
  ⟨3709013,3980518⟩
]

theorem screenB541500Block10592_10624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10592 screenB541500Boundary10624 screenB541500Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10592 screenB541500Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10624_10656 : List CellEndpoint := [
  ⟨3708965,3980473⟩,
  ⟨3708916,3980429⟩,
  ⟨3708867,3980384⟩,
  ⟨3708819,3980339⟩,
  ⟨3708770,3980294⟩,
  ⟨3708721,3980250⟩,
  ⟨3708673,3980205⟩,
  ⟨3708624,3980160⟩,
  ⟨3708576,3980115⟩,
  ⟨3708527,3980071⟩,
  ⟨3708478,3980026⟩,
  ⟨3708430,3979981⟩,
  ⟨3708381,3979937⟩,
  ⟨3708333,3979892⟩,
  ⟨3708284,3979847⟩,
  ⟨3708235,3979803⟩,
  ⟨3708187,3979758⟩,
  ⟨3708138,3979713⟩,
  ⟨3708090,3979668⟩,
  ⟨3708041,3979624⟩,
  ⟨3707993,3979579⟩,
  ⟨3707944,3979534⟩,
  ⟨3707896,3979490⟩,
  ⟨3707847,3979445⟩,
  ⟨3707798,3979400⟩,
  ⟨3707750,3979356⟩,
  ⟨3707701,3979311⟩,
  ⟨3707653,3979267⟩,
  ⟨3707604,3979222⟩,
  ⟨3707556,3979177⟩,
  ⟨3707507,3979133⟩,
  ⟨3707459,3979088⟩
]

theorem screenB541500Block10624_10656 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10624 screenB541500Boundary10656 screenB541500Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10624 screenB541500Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10656_10688 : List CellEndpoint := [
  ⟨3707410,3979043⟩,
  ⟨3707362,3978999⟩,
  ⟨3707313,3978954⟩,
  ⟨3707265,3978909⟩,
  ⟨3707216,3978865⟩,
  ⟨3707168,3978820⟩,
  ⟨3707119,3978776⟩,
  ⟨3707071,3978731⟩,
  ⟨3707022,3978686⟩,
  ⟨3706974,3978642⟩,
  ⟨3706925,3978597⟩,
  ⟨3706877,3978553⟩,
  ⟨3706828,3978508⟩,
  ⟨3706780,3978463⟩,
  ⟨3706732,3978419⟩,
  ⟨3706683,3978374⟩,
  ⟨3706635,3978330⟩,
  ⟨3706586,3978285⟩,
  ⟨3706538,3978241⟩,
  ⟨3706489,3978196⟩,
  ⟨3706441,3978152⟩,
  ⟨3706392,3978107⟩,
  ⟨3706344,3978062⟩,
  ⟨3706296,3978018⟩,
  ⟨3706247,3977973⟩,
  ⟨3706199,3977929⟩,
  ⟨3706150,3977884⟩,
  ⟨3706102,3977840⟩,
  ⟨3706054,3977795⟩,
  ⟨3706005,3977751⟩,
  ⟨3705957,3977706⟩,
  ⟨3705908,3977662⟩
]

theorem screenB541500Block10656_10688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10656 screenB541500Boundary10688 screenB541500Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10656 screenB541500Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10688_10720 : List CellEndpoint := [
  ⟨3705860,3977617⟩,
  ⟨3705812,3977573⟩,
  ⟨3705763,3977528⟩,
  ⟨3705715,3977484⟩,
  ⟨3705666,3977439⟩,
  ⟨3705618,3977395⟩,
  ⟨3705570,3977350⟩,
  ⟨3705521,3977306⟩,
  ⟨3705473,3977261⟩,
  ⟨3705425,3977217⟩,
  ⟨3705376,3977172⟩,
  ⟨3705328,3977128⟩,
  ⟨3705279,3977083⟩,
  ⟨3705231,3977039⟩,
  ⟨3705183,3976994⟩,
  ⟨3705134,3976950⟩,
  ⟨3705086,3976905⟩,
  ⟨3705038,3976861⟩,
  ⟨3704989,3976817⟩,
  ⟨3704941,3976772⟩,
  ⟨3704893,3976728⟩,
  ⟨3704844,3976683⟩,
  ⟨3704796,3976639⟩,
  ⟨3704748,3976594⟩,
  ⟨3704700,3976550⟩,
  ⟨3704651,3976506⟩,
  ⟨3704603,3976461⟩,
  ⟨3704555,3976417⟩,
  ⟨3704506,3976372⟩,
  ⟨3704458,3976328⟩,
  ⟨3704410,3976284⟩,
  ⟨3704361,3976239⟩
]

theorem screenB541500Block10688_10720 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10688 screenB541500Boundary10720 screenB541500Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10688 screenB541500Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10720_10752 : List CellEndpoint := [
  ⟨3704313,3976195⟩,
  ⟨3704265,3976150⟩,
  ⟨3704217,3976106⟩,
  ⟨3704168,3976062⟩,
  ⟨3704120,3976017⟩,
  ⟨3704072,3975973⟩,
  ⟨3704024,3975929⟩,
  ⟨3703975,3975884⟩,
  ⟨3703927,3975840⟩,
  ⟨3703879,3975795⟩,
  ⟨3703831,3975751⟩,
  ⟨3703782,3975707⟩,
  ⟨3703734,3975662⟩,
  ⟨3703686,3975618⟩,
  ⟨3703638,3975574⟩,
  ⟨3703589,3975529⟩,
  ⟨3703541,3975485⟩,
  ⟨3703493,3975441⟩,
  ⟨3703445,3975396⟩,
  ⟨3703396,3975352⟩,
  ⟨3703348,3975308⟩,
  ⟨3703300,3975263⟩,
  ⟨3703252,3975219⟩,
  ⟨3703204,3975175⟩,
  ⟨3703155,3975130⟩,
  ⟨3703107,3975086⟩,
  ⟨3703059,3975042⟩,
  ⟨3703011,3974998⟩,
  ⟨3702963,3974953⟩,
  ⟨3702914,3974909⟩,
  ⟨3702866,3974865⟩,
  ⟨3702818,3974820⟩
]

theorem screenB541500Block10720_10752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10720 screenB541500Boundary10752 screenB541500Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10720 screenB541500Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10752_10784 : List CellEndpoint := [
  ⟨3702770,3974776⟩,
  ⟨3702722,3974732⟩,
  ⟨3702674,3974688⟩,
  ⟨3702625,3974643⟩,
  ⟨3702577,3974599⟩,
  ⟨3702529,3974555⟩,
  ⟨3702481,3974511⟩,
  ⟨3702433,3974466⟩,
  ⟨3702385,3974422⟩,
  ⟨3702337,3974378⟩,
  ⟨3702288,3974334⟩,
  ⟨3702240,3974289⟩,
  ⟨3702192,3974245⟩,
  ⟨3702144,3974201⟩,
  ⟨3702096,3974157⟩,
  ⟨3702048,3974113⟩,
  ⟨3702000,3974068⟩,
  ⟨3701952,3974024⟩,
  ⟨3701904,3973980⟩,
  ⟨3701855,3973936⟩,
  ⟨3701807,3973891⟩,
  ⟨3701759,3973847⟩,
  ⟨3701711,3973803⟩,
  ⟨3701663,3973759⟩,
  ⟨3701615,3973715⟩,
  ⟨3701567,3973671⟩,
  ⟨3701519,3973626⟩,
  ⟨3701471,3973582⟩,
  ⟨3701423,3973538⟩,
  ⟨3701375,3973494⟩,
  ⟨3701327,3973450⟩,
  ⟨3701279,3973406⟩
]

theorem screenB541500Block10752_10784 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10752 screenB541500Boundary10784 screenB541500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10752 screenB541500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10784_10816 : List CellEndpoint := [
  ⟨3701231,3973361⟩,
  ⟨3701183,3973317⟩,
  ⟨3701134,3973273⟩,
  ⟨3701086,3973229⟩,
  ⟨3701038,3973185⟩,
  ⟨3700990,3973141⟩,
  ⟨3700942,3973096⟩,
  ⟨3700894,3973052⟩,
  ⟨3700846,3973008⟩,
  ⟨3700798,3972964⟩,
  ⟨3700750,3972920⟩,
  ⟨3700702,3972876⟩,
  ⟨3700654,3972832⟩,
  ⟨3700606,3972788⟩,
  ⟨3700558,3972744⟩,
  ⟨3700510,3972699⟩,
  ⟨3700462,3972655⟩,
  ⟨3700414,3972611⟩,
  ⟨3700366,3972567⟩,
  ⟨3700318,3972523⟩,
  ⟨3700270,3972479⟩,
  ⟨3700222,3972435⟩,
  ⟨3700174,3972391⟩,
  ⟨3700126,3972347⟩,
  ⟨3700079,3972303⟩,
  ⟨3700031,3972259⟩,
  ⟨3699983,3972215⟩,
  ⟨3699935,3972171⟩,
  ⟨3699887,3972126⟩,
  ⟨3699839,3972082⟩,
  ⟨3699791,3972038⟩,
  ⟨3699743,3971994⟩
]

theorem screenB541500Block10784_10816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10784 screenB541500Boundary10816 screenB541500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10784 screenB541500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10816_10848 : List CellEndpoint := [
  ⟨3699695,3971950⟩,
  ⟨3699647,3971906⟩,
  ⟨3699599,3971862⟩,
  ⟨3699551,3971818⟩,
  ⟨3699503,3971774⟩,
  ⟨3699455,3971730⟩,
  ⟨3699408,3971686⟩,
  ⟨3699360,3971642⟩,
  ⟨3699312,3971598⟩,
  ⟨3699264,3971554⟩,
  ⟨3699216,3971510⟩,
  ⟨3699168,3971466⟩,
  ⟨3699120,3971422⟩,
  ⟨3699072,3971378⟩,
  ⟨3699024,3971334⟩,
  ⟨3698976,3971290⟩,
  ⟨3698929,3971246⟩,
  ⟨3698881,3971202⟩,
  ⟨3698833,3971158⟩,
  ⟨3698785,3971114⟩,
  ⟨3698737,3971070⟩,
  ⟨3698689,3971026⟩,
  ⟨3698641,3970982⟩,
  ⟨3698594,3970938⟩,
  ⟨3698546,3970894⟩,
  ⟨3698498,3970850⟩,
  ⟨3698450,3970806⟩,
  ⟨3698402,3970763⟩,
  ⟨3698354,3970719⟩,
  ⟨3698307,3970675⟩,
  ⟨3698259,3970631⟩,
  ⟨3698211,3970587⟩
]

theorem screenB541500Block10816_10848 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10816 screenB541500Boundary10848 screenB541500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10816 screenB541500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10848_10880 : List CellEndpoint := [
  ⟨3698163,3970543⟩,
  ⟨3698115,3970499⟩,
  ⟨3698067,3970455⟩,
  ⟨3698020,3970411⟩,
  ⟨3697972,3970367⟩,
  ⟨3697924,3970323⟩,
  ⟨3697876,3970279⟩,
  ⟨3697828,3970236⟩,
  ⟨3697781,3970192⟩,
  ⟨3697733,3970148⟩,
  ⟨3697685,3970104⟩,
  ⟨3697637,3970060⟩,
  ⟨3697589,3970016⟩,
  ⟨3697542,3969972⟩,
  ⟨3697494,3969928⟩,
  ⟨3697446,3969884⟩,
  ⟨3697398,3969841⟩,
  ⟨3697351,3969797⟩,
  ⟨3697303,3969753⟩,
  ⟨3697255,3969709⟩,
  ⟨3697207,3969665⟩,
  ⟨3697160,3969621⟩,
  ⟨3697112,3969577⟩,
  ⟨3697064,3969534⟩,
  ⟨3697016,3969490⟩,
  ⟨3696969,3969446⟩,
  ⟨3696921,3969402⟩,
  ⟨3696873,3969358⟩,
  ⟨3696825,3969314⟩,
  ⟨3696778,3969271⟩,
  ⟨3696730,3969227⟩,
  ⟨3696682,3969183⟩
]

theorem screenB541500Block10848_10880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10848 screenB541500Boundary10880 screenB541500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10848 screenB541500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10880_10912 : List CellEndpoint := [
  ⟨3696634,3969139⟩,
  ⟨3696587,3969095⟩,
  ⟨3696539,3969052⟩,
  ⟨3696491,3969008⟩,
  ⟨3696444,3968964⟩,
  ⟨3696396,3968920⟩,
  ⟨3696348,3968876⟩,
  ⟨3696301,3968833⟩,
  ⟨3696253,3968789⟩,
  ⟨3696205,3968745⟩,
  ⟨3696158,3968701⟩,
  ⟨3696110,3968658⟩,
  ⟨3696062,3968614⟩,
  ⟨3696015,3968570⟩,
  ⟨3695967,3968526⟩,
  ⟨3695919,3968483⟩,
  ⟨3695872,3968439⟩,
  ⟨3695824,3968395⟩,
  ⟨3695776,3968351⟩,
  ⟨3695729,3968308⟩,
  ⟨3695681,3968264⟩,
  ⟨3695633,3968220⟩,
  ⟨3695586,3968176⟩,
  ⟨3695538,3968133⟩,
  ⟨3695490,3968089⟩,
  ⟨3695443,3968045⟩,
  ⟨3695395,3968001⟩,
  ⟨3695348,3967958⟩,
  ⟨3695300,3967914⟩,
  ⟨3695252,3967870⟩,
  ⟨3695205,3967827⟩,
  ⟨3695157,3967783⟩
]

theorem screenB541500Block10880_10912 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10880 screenB541500Boundary10912 screenB541500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10880 screenB541500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10912_10944 : List CellEndpoint := [
  ⟨3695110,3967739⟩,
  ⟨3695062,3967696⟩,
  ⟨3695014,3967652⟩,
  ⟨3694967,3967608⟩,
  ⟨3694919,3967564⟩,
  ⟨3694872,3967521⟩,
  ⟨3694824,3967477⟩,
  ⟨3694777,3967433⟩,
  ⟨3694729,3967390⟩,
  ⟨3694681,3967346⟩,
  ⟨3694634,3967302⟩,
  ⟨3694586,3967259⟩,
  ⟨3694539,3967215⟩,
  ⟨3694491,3967172⟩,
  ⟨3694444,3967128⟩,
  ⟨3694396,3967084⟩,
  ⟨3694349,3967041⟩,
  ⟨3694301,3966997⟩,
  ⟨3694254,3966953⟩,
  ⟨3694206,3966910⟩,
  ⟨3694158,3966866⟩,
  ⟨3694111,3966822⟩,
  ⟨3694063,3966779⟩,
  ⟨3694016,3966735⟩,
  ⟨3693968,3966692⟩,
  ⟨3693921,3966648⟩,
  ⟨3693873,3966604⟩,
  ⟨3693826,3966561⟩,
  ⟨3693778,3966517⟩,
  ⟨3693731,3966474⟩,
  ⟨3693683,3966430⟩,
  ⟨3693636,3966386⟩
]

theorem screenB541500Block10912_10944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10912 screenB541500Boundary10944 screenB541500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10912 screenB541500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10944_10976 : List CellEndpoint := [
  ⟨3693589,3966343⟩,
  ⟨3693541,3966299⟩,
  ⟨3693494,3966256⟩,
  ⟨3693446,3966212⟩,
  ⟨3693399,3966169⟩,
  ⟨3693351,3966125⟩,
  ⟨3693304,3966081⟩,
  ⟨3693256,3966038⟩,
  ⟨3693209,3965994⟩,
  ⟨3693161,3965951⟩,
  ⟨3693114,3965907⟩,
  ⟨3693066,3965864⟩,
  ⟨3693019,3965820⟩,
  ⟨3692972,3965777⟩,
  ⟨3692924,3965733⟩,
  ⟨3692877,3965690⟩,
  ⟨3692829,3965646⟩,
  ⟨3692782,3965603⟩,
  ⟨3692734,3965559⟩,
  ⟨3692687,3965516⟩,
  ⟨3692640,3965472⟩,
  ⟨3692592,3965429⟩,
  ⟨3692545,3965385⟩,
  ⟨3692497,3965342⟩,
  ⟨3692450,3965298⟩,
  ⟨3692403,3965255⟩,
  ⟨3692355,3965211⟩,
  ⟨3692308,3965168⟩,
  ⟨3692260,3965124⟩,
  ⟨3692213,3965081⟩,
  ⟨3692166,3965037⟩,
  ⟨3692118,3964994⟩
]

theorem screenB541500Block10944_10976 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10944 screenB541500Boundary10976 screenB541500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10944 screenB541500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10976_11008 : List CellEndpoint := [
  ⟨3692071,3964950⟩,
  ⟨3692024,3964907⟩,
  ⟨3691976,3964863⟩,
  ⟨3691929,3964820⟩,
  ⟨3691882,3964776⟩,
  ⟨3691834,3964733⟩,
  ⟨3691787,3964689⟩,
  ⟨3691739,3964646⟩,
  ⟨3691692,3964603⟩,
  ⟨3691645,3964559⟩,
  ⟨3691597,3964516⟩,
  ⟨3691550,3964472⟩,
  ⟨3691503,3964429⟩,
  ⟨3691455,3964385⟩,
  ⟨3691408,3964342⟩,
  ⟨3691361,3964299⟩,
  ⟨3691314,3964255⟩,
  ⟨3691266,3964212⟩,
  ⟨3691219,3964168⟩,
  ⟨3691172,3964125⟩,
  ⟨3691124,3964082⟩,
  ⟨3691077,3964038⟩,
  ⟨3691030,3963995⟩,
  ⟨3690982,3963951⟩,
  ⟨3690935,3963908⟩,
  ⟨3690888,3963865⟩,
  ⟨3690841,3963821⟩,
  ⟨3690793,3963778⟩,
  ⟨3690746,3963735⟩,
  ⟨3690699,3963691⟩,
  ⟨3690651,3963648⟩,
  ⟨3690604,3963604⟩
]

theorem screenB541500Block10976_11008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10976 screenB541500Boundary11008 screenB541500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 10976 screenB541500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11008_11040 : List CellEndpoint := [
  ⟨3690557,3963561⟩,
  ⟨3690510,3963518⟩,
  ⟨3690462,3963474⟩,
  ⟨3690415,3963431⟩,
  ⟨3690368,3963388⟩,
  ⟨3690321,3963344⟩,
  ⟨3690273,3963301⟩,
  ⟨3690226,3963258⟩,
  ⟨3690179,3963214⟩,
  ⟨3690132,3963171⟩,
  ⟨3690084,3963128⟩,
  ⟨3690037,3963084⟩,
  ⟨3689990,3963041⟩,
  ⟨3689943,3962998⟩,
  ⟨3689895,3962955⟩,
  ⟨3689848,3962911⟩,
  ⟨3689801,3962868⟩,
  ⟨3689754,3962825⟩,
  ⟨3689707,3962781⟩,
  ⟨3689659,3962738⟩,
  ⟨3689612,3962695⟩,
  ⟨3689565,3962651⟩,
  ⟨3689518,3962608⟩,
  ⟨3689471,3962565⟩,
  ⟨3689423,3962522⟩,
  ⟨3689376,3962478⟩,
  ⟨3689329,3962435⟩,
  ⟨3689282,3962392⟩,
  ⟨3689235,3962349⟩,
  ⟨3689188,3962305⟩,
  ⟨3689140,3962262⟩,
  ⟨3689093,3962219⟩
]

theorem screenB541500Block11008_11040 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11008 screenB541500Boundary11040 screenB541500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11008 screenB541500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11040_11072 : List CellEndpoint := [
  ⟨3689046,3962176⟩,
  ⟨3688999,3962132⟩,
  ⟨3688952,3962089⟩,
  ⟨3688905,3962046⟩,
  ⟨3688858,3962003⟩,
  ⟨3688810,3961959⟩,
  ⟨3688763,3961916⟩,
  ⟨3688716,3961873⟩,
  ⟨3688669,3961830⟩,
  ⟨3688622,3961787⟩,
  ⟨3688575,3961743⟩,
  ⟨3688528,3961700⟩,
  ⟨3688481,3961657⟩,
  ⟨3688434,3961614⟩,
  ⟨3688386,3961571⟩,
  ⟨3688339,3961527⟩,
  ⟨3688292,3961484⟩,
  ⟨3688245,3961441⟩,
  ⟨3688198,3961398⟩,
  ⟨3688151,3961355⟩,
  ⟨3688104,3961311⟩,
  ⟨3688057,3961268⟩,
  ⟨3688010,3961225⟩,
  ⟨3687963,3961182⟩,
  ⟨3687916,3961139⟩,
  ⟨3687869,3961096⟩,
  ⟨3687821,3961053⟩,
  ⟨3687774,3961009⟩,
  ⟨3687727,3960966⟩,
  ⟨3687680,3960923⟩,
  ⟨3687633,3960880⟩,
  ⟨3687586,3960837⟩
]

theorem screenB541500Block11040_11072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11040 screenB541500Boundary11072 screenB541500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11040 screenB541500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11072_11104 : List CellEndpoint := [
  ⟨3687539,3960794⟩,
  ⟨3687492,3960751⟩,
  ⟨3687445,3960707⟩,
  ⟨3687398,3960664⟩,
  ⟨3687351,3960621⟩,
  ⟨3687304,3960578⟩,
  ⟨3687257,3960535⟩,
  ⟨3687210,3960492⟩,
  ⟨3687163,3960449⟩,
  ⟨3687116,3960406⟩,
  ⟨3687069,3960363⟩,
  ⟨3687022,3960319⟩,
  ⟨3686975,3960276⟩,
  ⟨3686928,3960233⟩,
  ⟨3686881,3960190⟩,
  ⟨3686834,3960147⟩,
  ⟨3686787,3960104⟩,
  ⟨3686740,3960061⟩,
  ⟨3686693,3960018⟩,
  ⟨3686646,3959975⟩,
  ⟨3686599,3959932⟩,
  ⟨3686552,3959889⟩,
  ⟨3686505,3959846⟩,
  ⟨3686458,3959803⟩,
  ⟨3686411,3959760⟩,
  ⟨3686364,3959717⟩,
  ⟨3686317,3959673⟩,
  ⟨3686270,3959630⟩,
  ⟨3686223,3959587⟩,
  ⟨3686176,3959544⟩,
  ⟨3686129,3959501⟩,
  ⟨3686083,3959458⟩
]

theorem screenB541500Block11072_11104 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11072 screenB541500Boundary11104 screenB541500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11072 screenB541500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11104_11136 : List CellEndpoint := [
  ⟨3686036,3959415⟩,
  ⟨3685989,3959372⟩,
  ⟨3685942,3959329⟩,
  ⟨3685895,3959286⟩,
  ⟨3685848,3959243⟩,
  ⟨3685801,3959200⟩,
  ⟨3685754,3959157⟩,
  ⟨3685707,3959114⟩,
  ⟨3685660,3959071⟩,
  ⟨3685613,3959028⟩,
  ⟨3685566,3958985⟩,
  ⟨3685520,3958942⟩,
  ⟨3685473,3958899⟩,
  ⟨3685426,3958856⟩,
  ⟨3685379,3958813⟩,
  ⟨3685332,3958770⟩,
  ⟨3685285,3958727⟩,
  ⟨3685238,3958685⟩,
  ⟨3685191,3958642⟩,
  ⟨3685145,3958599⟩,
  ⟨3685098,3958556⟩,
  ⟨3685051,3958513⟩,
  ⟨3685004,3958470⟩,
  ⟨3684957,3958427⟩,
  ⟨3684910,3958384⟩,
  ⟨3684863,3958341⟩,
  ⟨3684817,3958298⟩,
  ⟨3684770,3958255⟩,
  ⟨3684723,3958212⟩,
  ⟨3684676,3958169⟩,
  ⟨3684629,3958126⟩,
  ⟨3684582,3958083⟩
]

theorem screenB541500Block11104_11136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11104 screenB541500Boundary11136 screenB541500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11104 screenB541500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11136_11168 : List CellEndpoint := [
  ⟨3684536,3958040⟩,
  ⟨3684489,3957998⟩,
  ⟨3684442,3957955⟩,
  ⟨3684395,3957912⟩,
  ⟨3684348,3957869⟩,
  ⟨3684301,3957826⟩,
  ⟨3684255,3957783⟩,
  ⟨3684208,3957740⟩,
  ⟨3684161,3957697⟩,
  ⟨3684114,3957654⟩,
  ⟨3684067,3957612⟩,
  ⟨3684021,3957569⟩,
  ⟨3683974,3957526⟩,
  ⟨3683927,3957483⟩,
  ⟨3683880,3957440⟩,
  ⟨3683834,3957397⟩,
  ⟨3683787,3957354⟩,
  ⟨3683740,3957312⟩,
  ⟨3683693,3957269⟩,
  ⟨3683646,3957226⟩,
  ⟨3683600,3957183⟩,
  ⟨3683553,3957140⟩,
  ⟨3683506,3957097⟩,
  ⟨3683459,3957055⟩,
  ⟨3683413,3957012⟩,
  ⟨3683366,3956969⟩,
  ⟨3683319,3956926⟩,
  ⟨3683273,3956883⟩,
  ⟨3683226,3956840⟩,
  ⟨3683179,3956798⟩,
  ⟨3683132,3956755⟩,
  ⟨3683086,3956712⟩
]

theorem screenB541500Block11136_11168 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11136 screenB541500Boundary11168 screenB541500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11136 screenB541500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11168_11200 : List CellEndpoint := [
  ⟨3683039,3956669⟩,
  ⟨3682992,3956626⟩,
  ⟨3682945,3956584⟩,
  ⟨3682899,3956541⟩,
  ⟨3682852,3956498⟩,
  ⟨3682805,3956455⟩,
  ⟨3682759,3956412⟩,
  ⟨3682712,3956370⟩,
  ⟨3682665,3956327⟩,
  ⟨3682619,3956284⟩,
  ⟨3682572,3956241⟩,
  ⟨3682525,3956199⟩,
  ⟨3682479,3956156⟩,
  ⟨3682432,3956113⟩,
  ⟨3682385,3956070⟩,
  ⟨3682339,3956028⟩,
  ⟨3682292,3955985⟩,
  ⟨3682245,3955942⟩,
  ⟨3682199,3955899⟩,
  ⟨3682152,3955857⟩,
  ⟨3682105,3955814⟩,
  ⟨3682059,3955771⟩,
  ⟨3682012,3955728⟩,
  ⟨3681965,3955686⟩,
  ⟨3681919,3955643⟩,
  ⟨3681872,3955600⟩,
  ⟨3681825,3955558⟩,
  ⟨3681779,3955515⟩,
  ⟨3681732,3955472⟩,
  ⟨3681686,3955429⟩,
  ⟨3681639,3955387⟩,
  ⟨3681592,3955344⟩
]

theorem screenB541500Block11168_11200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11168 screenB541500Boundary11200 screenB541500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11168 screenB541500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11200_11232 : List CellEndpoint := [
  ⟨3681546,3955301⟩,
  ⟨3681499,3955259⟩,
  ⟨3681452,3955216⟩,
  ⟨3681406,3955173⟩,
  ⟨3681359,3955131⟩,
  ⟨3681313,3955088⟩,
  ⟨3681266,3955045⟩,
  ⟨3681219,3955003⟩,
  ⟨3681173,3954960⟩,
  ⟨3681126,3954917⟩,
  ⟨3681080,3954875⟩,
  ⟨3681033,3954832⟩,
  ⟨3680987,3954789⟩,
  ⟨3680940,3954747⟩,
  ⟨3680893,3954704⟩,
  ⟨3680847,3954661⟩,
  ⟨3680800,3954619⟩,
  ⟨3680754,3954576⟩,
  ⟨3680707,3954534⟩,
  ⟨3680661,3954491⟩,
  ⟨3680614,3954448⟩,
  ⟨3680568,3954406⟩,
  ⟨3680521,3954363⟩,
  ⟨3680474,3954320⟩,
  ⟨3680428,3954278⟩,
  ⟨3680381,3954235⟩,
  ⟨3680335,3954193⟩,
  ⟨3680288,3954150⟩,
  ⟨3680242,3954107⟩,
  ⟨3680195,3954065⟩,
  ⟨3680149,3954022⟩,
  ⟨3680102,3953980⟩
]

theorem screenB541500Block11200_11232 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11200 screenB541500Boundary11232 screenB541500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11200 screenB541500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11232_11264 : List CellEndpoint := [
  ⟨3680056,3953937⟩,
  ⟨3680009,3953894⟩,
  ⟨3679963,3953852⟩,
  ⟨3679916,3953809⟩,
  ⟨3679870,3953767⟩,
  ⟨3679823,3953724⟩,
  ⟨3679777,3953682⟩,
  ⟨3679730,3953639⟩,
  ⟨3679684,3953597⟩,
  ⟨3679637,3953554⟩,
  ⟨3679591,3953511⟩,
  ⟨3679544,3953469⟩,
  ⟨3679498,3953426⟩,
  ⟨3679451,3953384⟩,
  ⟨3679405,3953341⟩,
  ⟨3679359,3953299⟩,
  ⟨3679312,3953256⟩,
  ⟨3679266,3953214⟩,
  ⟨3679219,3953171⟩,
  ⟨3679173,3953129⟩,
  ⟨3679126,3953086⟩,
  ⟨3679080,3953044⟩,
  ⟨3679033,3953001⟩,
  ⟨3678987,3952959⟩,
  ⟨3678941,3952916⟩,
  ⟨3678894,3952874⟩,
  ⟨3678848,3952831⟩,
  ⟨3678801,3952789⟩,
  ⟨3678755,3952746⟩,
  ⟨3678709,3952704⟩,
  ⟨3678662,3952661⟩,
  ⟨3678616,3952619⟩
]

theorem screenB541500Block11232_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11232 screenB541500Boundary11264 screenB541500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11232 screenB541500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows10240_10304 : List CellEndpoint := screenB541500Rows10240_10272++screenB541500Rows10272_10304
theorem screenB541500Block10240_10304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary10304 screenB541500Rows10240_10304 :=
  screenB541500Block10240_10272.append screenB541500Block10272_10304

def screenB541500Rows10304_10368 : List CellEndpoint := screenB541500Rows10304_10336++screenB541500Rows10336_10368
theorem screenB541500Block10304_10368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10304 screenB541500Boundary10368 screenB541500Rows10304_10368 :=
  screenB541500Block10304_10336.append screenB541500Block10336_10368

def screenB541500Rows10240_10368 : List CellEndpoint := screenB541500Rows10240_10304++screenB541500Rows10304_10368
theorem screenB541500Block10240_10368 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary10368 screenB541500Rows10240_10368 :=
  screenB541500Block10240_10304.append screenB541500Block10304_10368

def screenB541500Rows10368_10432 : List CellEndpoint := screenB541500Rows10368_10400++screenB541500Rows10400_10432
theorem screenB541500Block10368_10432 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10368 screenB541500Boundary10432 screenB541500Rows10368_10432 :=
  screenB541500Block10368_10400.append screenB541500Block10400_10432

def screenB541500Rows10432_10496 : List CellEndpoint := screenB541500Rows10432_10464++screenB541500Rows10464_10496
theorem screenB541500Block10432_10496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10432 screenB541500Boundary10496 screenB541500Rows10432_10496 :=
  screenB541500Block10432_10464.append screenB541500Block10464_10496

def screenB541500Rows10368_10496 : List CellEndpoint := screenB541500Rows10368_10432++screenB541500Rows10432_10496
theorem screenB541500Block10368_10496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10368 screenB541500Boundary10496 screenB541500Rows10368_10496 :=
  screenB541500Block10368_10432.append screenB541500Block10432_10496

def screenB541500Rows10240_10496 : List CellEndpoint := screenB541500Rows10240_10368++screenB541500Rows10368_10496
theorem screenB541500Block10240_10496 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary10496 screenB541500Rows10240_10496 :=
  screenB541500Block10240_10368.append screenB541500Block10368_10496

def screenB541500Rows10496_10560 : List CellEndpoint := screenB541500Rows10496_10528++screenB541500Rows10528_10560
theorem screenB541500Block10496_10560 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10496 screenB541500Boundary10560 screenB541500Rows10496_10560 :=
  screenB541500Block10496_10528.append screenB541500Block10528_10560

def screenB541500Rows10560_10624 : List CellEndpoint := screenB541500Rows10560_10592++screenB541500Rows10592_10624
theorem screenB541500Block10560_10624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10560 screenB541500Boundary10624 screenB541500Rows10560_10624 :=
  screenB541500Block10560_10592.append screenB541500Block10592_10624

def screenB541500Rows10496_10624 : List CellEndpoint := screenB541500Rows10496_10560++screenB541500Rows10560_10624
theorem screenB541500Block10496_10624 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10496 screenB541500Boundary10624 screenB541500Rows10496_10624 :=
  screenB541500Block10496_10560.append screenB541500Block10560_10624

def screenB541500Rows10624_10688 : List CellEndpoint := screenB541500Rows10624_10656++screenB541500Rows10656_10688
theorem screenB541500Block10624_10688 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10624 screenB541500Boundary10688 screenB541500Rows10624_10688 :=
  screenB541500Block10624_10656.append screenB541500Block10656_10688

def screenB541500Rows10688_10752 : List CellEndpoint := screenB541500Rows10688_10720++screenB541500Rows10720_10752
theorem screenB541500Block10688_10752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10688 screenB541500Boundary10752 screenB541500Rows10688_10752 :=
  screenB541500Block10688_10720.append screenB541500Block10720_10752

def screenB541500Rows10624_10752 : List CellEndpoint := screenB541500Rows10624_10688++screenB541500Rows10688_10752
theorem screenB541500Block10624_10752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10624 screenB541500Boundary10752 screenB541500Rows10624_10752 :=
  screenB541500Block10624_10688.append screenB541500Block10688_10752

def screenB541500Rows10496_10752 : List CellEndpoint := screenB541500Rows10496_10624++screenB541500Rows10624_10752
theorem screenB541500Block10496_10752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10496 screenB541500Boundary10752 screenB541500Rows10496_10752 :=
  screenB541500Block10496_10624.append screenB541500Block10624_10752

def screenB541500Rows10240_10752 : List CellEndpoint := screenB541500Rows10240_10496++screenB541500Rows10496_10752
theorem screenB541500Block10240_10752 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary10752 screenB541500Rows10240_10752 :=
  screenB541500Block10240_10496.append screenB541500Block10496_10752

def screenB541500Rows10752_10816 : List CellEndpoint := screenB541500Rows10752_10784++screenB541500Rows10784_10816
theorem screenB541500Block10752_10816 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10752 screenB541500Boundary10816 screenB541500Rows10752_10816 :=
  screenB541500Block10752_10784.append screenB541500Block10784_10816

def screenB541500Rows10816_10880 : List CellEndpoint := screenB541500Rows10816_10848++screenB541500Rows10848_10880
theorem screenB541500Block10816_10880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10816 screenB541500Boundary10880 screenB541500Rows10816_10880 :=
  screenB541500Block10816_10848.append screenB541500Block10848_10880

def screenB541500Rows10752_10880 : List CellEndpoint := screenB541500Rows10752_10816++screenB541500Rows10816_10880
theorem screenB541500Block10752_10880 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10752 screenB541500Boundary10880 screenB541500Rows10752_10880 :=
  screenB541500Block10752_10816.append screenB541500Block10816_10880

def screenB541500Rows10880_10944 : List CellEndpoint := screenB541500Rows10880_10912++screenB541500Rows10912_10944
theorem screenB541500Block10880_10944 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10880 screenB541500Boundary10944 screenB541500Rows10880_10944 :=
  screenB541500Block10880_10912.append screenB541500Block10912_10944

def screenB541500Rows10944_11008 : List CellEndpoint := screenB541500Rows10944_10976++screenB541500Rows10976_11008
theorem screenB541500Block10944_11008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10944 screenB541500Boundary11008 screenB541500Rows10944_11008 :=
  screenB541500Block10944_10976.append screenB541500Block10976_11008

def screenB541500Rows10880_11008 : List CellEndpoint := screenB541500Rows10880_10944++screenB541500Rows10944_11008
theorem screenB541500Block10880_11008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10880 screenB541500Boundary11008 screenB541500Rows10880_11008 :=
  screenB541500Block10880_10944.append screenB541500Block10944_11008

def screenB541500Rows10752_11008 : List CellEndpoint := screenB541500Rows10752_10880++screenB541500Rows10880_11008
theorem screenB541500Block10752_11008 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10752 screenB541500Boundary11008 screenB541500Rows10752_11008 :=
  screenB541500Block10752_10880.append screenB541500Block10880_11008

def screenB541500Rows11008_11072 : List CellEndpoint := screenB541500Rows11008_11040++screenB541500Rows11040_11072
theorem screenB541500Block11008_11072 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11008 screenB541500Boundary11072 screenB541500Rows11008_11072 :=
  screenB541500Block11008_11040.append screenB541500Block11040_11072

def screenB541500Rows11072_11136 : List CellEndpoint := screenB541500Rows11072_11104++screenB541500Rows11104_11136
theorem screenB541500Block11072_11136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11072 screenB541500Boundary11136 screenB541500Rows11072_11136 :=
  screenB541500Block11072_11104.append screenB541500Block11104_11136

def screenB541500Rows11008_11136 : List CellEndpoint := screenB541500Rows11008_11072++screenB541500Rows11072_11136
theorem screenB541500Block11008_11136 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11008 screenB541500Boundary11136 screenB541500Rows11008_11136 :=
  screenB541500Block11008_11072.append screenB541500Block11072_11136

def screenB541500Rows11136_11200 : List CellEndpoint := screenB541500Rows11136_11168++screenB541500Rows11168_11200
theorem screenB541500Block11136_11200 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11136 screenB541500Boundary11200 screenB541500Rows11136_11200 :=
  screenB541500Block11136_11168.append screenB541500Block11168_11200

def screenB541500Rows11200_11264 : List CellEndpoint := screenB541500Rows11200_11232++screenB541500Rows11232_11264
theorem screenB541500Block11200_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11200 screenB541500Boundary11264 screenB541500Rows11200_11264 :=
  screenB541500Block11200_11232.append screenB541500Block11232_11264

def screenB541500Rows11136_11264 : List CellEndpoint := screenB541500Rows11136_11200++screenB541500Rows11200_11264
theorem screenB541500Block11136_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11136 screenB541500Boundary11264 screenB541500Rows11136_11264 :=
  screenB541500Block11136_11200.append screenB541500Block11200_11264

def screenB541500Rows11008_11264 : List CellEndpoint := screenB541500Rows11008_11136++screenB541500Rows11136_11264
theorem screenB541500Block11008_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11008 screenB541500Boundary11264 screenB541500Rows11008_11264 :=
  screenB541500Block11008_11136.append screenB541500Block11136_11264

def screenB541500Rows10752_11264 : List CellEndpoint := screenB541500Rows10752_11008++screenB541500Rows11008_11264
theorem screenB541500Block10752_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10752 screenB541500Boundary11264 screenB541500Rows10752_11264 :=
  screenB541500Block10752_11008.append screenB541500Block11008_11264

def screenB541500Rows10240_11264 : List CellEndpoint := screenB541500Rows10240_10752++screenB541500Rows10752_11264
theorem screenB541500Block10240_11264 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary11264 screenB541500Rows10240_11264 :=
  screenB541500Block10240_10752.append screenB541500Block10752_11264

end V8.RealModel.ScreenGrid
