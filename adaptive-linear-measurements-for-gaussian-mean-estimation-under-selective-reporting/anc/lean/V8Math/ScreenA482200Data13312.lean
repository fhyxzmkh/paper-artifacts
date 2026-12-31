import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows13312_13344 : List CellEndpoint := [
  ⟨3557046,3840749⟩,
  ⟨3557005,3840713⟩,
  ⟨3556964,3840676⟩,
  ⟨3556924,3840639⟩,
  ⟨3556883,3840602⟩,
  ⟨3556842,3840565⟩,
  ⟨3556801,3840528⟩,
  ⟨3556760,3840491⟩,
  ⟨3556719,3840454⟩,
  ⟨3556678,3840418⟩,
  ⟨3556637,3840381⟩,
  ⟨3556597,3840344⟩,
  ⟨3556556,3840307⟩,
  ⟨3556515,3840270⟩,
  ⟨3556474,3840233⟩,
  ⟨3556433,3840197⟩,
  ⟨3556392,3840160⟩,
  ⟨3556352,3840123⟩,
  ⟨3556311,3840086⟩,
  ⟨3556270,3840049⟩,
  ⟨3556229,3840012⟩,
  ⟨3556188,3839976⟩,
  ⟨3556147,3839939⟩,
  ⟨3556107,3839902⟩,
  ⟨3556066,3839865⟩,
  ⟨3556025,3839828⟩,
  ⟨3555984,3839791⟩,
  ⟨3555943,3839755⟩,
  ⟨3555903,3839718⟩,
  ⟨3555862,3839681⟩,
  ⟨3555821,3839644⟩,
  ⟨3555780,3839607⟩
]

theorem screenA482200Block13312_13344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary13344 screenA482200Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13312 screenA482200Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13344_13376 : List CellEndpoint := [
  ⟨3555739,3839571⟩,
  ⟨3555698,3839534⟩,
  ⟨3555658,3839497⟩,
  ⟨3555617,3839460⟩,
  ⟨3555576,3839423⟩,
  ⟨3555535,3839387⟩,
  ⟨3555494,3839350⟩,
  ⟨3555454,3839313⟩,
  ⟨3555413,3839276⟩,
  ⟨3555372,3839239⟩,
  ⟨3555331,3839203⟩,
  ⟨3555291,3839166⟩,
  ⟨3555250,3839129⟩,
  ⟨3555209,3839092⟩,
  ⟨3555168,3839056⟩,
  ⟨3555127,3839019⟩,
  ⟨3555087,3838982⟩,
  ⟨3555046,3838945⟩,
  ⟨3555005,3838909⟩,
  ⟨3554964,3838872⟩,
  ⟨3554924,3838835⟩,
  ⟨3554883,3838798⟩,
  ⟨3554842,3838762⟩,
  ⟨3554801,3838725⟩,
  ⟨3554761,3838688⟩,
  ⟨3554720,3838651⟩,
  ⟨3554679,3838615⟩,
  ⟨3554638,3838578⟩,
  ⟨3554598,3838541⟩,
  ⟨3554557,3838504⟩,
  ⟨3554516,3838468⟩,
  ⟨3554475,3838431⟩
]

theorem screenA482200Block13344_13376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13344 screenA482200Boundary13376 screenA482200Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13344 screenA482200Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13376_13408 : List CellEndpoint := [
  ⟨3554435,3838394⟩,
  ⟨3554394,3838358⟩,
  ⟨3554353,3838321⟩,
  ⟨3554312,3838284⟩,
  ⟨3554272,3838247⟩,
  ⟨3554231,3838211⟩,
  ⟨3554190,3838174⟩,
  ⟨3554150,3838137⟩,
  ⟨3554109,3838101⟩,
  ⟨3554068,3838064⟩,
  ⟨3554027,3838027⟩,
  ⟨3553987,3837990⟩,
  ⟨3553946,3837954⟩,
  ⟨3553905,3837917⟩,
  ⟨3553865,3837880⟩,
  ⟨3553824,3837844⟩,
  ⟨3553783,3837807⟩,
  ⟨3553743,3837770⟩,
  ⟨3553702,3837734⟩,
  ⟨3553661,3837697⟩,
  ⟨3553620,3837660⟩,
  ⟨3553580,3837624⟩,
  ⟨3553539,3837587⟩,
  ⟨3553498,3837550⟩,
  ⟨3553458,3837514⟩,
  ⟨3553417,3837477⟩,
  ⟨3553376,3837440⟩,
  ⟨3553336,3837404⟩,
  ⟨3553295,3837367⟩,
  ⟨3553254,3837330⟩,
  ⟨3553214,3837294⟩,
  ⟨3553173,3837257⟩
]

theorem screenA482200Block13376_13408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13376 screenA482200Boundary13408 screenA482200Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13376 screenA482200Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13408_13440 : List CellEndpoint := [
  ⟨3553132,3837220⟩,
  ⟨3553092,3837184⟩,
  ⟨3553051,3837147⟩,
  ⟨3553010,3837110⟩,
  ⟨3552970,3837074⟩,
  ⟨3552929,3837037⟩,
  ⟨3552889,3837001⟩,
  ⟨3552848,3836964⟩,
  ⟨3552807,3836927⟩,
  ⟨3552767,3836891⟩,
  ⟨3552726,3836854⟩,
  ⟨3552685,3836817⟩,
  ⟨3552645,3836781⟩,
  ⟨3552604,3836744⟩,
  ⟨3552563,3836708⟩,
  ⟨3552523,3836671⟩,
  ⟨3552482,3836634⟩,
  ⟨3552442,3836598⟩,
  ⟨3552401,3836561⟩,
  ⟨3552360,3836525⟩,
  ⟨3552320,3836488⟩,
  ⟨3552279,3836451⟩,
  ⟨3552239,3836415⟩,
  ⟨3552198,3836378⟩,
  ⟨3552157,3836342⟩,
  ⟨3552117,3836305⟩,
  ⟨3552076,3836268⟩,
  ⟨3552036,3836232⟩,
  ⟨3551995,3836195⟩,
  ⟨3551954,3836159⟩,
  ⟨3551914,3836122⟩,
  ⟨3551873,3836086⟩
]

theorem screenA482200Block13408_13440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13408 screenA482200Boundary13440 screenA482200Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13408 screenA482200Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13440_13472 : List CellEndpoint := [
  ⟨3551833,3836049⟩,
  ⟨3551792,3836012⟩,
  ⟨3551752,3835976⟩,
  ⟨3551711,3835939⟩,
  ⟨3551670,3835903⟩,
  ⟨3551630,3835866⟩,
  ⟨3551589,3835830⟩,
  ⟨3551549,3835793⟩,
  ⟨3551508,3835757⟩,
  ⟨3551468,3835720⟩,
  ⟨3551427,3835684⟩,
  ⟨3551387,3835647⟩,
  ⟨3551346,3835610⟩,
  ⟨3551305,3835574⟩,
  ⟨3551265,3835537⟩,
  ⟨3551224,3835501⟩,
  ⟨3551184,3835464⟩,
  ⟨3551143,3835428⟩,
  ⟨3551103,3835391⟩,
  ⟨3551062,3835355⟩,
  ⟨3551022,3835318⟩,
  ⟨3550981,3835282⟩,
  ⟨3550941,3835245⟩,
  ⟨3550900,3835209⟩,
  ⟨3550860,3835172⟩,
  ⟨3550819,3835136⟩,
  ⟨3550779,3835099⟩,
  ⟨3550738,3835063⟩,
  ⟨3550698,3835026⟩,
  ⟨3550657,3834990⟩,
  ⟨3550617,3834953⟩,
  ⟨3550576,3834917⟩
]

theorem screenA482200Block13440_13472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13440 screenA482200Boundary13472 screenA482200Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13440 screenA482200Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13472_13504 : List CellEndpoint := [
  ⟨3550536,3834880⟩,
  ⟨3550495,3834844⟩,
  ⟨3550455,3834807⟩,
  ⟨3550414,3834771⟩,
  ⟨3550374,3834734⟩,
  ⟨3550333,3834698⟩,
  ⟨3550293,3834661⟩,
  ⟨3550252,3834625⟩,
  ⟨3550212,3834588⟩,
  ⟨3550171,3834552⟩,
  ⟨3550131,3834515⟩,
  ⟨3550090,3834479⟩,
  ⟨3550050,3834442⟩,
  ⟨3550009,3834406⟩,
  ⟨3549969,3834370⟩,
  ⟨3549928,3834333⟩,
  ⟨3549888,3834297⟩,
  ⟨3549847,3834260⟩,
  ⟨3549807,3834224⟩,
  ⟨3549766,3834187⟩,
  ⟨3549726,3834151⟩,
  ⟨3549685,3834114⟩,
  ⟨3549645,3834078⟩,
  ⟨3549605,3834042⟩,
  ⟨3549564,3834005⟩,
  ⟨3549524,3833969⟩,
  ⟨3549483,3833932⟩,
  ⟨3549443,3833896⟩,
  ⟨3549402,3833859⟩,
  ⟨3549362,3833823⟩,
  ⟨3549321,3833787⟩,
  ⟨3549281,3833750⟩
]

theorem screenA482200Block13472_13504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13472 screenA482200Boundary13504 screenA482200Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13472 screenA482200Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13504_13536 : List CellEndpoint := [
  ⟨3549241,3833714⟩,
  ⟨3549200,3833677⟩,
  ⟨3549160,3833641⟩,
  ⟨3549119,3833604⟩,
  ⟨3549079,3833568⟩,
  ⟨3549038,3833532⟩,
  ⟨3548998,3833495⟩,
  ⟨3548958,3833459⟩,
  ⟨3548917,3833422⟩,
  ⟨3548877,3833386⟩,
  ⟨3548836,3833350⟩,
  ⟨3548796,3833313⟩,
  ⟨3548756,3833277⟩,
  ⟨3548715,3833241⟩,
  ⟨3548675,3833204⟩,
  ⟨3548634,3833168⟩,
  ⟨3548594,3833131⟩,
  ⟨3548554,3833095⟩,
  ⟨3548513,3833059⟩,
  ⟨3548473,3833022⟩,
  ⟨3548433,3832986⟩,
  ⟨3548392,3832950⟩,
  ⟨3548352,3832913⟩,
  ⟨3548311,3832877⟩,
  ⟨3548271,3832840⟩,
  ⟨3548231,3832804⟩,
  ⟨3548190,3832768⟩,
  ⟨3548150,3832731⟩,
  ⟨3548110,3832695⟩,
  ⟨3548069,3832659⟩,
  ⟨3548029,3832622⟩,
  ⟨3547988,3832586⟩
]

theorem screenA482200Block13504_13536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13504 screenA482200Boundary13536 screenA482200Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13504 screenA482200Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13536_13568 : List CellEndpoint := [
  ⟨3547948,3832550⟩,
  ⟨3547908,3832513⟩,
  ⟨3547867,3832477⟩,
  ⟨3547827,3832441⟩,
  ⟨3547787,3832404⟩,
  ⟨3547746,3832368⟩,
  ⟨3547706,3832332⟩,
  ⟨3547666,3832295⟩,
  ⟨3547625,3832259⟩,
  ⟨3547585,3832223⟩,
  ⟨3547545,3832186⟩,
  ⟨3547504,3832150⟩,
  ⟨3547464,3832114⟩,
  ⟨3547424,3832078⟩,
  ⟨3547383,3832041⟩,
  ⟨3547343,3832005⟩,
  ⟨3547303,3831969⟩,
  ⟨3547262,3831932⟩,
  ⟨3547222,3831896⟩,
  ⟨3547182,3831860⟩,
  ⟨3547142,3831823⟩,
  ⟨3547101,3831787⟩,
  ⟨3547061,3831751⟩,
  ⟨3547021,3831715⟩,
  ⟨3546980,3831678⟩,
  ⟨3546940,3831642⟩,
  ⟨3546900,3831606⟩,
  ⟨3546859,3831569⟩,
  ⟨3546819,3831533⟩,
  ⟨3546779,3831497⟩,
  ⟨3546739,3831461⟩,
  ⟨3546698,3831424⟩
]

theorem screenA482200Block13536_13568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13536 screenA482200Boundary13568 screenA482200Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13536 screenA482200Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13568_13600 : List CellEndpoint := [
  ⟨3546658,3831388⟩,
  ⟨3546618,3831352⟩,
  ⟨3546577,3831316⟩,
  ⟨3546537,3831279⟩,
  ⟨3546497,3831243⟩,
  ⟨3546457,3831207⟩,
  ⟨3546416,3831171⟩,
  ⟨3546376,3831134⟩,
  ⟨3546336,3831098⟩,
  ⟨3546296,3831062⟩,
  ⟨3546255,3831026⟩,
  ⟨3546215,3830989⟩,
  ⟨3546175,3830953⟩,
  ⟨3546135,3830917⟩,
  ⟨3546094,3830881⟩,
  ⟨3546054,3830844⟩,
  ⟨3546014,3830808⟩,
  ⟨3545974,3830772⟩,
  ⟨3545933,3830736⟩,
  ⟨3545893,3830700⟩,
  ⟨3545853,3830663⟩,
  ⟨3545813,3830627⟩,
  ⟨3545772,3830591⟩,
  ⟨3545732,3830555⟩,
  ⟨3545692,3830519⟩,
  ⟨3545652,3830482⟩,
  ⟨3545612,3830446⟩,
  ⟨3545571,3830410⟩,
  ⟨3545531,3830374⟩,
  ⟨3545491,3830338⟩,
  ⟨3545451,3830301⟩,
  ⟨3545410,3830265⟩
]

theorem screenA482200Block13568_13600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13568 screenA482200Boundary13600 screenA482200Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13568 screenA482200Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13600_13632 : List CellEndpoint := [
  ⟨3545370,3830229⟩,
  ⟨3545330,3830193⟩,
  ⟨3545290,3830157⟩,
  ⟨3545250,3830120⟩,
  ⟨3545209,3830084⟩,
  ⟨3545169,3830048⟩,
  ⟨3545129,3830012⟩,
  ⟨3545089,3829976⟩,
  ⟨3545049,3829940⟩,
  ⟨3545009,3829903⟩,
  ⟨3544968,3829867⟩,
  ⟨3544928,3829831⟩,
  ⟨3544888,3829795⟩,
  ⟨3544848,3829759⟩,
  ⟨3544808,3829723⟩,
  ⟨3544767,3829686⟩,
  ⟨3544727,3829650⟩,
  ⟨3544687,3829614⟩,
  ⟨3544647,3829578⟩,
  ⟨3544607,3829542⟩,
  ⟨3544567,3829506⟩,
  ⟨3544526,3829470⟩,
  ⟨3544486,3829433⟩,
  ⟨3544446,3829397⟩,
  ⟨3544406,3829361⟩,
  ⟨3544366,3829325⟩,
  ⟨3544326,3829289⟩,
  ⟨3544286,3829253⟩,
  ⟨3544245,3829217⟩,
  ⟨3544205,3829181⟩,
  ⟨3544165,3829144⟩,
  ⟨3544125,3829108⟩
]

theorem screenA482200Block13600_13632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13600 screenA482200Boundary13632 screenA482200Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13600 screenA482200Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13632_13664 : List CellEndpoint := [
  ⟨3544085,3829072⟩,
  ⟨3544045,3829036⟩,
  ⟨3544005,3829000⟩,
  ⟨3543964,3828964⟩,
  ⟨3543924,3828928⟩,
  ⟨3543884,3828892⟩,
  ⟨3543844,3828856⟩,
  ⟨3543804,3828820⟩,
  ⟨3543764,3828783⟩,
  ⟨3543724,3828747⟩,
  ⟨3543684,3828711⟩,
  ⟨3543644,3828675⟩,
  ⟨3543603,3828639⟩,
  ⟨3543563,3828603⟩,
  ⟨3543523,3828567⟩,
  ⟨3543483,3828531⟩,
  ⟨3543443,3828495⟩,
  ⟨3543403,3828459⟩,
  ⟨3543363,3828423⟩,
  ⟨3543323,3828387⟩,
  ⟨3543283,3828351⟩,
  ⟨3543243,3828314⟩,
  ⟨3543203,3828278⟩,
  ⟨3543162,3828242⟩,
  ⟨3543122,3828206⟩,
  ⟨3543082,3828170⟩,
  ⟨3543042,3828134⟩,
  ⟨3543002,3828098⟩,
  ⟨3542962,3828062⟩,
  ⟨3542922,3828026⟩,
  ⟨3542882,3827990⟩,
  ⟨3542842,3827954⟩
]

theorem screenA482200Block13632_13664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13632 screenA482200Boundary13664 screenA482200Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13632 screenA482200Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13664_13696 : List CellEndpoint := [
  ⟨3542802,3827918⟩,
  ⟨3542762,3827882⟩,
  ⟨3542722,3827846⟩,
  ⟨3542682,3827810⟩,
  ⟨3542642,3827774⟩,
  ⟨3542602,3827738⟩,
  ⟨3542562,3827702⟩,
  ⟨3542522,3827666⟩,
  ⟨3542481,3827630⟩,
  ⟨3542441,3827594⟩,
  ⟨3542401,3827558⟩,
  ⟨3542361,3827522⟩,
  ⟨3542321,3827486⟩,
  ⟨3542281,3827450⟩,
  ⟨3542241,3827414⟩,
  ⟨3542201,3827378⟩,
  ⟨3542161,3827342⟩,
  ⟨3542121,3827306⟩,
  ⟨3542081,3827270⟩,
  ⟨3542041,3827234⟩,
  ⟨3542001,3827198⟩,
  ⟨3541961,3827162⟩,
  ⟨3541921,3827126⟩,
  ⟨3541881,3827090⟩,
  ⟨3541841,3827054⟩,
  ⟨3541801,3827018⟩,
  ⟨3541761,3826982⟩,
  ⟨3541721,3826946⟩,
  ⟨3541681,3826910⟩,
  ⟨3541641,3826874⟩,
  ⟨3541601,3826838⟩,
  ⟨3541561,3826802⟩
]

theorem screenA482200Block13664_13696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13664 screenA482200Boundary13696 screenA482200Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13664 screenA482200Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13696_13728 : List CellEndpoint := [
  ⟨3541521,3826766⟩,
  ⟨3541481,3826730⟩,
  ⟨3541441,3826694⟩,
  ⟨3541401,3826658⟩,
  ⟨3541361,3826622⟩,
  ⟨3541321,3826586⟩,
  ⟨3541281,3826550⟩,
  ⟨3541241,3826514⟩,
  ⟨3541201,3826478⟩,
  ⟨3541161,3826442⟩,
  ⟨3541122,3826406⟩,
  ⟨3541082,3826371⟩,
  ⟨3541042,3826335⟩,
  ⟨3541002,3826299⟩,
  ⟨3540962,3826263⟩,
  ⟨3540922,3826227⟩,
  ⟨3540882,3826191⟩,
  ⟨3540842,3826155⟩,
  ⟨3540802,3826119⟩,
  ⟨3540762,3826083⟩,
  ⟨3540722,3826047⟩,
  ⟨3540682,3826011⟩,
  ⟨3540642,3825975⟩,
  ⟨3540602,3825940⟩,
  ⟨3540562,3825904⟩,
  ⟨3540522,3825868⟩,
  ⟨3540482,3825832⟩,
  ⟨3540442,3825796⟩,
  ⟨3540403,3825760⟩,
  ⟨3540363,3825724⟩,
  ⟨3540323,3825688⟩,
  ⟨3540283,3825652⟩
]

theorem screenA482200Block13696_13728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13696 screenA482200Boundary13728 screenA482200Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13696 screenA482200Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13728_13760 : List CellEndpoint := [
  ⟨3540243,3825616⟩,
  ⟨3540203,3825581⟩,
  ⟨3540163,3825545⟩,
  ⟨3540123,3825509⟩,
  ⟨3540083,3825473⟩,
  ⟨3540043,3825437⟩,
  ⟨3540003,3825401⟩,
  ⟨3539964,3825365⟩,
  ⟨3539924,3825329⟩,
  ⟨3539884,3825294⟩,
  ⟨3539844,3825258⟩,
  ⟨3539804,3825222⟩,
  ⟨3539764,3825186⟩,
  ⟨3539724,3825150⟩,
  ⟨3539684,3825114⟩,
  ⟨3539644,3825078⟩,
  ⟨3539605,3825043⟩,
  ⟨3539565,3825007⟩,
  ⟨3539525,3824971⟩,
  ⟨3539485,3824935⟩,
  ⟨3539445,3824899⟩,
  ⟨3539405,3824863⟩,
  ⟨3539365,3824827⟩,
  ⟨3539325,3824792⟩,
  ⟨3539286,3824756⟩,
  ⟨3539246,3824720⟩,
  ⟨3539206,3824684⟩,
  ⟨3539166,3824648⟩,
  ⟨3539126,3824612⟩,
  ⟨3539086,3824577⟩,
  ⟨3539046,3824541⟩,
  ⟨3539007,3824505⟩
]

theorem screenA482200Block13728_13760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13728 screenA482200Boundary13760 screenA482200Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13728 screenA482200Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13760_13792 : List CellEndpoint := [
  ⟨3538967,3824469⟩,
  ⟨3538927,3824433⟩,
  ⟨3538887,3824398⟩,
  ⟨3538847,3824362⟩,
  ⟨3538807,3824326⟩,
  ⟨3538768,3824290⟩,
  ⟨3538728,3824254⟩,
  ⟨3538688,3824219⟩,
  ⟨3538648,3824183⟩,
  ⟨3538608,3824147⟩,
  ⟨3538568,3824111⟩,
  ⟨3538529,3824075⟩,
  ⟨3538489,3824040⟩,
  ⟨3538449,3824004⟩,
  ⟨3538409,3823968⟩,
  ⟨3538369,3823932⟩,
  ⟨3538330,3823897⟩,
  ⟨3538290,3823861⟩,
  ⟨3538250,3823825⟩,
  ⟨3538210,3823789⟩,
  ⟨3538170,3823753⟩,
  ⟨3538131,3823718⟩,
  ⟨3538091,3823682⟩,
  ⟨3538051,3823646⟩,
  ⟨3538011,3823610⟩,
  ⟨3537971,3823575⟩,
  ⟨3537932,3823539⟩,
  ⟨3537892,3823503⟩,
  ⟨3537852,3823467⟩,
  ⟨3537812,3823432⟩,
  ⟨3537773,3823396⟩,
  ⟨3537733,3823360⟩
]

theorem screenA482200Block13760_13792 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13760 screenA482200Boundary13792 screenA482200Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13760 screenA482200Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13792_13824 : List CellEndpoint := [
  ⟨3537693,3823324⟩,
  ⟨3537653,3823289⟩,
  ⟨3537613,3823253⟩,
  ⟨3537574,3823217⟩,
  ⟨3537534,3823181⟩,
  ⟨3537494,3823146⟩,
  ⟨3537454,3823110⟩,
  ⟨3537415,3823074⟩,
  ⟨3537375,3823039⟩,
  ⟨3537335,3823003⟩,
  ⟨3537295,3822967⟩,
  ⟨3537256,3822931⟩,
  ⟨3537216,3822896⟩,
  ⟨3537176,3822860⟩,
  ⟨3537136,3822824⟩,
  ⟨3537097,3822789⟩,
  ⟨3537057,3822753⟩,
  ⟨3537017,3822717⟩,
  ⟨3536978,3822681⟩,
  ⟨3536938,3822646⟩,
  ⟨3536898,3822610⟩,
  ⟨3536858,3822574⟩,
  ⟨3536819,3822539⟩,
  ⟨3536779,3822503⟩,
  ⟨3536739,3822467⟩,
  ⟨3536700,3822432⟩,
  ⟨3536660,3822396⟩,
  ⟨3536620,3822360⟩,
  ⟨3536580,3822325⟩,
  ⟨3536541,3822289⟩,
  ⟨3536501,3822253⟩,
  ⟨3536461,3822218⟩
]

theorem screenA482200Block13792_13824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13792 screenA482200Boundary13824 screenA482200Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13792 screenA482200Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13312_13376 : List CellEndpoint := screenA482200Rows13312_13344++screenA482200Rows13344_13376
theorem screenA482200Block13312_13376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary13376 screenA482200Rows13312_13376 :=
  screenA482200Block13312_13344.append screenA482200Block13344_13376

def screenA482200Rows13376_13440 : List CellEndpoint := screenA482200Rows13376_13408++screenA482200Rows13408_13440
theorem screenA482200Block13376_13440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13376 screenA482200Boundary13440 screenA482200Rows13376_13440 :=
  screenA482200Block13376_13408.append screenA482200Block13408_13440

def screenA482200Rows13312_13440 : List CellEndpoint := screenA482200Rows13312_13376++screenA482200Rows13376_13440
theorem screenA482200Block13312_13440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary13440 screenA482200Rows13312_13440 :=
  screenA482200Block13312_13376.append screenA482200Block13376_13440

def screenA482200Rows13440_13504 : List CellEndpoint := screenA482200Rows13440_13472++screenA482200Rows13472_13504
theorem screenA482200Block13440_13504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13440 screenA482200Boundary13504 screenA482200Rows13440_13504 :=
  screenA482200Block13440_13472.append screenA482200Block13472_13504

def screenA482200Rows13504_13568 : List CellEndpoint := screenA482200Rows13504_13536++screenA482200Rows13536_13568
theorem screenA482200Block13504_13568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13504 screenA482200Boundary13568 screenA482200Rows13504_13568 :=
  screenA482200Block13504_13536.append screenA482200Block13536_13568

def screenA482200Rows13440_13568 : List CellEndpoint := screenA482200Rows13440_13504++screenA482200Rows13504_13568
theorem screenA482200Block13440_13568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13440 screenA482200Boundary13568 screenA482200Rows13440_13568 :=
  screenA482200Block13440_13504.append screenA482200Block13504_13568

def screenA482200Rows13312_13568 : List CellEndpoint := screenA482200Rows13312_13440++screenA482200Rows13440_13568
theorem screenA482200Block13312_13568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary13568 screenA482200Rows13312_13568 :=
  screenA482200Block13312_13440.append screenA482200Block13440_13568

def screenA482200Rows13568_13632 : List CellEndpoint := screenA482200Rows13568_13600++screenA482200Rows13600_13632
theorem screenA482200Block13568_13632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13568 screenA482200Boundary13632 screenA482200Rows13568_13632 :=
  screenA482200Block13568_13600.append screenA482200Block13600_13632

def screenA482200Rows13632_13696 : List CellEndpoint := screenA482200Rows13632_13664++screenA482200Rows13664_13696
theorem screenA482200Block13632_13696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13632 screenA482200Boundary13696 screenA482200Rows13632_13696 :=
  screenA482200Block13632_13664.append screenA482200Block13664_13696

def screenA482200Rows13568_13696 : List CellEndpoint := screenA482200Rows13568_13632++screenA482200Rows13632_13696
theorem screenA482200Block13568_13696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13568 screenA482200Boundary13696 screenA482200Rows13568_13696 :=
  screenA482200Block13568_13632.append screenA482200Block13632_13696

def screenA482200Rows13696_13760 : List CellEndpoint := screenA482200Rows13696_13728++screenA482200Rows13728_13760
theorem screenA482200Block13696_13760 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13696 screenA482200Boundary13760 screenA482200Rows13696_13760 :=
  screenA482200Block13696_13728.append screenA482200Block13728_13760

def screenA482200Rows13760_13824 : List CellEndpoint := screenA482200Rows13760_13792++screenA482200Rows13792_13824
theorem screenA482200Block13760_13824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13760 screenA482200Boundary13824 screenA482200Rows13760_13824 :=
  screenA482200Block13760_13792.append screenA482200Block13792_13824

def screenA482200Rows13696_13824 : List CellEndpoint := screenA482200Rows13696_13760++screenA482200Rows13760_13824
theorem screenA482200Block13696_13824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13696 screenA482200Boundary13824 screenA482200Rows13696_13824 :=
  screenA482200Block13696_13760.append screenA482200Block13760_13824

def screenA482200Rows13568_13824 : List CellEndpoint := screenA482200Rows13568_13696++screenA482200Rows13696_13824
theorem screenA482200Block13568_13824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13568 screenA482200Boundary13824 screenA482200Rows13568_13824 :=
  screenA482200Block13568_13696.append screenA482200Block13696_13824

def screenA482200Rows13312_13824 : List CellEndpoint := screenA482200Rows13312_13568++screenA482200Rows13568_13824
theorem screenA482200Block13312_13824 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary13824 screenA482200Rows13312_13824 :=
  screenA482200Block13312_13568.append screenA482200Block13568_13824

end V8.RealModel.ScreenGrid
