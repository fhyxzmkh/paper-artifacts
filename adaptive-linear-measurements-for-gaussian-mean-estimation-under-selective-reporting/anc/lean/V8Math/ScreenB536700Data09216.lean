import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows09216_09248 : List CellEndpoint := [
  ⟨3779172,4045429⟩,
  ⟨3779117,4045378⟩,
  ⟨3779062,4045327⟩,
  ⟨3779008,4045276⟩,
  ⟨3778953,4045226⟩,
  ⟨3778898,4045175⟩,
  ⟨3778844,4045124⟩,
  ⟨3778789,4045073⟩,
  ⟨3778734,4045022⟩,
  ⟨3778680,4044972⟩,
  ⟨3778625,4044921⟩,
  ⟨3778570,4044870⟩,
  ⟨3778516,4044819⟩,
  ⟨3778461,4044768⟩,
  ⟨3778407,4044718⟩,
  ⟨3778352,4044667⟩,
  ⟨3778297,4044616⟩,
  ⟨3778243,4044565⟩,
  ⟨3778188,4044515⟩,
  ⟨3778134,4044464⟩,
  ⟨3778079,4044413⟩,
  ⟨3778025,4044362⟩,
  ⟨3777970,4044312⟩,
  ⟨3777915,4044261⟩,
  ⟨3777861,4044210⟩,
  ⟨3777806,4044159⟩,
  ⟨3777752,4044109⟩,
  ⟨3777697,4044058⟩,
  ⟨3777643,4044007⟩,
  ⟨3777588,4043957⟩,
  ⟨3777534,4043906⟩,
  ⟨3777479,4043855⟩
]

theorem screenB536700Block09216_09248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary09248 screenB536700Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9216 screenB536700Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09248_09280 : List CellEndpoint := [
  ⟨3777425,4043805⟩,
  ⟨3777370,4043754⟩,
  ⟨3777316,4043703⟩,
  ⟨3777261,4043653⟩,
  ⟨3777207,4043602⟩,
  ⟨3777152,4043551⟩,
  ⟨3777098,4043501⟩,
  ⟨3777043,4043450⟩,
  ⟨3776989,4043399⟩,
  ⟨3776934,4043349⟩,
  ⟨3776880,4043298⟩,
  ⟨3776825,4043247⟩,
  ⟨3776771,4043197⟩,
  ⟨3776716,4043146⟩,
  ⟨3776662,4043096⟩,
  ⟨3776608,4043045⟩,
  ⟨3776553,4042994⟩,
  ⟨3776499,4042944⟩,
  ⟨3776444,4042893⟩,
  ⟨3776390,4042843⟩,
  ⟨3776335,4042792⟩,
  ⟨3776281,4042741⟩,
  ⟨3776227,4042691⟩,
  ⟨3776172,4042640⟩,
  ⟨3776118,4042590⟩,
  ⟨3776063,4042539⟩,
  ⟨3776009,4042489⟩,
  ⟨3775955,4042438⟩,
  ⟨3775900,4042388⟩,
  ⟨3775846,4042337⟩,
  ⟨3775792,4042286⟩,
  ⟨3775737,4042236⟩
]

theorem screenB536700Block09248_09280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09248 screenB536700Boundary09280 screenB536700Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9248 screenB536700Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09280_09312 : List CellEndpoint := [
  ⟨3775683,4042185⟩,
  ⟨3775628,4042135⟩,
  ⟨3775574,4042084⟩,
  ⟨3775520,4042034⟩,
  ⟨3775465,4041983⟩,
  ⟨3775411,4041933⟩,
  ⟨3775357,4041882⟩,
  ⟨3775302,4041832⟩,
  ⟨3775248,4041781⟩,
  ⟨3775194,4041731⟩,
  ⟨3775140,4041680⟩,
  ⟨3775085,4041630⟩,
  ⟨3775031,4041580⟩,
  ⟨3774977,4041529⟩,
  ⟨3774922,4041479⟩,
  ⟨3774868,4041428⟩,
  ⟨3774814,4041378⟩,
  ⟨3774760,4041327⟩,
  ⟨3774705,4041277⟩,
  ⟨3774651,4041226⟩,
  ⟨3774597,4041176⟩,
  ⟨3774542,4041126⟩,
  ⟨3774488,4041075⟩,
  ⟨3774434,4041025⟩,
  ⟨3774380,4040974⟩,
  ⟨3774325,4040924⟩,
  ⟨3774271,4040873⟩,
  ⟨3774217,4040823⟩,
  ⟨3774163,4040773⟩,
  ⟨3774109,4040722⟩,
  ⟨3774054,4040672⟩,
  ⟨3774000,4040622⟩
]

theorem screenB536700Block09280_09312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09280 screenB536700Boundary09312 screenB536700Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9280 screenB536700Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09312_09344 : List CellEndpoint := [
  ⟨3773946,4040571⟩,
  ⟨3773892,4040521⟩,
  ⟨3773838,4040470⟩,
  ⟨3773783,4040420⟩,
  ⟨3773729,4040370⟩,
  ⟨3773675,4040319⟩,
  ⟨3773621,4040269⟩,
  ⟨3773567,4040219⟩,
  ⟨3773512,4040168⟩,
  ⟨3773458,4040118⟩,
  ⟨3773404,4040068⟩,
  ⟨3773350,4040017⟩,
  ⟨3773296,4039967⟩,
  ⟨3773242,4039917⟩,
  ⟨3773188,4039867⟩,
  ⟨3773133,4039816⟩,
  ⟨3773079,4039766⟩,
  ⟨3773025,4039716⟩,
  ⟨3772971,4039665⟩,
  ⟨3772917,4039615⟩,
  ⟨3772863,4039565⟩,
  ⟨3772809,4039515⟩,
  ⟨3772755,4039464⟩,
  ⟨3772701,4039414⟩,
  ⟨3772646,4039364⟩,
  ⟨3772592,4039314⟩,
  ⟨3772538,4039263⟩,
  ⟨3772484,4039213⟩,
  ⟨3772430,4039163⟩,
  ⟨3772376,4039113⟩,
  ⟨3772322,4039062⟩,
  ⟨3772268,4039012⟩
]

theorem screenB536700Block09312_09344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09312 screenB536700Boundary09344 screenB536700Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9312 screenB536700Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09344_09376 : List CellEndpoint := [
  ⟨3772214,4038962⟩,
  ⟨3772160,4038912⟩,
  ⟨3772106,4038862⟩,
  ⟨3772052,4038811⟩,
  ⟨3771998,4038761⟩,
  ⟨3771944,4038711⟩,
  ⟨3771890,4038661⟩,
  ⟨3771836,4038611⟩,
  ⟨3771782,4038560⟩,
  ⟨3771728,4038510⟩,
  ⟨3771674,4038460⟩,
  ⟨3771620,4038410⟩,
  ⟨3771566,4038360⟩,
  ⟨3771512,4038310⟩,
  ⟨3771458,4038259⟩,
  ⟨3771404,4038209⟩,
  ⟨3771350,4038159⟩,
  ⟨3771296,4038109⟩,
  ⟨3771242,4038059⟩,
  ⟨3771188,4038009⟩,
  ⟨3771134,4037959⟩,
  ⟨3771080,4037909⟩,
  ⟨3771026,4037858⟩,
  ⟨3770972,4037808⟩,
  ⟨3770918,4037758⟩,
  ⟨3770864,4037708⟩,
  ⟨3770810,4037658⟩,
  ⟨3770756,4037608⟩,
  ⟨3770702,4037558⟩,
  ⟨3770648,4037508⟩,
  ⟨3770594,4037458⟩,
  ⟨3770541,4037408⟩
]

theorem screenB536700Block09344_09376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09344 screenB536700Boundary09376 screenB536700Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9344 screenB536700Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09376_09408 : List CellEndpoint := [
  ⟨3770487,4037358⟩,
  ⟨3770433,4037308⟩,
  ⟨3770379,4037258⟩,
  ⟨3770325,4037207⟩,
  ⟨3770271,4037157⟩,
  ⟨3770217,4037107⟩,
  ⟨3770163,4037057⟩,
  ⟨3770110,4037007⟩,
  ⟨3770056,4036957⟩,
  ⟨3770002,4036907⟩,
  ⟨3769948,4036857⟩,
  ⟨3769894,4036807⟩,
  ⟨3769840,4036757⟩,
  ⟨3769786,4036707⟩,
  ⟨3769733,4036657⟩,
  ⟨3769679,4036607⟩,
  ⟨3769625,4036557⟩,
  ⟨3769571,4036507⟩,
  ⟨3769517,4036457⟩,
  ⟨3769464,4036407⟩,
  ⟨3769410,4036357⟩,
  ⟨3769356,4036307⟩,
  ⟨3769302,4036258⟩,
  ⟨3769248,4036208⟩,
  ⟨3769195,4036158⟩,
  ⟨3769141,4036108⟩,
  ⟨3769087,4036058⟩,
  ⟨3769033,4036008⟩,
  ⟨3768980,4035958⟩,
  ⟨3768926,4035908⟩,
  ⟨3768872,4035858⟩,
  ⟨3768818,4035808⟩
]

theorem screenB536700Block09376_09408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09376 screenB536700Boundary09408 screenB536700Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9376 screenB536700Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09408_09440 : List CellEndpoint := [
  ⟨3768765,4035758⟩,
  ⟨3768711,4035708⟩,
  ⟨3768657,4035658⟩,
  ⟨3768603,4035609⟩,
  ⟨3768550,4035559⟩,
  ⟨3768496,4035509⟩,
  ⟨3768442,4035459⟩,
  ⟨3768389,4035409⟩,
  ⟨3768335,4035359⟩,
  ⟨3768281,4035309⟩,
  ⟨3768227,4035259⟩,
  ⟨3768174,4035210⟩,
  ⟨3768120,4035160⟩,
  ⟨3768066,4035110⟩,
  ⟨3768013,4035060⟩,
  ⟨3767959,4035010⟩,
  ⟨3767905,4034960⟩,
  ⟨3767852,4034911⟩,
  ⟨3767798,4034861⟩,
  ⟨3767744,4034811⟩,
  ⟨3767691,4034761⟩,
  ⟨3767637,4034711⟩,
  ⟨3767583,4034661⟩,
  ⟨3767530,4034612⟩,
  ⟨3767476,4034562⟩,
  ⟨3767423,4034512⟩,
  ⟨3767369,4034462⟩,
  ⟨3767315,4034412⟩,
  ⟨3767262,4034363⟩,
  ⟨3767208,4034313⟩,
  ⟨3767154,4034263⟩,
  ⟨3767101,4034213⟩
]

theorem screenB536700Block09408_09440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09408 screenB536700Boundary09440 screenB536700Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9408 screenB536700Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09440_09472 : List CellEndpoint := [
  ⟨3767047,4034164⟩,
  ⟨3766994,4034114⟩,
  ⟨3766940,4034064⟩,
  ⟨3766886,4034014⟩,
  ⟨3766833,4033965⟩,
  ⟨3766779,4033915⟩,
  ⟨3766726,4033865⟩,
  ⟨3766672,4033815⟩,
  ⟨3766619,4033766⟩,
  ⟨3766565,4033716⟩,
  ⟨3766512,4033666⟩,
  ⟨3766458,4033617⟩,
  ⟨3766404,4033567⟩,
  ⟨3766351,4033517⟩,
  ⟨3766297,4033468⟩,
  ⟨3766244,4033418⟩,
  ⟨3766190,4033368⟩,
  ⟨3766137,4033319⟩,
  ⟨3766083,4033269⟩,
  ⟨3766030,4033219⟩,
  ⟨3765976,4033169⟩,
  ⟨3765923,4033120⟩,
  ⟨3765869,4033070⟩,
  ⟨3765816,4033021⟩,
  ⟨3765762,4032971⟩,
  ⟨3765709,4032921⟩,
  ⟨3765655,4032872⟩,
  ⟨3765602,4032822⟩,
  ⟨3765548,4032772⟩,
  ⟨3765495,4032723⟩,
  ⟨3765441,4032673⟩,
  ⟨3765388,4032624⟩
]

theorem screenB536700Block09440_09472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09440 screenB536700Boundary09472 screenB536700Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9440 screenB536700Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09472_09504 : List CellEndpoint := [
  ⟨3765334,4032574⟩,
  ⟨3765281,4032524⟩,
  ⟨3765228,4032475⟩,
  ⟨3765174,4032425⟩,
  ⟨3765121,4032376⟩,
  ⟨3765067,4032326⟩,
  ⟨3765014,4032276⟩,
  ⟨3764960,4032227⟩,
  ⟨3764907,4032177⟩,
  ⟨3764854,4032128⟩,
  ⟨3764800,4032078⟩,
  ⟨3764747,4032029⟩,
  ⟨3764693,4031979⟩,
  ⟨3764640,4031929⟩,
  ⟨3764587,4031880⟩,
  ⟨3764533,4031830⟩,
  ⟨3764480,4031781⟩,
  ⟨3764427,4031731⟩,
  ⟨3764373,4031682⟩,
  ⟨3764320,4031632⟩,
  ⟨3764266,4031583⟩,
  ⟨3764213,4031533⟩,
  ⟨3764160,4031484⟩,
  ⟨3764106,4031434⟩,
  ⟨3764053,4031385⟩,
  ⟨3764000,4031335⟩,
  ⟨3763946,4031286⟩,
  ⟨3763893,4031236⟩,
  ⟨3763840,4031187⟩,
  ⟨3763786,4031137⟩,
  ⟨3763733,4031088⟩,
  ⟨3763680,4031038⟩
]

theorem screenB536700Block09472_09504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09472 screenB536700Boundary09504 screenB536700Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9472 screenB536700Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09504_09536 : List CellEndpoint := [
  ⟨3763627,4030989⟩,
  ⟨3763573,4030940⟩,
  ⟨3763520,4030890⟩,
  ⟨3763467,4030841⟩,
  ⟨3763413,4030791⟩,
  ⟨3763360,4030742⟩,
  ⟨3763307,4030692⟩,
  ⟨3763254,4030643⟩,
  ⟨3763200,4030593⟩,
  ⟨3763147,4030544⟩,
  ⟨3763094,4030495⟩,
  ⟨3763041,4030445⟩,
  ⟨3762987,4030396⟩,
  ⟨3762934,4030346⟩,
  ⟨3762881,4030297⟩,
  ⟨3762828,4030248⟩,
  ⟨3762774,4030198⟩,
  ⟨3762721,4030149⟩,
  ⟨3762668,4030100⟩,
  ⟨3762615,4030050⟩,
  ⟨3762562,4030001⟩,
  ⟨3762508,4029951⟩,
  ⟨3762455,4029902⟩,
  ⟨3762402,4029853⟩,
  ⟨3762349,4029803⟩,
  ⟨3762296,4029754⟩,
  ⟨3762243,4029705⟩,
  ⟨3762189,4029655⟩,
  ⟨3762136,4029606⟩,
  ⟨3762083,4029557⟩,
  ⟨3762030,4029507⟩,
  ⟨3761977,4029458⟩
]

theorem screenB536700Block09504_09536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09504 screenB536700Boundary09536 screenB536700Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9504 screenB536700Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09536_09568 : List CellEndpoint := [
  ⟨3761924,4029409⟩,
  ⟨3761870,4029359⟩,
  ⟨3761817,4029310⟩,
  ⟨3761764,4029261⟩,
  ⟨3761711,4029212⟩,
  ⟨3761658,4029162⟩,
  ⟨3761605,4029113⟩,
  ⟨3761552,4029064⟩,
  ⟨3761499,4029014⟩,
  ⟨3761446,4028965⟩,
  ⟨3761392,4028916⟩,
  ⟨3761339,4028867⟩,
  ⟨3761286,4028817⟩,
  ⟨3761233,4028768⟩,
  ⟨3761180,4028719⟩,
  ⟨3761127,4028670⟩,
  ⟨3761074,4028620⟩,
  ⟨3761021,4028571⟩,
  ⟨3760968,4028522⟩,
  ⟨3760915,4028473⟩,
  ⟨3760862,4028424⟩,
  ⟨3760809,4028374⟩,
  ⟨3760756,4028325⟩,
  ⟨3760702,4028276⟩,
  ⟨3760649,4028227⟩,
  ⟨3760596,4028178⟩,
  ⟨3760543,4028128⟩,
  ⟨3760490,4028079⟩,
  ⟨3760437,4028030⟩,
  ⟨3760384,4027981⟩,
  ⟨3760331,4027932⟩,
  ⟨3760278,4027883⟩
]

theorem screenB536700Block09536_09568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09536 screenB536700Boundary09568 screenB536700Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9536 screenB536700Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09568_09600 : List CellEndpoint := [
  ⟨3760225,4027833⟩,
  ⟨3760172,4027784⟩,
  ⟨3760119,4027735⟩,
  ⟨3760066,4027686⟩,
  ⟨3760013,4027637⟩,
  ⟨3759960,4027588⟩,
  ⟨3759907,4027538⟩,
  ⟨3759854,4027489⟩,
  ⟨3759801,4027440⟩,
  ⟨3759748,4027391⟩,
  ⟨3759695,4027342⟩,
  ⟨3759642,4027293⟩,
  ⟨3759589,4027244⟩,
  ⟨3759536,4027195⟩,
  ⟨3759484,4027146⟩,
  ⟨3759431,4027096⟩,
  ⟨3759378,4027047⟩,
  ⟨3759325,4026998⟩,
  ⟨3759272,4026949⟩,
  ⟨3759219,4026900⟩,
  ⟨3759166,4026851⟩,
  ⟨3759113,4026802⟩,
  ⟨3759060,4026753⟩,
  ⟨3759007,4026704⟩,
  ⟨3758954,4026655⟩,
  ⟨3758901,4026606⟩,
  ⟨3758848,4026557⟩,
  ⟨3758796,4026508⟩,
  ⟨3758743,4026459⟩,
  ⟨3758690,4026410⟩,
  ⟨3758637,4026361⟩,
  ⟨3758584,4026312⟩
]

theorem screenB536700Block09568_09600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09568 screenB536700Boundary09600 screenB536700Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9568 screenB536700Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09600_09632 : List CellEndpoint := [
  ⟨3758531,4026263⟩,
  ⟨3758478,4026214⟩,
  ⟨3758426,4026165⟩,
  ⟨3758373,4026116⟩,
  ⟨3758320,4026067⟩,
  ⟨3758267,4026018⟩,
  ⟨3758214,4025969⟩,
  ⟨3758161,4025920⟩,
  ⟨3758109,4025871⟩,
  ⟨3758056,4025822⟩,
  ⟨3758003,4025773⟩,
  ⟨3757950,4025724⟩,
  ⟨3757897,4025675⟩,
  ⟨3757844,4025626⟩,
  ⟨3757792,4025577⟩,
  ⟨3757739,4025528⟩,
  ⟨3757686,4025479⟩,
  ⟨3757633,4025430⟩,
  ⟨3757581,4025381⟩,
  ⟨3757528,4025332⟩,
  ⟨3757475,4025283⟩,
  ⟨3757422,4025234⟩,
  ⟨3757369,4025185⟩,
  ⟨3757317,4025137⟩,
  ⟨3757264,4025088⟩,
  ⟨3757211,4025039⟩,
  ⟨3757158,4024990⟩,
  ⟨3757106,4024941⟩,
  ⟨3757053,4024892⟩,
  ⟨3757000,4024843⟩,
  ⟨3756948,4024794⟩,
  ⟨3756895,4024745⟩
]

theorem screenB536700Block09600_09632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09600 screenB536700Boundary09632 screenB536700Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9600 screenB536700Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09632_09664 : List CellEndpoint := [
  ⟨3756842,4024697⟩,
  ⟨3756789,4024648⟩,
  ⟨3756737,4024599⟩,
  ⟨3756684,4024550⟩,
  ⟨3756631,4024501⟩,
  ⟨3756579,4024452⟩,
  ⟨3756526,4024403⟩,
  ⟨3756473,4024355⟩,
  ⟨3756421,4024306⟩,
  ⟨3756368,4024257⟩,
  ⟨3756315,4024208⟩,
  ⟨3756263,4024159⟩,
  ⟨3756210,4024111⟩,
  ⟨3756157,4024062⟩,
  ⟨3756105,4024013⟩,
  ⟨3756052,4023964⟩,
  ⟨3755999,4023915⟩,
  ⟨3755947,4023866⟩,
  ⟨3755894,4023818⟩,
  ⟨3755842,4023769⟩,
  ⟨3755789,4023720⟩,
  ⟨3755736,4023671⟩,
  ⟨3755684,4023623⟩,
  ⟨3755631,4023574⟩,
  ⟨3755578,4023525⟩,
  ⟨3755526,4023476⟩,
  ⟨3755473,4023428⟩,
  ⟨3755421,4023379⟩,
  ⟨3755368,4023330⟩,
  ⟨3755316,4023281⟩,
  ⟨3755263,4023233⟩,
  ⟨3755210,4023184⟩
]

theorem screenB536700Block09632_09664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09632 screenB536700Boundary09664 screenB536700Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9632 screenB536700Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09664_09696 : List CellEndpoint := [
  ⟨3755158,4023135⟩,
  ⟨3755105,4023086⟩,
  ⟨3755053,4023038⟩,
  ⟨3755000,4022989⟩,
  ⟨3754948,4022940⟩,
  ⟨3754895,4022892⟩,
  ⟨3754843,4022843⟩,
  ⟨3754790,4022794⟩,
  ⟨3754737,4022746⟩,
  ⟨3754685,4022697⟩,
  ⟨3754632,4022648⟩,
  ⟨3754580,4022599⟩,
  ⟨3754527,4022551⟩,
  ⟨3754475,4022502⟩,
  ⟨3754422,4022454⟩,
  ⟨3754370,4022405⟩,
  ⟨3754317,4022356⟩,
  ⟨3754265,4022308⟩,
  ⟨3754212,4022259⟩,
  ⟨3754160,4022210⟩,
  ⟨3754107,4022162⟩,
  ⟨3754055,4022113⟩,
  ⟨3754002,4022064⟩,
  ⟨3753950,4022016⟩,
  ⟨3753897,4021967⟩,
  ⟨3753845,4021919⟩,
  ⟨3753792,4021870⟩,
  ⟨3753740,4021821⟩,
  ⟨3753688,4021773⟩,
  ⟨3753635,4021724⟩,
  ⟨3753583,4021676⟩,
  ⟨3753530,4021627⟩
]

theorem screenB536700Block09664_09696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09664 screenB536700Boundary09696 screenB536700Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9664 screenB536700Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09696_09728 : List CellEndpoint := [
  ⟨3753478,4021578⟩,
  ⟨3753425,4021530⟩,
  ⟨3753373,4021481⟩,
  ⟨3753321,4021433⟩,
  ⟨3753268,4021384⟩,
  ⟨3753216,4021336⟩,
  ⟨3753163,4021287⟩,
  ⟨3753111,4021238⟩,
  ⟨3753058,4021190⟩,
  ⟨3753006,4021141⟩,
  ⟨3752954,4021093⟩,
  ⟨3752901,4021044⟩,
  ⟨3752849,4020996⟩,
  ⟨3752797,4020947⟩,
  ⟨3752744,4020899⟩,
  ⟨3752692,4020850⟩,
  ⟨3752639,4020802⟩,
  ⟨3752587,4020753⟩,
  ⟨3752535,4020705⟩,
  ⟨3752482,4020656⟩,
  ⟨3752430,4020608⟩,
  ⟨3752378,4020559⟩,
  ⟨3752325,4020511⟩,
  ⟨3752273,4020462⟩,
  ⟨3752221,4020414⟩,
  ⟨3752168,4020365⟩,
  ⟨3752116,4020317⟩,
  ⟨3752064,4020268⟩,
  ⟨3752011,4020220⟩,
  ⟨3751959,4020171⟩,
  ⟨3751907,4020123⟩,
  ⟨3751855,4020075⟩
]

theorem screenB536700Block09696_09728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09696 screenB536700Boundary09728 screenB536700Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9696 screenB536700Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09728_09760 : List CellEndpoint := [
  ⟨3751802,4020026⟩,
  ⟨3751750,4019978⟩,
  ⟨3751698,4019929⟩,
  ⟨3751645,4019881⟩,
  ⟨3751593,4019832⟩,
  ⟨3751541,4019784⟩,
  ⟨3751489,4019736⟩,
  ⟨3751436,4019687⟩,
  ⟨3751384,4019639⟩,
  ⟨3751332,4019590⟩,
  ⟨3751280,4019542⟩,
  ⟨3751227,4019494⟩,
  ⟨3751175,4019445⟩,
  ⟨3751123,4019397⟩,
  ⟨3751071,4019349⟩,
  ⟨3751018,4019300⟩,
  ⟨3750966,4019252⟩,
  ⟨3750914,4019203⟩,
  ⟨3750862,4019155⟩,
  ⟨3750810,4019107⟩,
  ⟨3750757,4019058⟩,
  ⟨3750705,4019010⟩,
  ⟨3750653,4018962⟩,
  ⟨3750601,4018913⟩,
  ⟨3750549,4018865⟩,
  ⟨3750496,4018817⟩,
  ⟨3750444,4018768⟩,
  ⟨3750392,4018720⟩,
  ⟨3750340,4018672⟩,
  ⟨3750288,4018623⟩,
  ⟨3750236,4018575⟩,
  ⟨3750184,4018527⟩
]

theorem screenB536700Block09728_09760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09728 screenB536700Boundary09760 screenB536700Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9728 screenB536700Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09760_09792 : List CellEndpoint := [
  ⟨3750131,4018479⟩,
  ⟨3750079,4018430⟩,
  ⟨3750027,4018382⟩,
  ⟨3749975,4018334⟩,
  ⟨3749923,4018285⟩,
  ⟨3749871,4018237⟩,
  ⟨3749819,4018189⟩,
  ⟨3749767,4018141⟩,
  ⟨3749714,4018092⟩,
  ⟨3749662,4018044⟩,
  ⟨3749610,4017996⟩,
  ⟨3749558,4017948⟩,
  ⟨3749506,4017899⟩,
  ⟨3749454,4017851⟩,
  ⟨3749402,4017803⟩,
  ⟨3749350,4017755⟩,
  ⟨3749298,4017706⟩,
  ⟨3749246,4017658⟩,
  ⟨3749194,4017610⟩,
  ⟨3749142,4017562⟩,
  ⟨3749090,4017514⟩,
  ⟨3749037,4017465⟩,
  ⟨3748985,4017417⟩,
  ⟨3748933,4017369⟩,
  ⟨3748881,4017321⟩,
  ⟨3748829,4017273⟩,
  ⟨3748777,4017224⟩,
  ⟨3748725,4017176⟩,
  ⟨3748673,4017128⟩,
  ⟨3748621,4017080⟩,
  ⟨3748569,4017032⟩,
  ⟨3748517,4016984⟩
]

theorem screenB536700Block09760_09792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09760 screenB536700Boundary09792 screenB536700Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9760 screenB536700Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09792_09824 : List CellEndpoint := [
  ⟨3748465,4016935⟩,
  ⟨3748413,4016887⟩,
  ⟨3748361,4016839⟩,
  ⟨3748309,4016791⟩,
  ⟨3748257,4016743⟩,
  ⟨3748205,4016695⟩,
  ⟨3748153,4016647⟩,
  ⟨3748101,4016598⟩,
  ⟨3748049,4016550⟩,
  ⟨3747997,4016502⟩,
  ⟨3747945,4016454⟩,
  ⟨3747893,4016406⟩,
  ⟨3747841,4016358⟩,
  ⟨3747789,4016310⟩,
  ⟨3747737,4016262⟩,
  ⟨3747685,4016214⟩,
  ⟨3747633,4016166⟩,
  ⟨3747582,4016117⟩,
  ⟨3747530,4016069⟩,
  ⟨3747478,4016021⟩,
  ⟨3747426,4015973⟩,
  ⟨3747374,4015925⟩,
  ⟨3747322,4015877⟩,
  ⟨3747270,4015829⟩,
  ⟨3747218,4015781⟩,
  ⟨3747166,4015733⟩,
  ⟨3747114,4015685⟩,
  ⟨3747062,4015637⟩,
  ⟨3747011,4015589⟩,
  ⟨3746959,4015541⟩,
  ⟨3746907,4015493⟩,
  ⟨3746855,4015445⟩
]

theorem screenB536700Block09792_09824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09792 screenB536700Boundary09824 screenB536700Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9792 screenB536700Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09824_09856 : List CellEndpoint := [
  ⟨3746803,4015397⟩,
  ⟨3746751,4015349⟩,
  ⟨3746699,4015301⟩,
  ⟨3746647,4015253⟩,
  ⟨3746596,4015205⟩,
  ⟨3746544,4015157⟩,
  ⟨3746492,4015109⟩,
  ⟨3746440,4015061⟩,
  ⟨3746388,4015013⟩,
  ⟨3746336,4014965⟩,
  ⟨3746285,4014917⟩,
  ⟨3746233,4014869⟩,
  ⟨3746181,4014821⟩,
  ⟨3746129,4014773⟩,
  ⟨3746077,4014725⟩,
  ⟨3746025,4014677⟩,
  ⟨3745974,4014629⟩,
  ⟨3745922,4014581⟩,
  ⟨3745870,4014533⟩,
  ⟨3745818,4014485⟩,
  ⟨3745767,4014437⟩,
  ⟨3745715,4014390⟩,
  ⟨3745663,4014342⟩,
  ⟨3745611,4014294⟩,
  ⟨3745559,4014246⟩,
  ⟨3745508,4014198⟩,
  ⟨3745456,4014150⟩,
  ⟨3745404,4014102⟩,
  ⟨3745352,4014054⟩,
  ⟨3745301,4014006⟩,
  ⟨3745249,4013958⟩,
  ⟨3745197,4013911⟩
]

theorem screenB536700Block09824_09856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09824 screenB536700Boundary09856 screenB536700Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9824 screenB536700Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09856_09888 : List CellEndpoint := [
  ⟨3745145,4013863⟩,
  ⟨3745094,4013815⟩,
  ⟨3745042,4013767⟩,
  ⟨3744990,4013719⟩,
  ⟨3744939,4013671⟩,
  ⟨3744887,4013623⟩,
  ⟨3744835,4013575⟩,
  ⟨3744783,4013528⟩,
  ⟨3744732,4013480⟩,
  ⟨3744680,4013432⟩,
  ⟨3744628,4013384⟩,
  ⟨3744577,4013336⟩,
  ⟨3744525,4013288⟩,
  ⟨3744473,4013241⟩,
  ⟨3744422,4013193⟩,
  ⟨3744370,4013145⟩,
  ⟨3744318,4013097⟩,
  ⟨3744267,4013049⟩,
  ⟨3744215,4013002⟩,
  ⟨3744163,4012954⟩,
  ⟨3744112,4012906⟩,
  ⟨3744060,4012858⟩,
  ⟨3744008,4012811⟩,
  ⟨3743957,4012763⟩,
  ⟨3743905,4012715⟩,
  ⟨3743854,4012667⟩,
  ⟨3743802,4012619⟩,
  ⟨3743750,4012572⟩,
  ⟨3743699,4012524⟩,
  ⟨3743647,4012476⟩,
  ⟨3743596,4012428⟩,
  ⟨3743544,4012381⟩
]

theorem screenB536700Block09856_09888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09856 screenB536700Boundary09888 screenB536700Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9856 screenB536700Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09888_09920 : List CellEndpoint := [
  ⟨3743492,4012333⟩,
  ⟨3743441,4012285⟩,
  ⟨3743389,4012238⟩,
  ⟨3743338,4012190⟩,
  ⟨3743286,4012142⟩,
  ⟨3743234,4012094⟩,
  ⟨3743183,4012047⟩,
  ⟨3743131,4011999⟩,
  ⟨3743080,4011951⟩,
  ⟨3743028,4011904⟩,
  ⟨3742977,4011856⟩,
  ⟨3742925,4011808⟩,
  ⟨3742874,4011760⟩,
  ⟨3742822,4011713⟩,
  ⟨3742770,4011665⟩,
  ⟨3742719,4011617⟩,
  ⟨3742667,4011570⟩,
  ⟨3742616,4011522⟩,
  ⟨3742564,4011474⟩,
  ⟨3742513,4011427⟩,
  ⟨3742461,4011379⟩,
  ⟨3742410,4011332⟩,
  ⟨3742358,4011284⟩,
  ⟨3742307,4011236⟩,
  ⟨3742255,4011189⟩,
  ⟨3742204,4011141⟩,
  ⟨3742152,4011093⟩,
  ⟨3742101,4011046⟩,
  ⟨3742049,4010998⟩,
  ⟨3741998,4010950⟩,
  ⟨3741946,4010903⟩,
  ⟨3741895,4010855⟩
]

theorem screenB536700Block09888_09920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09888 screenB536700Boundary09920 screenB536700Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9888 screenB536700Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09920_09952 : List CellEndpoint := [
  ⟨3741844,4010808⟩,
  ⟨3741792,4010760⟩,
  ⟨3741741,4010713⟩,
  ⟨3741689,4010665⟩,
  ⟨3741638,4010617⟩,
  ⟨3741586,4010570⟩,
  ⟨3741535,4010522⟩,
  ⟨3741483,4010475⟩,
  ⟨3741432,4010427⟩,
  ⟨3741381,4010379⟩,
  ⟨3741329,4010332⟩,
  ⟨3741278,4010284⟩,
  ⟨3741226,4010237⟩,
  ⟨3741175,4010189⟩,
  ⟨3741123,4010142⟩,
  ⟨3741072,4010094⟩,
  ⟨3741021,4010047⟩,
  ⟨3740969,4009999⟩,
  ⟨3740918,4009952⟩,
  ⟨3740867,4009904⟩,
  ⟨3740815,4009857⟩,
  ⟨3740764,4009809⟩,
  ⟨3740712,4009762⟩,
  ⟨3740661,4009714⟩,
  ⟨3740610,4009667⟩,
  ⟨3740558,4009619⟩,
  ⟨3740507,4009572⟩,
  ⟨3740456,4009524⟩,
  ⟨3740404,4009477⟩,
  ⟨3740353,4009429⟩,
  ⟨3740302,4009382⟩,
  ⟨3740250,4009334⟩
]

theorem screenB536700Block09920_09952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09920 screenB536700Boundary09952 screenB536700Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9920 screenB536700Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09952_09984 : List CellEndpoint := [
  ⟨3740199,4009287⟩,
  ⟨3740148,4009239⟩,
  ⟨3740096,4009192⟩,
  ⟨3740045,4009144⟩,
  ⟨3739994,4009097⟩,
  ⟨3739942,4009050⟩,
  ⟨3739891,4009002⟩,
  ⟨3739840,4008955⟩,
  ⟨3739789,4008907⟩,
  ⟨3739737,4008860⟩,
  ⟨3739686,4008812⟩,
  ⟨3739635,4008765⟩,
  ⟨3739584,4008718⟩,
  ⟨3739532,4008670⟩,
  ⟨3739481,4008623⟩,
  ⟨3739430,4008575⟩,
  ⟨3739378,4008528⟩,
  ⟨3739327,4008481⟩,
  ⟨3739276,4008433⟩,
  ⟨3739225,4008386⟩,
  ⟨3739174,4008338⟩,
  ⟨3739122,4008291⟩,
  ⟨3739071,4008244⟩,
  ⟨3739020,4008196⟩,
  ⟨3738969,4008149⟩,
  ⟨3738917,4008102⟩,
  ⟨3738866,4008054⟩,
  ⟨3738815,4008007⟩,
  ⟨3738764,4007960⟩,
  ⟨3738713,4007912⟩,
  ⟨3738661,4007865⟩,
  ⟨3738610,4007818⟩
]

theorem screenB536700Block09952_09984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09952 screenB536700Boundary09984 screenB536700Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9952 screenB536700Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09984_10016 : List CellEndpoint := [
  ⟨3738559,4007770⟩,
  ⟨3738508,4007723⟩,
  ⟨3738457,4007676⟩,
  ⟨3738405,4007628⟩,
  ⟨3738354,4007581⟩,
  ⟨3738303,4007534⟩,
  ⟨3738252,4007486⟩,
  ⟨3738201,4007439⟩,
  ⟨3738150,4007392⟩,
  ⟨3738099,4007345⟩,
  ⟨3738047,4007297⟩,
  ⟨3737996,4007250⟩,
  ⟨3737945,4007203⟩,
  ⟨3737894,4007155⟩,
  ⟨3737843,4007108⟩,
  ⟨3737792,4007061⟩,
  ⟨3737741,4007014⟩,
  ⟨3737689,4006966⟩,
  ⟨3737638,4006919⟩,
  ⟨3737587,4006872⟩,
  ⟨3737536,4006825⟩,
  ⟨3737485,4006777⟩,
  ⟨3737434,4006730⟩,
  ⟨3737383,4006683⟩,
  ⟨3737332,4006636⟩,
  ⟨3737281,4006589⟩,
  ⟨3737230,4006541⟩,
  ⟨3737178,4006494⟩,
  ⟨3737127,4006447⟩,
  ⟨3737076,4006400⟩,
  ⟨3737025,4006352⟩,
  ⟨3736974,4006305⟩
]

theorem screenB536700Block09984_10016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09984 screenB536700Boundary10016 screenB536700Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 9984 screenB536700Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10016_10048 : List CellEndpoint := [
  ⟨3736923,4006258⟩,
  ⟨3736872,4006211⟩,
  ⟨3736821,4006164⟩,
  ⟨3736770,4006117⟩,
  ⟨3736719,4006069⟩,
  ⟨3736668,4006022⟩,
  ⟨3736617,4005975⟩,
  ⟨3736566,4005928⟩,
  ⟨3736515,4005881⟩,
  ⟨3736464,4005834⟩,
  ⟨3736413,4005786⟩,
  ⟨3736362,4005739⟩,
  ⟨3736311,4005692⟩,
  ⟨3736260,4005645⟩,
  ⟨3736209,4005598⟩,
  ⟨3736158,4005551⟩,
  ⟨3736107,4005504⟩,
  ⟨3736056,4005457⟩,
  ⟨3736005,4005409⟩,
  ⟨3735954,4005362⟩,
  ⟨3735903,4005315⟩,
  ⟨3735852,4005268⟩,
  ⟨3735801,4005221⟩,
  ⟨3735750,4005174⟩,
  ⟨3735699,4005127⟩,
  ⟨3735648,4005080⟩,
  ⟨3735597,4005033⟩,
  ⟨3735546,4004986⟩,
  ⟨3735495,4004938⟩,
  ⟨3735444,4004891⟩,
  ⟨3735393,4004844⟩,
  ⟨3735342,4004797⟩
]

theorem screenB536700Block10016_10048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10016 screenB536700Boundary10048 screenB536700Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10016 screenB536700Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10048_10080 : List CellEndpoint := [
  ⟨3735291,4004750⟩,
  ⟨3735240,4004703⟩,
  ⟨3735190,4004656⟩,
  ⟨3735139,4004609⟩,
  ⟨3735088,4004562⟩,
  ⟨3735037,4004515⟩,
  ⟨3734986,4004468⟩,
  ⟨3734935,4004421⟩,
  ⟨3734884,4004374⟩,
  ⟨3734833,4004327⟩,
  ⟨3734782,4004280⟩,
  ⟨3734731,4004233⟩,
  ⟨3734681,4004186⟩,
  ⟨3734630,4004139⟩,
  ⟨3734579,4004092⟩,
  ⟨3734528,4004045⟩,
  ⟨3734477,4003998⟩,
  ⟨3734426,4003951⟩,
  ⟨3734375,4003904⟩,
  ⟨3734325,4003857⟩,
  ⟨3734274,4003810⟩,
  ⟨3734223,4003763⟩,
  ⟨3734172,4003716⟩,
  ⟨3734121,4003669⟩,
  ⟨3734070,4003622⟩,
  ⟨3734020,4003575⟩,
  ⟨3733969,4003528⟩,
  ⟨3733918,4003481⟩,
  ⟨3733867,4003434⟩,
  ⟨3733816,4003387⟩,
  ⟨3733766,4003340⟩,
  ⟨3733715,4003294⟩
]

theorem screenB536700Block10048_10080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10048 screenB536700Boundary10080 screenB536700Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10048 screenB536700Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10080_10112 : List CellEndpoint := [
  ⟨3733664,4003247⟩,
  ⟨3733613,4003200⟩,
  ⟨3733562,4003153⟩,
  ⟨3733512,4003106⟩,
  ⟨3733461,4003059⟩,
  ⟨3733410,4003012⟩,
  ⟨3733359,4002965⟩,
  ⟨3733309,4002918⟩,
  ⟨3733258,4002871⟩,
  ⟨3733207,4002825⟩,
  ⟨3733156,4002778⟩,
  ⟨3733106,4002731⟩,
  ⟨3733055,4002684⟩,
  ⟨3733004,4002637⟩,
  ⟨3732953,4002590⟩,
  ⟨3732903,4002543⟩,
  ⟨3732852,4002496⟩,
  ⟨3732801,4002450⟩,
  ⟨3732751,4002403⟩,
  ⟨3732700,4002356⟩,
  ⟨3732649,4002309⟩,
  ⟨3732598,4002262⟩,
  ⟨3732548,4002215⟩,
  ⟨3732497,4002169⟩,
  ⟨3732446,4002122⟩,
  ⟨3732396,4002075⟩,
  ⟨3732345,4002028⟩,
  ⟨3732294,4001981⟩,
  ⟨3732244,4001934⟩,
  ⟨3732193,4001888⟩,
  ⟨3732142,4001841⟩,
  ⟨3732092,4001794⟩
]

theorem screenB536700Block10080_10112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10080 screenB536700Boundary10112 screenB536700Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10080 screenB536700Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10112_10144 : List CellEndpoint := [
  ⟨3732041,4001747⟩,
  ⟨3731990,4001701⟩,
  ⟨3731940,4001654⟩,
  ⟨3731889,4001607⟩,
  ⟨3731838,4001560⟩,
  ⟨3731788,4001513⟩,
  ⟨3731737,4001467⟩,
  ⟨3731686,4001420⟩,
  ⟨3731636,4001373⟩,
  ⟨3731585,4001326⟩,
  ⟨3731535,4001280⟩,
  ⟨3731484,4001233⟩,
  ⟨3731433,4001186⟩,
  ⟨3731383,4001139⟩,
  ⟨3731332,4001093⟩,
  ⟨3731282,4001046⟩,
  ⟨3731231,4000999⟩,
  ⟨3731180,4000953⟩,
  ⟨3731130,4000906⟩,
  ⟨3731079,4000859⟩,
  ⟨3731029,4000812⟩,
  ⟨3730978,4000766⟩,
  ⟨3730927,4000719⟩,
  ⟨3730877,4000672⟩,
  ⟨3730826,4000626⟩,
  ⟨3730776,4000579⟩,
  ⟨3730725,4000532⟩,
  ⟨3730675,4000486⟩,
  ⟨3730624,4000439⟩,
  ⟨3730574,4000392⟩,
  ⟨3730523,4000346⟩,
  ⟨3730472,4000299⟩
]

theorem screenB536700Block10112_10144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10112 screenB536700Boundary10144 screenB536700Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10112 screenB536700Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10144_10176 : List CellEndpoint := [
  ⟨3730422,4000252⟩,
  ⟨3730371,4000206⟩,
  ⟨3730321,4000159⟩,
  ⟨3730270,4000112⟩,
  ⟨3730220,4000066⟩,
  ⟨3730169,4000019⟩,
  ⟨3730119,3999972⟩,
  ⟨3730068,3999926⟩,
  ⟨3730018,3999879⟩,
  ⟨3729967,3999832⟩,
  ⟨3729917,3999786⟩,
  ⟨3729866,3999739⟩,
  ⟨3729816,3999693⟩,
  ⟨3729765,3999646⟩,
  ⟨3729715,3999599⟩,
  ⟨3729664,3999553⟩,
  ⟨3729614,3999506⟩,
  ⟨3729563,3999460⟩,
  ⟨3729513,3999413⟩,
  ⟨3729463,3999366⟩,
  ⟨3729412,3999320⟩,
  ⟨3729362,3999273⟩,
  ⟨3729311,3999227⟩,
  ⟨3729261,3999180⟩,
  ⟨3729210,3999134⟩,
  ⟨3729160,3999087⟩,
  ⟨3729109,3999041⟩,
  ⟨3729059,3998994⟩,
  ⟨3729009,3998947⟩,
  ⟨3728958,3998901⟩,
  ⟨3728908,3998854⟩,
  ⟨3728857,3998808⟩
]

theorem screenB536700Block10144_10176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10144 screenB536700Boundary10176 screenB536700Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10144 screenB536700Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10176_10208 : List CellEndpoint := [
  ⟨3728807,3998761⟩,
  ⟨3728757,3998715⟩,
  ⟨3728706,3998668⟩,
  ⟨3728656,3998622⟩,
  ⟨3728605,3998575⟩,
  ⟨3728555,3998529⟩,
  ⟨3728505,3998482⟩,
  ⟨3728454,3998436⟩,
  ⟨3728404,3998389⟩,
  ⟨3728354,3998343⟩,
  ⟨3728303,3998296⟩,
  ⟨3728253,3998250⟩,
  ⟨3728202,3998203⟩,
  ⟨3728152,3998157⟩,
  ⟨3728102,3998110⟩,
  ⟨3728051,3998064⟩,
  ⟨3728001,3998017⟩,
  ⟨3727951,3997971⟩,
  ⟨3727900,3997925⟩,
  ⟨3727850,3997878⟩,
  ⟨3727800,3997832⟩,
  ⟨3727749,3997785⟩,
  ⟨3727699,3997739⟩,
  ⟨3727649,3997692⟩,
  ⟨3727599,3997646⟩,
  ⟨3727548,3997599⟩,
  ⟨3727498,3997553⟩,
  ⟨3727448,3997507⟩,
  ⟨3727397,3997460⟩,
  ⟨3727347,3997414⟩,
  ⟨3727297,3997367⟩,
  ⟨3727247,3997321⟩
]

theorem screenB536700Block10176_10208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10176 screenB536700Boundary10208 screenB536700Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10176 screenB536700Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10208_10240 : List CellEndpoint := [
  ⟨3727196,3997275⟩,
  ⟨3727146,3997228⟩,
  ⟨3727096,3997182⟩,
  ⟨3727045,3997135⟩,
  ⟨3726995,3997089⟩,
  ⟨3726945,3997043⟩,
  ⟨3726895,3996996⟩,
  ⟨3726844,3996950⟩,
  ⟨3726794,3996904⟩,
  ⟨3726744,3996857⟩,
  ⟨3726694,3996811⟩,
  ⟨3726644,3996765⟩,
  ⟨3726593,3996718⟩,
  ⟨3726543,3996672⟩,
  ⟨3726493,3996625⟩,
  ⟨3726443,3996579⟩,
  ⟨3726392,3996533⟩,
  ⟨3726342,3996486⟩,
  ⟨3726292,3996440⟩,
  ⟨3726242,3996394⟩,
  ⟨3726192,3996348⟩,
  ⟨3726141,3996301⟩,
  ⟨3726091,3996255⟩,
  ⟨3726041,3996209⟩,
  ⟨3725991,3996162⟩,
  ⟨3725941,3996116⟩,
  ⟨3725891,3996070⟩,
  ⟨3725840,3996023⟩,
  ⟨3725790,3995977⟩,
  ⟨3725740,3995931⟩,
  ⟨3725690,3995885⟩,
  ⟨3725640,3995838⟩
]

theorem screenB536700Block10208_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10208 screenB536700Boundary10240 screenB536700Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10208 screenB536700Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows09216_09280 : List CellEndpoint := screenB536700Rows09216_09248++screenB536700Rows09248_09280
theorem screenB536700Block09216_09280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary09280 screenB536700Rows09216_09280 :=
  screenB536700Block09216_09248.append screenB536700Block09248_09280

def screenB536700Rows09280_09344 : List CellEndpoint := screenB536700Rows09280_09312++screenB536700Rows09312_09344
theorem screenB536700Block09280_09344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09280 screenB536700Boundary09344 screenB536700Rows09280_09344 :=
  screenB536700Block09280_09312.append screenB536700Block09312_09344

def screenB536700Rows09216_09344 : List CellEndpoint := screenB536700Rows09216_09280++screenB536700Rows09280_09344
theorem screenB536700Block09216_09344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary09344 screenB536700Rows09216_09344 :=
  screenB536700Block09216_09280.append screenB536700Block09280_09344

def screenB536700Rows09344_09408 : List CellEndpoint := screenB536700Rows09344_09376++screenB536700Rows09376_09408
theorem screenB536700Block09344_09408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09344 screenB536700Boundary09408 screenB536700Rows09344_09408 :=
  screenB536700Block09344_09376.append screenB536700Block09376_09408

def screenB536700Rows09408_09472 : List CellEndpoint := screenB536700Rows09408_09440++screenB536700Rows09440_09472
theorem screenB536700Block09408_09472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09408 screenB536700Boundary09472 screenB536700Rows09408_09472 :=
  screenB536700Block09408_09440.append screenB536700Block09440_09472

def screenB536700Rows09344_09472 : List CellEndpoint := screenB536700Rows09344_09408++screenB536700Rows09408_09472
theorem screenB536700Block09344_09472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09344 screenB536700Boundary09472 screenB536700Rows09344_09472 :=
  screenB536700Block09344_09408.append screenB536700Block09408_09472

def screenB536700Rows09216_09472 : List CellEndpoint := screenB536700Rows09216_09344++screenB536700Rows09344_09472
theorem screenB536700Block09216_09472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary09472 screenB536700Rows09216_09472 :=
  screenB536700Block09216_09344.append screenB536700Block09344_09472

def screenB536700Rows09472_09536 : List CellEndpoint := screenB536700Rows09472_09504++screenB536700Rows09504_09536
theorem screenB536700Block09472_09536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09472 screenB536700Boundary09536 screenB536700Rows09472_09536 :=
  screenB536700Block09472_09504.append screenB536700Block09504_09536

def screenB536700Rows09536_09600 : List CellEndpoint := screenB536700Rows09536_09568++screenB536700Rows09568_09600
theorem screenB536700Block09536_09600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09536 screenB536700Boundary09600 screenB536700Rows09536_09600 :=
  screenB536700Block09536_09568.append screenB536700Block09568_09600

def screenB536700Rows09472_09600 : List CellEndpoint := screenB536700Rows09472_09536++screenB536700Rows09536_09600
theorem screenB536700Block09472_09600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09472 screenB536700Boundary09600 screenB536700Rows09472_09600 :=
  screenB536700Block09472_09536.append screenB536700Block09536_09600

def screenB536700Rows09600_09664 : List CellEndpoint := screenB536700Rows09600_09632++screenB536700Rows09632_09664
theorem screenB536700Block09600_09664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09600 screenB536700Boundary09664 screenB536700Rows09600_09664 :=
  screenB536700Block09600_09632.append screenB536700Block09632_09664

def screenB536700Rows09664_09728 : List CellEndpoint := screenB536700Rows09664_09696++screenB536700Rows09696_09728
theorem screenB536700Block09664_09728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09664 screenB536700Boundary09728 screenB536700Rows09664_09728 :=
  screenB536700Block09664_09696.append screenB536700Block09696_09728

def screenB536700Rows09600_09728 : List CellEndpoint := screenB536700Rows09600_09664++screenB536700Rows09664_09728
theorem screenB536700Block09600_09728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09600 screenB536700Boundary09728 screenB536700Rows09600_09728 :=
  screenB536700Block09600_09664.append screenB536700Block09664_09728

def screenB536700Rows09472_09728 : List CellEndpoint := screenB536700Rows09472_09600++screenB536700Rows09600_09728
theorem screenB536700Block09472_09728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09472 screenB536700Boundary09728 screenB536700Rows09472_09728 :=
  screenB536700Block09472_09600.append screenB536700Block09600_09728

def screenB536700Rows09216_09728 : List CellEndpoint := screenB536700Rows09216_09472++screenB536700Rows09472_09728
theorem screenB536700Block09216_09728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary09728 screenB536700Rows09216_09728 :=
  screenB536700Block09216_09472.append screenB536700Block09472_09728

def screenB536700Rows09728_09792 : List CellEndpoint := screenB536700Rows09728_09760++screenB536700Rows09760_09792
theorem screenB536700Block09728_09792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09728 screenB536700Boundary09792 screenB536700Rows09728_09792 :=
  screenB536700Block09728_09760.append screenB536700Block09760_09792

def screenB536700Rows09792_09856 : List CellEndpoint := screenB536700Rows09792_09824++screenB536700Rows09824_09856
theorem screenB536700Block09792_09856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09792 screenB536700Boundary09856 screenB536700Rows09792_09856 :=
  screenB536700Block09792_09824.append screenB536700Block09824_09856

def screenB536700Rows09728_09856 : List CellEndpoint := screenB536700Rows09728_09792++screenB536700Rows09792_09856
theorem screenB536700Block09728_09856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09728 screenB536700Boundary09856 screenB536700Rows09728_09856 :=
  screenB536700Block09728_09792.append screenB536700Block09792_09856

def screenB536700Rows09856_09920 : List CellEndpoint := screenB536700Rows09856_09888++screenB536700Rows09888_09920
theorem screenB536700Block09856_09920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09856 screenB536700Boundary09920 screenB536700Rows09856_09920 :=
  screenB536700Block09856_09888.append screenB536700Block09888_09920

def screenB536700Rows09920_09984 : List CellEndpoint := screenB536700Rows09920_09952++screenB536700Rows09952_09984
theorem screenB536700Block09920_09984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09920 screenB536700Boundary09984 screenB536700Rows09920_09984 :=
  screenB536700Block09920_09952.append screenB536700Block09952_09984

def screenB536700Rows09856_09984 : List CellEndpoint := screenB536700Rows09856_09920++screenB536700Rows09920_09984
theorem screenB536700Block09856_09984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09856 screenB536700Boundary09984 screenB536700Rows09856_09984 :=
  screenB536700Block09856_09920.append screenB536700Block09920_09984

def screenB536700Rows09728_09984 : List CellEndpoint := screenB536700Rows09728_09856++screenB536700Rows09856_09984
theorem screenB536700Block09728_09984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09728 screenB536700Boundary09984 screenB536700Rows09728_09984 :=
  screenB536700Block09728_09856.append screenB536700Block09856_09984

def screenB536700Rows09984_10048 : List CellEndpoint := screenB536700Rows09984_10016++screenB536700Rows10016_10048
theorem screenB536700Block09984_10048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09984 screenB536700Boundary10048 screenB536700Rows09984_10048 :=
  screenB536700Block09984_10016.append screenB536700Block10016_10048

def screenB536700Rows10048_10112 : List CellEndpoint := screenB536700Rows10048_10080++screenB536700Rows10080_10112
theorem screenB536700Block10048_10112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10048 screenB536700Boundary10112 screenB536700Rows10048_10112 :=
  screenB536700Block10048_10080.append screenB536700Block10080_10112

def screenB536700Rows09984_10112 : List CellEndpoint := screenB536700Rows09984_10048++screenB536700Rows10048_10112
theorem screenB536700Block09984_10112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09984 screenB536700Boundary10112 screenB536700Rows09984_10112 :=
  screenB536700Block09984_10048.append screenB536700Block10048_10112

def screenB536700Rows10112_10176 : List CellEndpoint := screenB536700Rows10112_10144++screenB536700Rows10144_10176
theorem screenB536700Block10112_10176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10112 screenB536700Boundary10176 screenB536700Rows10112_10176 :=
  screenB536700Block10112_10144.append screenB536700Block10144_10176

def screenB536700Rows10176_10240 : List CellEndpoint := screenB536700Rows10176_10208++screenB536700Rows10208_10240
theorem screenB536700Block10176_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10176 screenB536700Boundary10240 screenB536700Rows10176_10240 :=
  screenB536700Block10176_10208.append screenB536700Block10208_10240

def screenB536700Rows10112_10240 : List CellEndpoint := screenB536700Rows10112_10176++screenB536700Rows10176_10240
theorem screenB536700Block10112_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10112 screenB536700Boundary10240 screenB536700Rows10112_10240 :=
  screenB536700Block10112_10176.append screenB536700Block10176_10240

def screenB536700Rows09984_10240 : List CellEndpoint := screenB536700Rows09984_10112++screenB536700Rows10112_10240
theorem screenB536700Block09984_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09984 screenB536700Boundary10240 screenB536700Rows09984_10240 :=
  screenB536700Block09984_10112.append screenB536700Block10112_10240

def screenB536700Rows09728_10240 : List CellEndpoint := screenB536700Rows09728_09984++screenB536700Rows09984_10240
theorem screenB536700Block09728_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09728 screenB536700Boundary10240 screenB536700Rows09728_10240 :=
  screenB536700Block09728_09984.append screenB536700Block09984_10240

def screenB536700Rows09216_10240 : List CellEndpoint := screenB536700Rows09216_09728++screenB536700Rows09728_10240
theorem screenB536700Block09216_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary09216 screenB536700Boundary10240 screenB536700Rows09216_10240 :=
  screenB536700Block09216_09728.append screenB536700Block09728_10240

end V8.RealModel.ScreenGrid
