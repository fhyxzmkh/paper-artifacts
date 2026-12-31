import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows05120_05152 : List CellEndpoint := [
  ⟨4065434,4314810⟩,
  ⟨4065343,4314724⟩,
  ⟨4065252,4314637⟩,
  ⟨4065161,4314551⟩,
  ⟨4065070,4314465⟩,
  ⟨4064979,4314379⟩,
  ⟨4064888,4314293⟩,
  ⟨4064797,4314206⟩,
  ⟨4064706,4314120⟩,
  ⟨4064615,4314034⟩,
  ⟨4064524,4313948⟩,
  ⟨4064433,4313862⟩,
  ⟨4064342,4313776⟩,
  ⟨4064251,4313689⟩,
  ⟨4064160,4313603⟩,
  ⟨4064069,4313517⟩,
  ⟨4063978,4313431⟩,
  ⟨4063888,4313345⟩,
  ⟨4063797,4313259⟩,
  ⟨4063706,4313173⟩,
  ⟨4063615,4313087⟩,
  ⟨4063524,4313001⟩,
  ⟨4063434,4312915⟩,
  ⟨4063343,4312829⟩,
  ⟨4063252,4312743⟩,
  ⟨4063162,4312657⟩,
  ⟨4063071,4312571⟩,
  ⟨4062980,4312486⟩,
  ⟨4062890,4312400⟩,
  ⟨4062799,4312314⟩,
  ⟨4062708,4312228⟩,
  ⟨4062618,4312142⟩
]

theorem screenB541500Block05120_05152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary05152 screenB541500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5120 screenB541500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05152_05184 : List CellEndpoint := [
  ⟨4062527,4312056⟩,
  ⟨4062436,4311971⟩,
  ⟨4062346,4311885⟩,
  ⟨4062255,4311799⟩,
  ⟨4062165,4311713⟩,
  ⟨4062074,4311627⟩,
  ⟨4061984,4311542⟩,
  ⟨4061893,4311456⟩,
  ⟨4061803,4311370⟩,
  ⟨4061712,4311285⟩,
  ⟨4061622,4311199⟩,
  ⟨4061532,4311113⟩,
  ⟨4061441,4311028⟩,
  ⟨4061351,4310942⟩,
  ⟨4061260,4310856⟩,
  ⟨4061170,4310771⟩,
  ⟨4061080,4310685⟩,
  ⟨4060989,4310600⟩,
  ⟨4060899,4310514⟩,
  ⟨4060809,4310429⟩,
  ⟨4060718,4310343⟩,
  ⟨4060628,4310258⟩,
  ⟨4060538,4310172⟩,
  ⟨4060448,4310087⟩,
  ⟨4060357,4310001⟩,
  ⟨4060267,4309916⟩,
  ⟨4060177,4309830⟩,
  ⟨4060087,4309745⟩,
  ⟨4059997,4309660⟩,
  ⟨4059907,4309574⟩,
  ⟨4059816,4309489⟩,
  ⟨4059726,4309403⟩
]

theorem screenB541500Block05152_05184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05152 screenB541500Boundary05184 screenB541500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5152 screenB541500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05184_05216 : List CellEndpoint := [
  ⟨4059636,4309318⟩,
  ⟨4059546,4309233⟩,
  ⟨4059456,4309147⟩,
  ⟨4059366,4309062⟩,
  ⟨4059276,4308977⟩,
  ⟨4059186,4308892⟩,
  ⟨4059096,4308806⟩,
  ⟨4059006,4308721⟩,
  ⟨4058916,4308636⟩,
  ⟨4058826,4308551⟩,
  ⟨4058736,4308466⟩,
  ⟨4058646,4308380⟩,
  ⟨4058556,4308295⟩,
  ⟨4058466,4308210⟩,
  ⟨4058377,4308125⟩,
  ⟨4058287,4308040⟩,
  ⟨4058197,4307955⟩,
  ⟨4058107,4307870⟩,
  ⟨4058017,4307785⟩,
  ⟨4057927,4307700⟩,
  ⟨4057838,4307614⟩,
  ⟨4057748,4307529⟩,
  ⟨4057658,4307444⟩,
  ⟨4057568,4307359⟩,
  ⟨4057479,4307274⟩,
  ⟨4057389,4307189⟩,
  ⟨4057299,4307105⟩,
  ⟨4057209,4307020⟩,
  ⟨4057120,4306935⟩,
  ⟨4057030,4306850⟩,
  ⟨4056941,4306765⟩,
  ⟨4056851,4306680⟩
]

theorem screenB541500Block05184_05216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05184 screenB541500Boundary05216 screenB541500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5184 screenB541500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05216_05248 : List CellEndpoint := [
  ⟨4056761,4306595⟩,
  ⟨4056672,4306510⟩,
  ⟨4056582,4306425⟩,
  ⟨4056493,4306341⟩,
  ⟨4056403,4306256⟩,
  ⟨4056314,4306171⟩,
  ⟨4056224,4306086⟩,
  ⟨4056135,4306002⟩,
  ⟨4056045,4305917⟩,
  ⟨4055956,4305832⟩,
  ⟨4055866,4305747⟩,
  ⟨4055777,4305663⟩,
  ⟨4055687,4305578⟩,
  ⟨4055598,4305493⟩,
  ⟨4055509,4305409⟩,
  ⟨4055419,4305324⟩,
  ⟨4055330,4305239⟩,
  ⟨4055240,4305155⟩,
  ⟨4055151,4305070⟩,
  ⟨4055062,4304986⟩,
  ⟨4054973,4304901⟩,
  ⟨4054883,4304816⟩,
  ⟨4054794,4304732⟩,
  ⟨4054705,4304647⟩,
  ⟨4054615,4304563⟩,
  ⟨4054526,4304478⟩,
  ⟨4054437,4304394⟩,
  ⟨4054348,4304309⟩,
  ⟨4054259,4304225⟩,
  ⟨4054170,4304141⟩,
  ⟨4054080,4304056⟩,
  ⟨4053991,4303972⟩
]

theorem screenB541500Block05216_05248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05216 screenB541500Boundary05248 screenB541500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5216 screenB541500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05248_05280 : List CellEndpoint := [
  ⟨4053902,4303887⟩,
  ⟨4053813,4303803⟩,
  ⟨4053724,4303719⟩,
  ⟨4053635,4303634⟩,
  ⟨4053546,4303550⟩,
  ⟨4053457,4303466⟩,
  ⟨4053368,4303381⟩,
  ⟨4053279,4303297⟩,
  ⟨4053190,4303213⟩,
  ⟨4053101,4303128⟩,
  ⟨4053012,4303044⟩,
  ⟨4052923,4302960⟩,
  ⟨4052834,4302876⟩,
  ⟨4052745,4302791⟩,
  ⟨4052656,4302707⟩,
  ⟨4052567,4302623⟩,
  ⟨4052478,4302539⟩,
  ⟨4052390,4302455⟩,
  ⟨4052301,4302371⟩,
  ⟨4052212,4302287⟩,
  ⟨4052123,4302202⟩,
  ⟨4052034,4302118⟩,
  ⟨4051946,4302034⟩,
  ⟨4051857,4301950⟩,
  ⟨4051768,4301866⟩,
  ⟨4051679,4301782⟩,
  ⟨4051591,4301698⟩,
  ⟨4051502,4301614⟩,
  ⟨4051413,4301530⟩,
  ⟨4051324,4301446⟩,
  ⟨4051236,4301362⟩,
  ⟨4051147,4301278⟩
]

theorem screenB541500Block05248_05280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05248 screenB541500Boundary05280 screenB541500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5248 screenB541500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05280_05312 : List CellEndpoint := [
  ⟨4051059,4301194⟩,
  ⟨4050970,4301110⟩,
  ⟨4050881,4301027⟩,
  ⟨4050793,4300943⟩,
  ⟨4050704,4300859⟩,
  ⟨4050616,4300775⟩,
  ⟨4050527,4300691⟩,
  ⟨4050439,4300607⟩,
  ⟨4050350,4300523⟩,
  ⟨4050262,4300440⟩,
  ⟨4050173,4300356⟩,
  ⟨4050085,4300272⟩,
  ⟨4049996,4300188⟩,
  ⟨4049908,4300105⟩,
  ⟨4049819,4300021⟩,
  ⟨4049731,4299937⟩,
  ⟨4049642,4299853⟩,
  ⟨4049554,4299770⟩,
  ⟨4049466,4299686⟩,
  ⟨4049377,4299602⟩,
  ⟨4049289,4299519⟩,
  ⟨4049201,4299435⟩,
  ⟨4049112,4299352⟩,
  ⟨4049024,4299268⟩,
  ⟨4048936,4299184⟩,
  ⟨4048848,4299101⟩,
  ⟨4048759,4299017⟩,
  ⟨4048671,4298934⟩,
  ⟨4048583,4298850⟩,
  ⟨4048495,4298767⟩,
  ⟨4048407,4298683⟩,
  ⟨4048318,4298600⟩
]

theorem screenB541500Block05280_05312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05280 screenB541500Boundary05312 screenB541500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5280 screenB541500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05312_05344 : List CellEndpoint := [
  ⟨4048230,4298516⟩,
  ⟨4048142,4298433⟩,
  ⟨4048054,4298349⟩,
  ⟨4047966,4298266⟩,
  ⟨4047878,4298182⟩,
  ⟨4047790,4298099⟩,
  ⟨4047702,4298016⟩,
  ⟨4047614,4297932⟩,
  ⟨4047526,4297849⟩,
  ⟨4047437,4297766⟩,
  ⟨4047349,4297682⟩,
  ⟨4047261,4297599⟩,
  ⟨4047174,4297516⟩,
  ⟨4047086,4297432⟩,
  ⟨4046998,4297349⟩,
  ⟨4046910,4297266⟩,
  ⟨4046822,4297183⟩,
  ⟨4046734,4297099⟩,
  ⟨4046646,4297016⟩,
  ⟨4046558,4296933⟩,
  ⟨4046470,4296850⟩,
  ⟨4046382,4296767⟩,
  ⟨4046295,4296683⟩,
  ⟨4046207,4296600⟩,
  ⟨4046119,4296517⟩,
  ⟨4046031,4296434⟩,
  ⟨4045943,4296351⟩,
  ⟨4045856,4296268⟩,
  ⟨4045768,4296185⟩,
  ⟨4045680,4296102⟩,
  ⟨4045592,4296019⟩,
  ⟨4045505,4295936⟩
]

theorem screenB541500Block05312_05344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05312 screenB541500Boundary05344 screenB541500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5312 screenB541500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05344_05376 : List CellEndpoint := [
  ⟨4045417,4295853⟩,
  ⟨4045329,4295770⟩,
  ⟨4045242,4295687⟩,
  ⟨4045154,4295604⟩,
  ⟨4045067,4295521⟩,
  ⟨4044979,4295438⟩,
  ⟨4044891,4295355⟩,
  ⟨4044804,4295272⟩,
  ⟨4044716,4295189⟩,
  ⟨4044629,4295106⟩,
  ⟨4044541,4295023⟩,
  ⟨4044454,4294940⟩,
  ⟨4044366,4294857⟩,
  ⟨4044279,4294775⟩,
  ⟨4044191,4294692⟩,
  ⟨4044104,4294609⟩,
  ⟨4044016,4294526⟩,
  ⟨4043929,4294443⟩,
  ⟨4043841,4294361⟩,
  ⟨4043754,4294278⟩,
  ⟨4043667,4294195⟩,
  ⟨4043579,4294112⟩,
  ⟨4043492,4294030⟩,
  ⟨4043404,4293947⟩,
  ⟨4043317,4293864⟩,
  ⟨4043230,4293782⟩,
  ⟨4043143,4293699⟩,
  ⟨4043055,4293616⟩,
  ⟨4042968,4293534⟩,
  ⟨4042881,4293451⟩,
  ⟨4042793,4293368⟩,
  ⟨4042706,4293286⟩
]

theorem screenB541500Block05344_05376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05344 screenB541500Boundary05376 screenB541500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5344 screenB541500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05376_05408 : List CellEndpoint := [
  ⟨4042619,4293203⟩,
  ⟨4042532,4293121⟩,
  ⟨4042445,4293038⟩,
  ⟨4042357,4292956⟩,
  ⟨4042270,4292873⟩,
  ⟨4042183,4292791⟩,
  ⟨4042096,4292708⟩,
  ⟨4042009,4292626⟩,
  ⟨4041922,4292543⟩,
  ⟨4041835,4292461⟩,
  ⟨4041748,4292378⟩,
  ⟨4041661,4292296⟩,
  ⟨4041574,4292214⟩,
  ⟨4041486,4292131⟩,
  ⟨4041399,4292049⟩,
  ⟨4041312,4291966⟩,
  ⟨4041225,4291884⟩,
  ⟨4041139,4291802⟩,
  ⟨4041052,4291719⟩,
  ⟨4040965,4291637⟩,
  ⟨4040878,4291555⟩,
  ⟨4040791,4291473⟩,
  ⟨4040704,4291390⟩,
  ⟨4040617,4291308⟩,
  ⟨4040530,4291226⟩,
  ⟨4040443,4291144⟩,
  ⟨4040356,4291061⟩,
  ⟨4040270,4290979⟩,
  ⟨4040183,4290897⟩,
  ⟨4040096,4290815⟩,
  ⟨4040009,4290733⟩,
  ⟨4039922,4290650⟩
]

theorem screenB541500Block05376_05408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05376 screenB541500Boundary05408 screenB541500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5376 screenB541500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05408_05440 : List CellEndpoint := [
  ⟨4039836,4290568⟩,
  ⟨4039749,4290486⟩,
  ⟨4039662,4290404⟩,
  ⟨4039575,4290322⟩,
  ⟨4039489,4290240⟩,
  ⟨4039402,4290158⟩,
  ⟨4039315,4290076⟩,
  ⟨4039229,4289994⟩,
  ⟨4039142,4289912⟩,
  ⟨4039056,4289830⟩,
  ⟨4038969,4289748⟩,
  ⟨4038882,4289666⟩,
  ⟨4038796,4289584⟩,
  ⟨4038709,4289502⟩,
  ⟨4038623,4289420⟩,
  ⟨4038536,4289338⟩,
  ⟨4038450,4289256⟩,
  ⟨4038363,4289174⟩,
  ⟨4038276,4289092⟩,
  ⟨4038190,4289010⟩,
  ⟨4038104,4288929⟩,
  ⟨4038017,4288847⟩,
  ⟨4037931,4288765⟩,
  ⟨4037844,4288683⟩,
  ⟨4037758,4288601⟩,
  ⟨4037671,4288520⟩,
  ⟨4037585,4288438⟩,
  ⟨4037499,4288356⟩,
  ⟨4037412,4288274⟩,
  ⟨4037326,4288193⟩,
  ⟨4037240,4288111⟩,
  ⟨4037153,4288029⟩
]

theorem screenB541500Block05408_05440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05408 screenB541500Boundary05440 screenB541500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5408 screenB541500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05440_05472 : List CellEndpoint := [
  ⟨4037067,4287947⟩,
  ⟨4036981,4287866⟩,
  ⟨4036894,4287784⟩,
  ⟨4036808,4287702⟩,
  ⟨4036722,4287621⟩,
  ⟨4036636,4287539⟩,
  ⟨4036550,4287458⟩,
  ⟨4036463,4287376⟩,
  ⟨4036377,4287294⟩,
  ⟨4036291,4287213⟩,
  ⟨4036205,4287131⟩,
  ⟨4036119,4287050⟩,
  ⟨4036033,4286968⟩,
  ⟨4035946,4286887⟩,
  ⟨4035860,4286805⟩,
  ⟨4035774,4286724⟩,
  ⟨4035688,4286642⟩,
  ⟨4035602,4286561⟩,
  ⟨4035516,4286479⟩,
  ⟨4035430,4286398⟩,
  ⟨4035344,4286316⟩,
  ⟨4035258,4286235⟩,
  ⟨4035172,4286154⟩,
  ⟨4035086,4286072⟩,
  ⟨4035000,4285991⟩,
  ⟨4034914,4285910⟩,
  ⟨4034828,4285828⟩,
  ⟨4034742,4285747⟩,
  ⟨4034656,4285666⟩,
  ⟨4034570,4285584⟩,
  ⟨4034485,4285503⟩,
  ⟨4034399,4285422⟩
]

theorem screenB541500Block05440_05472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05440 screenB541500Boundary05472 screenB541500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5440 screenB541500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05472_05504 : List CellEndpoint := [
  ⟨4034313,4285340⟩,
  ⟨4034227,4285259⟩,
  ⟨4034141,4285178⟩,
  ⟨4034055,4285097⟩,
  ⟨4033970,4285016⟩,
  ⟨4033884,4284934⟩,
  ⟨4033798,4284853⟩,
  ⟨4033712,4284772⟩,
  ⟨4033627,4284691⟩,
  ⟨4033541,4284610⟩,
  ⟨4033455,4284529⟩,
  ⟨4033369,4284448⟩,
  ⟨4033284,4284366⟩,
  ⟨4033198,4284285⟩,
  ⟨4033112,4284204⟩,
  ⟨4033027,4284123⟩,
  ⟨4032941,4284042⟩,
  ⟨4032856,4283961⟩,
  ⟨4032770,4283880⟩,
  ⟨4032684,4283799⟩,
  ⟨4032599,4283718⟩,
  ⟨4032513,4283637⟩,
  ⟨4032428,4283556⟩,
  ⟨4032342,4283475⟩,
  ⟨4032257,4283394⟩,
  ⟨4032171,4283313⟩,
  ⟨4032086,4283232⟩,
  ⟨4032000,4283152⟩,
  ⟨4031915,4283071⟩,
  ⟨4031829,4282990⟩,
  ⟨4031744,4282909⟩,
  ⟨4031658,4282828⟩
]

theorem screenB541500Block05472_05504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05472 screenB541500Boundary05504 screenB541500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5472 screenB541500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05504_05536 : List CellEndpoint := [
  ⟨4031573,4282747⟩,
  ⟨4031488,4282666⟩,
  ⟨4031402,4282586⟩,
  ⟨4031317,4282505⟩,
  ⟨4031232,4282424⟩,
  ⟨4031146,4282343⟩,
  ⟨4031061,4282263⟩,
  ⟨4030976,4282182⟩,
  ⟨4030890,4282101⟩,
  ⟨4030805,4282020⟩,
  ⟨4030720,4281940⟩,
  ⟨4030635,4281859⟩,
  ⟨4030549,4281778⟩,
  ⟨4030464,4281698⟩,
  ⟨4030379,4281617⟩,
  ⟨4030294,4281536⟩,
  ⟨4030208,4281456⟩,
  ⟨4030123,4281375⟩,
  ⟨4030038,4281295⟩,
  ⟨4029953,4281214⟩,
  ⟨4029868,4281133⟩,
  ⟨4029783,4281053⟩,
  ⟨4029698,4280972⟩,
  ⟨4029613,4280892⟩,
  ⟨4029527,4280811⟩,
  ⟨4029442,4280731⟩,
  ⟨4029357,4280650⟩,
  ⟨4029272,4280570⟩,
  ⟨4029187,4280489⟩,
  ⟨4029102,4280409⟩,
  ⟨4029017,4280329⟩,
  ⟨4028932,4280248⟩
]

theorem screenB541500Block05504_05536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05504 screenB541500Boundary05536 screenB541500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5504 screenB541500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05536_05568 : List CellEndpoint := [
  ⟨4028847,4280168⟩,
  ⟨4028762,4280087⟩,
  ⟨4028677,4280007⟩,
  ⟨4028593,4279927⟩,
  ⟨4028508,4279846⟩,
  ⟨4028423,4279766⟩,
  ⟨4028338,4279686⟩,
  ⟨4028253,4279605⟩,
  ⟨4028168,4279525⟩,
  ⟨4028083,4279445⟩,
  ⟨4027998,4279364⟩,
  ⟨4027914,4279284⟩,
  ⟨4027829,4279204⟩,
  ⟨4027744,4279124⟩,
  ⟨4027659,4279043⟩,
  ⟨4027575,4278963⟩,
  ⟨4027490,4278883⟩,
  ⟨4027405,4278803⟩,
  ⟨4027320,4278723⟩,
  ⟨4027236,4278642⟩,
  ⟨4027151,4278562⟩,
  ⟨4027066,4278482⟩,
  ⟨4026982,4278402⟩,
  ⟨4026897,4278322⟩,
  ⟨4026812,4278242⟩,
  ⟨4026728,4278162⟩,
  ⟨4026643,4278082⟩,
  ⟨4026558,4278002⟩,
  ⟨4026474,4277922⟩,
  ⟨4026389,4277842⟩,
  ⟨4026305,4277762⟩,
  ⟨4026220,4277682⟩
]

theorem screenB541500Block05536_05568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05536 screenB541500Boundary05568 screenB541500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5536 screenB541500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05568_05600 : List CellEndpoint := [
  ⟨4026136,4277602⟩,
  ⟨4026051,4277522⟩,
  ⟨4025967,4277442⟩,
  ⟨4025882,4277362⟩,
  ⟨4025798,4277282⟩,
  ⟨4025713,4277202⟩,
  ⟨4025629,4277122⟩,
  ⟨4025544,4277042⟩,
  ⟨4025460,4276962⟩,
  ⟨4025376,4276882⟩,
  ⟨4025291,4276802⟩,
  ⟨4025207,4276723⟩,
  ⟨4025122,4276643⟩,
  ⟨4025038,4276563⟩,
  ⟨4024954,4276483⟩,
  ⟨4024869,4276403⟩,
  ⟨4024785,4276323⟩,
  ⟨4024701,4276244⟩,
  ⟨4024616,4276164⟩,
  ⟨4024532,4276084⟩,
  ⟨4024448,4276004⟩,
  ⟨4024364,4275925⟩,
  ⟨4024279,4275845⟩,
  ⟨4024195,4275765⟩,
  ⟨4024111,4275686⟩,
  ⟨4024027,4275606⟩,
  ⟨4023943,4275526⟩,
  ⟨4023859,4275447⟩,
  ⟨4023774,4275367⟩,
  ⟨4023690,4275287⟩,
  ⟨4023606,4275208⟩,
  ⟨4023522,4275128⟩
]

theorem screenB541500Block05568_05600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05568 screenB541500Boundary05600 screenB541500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5568 screenB541500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05600_05632 : List CellEndpoint := [
  ⟨4023438,4275049⟩,
  ⟨4023354,4274969⟩,
  ⟨4023270,4274890⟩,
  ⟨4023186,4274810⟩,
  ⟨4023102,4274731⟩,
  ⟨4023018,4274651⟩,
  ⟨4022934,4274572⟩,
  ⟨4022850,4274492⟩,
  ⟨4022766,4274413⟩,
  ⟨4022682,4274333⟩,
  ⟨4022598,4274254⟩,
  ⟨4022514,4274174⟩,
  ⟨4022430,4274095⟩,
  ⟨4022346,4274015⟩,
  ⟨4022262,4273936⟩,
  ⟨4022178,4273857⟩,
  ⟨4022094,4273777⟩,
  ⟨4022010,4273698⟩,
  ⟨4021926,4273619⟩,
  ⟨4021843,4273539⟩,
  ⟨4021759,4273460⟩,
  ⟨4021675,4273381⟩,
  ⟨4021591,4273301⟩,
  ⟨4021507,4273222⟩,
  ⟨4021424,4273143⟩,
  ⟨4021340,4273064⟩,
  ⟨4021256,4272984⟩,
  ⟨4021172,4272905⟩,
  ⟨4021089,4272826⟩,
  ⟨4021005,4272747⟩,
  ⟨4020921,4272667⟩,
  ⟨4020837,4272588⟩
]

theorem screenB541500Block05600_05632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05600 screenB541500Boundary05632 screenB541500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5600 screenB541500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05632_05664 : List CellEndpoint := [
  ⟨4020754,4272509⟩,
  ⟨4020670,4272430⟩,
  ⟨4020586,4272351⟩,
  ⟨4020503,4272272⟩,
  ⟨4020419,4272193⟩,
  ⟨4020336,4272113⟩,
  ⟨4020252,4272034⟩,
  ⟨4020168,4271955⟩,
  ⟨4020085,4271876⟩,
  ⟨4020001,4271797⟩,
  ⟨4019918,4271718⟩,
  ⟨4019834,4271639⟩,
  ⟨4019751,4271560⟩,
  ⟨4019667,4271481⟩,
  ⟨4019584,4271402⟩,
  ⟨4019500,4271323⟩,
  ⟨4019417,4271244⟩,
  ⟨4019333,4271165⟩,
  ⟨4019250,4271086⟩,
  ⟨4019166,4271007⟩,
  ⟨4019083,4270928⟩,
  ⟨4019000,4270850⟩,
  ⟨4018916,4270771⟩,
  ⟨4018833,4270692⟩,
  ⟨4018750,4270613⟩,
  ⟨4018666,4270534⟩,
  ⟨4018583,4270455⟩,
  ⟨4018500,4270376⟩,
  ⟨4018416,4270298⟩,
  ⟨4018333,4270219⟩,
  ⟨4018250,4270140⟩,
  ⟨4018166,4270061⟩
]

theorem screenB541500Block05632_05664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05632 screenB541500Boundary05664 screenB541500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5632 screenB541500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05664_05696 : List CellEndpoint := [
  ⟨4018083,4269982⟩,
  ⟨4018000,4269904⟩,
  ⟨4017917,4269825⟩,
  ⟨4017833,4269746⟩,
  ⟨4017750,4269668⟩,
  ⟨4017667,4269589⟩,
  ⟨4017584,4269510⟩,
  ⟨4017501,4269431⟩,
  ⟨4017418,4269353⟩,
  ⟨4017334,4269274⟩,
  ⟨4017251,4269196⟩,
  ⟨4017168,4269117⟩,
  ⟨4017085,4269038⟩,
  ⟨4017002,4268960⟩,
  ⟨4016919,4268881⟩,
  ⟨4016836,4268803⟩,
  ⟨4016753,4268724⟩,
  ⟨4016670,4268645⟩,
  ⟨4016587,4268567⟩,
  ⟨4016504,4268488⟩,
  ⟨4016421,4268410⟩,
  ⟨4016338,4268331⟩,
  ⟨4016255,4268253⟩,
  ⟨4016172,4268174⟩,
  ⟨4016089,4268096⟩,
  ⟨4016006,4268017⟩,
  ⟨4015923,4267939⟩,
  ⟨4015840,4267861⟩,
  ⟨4015757,4267782⟩,
  ⟨4015675,4267704⟩,
  ⟨4015592,4267625⟩,
  ⟨4015509,4267547⟩
]

theorem screenB541500Block05664_05696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05664 screenB541500Boundary05696 screenB541500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5664 screenB541500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05696_05728 : List CellEndpoint := [
  ⟨4015426,4267469⟩,
  ⟨4015343,4267390⟩,
  ⟨4015260,4267312⟩,
  ⟨4015178,4267234⟩,
  ⟨4015095,4267155⟩,
  ⟨4015012,4267077⟩,
  ⟨4014929,4266999⟩,
  ⟨4014846,4266921⟩,
  ⟨4014764,4266842⟩,
  ⟨4014681,4266764⟩,
  ⟨4014598,4266686⟩,
  ⟨4014516,4266608⟩,
  ⟨4014433,4266529⟩,
  ⟨4014350,4266451⟩,
  ⟨4014268,4266373⟩,
  ⟨4014185,4266295⟩,
  ⟨4014102,4266217⟩,
  ⟨4014020,4266138⟩,
  ⟨4013937,4266060⟩,
  ⟨4013855,4265982⟩,
  ⟨4013772,4265904⟩,
  ⟨4013689,4265826⟩,
  ⟨4013607,4265748⟩,
  ⟨4013524,4265670⟩,
  ⟨4013442,4265592⟩,
  ⟨4013359,4265514⟩,
  ⟨4013277,4265436⟩,
  ⟨4013194,4265358⟩,
  ⟨4013112,4265280⟩,
  ⟨4013029,4265202⟩,
  ⟨4012947,4265124⟩,
  ⟨4012864,4265046⟩
]

theorem screenB541500Block05696_05728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05696 screenB541500Boundary05728 screenB541500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5696 screenB541500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05728_05760 : List CellEndpoint := [
  ⟨4012782,4264968⟩,
  ⟨4012700,4264890⟩,
  ⟨4012617,4264812⟩,
  ⟨4012535,4264734⟩,
  ⟨4012452,4264656⟩,
  ⟨4012370,4264578⟩,
  ⟨4012288,4264500⟩,
  ⟨4012205,4264422⟩,
  ⟨4012123,4264344⟩,
  ⟨4012041,4264267⟩,
  ⟨4011959,4264189⟩,
  ⟨4011876,4264111⟩,
  ⟨4011794,4264033⟩,
  ⟨4011712,4263955⟩,
  ⟨4011629,4263877⟩,
  ⟨4011547,4263800⟩,
  ⟨4011465,4263722⟩,
  ⟨4011383,4263644⟩,
  ⟨4011301,4263566⟩,
  ⟨4011218,4263489⟩,
  ⟨4011136,4263411⟩,
  ⟨4011054,4263333⟩,
  ⟨4010972,4263256⟩,
  ⟨4010890,4263178⟩,
  ⟨4010808,4263100⟩,
  ⟨4010726,4263023⟩,
  ⟨4010644,4262945⟩,
  ⟨4010561,4262867⟩,
  ⟨4010479,4262790⟩,
  ⟨4010397,4262712⟩,
  ⟨4010315,4262634⟩,
  ⟨4010233,4262557⟩
]

theorem screenB541500Block05728_05760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05728 screenB541500Boundary05760 screenB541500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5728 screenB541500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05760_05792 : List CellEndpoint := [
  ⟨4010151,4262479⟩,
  ⟨4010069,4262402⟩,
  ⟨4009987,4262324⟩,
  ⟨4009905,4262247⟩,
  ⟨4009823,4262169⟩,
  ⟨4009741,4262092⟩,
  ⟨4009659,4262014⟩,
  ⟨4009577,4261937⟩,
  ⟨4009496,4261859⟩,
  ⟨4009414,4261782⟩,
  ⟨4009332,4261704⟩,
  ⟨4009250,4261627⟩,
  ⟨4009168,4261549⟩,
  ⟨4009086,4261472⟩,
  ⟨4009004,4261395⟩,
  ⟨4008922,4261317⟩,
  ⟨4008841,4261240⟩,
  ⟨4008759,4261162⟩,
  ⟨4008677,4261085⟩,
  ⟨4008595,4261008⟩,
  ⟨4008514,4260930⟩,
  ⟨4008432,4260853⟩,
  ⟨4008350,4260776⟩,
  ⟨4008268,4260698⟩,
  ⟨4008187,4260621⟩,
  ⟨4008105,4260544⟩,
  ⟨4008023,4260467⟩,
  ⟨4007942,4260389⟩,
  ⟨4007860,4260312⟩,
  ⟨4007778,4260235⟩,
  ⟨4007697,4260158⟩,
  ⟨4007615,4260081⟩
]

theorem screenB541500Block05760_05792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05760 screenB541500Boundary05792 screenB541500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5760 screenB541500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05792_05824 : List CellEndpoint := [
  ⟨4007533,4260003⟩,
  ⟨4007452,4259926⟩,
  ⟨4007370,4259849⟩,
  ⟨4007289,4259772⟩,
  ⟨4007207,4259695⟩,
  ⟨4007125,4259618⟩,
  ⟨4007044,4259541⟩,
  ⟨4006962,4259463⟩,
  ⟨4006881,4259386⟩,
  ⟨4006799,4259309⟩,
  ⟨4006718,4259232⟩,
  ⟨4006636,4259155⟩,
  ⟨4006555,4259078⟩,
  ⟨4006473,4259001⟩,
  ⟨4006392,4258924⟩,
  ⟨4006311,4258847⟩,
  ⟨4006229,4258770⟩,
  ⟨4006148,4258693⟩,
  ⟨4006066,4258616⟩,
  ⟨4005985,4258539⟩,
  ⟨4005904,4258462⟩,
  ⟨4005822,4258385⟩,
  ⟨4005741,4258308⟩,
  ⟨4005660,4258231⟩,
  ⟨4005578,4258155⟩,
  ⟨4005497,4258078⟩,
  ⟨4005416,4258001⟩,
  ⟨4005334,4257924⟩,
  ⟨4005253,4257847⟩,
  ⟨4005172,4257770⟩,
  ⟨4005091,4257693⟩,
  ⟨4005009,4257617⟩
]

theorem screenB541500Block05792_05824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05792 screenB541500Boundary05824 screenB541500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5792 screenB541500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05824_05856 : List CellEndpoint := [
  ⟨4004928,4257540⟩,
  ⟨4004847,4257463⟩,
  ⟨4004766,4257386⟩,
  ⟨4004685,4257309⟩,
  ⟨4004604,4257233⟩,
  ⟨4004522,4257156⟩,
  ⟨4004441,4257079⟩,
  ⟨4004360,4257003⟩,
  ⟨4004279,4256926⟩,
  ⟨4004198,4256849⟩,
  ⟨4004117,4256772⟩,
  ⟨4004036,4256696⟩,
  ⟨4003955,4256619⟩,
  ⟨4003874,4256542⟩,
  ⟨4003793,4256466⟩,
  ⟨4003712,4256389⟩,
  ⟨4003631,4256313⟩,
  ⟨4003550,4256236⟩,
  ⟨4003469,4256159⟩,
  ⟨4003388,4256083⟩,
  ⟨4003307,4256006⟩,
  ⟨4003226,4255930⟩,
  ⟨4003145,4255853⟩,
  ⟨4003064,4255777⟩,
  ⟨4002983,4255700⟩,
  ⟨4002902,4255624⟩,
  ⟨4002821,4255547⟩,
  ⟨4002740,4255471⟩,
  ⟨4002659,4255394⟩,
  ⟨4002578,4255318⟩,
  ⟨4002498,4255241⟩,
  ⟨4002417,4255165⟩
]

theorem screenB541500Block05824_05856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05824 screenB541500Boundary05856 screenB541500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5824 screenB541500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05856_05888 : List CellEndpoint := [
  ⟨4002336,4255088⟩,
  ⟨4002255,4255012⟩,
  ⟨4002174,4254936⟩,
  ⟨4002094,4254859⟩,
  ⟨4002013,4254783⟩,
  ⟨4001932,4254706⟩,
  ⟨4001851,4254630⟩,
  ⟨4001771,4254554⟩,
  ⟨4001690,4254477⟩,
  ⟨4001609,4254401⟩,
  ⟨4001528,4254325⟩,
  ⟨4001448,4254249⟩,
  ⟨4001367,4254172⟩,
  ⟨4001286,4254096⟩,
  ⟨4001206,4254020⟩,
  ⟨4001125,4253943⟩,
  ⟨4001044,4253867⟩,
  ⟨4000964,4253791⟩,
  ⟨4000883,4253715⟩,
  ⟨4000803,4253639⟩,
  ⟨4000722,4253562⟩,
  ⟨4000642,4253486⟩,
  ⟨4000561,4253410⟩,
  ⟨4000480,4253334⟩,
  ⟨4000400,4253258⟩,
  ⟨4000319,4253182⟩,
  ⟨4000239,4253106⟩,
  ⟨4000158,4253029⟩,
  ⟨4000078,4252953⟩,
  ⟨3999997,4252877⟩,
  ⟨3999917,4252801⟩,
  ⟨3999837,4252725⟩
]

theorem screenB541500Block05856_05888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05856 screenB541500Boundary05888 screenB541500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5856 screenB541500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05888_05920 : List CellEndpoint := [
  ⟨3999756,4252649⟩,
  ⟨3999676,4252573⟩,
  ⟨3999595,4252497⟩,
  ⟨3999515,4252421⟩,
  ⟨3999435,4252345⟩,
  ⟨3999354,4252269⟩,
  ⟨3999274,4252193⟩,
  ⟨3999193,4252117⟩,
  ⟨3999113,4252041⟩,
  ⟨3999033,4251965⟩,
  ⟨3998952,4251889⟩,
  ⟨3998872,4251813⟩,
  ⟨3998792,4251737⟩,
  ⟨3998712,4251662⟩,
  ⟨3998631,4251586⟩,
  ⟨3998551,4251510⟩,
  ⟨3998471,4251434⟩,
  ⟨3998391,4251358⟩,
  ⟨3998310,4251282⟩,
  ⟨3998230,4251206⟩,
  ⟨3998150,4251131⟩,
  ⟨3998070,4251055⟩,
  ⟨3997990,4250979⟩,
  ⟨3997910,4250903⟩,
  ⟨3997829,4250827⟩,
  ⟨3997749,4250752⟩,
  ⟨3997669,4250676⟩,
  ⟨3997589,4250600⟩,
  ⟨3997509,4250525⟩,
  ⟨3997429,4250449⟩,
  ⟨3997349,4250373⟩,
  ⟨3997269,4250297⟩
]

theorem screenB541500Block05888_05920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05888 screenB541500Boundary05920 screenB541500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5888 screenB541500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05920_05952 : List CellEndpoint := [
  ⟨3997189,4250222⟩,
  ⟨3997109,4250146⟩,
  ⟨3997029,4250070⟩,
  ⟨3996949,4249995⟩,
  ⟨3996869,4249919⟩,
  ⟨3996789,4249844⟩,
  ⟨3996709,4249768⟩,
  ⟨3996629,4249692⟩,
  ⟨3996549,4249617⟩,
  ⟨3996469,4249541⟩,
  ⟨3996389,4249466⟩,
  ⟨3996309,4249390⟩,
  ⟨3996229,4249315⟩,
  ⟨3996149,4249239⟩,
  ⟨3996069,4249164⟩,
  ⟨3995989,4249088⟩,
  ⟨3995910,4249013⟩,
  ⟨3995830,4248937⟩,
  ⟨3995750,4248862⟩,
  ⟨3995670,4248786⟩,
  ⟨3995590,4248711⟩,
  ⟨3995511,4248635⟩,
  ⟨3995431,4248560⟩,
  ⟨3995351,4248484⟩,
  ⟨3995271,4248409⟩,
  ⟨3995191,4248334⟩,
  ⟨3995112,4248258⟩,
  ⟨3995032,4248183⟩,
  ⟨3994952,4248108⟩,
  ⟨3994873,4248032⟩,
  ⟨3994793,4247957⟩,
  ⟨3994713,4247882⟩
]

theorem screenB541500Block05920_05952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05920 screenB541500Boundary05952 screenB541500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5920 screenB541500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05952_05984 : List CellEndpoint := [
  ⟨3994634,4247806⟩,
  ⟨3994554,4247731⟩,
  ⟨3994474,4247656⟩,
  ⟨3994395,4247580⟩,
  ⟨3994315,4247505⟩,
  ⟨3994235,4247430⟩,
  ⟨3994156,4247355⟩,
  ⟨3994076,4247279⟩,
  ⟨3993997,4247204⟩,
  ⟨3993917,4247129⟩,
  ⟨3993838,4247054⟩,
  ⟨3993758,4246979⟩,
  ⟨3993679,4246903⟩,
  ⟨3993599,4246828⟩,
  ⟨3993520,4246753⟩,
  ⟨3993440,4246678⟩,
  ⟨3993361,4246603⟩,
  ⟨3993281,4246528⟩,
  ⟨3993202,4246453⟩,
  ⟨3993122,4246378⟩,
  ⟨3993043,4246303⟩,
  ⟨3992963,4246227⟩,
  ⟨3992884,4246152⟩,
  ⟨3992805,4246077⟩,
  ⟨3992725,4246002⟩,
  ⟨3992646,4245927⟩,
  ⟨3992567,4245852⟩,
  ⟨3992487,4245777⟩,
  ⟨3992408,4245702⟩,
  ⟨3992329,4245627⟩,
  ⟨3992249,4245552⟩,
  ⟨3992170,4245477⟩
]

theorem screenB541500Block05952_05984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05952 screenB541500Boundary05984 screenB541500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5952 screenB541500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05984_06016 : List CellEndpoint := [
  ⟨3992091,4245402⟩,
  ⟨3992011,4245328⟩,
  ⟨3991932,4245253⟩,
  ⟨3991853,4245178⟩,
  ⟨3991774,4245103⟩,
  ⟨3991694,4245028⟩,
  ⟨3991615,4244953⟩,
  ⟨3991536,4244878⟩,
  ⟨3991457,4244803⟩,
  ⟨3991378,4244728⟩,
  ⟨3991298,4244654⟩,
  ⟨3991219,4244579⟩,
  ⟨3991140,4244504⟩,
  ⟨3991061,4244429⟩,
  ⟨3990982,4244354⟩,
  ⟨3990903,4244280⟩,
  ⟨3990824,4244205⟩,
  ⟨3990745,4244130⟩,
  ⟨3990666,4244055⟩,
  ⟨3990586,4243981⟩,
  ⟨3990507,4243906⟩,
  ⟨3990428,4243831⟩,
  ⟨3990349,4243757⟩,
  ⟨3990270,4243682⟩,
  ⟨3990191,4243607⟩,
  ⟨3990112,4243533⟩,
  ⟨3990033,4243458⟩,
  ⟨3989954,4243383⟩,
  ⟨3989875,4243309⟩,
  ⟨3989796,4243234⟩,
  ⟨3989718,4243159⟩,
  ⟨3989639,4243085⟩
]

theorem screenB541500Block05984_06016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05984 screenB541500Boundary06016 screenB541500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 5984 screenB541500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06016_06048 : List CellEndpoint := [
  ⟨3989560,4243010⟩,
  ⟨3989481,4242936⟩,
  ⟨3989402,4242861⟩,
  ⟨3989323,4242787⟩,
  ⟨3989244,4242712⟩,
  ⟨3989165,4242637⟩,
  ⟨3989086,4242563⟩,
  ⟨3989008,4242488⟩,
  ⟨3988929,4242414⟩,
  ⟨3988850,4242340⟩,
  ⟨3988771,4242265⟩,
  ⟨3988692,4242191⟩,
  ⟨3988614,4242116⟩,
  ⟨3988535,4242042⟩,
  ⟨3988456,4241967⟩,
  ⟨3988377,4241893⟩,
  ⟨3988299,4241818⟩,
  ⟨3988220,4241744⟩,
  ⟨3988141,4241670⟩,
  ⟨3988063,4241595⟩,
  ⟨3987984,4241521⟩,
  ⟨3987905,4241447⟩,
  ⟨3987827,4241372⟩,
  ⟨3987748,4241298⟩,
  ⟨3987669,4241224⟩,
  ⟨3987591,4241149⟩,
  ⟨3987512,4241075⟩,
  ⟨3987433,4241001⟩,
  ⟨3987355,4240926⟩,
  ⟨3987276,4240852⟩,
  ⟨3987198,4240778⟩,
  ⟨3987119,4240704⟩
]

theorem screenB541500Block06016_06048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06016 screenB541500Boundary06048 screenB541500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6016 screenB541500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06048_06080 : List CellEndpoint := [
  ⟨3987041,4240630⟩,
  ⟨3986962,4240555⟩,
  ⟨3986884,4240481⟩,
  ⟨3986805,4240407⟩,
  ⟨3986727,4240333⟩,
  ⟨3986648,4240259⟩,
  ⟨3986570,4240184⟩,
  ⟨3986491,4240110⟩,
  ⟨3986413,4240036⟩,
  ⟨3986334,4239962⟩,
  ⟨3986256,4239888⟩,
  ⟨3986177,4239814⟩,
  ⟨3986099,4239740⟩,
  ⟨3986021,4239666⟩,
  ⟨3985942,4239592⟩,
  ⟨3985864,4239517⟩,
  ⟨3985786,4239443⟩,
  ⟨3985707,4239369⟩,
  ⟨3985629,4239295⟩,
  ⟨3985551,4239221⟩,
  ⟨3985472,4239147⟩,
  ⟨3985394,4239073⟩,
  ⟨3985316,4238999⟩,
  ⟨3985237,4238925⟩,
  ⟨3985159,4238851⟩,
  ⟨3985081,4238777⟩,
  ⟨3985003,4238704⟩,
  ⟨3984924,4238630⟩,
  ⟨3984846,4238556⟩,
  ⟨3984768,4238482⟩,
  ⟨3984690,4238408⟩,
  ⟨3984612,4238334⟩
]

theorem screenB541500Block06048_06080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06048 screenB541500Boundary06080 screenB541500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6048 screenB541500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06080_06112 : List CellEndpoint := [
  ⟨3984533,4238260⟩,
  ⟨3984455,4238186⟩,
  ⟨3984377,4238112⟩,
  ⟨3984299,4238039⟩,
  ⟨3984221,4237965⟩,
  ⟨3984143,4237891⟩,
  ⟨3984065,4237817⟩,
  ⟨3983987,4237743⟩,
  ⟨3983908,4237670⟩,
  ⟨3983830,4237596⟩,
  ⟨3983752,4237522⟩,
  ⟨3983674,4237448⟩,
  ⟨3983596,4237374⟩,
  ⟨3983518,4237301⟩,
  ⟨3983440,4237227⟩,
  ⟨3983362,4237153⟩,
  ⟨3983284,4237080⟩,
  ⟨3983206,4237006⟩,
  ⟨3983128,4236932⟩,
  ⟨3983050,4236859⟩,
  ⟨3982972,4236785⟩,
  ⟨3982894,4236711⟩,
  ⟨3982817,4236638⟩,
  ⟨3982739,4236564⟩,
  ⟨3982661,4236490⟩,
  ⟨3982583,4236417⟩,
  ⟨3982505,4236343⟩,
  ⟨3982427,4236270⟩,
  ⟨3982349,4236196⟩,
  ⟨3982271,4236123⟩,
  ⟨3982194,4236049⟩,
  ⟨3982116,4235975⟩
]

theorem screenB541500Block06080_06112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06080 screenB541500Boundary06112 screenB541500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6080 screenB541500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows06112_06144 : List CellEndpoint := [
  ⟨3982038,4235902⟩,
  ⟨3981960,4235828⟩,
  ⟨3981882,4235755⟩,
  ⟨3981805,4235681⟩,
  ⟨3981727,4235608⟩,
  ⟨3981649,4235535⟩,
  ⟨3981571,4235461⟩,
  ⟨3981494,4235388⟩,
  ⟨3981416,4235314⟩,
  ⟨3981338,4235241⟩,
  ⟨3981260,4235167⟩,
  ⟨3981183,4235094⟩,
  ⟨3981105,4235021⟩,
  ⟨3981027,4234947⟩,
  ⟨3980950,4234874⟩,
  ⟨3980872,4234800⟩,
  ⟨3980794,4234727⟩,
  ⟨3980717,4234654⟩,
  ⟨3980639,4234580⟩,
  ⟨3980562,4234507⟩,
  ⟨3980484,4234434⟩,
  ⟨3980406,4234360⟩,
  ⟨3980329,4234287⟩,
  ⟨3980251,4234214⟩,
  ⟨3980174,4234141⟩,
  ⟨3980096,4234067⟩,
  ⟨3980019,4233994⟩,
  ⟨3979941,4233921⟩,
  ⟨3979864,4233848⟩,
  ⟨3979786,4233775⟩,
  ⟨3979709,4233701⟩,
  ⟨3979631,4233628⟩
]

theorem screenB541500Block06112_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06112 screenB541500Boundary06144 screenB541500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 6112 screenB541500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows05120_05184 : List CellEndpoint := screenB541500Rows05120_05152++screenB541500Rows05152_05184
theorem screenB541500Block05120_05184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary05184 screenB541500Rows05120_05184 :=
  screenB541500Block05120_05152.append screenB541500Block05152_05184

def screenB541500Rows05184_05248 : List CellEndpoint := screenB541500Rows05184_05216++screenB541500Rows05216_05248
theorem screenB541500Block05184_05248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05184 screenB541500Boundary05248 screenB541500Rows05184_05248 :=
  screenB541500Block05184_05216.append screenB541500Block05216_05248

def screenB541500Rows05120_05248 : List CellEndpoint := screenB541500Rows05120_05184++screenB541500Rows05184_05248
theorem screenB541500Block05120_05248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary05248 screenB541500Rows05120_05248 :=
  screenB541500Block05120_05184.append screenB541500Block05184_05248

def screenB541500Rows05248_05312 : List CellEndpoint := screenB541500Rows05248_05280++screenB541500Rows05280_05312
theorem screenB541500Block05248_05312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05248 screenB541500Boundary05312 screenB541500Rows05248_05312 :=
  screenB541500Block05248_05280.append screenB541500Block05280_05312

def screenB541500Rows05312_05376 : List CellEndpoint := screenB541500Rows05312_05344++screenB541500Rows05344_05376
theorem screenB541500Block05312_05376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05312 screenB541500Boundary05376 screenB541500Rows05312_05376 :=
  screenB541500Block05312_05344.append screenB541500Block05344_05376

def screenB541500Rows05248_05376 : List CellEndpoint := screenB541500Rows05248_05312++screenB541500Rows05312_05376
theorem screenB541500Block05248_05376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05248 screenB541500Boundary05376 screenB541500Rows05248_05376 :=
  screenB541500Block05248_05312.append screenB541500Block05312_05376

def screenB541500Rows05120_05376 : List CellEndpoint := screenB541500Rows05120_05248++screenB541500Rows05248_05376
theorem screenB541500Block05120_05376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary05376 screenB541500Rows05120_05376 :=
  screenB541500Block05120_05248.append screenB541500Block05248_05376

def screenB541500Rows05376_05440 : List CellEndpoint := screenB541500Rows05376_05408++screenB541500Rows05408_05440
theorem screenB541500Block05376_05440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05376 screenB541500Boundary05440 screenB541500Rows05376_05440 :=
  screenB541500Block05376_05408.append screenB541500Block05408_05440

def screenB541500Rows05440_05504 : List CellEndpoint := screenB541500Rows05440_05472++screenB541500Rows05472_05504
theorem screenB541500Block05440_05504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05440 screenB541500Boundary05504 screenB541500Rows05440_05504 :=
  screenB541500Block05440_05472.append screenB541500Block05472_05504

def screenB541500Rows05376_05504 : List CellEndpoint := screenB541500Rows05376_05440++screenB541500Rows05440_05504
theorem screenB541500Block05376_05504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05376 screenB541500Boundary05504 screenB541500Rows05376_05504 :=
  screenB541500Block05376_05440.append screenB541500Block05440_05504

def screenB541500Rows05504_05568 : List CellEndpoint := screenB541500Rows05504_05536++screenB541500Rows05536_05568
theorem screenB541500Block05504_05568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05504 screenB541500Boundary05568 screenB541500Rows05504_05568 :=
  screenB541500Block05504_05536.append screenB541500Block05536_05568

def screenB541500Rows05568_05632 : List CellEndpoint := screenB541500Rows05568_05600++screenB541500Rows05600_05632
theorem screenB541500Block05568_05632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05568 screenB541500Boundary05632 screenB541500Rows05568_05632 :=
  screenB541500Block05568_05600.append screenB541500Block05600_05632

def screenB541500Rows05504_05632 : List CellEndpoint := screenB541500Rows05504_05568++screenB541500Rows05568_05632
theorem screenB541500Block05504_05632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05504 screenB541500Boundary05632 screenB541500Rows05504_05632 :=
  screenB541500Block05504_05568.append screenB541500Block05568_05632

def screenB541500Rows05376_05632 : List CellEndpoint := screenB541500Rows05376_05504++screenB541500Rows05504_05632
theorem screenB541500Block05376_05632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05376 screenB541500Boundary05632 screenB541500Rows05376_05632 :=
  screenB541500Block05376_05504.append screenB541500Block05504_05632

def screenB541500Rows05120_05632 : List CellEndpoint := screenB541500Rows05120_05376++screenB541500Rows05376_05632
theorem screenB541500Block05120_05632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary05632 screenB541500Rows05120_05632 :=
  screenB541500Block05120_05376.append screenB541500Block05376_05632

def screenB541500Rows05632_05696 : List CellEndpoint := screenB541500Rows05632_05664++screenB541500Rows05664_05696
theorem screenB541500Block05632_05696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05632 screenB541500Boundary05696 screenB541500Rows05632_05696 :=
  screenB541500Block05632_05664.append screenB541500Block05664_05696

def screenB541500Rows05696_05760 : List CellEndpoint := screenB541500Rows05696_05728++screenB541500Rows05728_05760
theorem screenB541500Block05696_05760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05696 screenB541500Boundary05760 screenB541500Rows05696_05760 :=
  screenB541500Block05696_05728.append screenB541500Block05728_05760

def screenB541500Rows05632_05760 : List CellEndpoint := screenB541500Rows05632_05696++screenB541500Rows05696_05760
theorem screenB541500Block05632_05760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05632 screenB541500Boundary05760 screenB541500Rows05632_05760 :=
  screenB541500Block05632_05696.append screenB541500Block05696_05760

def screenB541500Rows05760_05824 : List CellEndpoint := screenB541500Rows05760_05792++screenB541500Rows05792_05824
theorem screenB541500Block05760_05824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05760 screenB541500Boundary05824 screenB541500Rows05760_05824 :=
  screenB541500Block05760_05792.append screenB541500Block05792_05824

def screenB541500Rows05824_05888 : List CellEndpoint := screenB541500Rows05824_05856++screenB541500Rows05856_05888
theorem screenB541500Block05824_05888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05824 screenB541500Boundary05888 screenB541500Rows05824_05888 :=
  screenB541500Block05824_05856.append screenB541500Block05856_05888

def screenB541500Rows05760_05888 : List CellEndpoint := screenB541500Rows05760_05824++screenB541500Rows05824_05888
theorem screenB541500Block05760_05888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05760 screenB541500Boundary05888 screenB541500Rows05760_05888 :=
  screenB541500Block05760_05824.append screenB541500Block05824_05888

def screenB541500Rows05632_05888 : List CellEndpoint := screenB541500Rows05632_05760++screenB541500Rows05760_05888
theorem screenB541500Block05632_05888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05632 screenB541500Boundary05888 screenB541500Rows05632_05888 :=
  screenB541500Block05632_05760.append screenB541500Block05760_05888

def screenB541500Rows05888_05952 : List CellEndpoint := screenB541500Rows05888_05920++screenB541500Rows05920_05952
theorem screenB541500Block05888_05952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05888 screenB541500Boundary05952 screenB541500Rows05888_05952 :=
  screenB541500Block05888_05920.append screenB541500Block05920_05952

def screenB541500Rows05952_06016 : List CellEndpoint := screenB541500Rows05952_05984++screenB541500Rows05984_06016
theorem screenB541500Block05952_06016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05952 screenB541500Boundary06016 screenB541500Rows05952_06016 :=
  screenB541500Block05952_05984.append screenB541500Block05984_06016

def screenB541500Rows05888_06016 : List CellEndpoint := screenB541500Rows05888_05952++screenB541500Rows05952_06016
theorem screenB541500Block05888_06016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05888 screenB541500Boundary06016 screenB541500Rows05888_06016 :=
  screenB541500Block05888_05952.append screenB541500Block05952_06016

def screenB541500Rows06016_06080 : List CellEndpoint := screenB541500Rows06016_06048++screenB541500Rows06048_06080
theorem screenB541500Block06016_06080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06016 screenB541500Boundary06080 screenB541500Rows06016_06080 :=
  screenB541500Block06016_06048.append screenB541500Block06048_06080

def screenB541500Rows06080_06144 : List CellEndpoint := screenB541500Rows06080_06112++screenB541500Rows06112_06144
theorem screenB541500Block06080_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06080 screenB541500Boundary06144 screenB541500Rows06080_06144 :=
  screenB541500Block06080_06112.append screenB541500Block06112_06144

def screenB541500Rows06016_06144 : List CellEndpoint := screenB541500Rows06016_06080++screenB541500Rows06080_06144
theorem screenB541500Block06016_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06016 screenB541500Boundary06144 screenB541500Rows06016_06144 :=
  screenB541500Block06016_06080.append screenB541500Block06080_06144

def screenB541500Rows05888_06144 : List CellEndpoint := screenB541500Rows05888_06016++screenB541500Rows06016_06144
theorem screenB541500Block05888_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05888 screenB541500Boundary06144 screenB541500Rows05888_06144 :=
  screenB541500Block05888_06016.append screenB541500Block06016_06144

def screenB541500Rows05632_06144 : List CellEndpoint := screenB541500Rows05632_05888++screenB541500Rows05888_06144
theorem screenB541500Block05632_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05632 screenB541500Boundary06144 screenB541500Rows05632_06144 :=
  screenB541500Block05632_05888.append screenB541500Block05888_06144

def screenB541500Rows05120_06144 : List CellEndpoint := screenB541500Rows05120_05632++screenB541500Rows05632_06144
theorem screenB541500Block05120_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary05120 screenB541500Boundary06144 screenB541500Rows05120_06144 :=
  screenB541500Block05120_05632.append screenB541500Block05632_06144

end V8.RealModel.ScreenGrid
