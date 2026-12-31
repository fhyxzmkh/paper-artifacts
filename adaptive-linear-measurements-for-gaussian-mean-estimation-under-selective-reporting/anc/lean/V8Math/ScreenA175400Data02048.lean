import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows02048_02080 : List CellEndpoint := [
  ⟨4211448,4453465⟩,
  ⟨4211228,4453256⟩,
  ⟨4211008,4453046⟩,
  ⟨4210788,4452837⟩,
  ⟨4210567,4452628⟩,
  ⟨4210347,4452418⟩,
  ⟨4210127,4452209⟩,
  ⟨4209908,4452000⟩,
  ⟨4209688,4451792⟩,
  ⟨4209468,4451583⟩,
  ⟨4209249,4451374⟩,
  ⟨4209029,4451165⟩,
  ⟨4208810,4450957⟩,
  ⟨4208591,4450749⟩,
  ⟨4208372,4450540⟩,
  ⟨4208152,4450332⟩,
  ⟨4207934,4450124⟩,
  ⟨4207715,4449916⟩,
  ⟨4207496,4449708⟩,
  ⟨4207277,4449500⟩,
  ⟨4207059,4449292⟩,
  ⟨4206840,4449084⟩,
  ⟨4206622,4448877⟩,
  ⟨4206403,4448669⟩,
  ⟨4206185,4448462⟩,
  ⟨4205967,4448255⟩,
  ⟨4205749,4448047⟩,
  ⟨4205531,4447840⟩,
  ⟨4205313,4447633⟩,
  ⟨4205096,4447426⟩,
  ⟨4204878,4447219⟩,
  ⟨4204661,4447013⟩
]

theorem screenA175400Block02048_02080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary02080 screenA175400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2048 screenA175400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02080_02112 : List CellEndpoint := [
  ⟨4204443,4446806⟩,
  ⟨4204226,4446599⟩,
  ⟨4204008,4446393⟩,
  ⟨4203791,4446186⟩,
  ⟨4203574,4445980⟩,
  ⟨4203357,4445774⟩,
  ⟨4203140,4445568⟩,
  ⟨4202924,4445362⟩,
  ⟨4202707,4445156⟩,
  ⟨4202490,4444950⟩,
  ⟨4202274,4444744⟩,
  ⟨4202057,4444538⟩,
  ⟨4201841,4444333⟩,
  ⟨4201625,4444127⟩,
  ⟨4201409,4443922⟩,
  ⟨4201193,4443716⟩,
  ⟨4200977,4443511⟩,
  ⟨4200761,4443306⟩,
  ⟨4200545,4443101⟩,
  ⟨4200329,4442896⟩,
  ⟨4200114,4442691⟩,
  ⟨4199898,4442486⟩,
  ⟨4199683,4442282⟩,
  ⟨4199468,4442077⟩,
  ⟨4199253,4441872⟩,
  ⟨4199037,4441668⟩,
  ⟨4198822,4441464⟩,
  ⟨4198607,4441259⟩,
  ⟨4198393,4441055⟩,
  ⟨4198178,4440851⟩,
  ⟨4197963,4440647⟩,
  ⟨4197749,4440443⟩
]

theorem screenA175400Block02080_02112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02080 screenA175400Boundary02112 screenA175400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2080 screenA175400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02112_02144 : List CellEndpoint := [
  ⟨4197534,4440239⟩,
  ⟨4197320,4440036⟩,
  ⟨4197106,4439832⟩,
  ⟨4196891,4439628⟩,
  ⟨4196677,4439425⟩,
  ⟨4196463,4439222⟩,
  ⟨4196249,4439018⟩,
  ⟨4196035,4438815⟩,
  ⟨4195822,4438612⟩,
  ⟨4195608,4438409⟩,
  ⟨4195395,4438206⟩,
  ⟨4195181,4438003⟩,
  ⟨4194968,4437800⟩,
  ⟨4194754,4437598⟩,
  ⟨4194541,4437395⟩,
  ⟨4194328,4437192⟩,
  ⟨4194115,4436990⟩,
  ⟨4193902,4436788⟩,
  ⟨4193689,4436585⟩,
  ⟨4193477,4436383⟩,
  ⟨4193264,4436181⟩,
  ⟨4193051,4435979⟩,
  ⟨4192839,4435777⟩,
  ⟨4192627,4435575⟩,
  ⟨4192414,4435374⟩,
  ⟨4192202,4435172⟩,
  ⟨4191990,4434970⟩,
  ⟨4191778,4434769⟩,
  ⟨4191566,4434568⟩,
  ⟨4191354,4434366⟩,
  ⟨4191142,4434165⟩,
  ⟨4190931,4433964⟩
]

theorem screenA175400Block02112_02144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02112 screenA175400Boundary02144 screenA175400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2112 screenA175400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02144_02176 : List CellEndpoint := [
  ⟨4190719,4433763⟩,
  ⟨4190508,4433562⟩,
  ⟨4190296,4433361⟩,
  ⟨4190085,4433160⟩,
  ⟨4189874,4432959⟩,
  ⟨4189662,4432759⟩,
  ⟨4189451,4432558⟩,
  ⟨4189240,4432358⟩,
  ⟨4189030,4432157⟩,
  ⟨4188819,4431957⟩,
  ⟨4188608,4431757⟩,
  ⟨4188398,4431557⟩,
  ⟨4188187,4431357⟩,
  ⟨4187977,4431157⟩,
  ⟨4187766,4430957⟩,
  ⟨4187556,4430757⟩,
  ⟨4187346,4430557⟩,
  ⟨4187136,4430358⟩,
  ⟨4186926,4430158⟩,
  ⟨4186716,4429959⟩,
  ⟨4186506,4429760⟩,
  ⟨4186296,4429560⟩,
  ⟨4186087,4429361⟩,
  ⟨4185877,4429162⟩,
  ⟨4185668,4428963⟩,
  ⟨4185458,4428764⟩,
  ⟨4185249,4428565⟩,
  ⟨4185040,4428366⟩,
  ⟨4184831,4428168⟩,
  ⟨4184622,4427969⟩,
  ⟨4184413,4427770⟩,
  ⟨4184204,4427572⟩
]

theorem screenA175400Block02144_02176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02144 screenA175400Boundary02176 screenA175400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2144 screenA175400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02176_02208 : List CellEndpoint := [
  ⟨4183995,4427374⟩,
  ⟨4183786,4427175⟩,
  ⟨4183578,4426977⟩,
  ⟨4183369,4426779⟩,
  ⟨4183161,4426581⟩,
  ⟨4182952,4426383⟩,
  ⟨4182744,4426185⟩,
  ⟨4182536,4425987⟩,
  ⟨4182328,4425790⟩,
  ⟨4182120,4425592⟩,
  ⟨4181912,4425395⟩,
  ⟨4181704,4425197⟩,
  ⟨4181496,4425000⟩,
  ⟨4181289,4424803⟩,
  ⟨4181081,4424605⟩,
  ⟨4180874,4424408⟩,
  ⟨4180666,4424211⟩,
  ⟨4180459,4424014⟩,
  ⟨4180252,4423817⟩,
  ⟨4180045,4423621⟩,
  ⟨4179837,4423424⟩,
  ⟨4179631,4423227⟩,
  ⟨4179424,4423031⟩,
  ⟨4179217,4422834⟩,
  ⟨4179010,4422638⟩,
  ⟨4178803,4422441⟩,
  ⟨4178597,4422245⟩,
  ⟨4178390,4422049⟩,
  ⟨4178184,4421853⟩,
  ⟨4177978,4421657⟩,
  ⟨4177772,4421461⟩,
  ⟨4177565,4421265⟩
]

theorem screenA175400Block02176_02208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02176 screenA175400Boundary02208 screenA175400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2176 screenA175400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02208_02240 : List CellEndpoint := [
  ⟨4177359,4421070⟩,
  ⟨4177153,4420874⟩,
  ⟨4176948,4420678⟩,
  ⟨4176742,4420483⟩,
  ⟨4176536,4420287⟩,
  ⟨4176330,4420092⟩,
  ⟨4176125,4419897⟩,
  ⟨4175919,4419702⟩,
  ⟨4175714,4419507⟩,
  ⟨4175509,4419312⟩,
  ⟨4175303,4419117⟩,
  ⟨4175098,4418922⟩,
  ⟨4174893,4418727⟩,
  ⟨4174688,4418532⟩,
  ⟨4174483,4418338⟩,
  ⟨4174279,4418143⟩,
  ⟨4174074,4417949⟩,
  ⟨4173869,4417754⟩,
  ⟨4173665,4417560⟩,
  ⟨4173460,4417366⟩,
  ⟨4173256,4417172⟩,
  ⟨4173052,4416978⟩,
  ⟨4172847,4416784⟩,
  ⟨4172643,4416590⟩,
  ⟨4172439,4416396⟩,
  ⟨4172235,4416202⟩,
  ⟨4172031,4416008⟩,
  ⟨4171828,4415815⟩,
  ⟨4171624,4415621⟩,
  ⟨4171420,4415428⟩,
  ⟨4171217,4415235⟩,
  ⟨4171013,4415041⟩
]

theorem screenA175400Block02208_02240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02208 screenA175400Boundary02240 screenA175400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2208 screenA175400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02240_02272 : List CellEndpoint := [
  ⟨4170810,4414848⟩,
  ⟨4170606,4414655⟩,
  ⟨4170403,4414462⟩,
  ⟨4170200,4414269⟩,
  ⟨4169997,4414076⟩,
  ⟨4169794,4413883⟩,
  ⟨4169591,4413691⟩,
  ⟨4169388,4413498⟩,
  ⟨4169186,4413305⟩,
  ⟨4168983,4413113⟩,
  ⟨4168780,4412920⟩,
  ⟨4168578,4412728⟩,
  ⟨4168375,4412536⟩,
  ⟨4168173,4412344⟩,
  ⟨4167971,4412152⟩,
  ⟨4167769,4411960⟩,
  ⟨4167567,4411768⟩,
  ⟨4167365,4411576⟩,
  ⟨4167163,4411384⟩,
  ⟨4166961,4411192⟩,
  ⟨4166759,4411001⟩,
  ⟨4166557,4410809⟩,
  ⟨4166356,4410618⟩,
  ⟨4166154,4410426⟩,
  ⟨4165953,4410235⟩,
  ⟨4165751,4410044⟩,
  ⟨4165550,4409852⟩,
  ⟨4165349,4409661⟩,
  ⟨4165148,4409470⟩,
  ⟨4164947,4409279⟩,
  ⟨4164746,4409089⟩,
  ⟨4164545,4408898⟩
]

theorem screenA175400Block02240_02272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02240 screenA175400Boundary02272 screenA175400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2240 screenA175400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02272_02304 : List CellEndpoint := [
  ⟨4164344,4408707⟩,
  ⟨4164143,4408516⟩,
  ⟨4163943,4408326⟩,
  ⟨4163742,4408135⟩,
  ⟨4163541,4407945⟩,
  ⟨4163341,4407755⟩,
  ⟨4163141,4407564⟩,
  ⟨4162940,4407374⟩,
  ⟨4162740,4407184⟩,
  ⟨4162540,4406994⟩,
  ⟨4162340,4406804⟩,
  ⟨4162140,4406614⟩,
  ⟨4161940,4406424⟩,
  ⟨4161741,4406235⟩,
  ⟨4161541,4406045⟩,
  ⟨4161341,4405855⟩,
  ⟨4161142,4405666⟩,
  ⟨4160942,4405476⟩,
  ⟨4160743,4405287⟩,
  ⟨4160544,4405098⟩,
  ⟨4160344,4404909⟩,
  ⟨4160145,4404720⟩,
  ⟨4159946,4404530⟩,
  ⟨4159747,4404342⟩,
  ⟨4159548,4404153⟩,
  ⟨4159349,4403964⟩,
  ⟨4159150,4403775⟩,
  ⟨4158952,4403586⟩,
  ⟨4158753,4403398⟩,
  ⟨4158555,4403209⟩,
  ⟨4158356,4403021⟩,
  ⟨4158158,4402832⟩
]

theorem screenA175400Block02272_02304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02272 screenA175400Boundary02304 screenA175400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2272 screenA175400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02304_02336 : List CellEndpoint := [
  ⟨4157960,4402644⟩,
  ⟨4157761,4402456⟩,
  ⟨4157563,4402268⟩,
  ⟨4157365,4402080⟩,
  ⟨4157167,4401892⟩,
  ⟨4156969,4401704⟩,
  ⟨4156771,4401516⟩,
  ⟨4156574,4401328⟩,
  ⟨4156376,4401140⟩,
  ⟨4156178,4400953⟩,
  ⟨4155981,4400765⟩,
  ⟨4155783,4400578⟩,
  ⟨4155586,4400390⟩,
  ⟨4155389,4400203⟩,
  ⟨4155191,4400016⟩,
  ⟨4154994,4399828⟩,
  ⟨4154797,4399641⟩,
  ⟨4154600,4399454⟩,
  ⟨4154403,4399267⟩,
  ⟨4154206,4399080⟩,
  ⟨4154010,4398894⟩,
  ⟨4153813,4398707⟩,
  ⟨4153616,4398520⟩,
  ⟨4153420,4398334⟩,
  ⟨4153223,4398147⟩,
  ⟨4153027,4397961⟩,
  ⟨4152831,4397774⟩,
  ⟨4152634,4397588⟩,
  ⟨4152438,4397402⟩,
  ⟨4152242,4397215⟩,
  ⟨4152046,4397029⟩,
  ⟨4151850,4396843⟩
]

theorem screenA175400Block02304_02336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02304 screenA175400Boundary02336 screenA175400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2304 screenA175400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02336_02368 : List CellEndpoint := [
  ⟨4151654,4396657⟩,
  ⟨4151459,4396471⟩,
  ⟨4151263,4396286⟩,
  ⟨4151067,4396100⟩,
  ⟨4150872,4395914⟩,
  ⟨4150676,4395729⟩,
  ⟨4150481,4395543⟩,
  ⟨4150286,4395358⟩,
  ⟨4150090,4395172⟩,
  ⟨4149895,4394987⟩,
  ⟨4149700,4394802⟩,
  ⟨4149505,4394617⟩,
  ⟨4149310,4394432⟩,
  ⟨4149115,4394247⟩,
  ⟨4148920,4394062⟩,
  ⟨4148726,4393877⟩,
  ⟨4148531,4393692⟩,
  ⟨4148336,4393507⟩,
  ⟨4148142,4393322⟩,
  ⟨4147947,4393138⟩,
  ⟨4147753,4392953⟩,
  ⟨4147559,4392769⟩,
  ⟨4147365,4392585⟩,
  ⟨4147170,4392400⟩,
  ⟨4146976,4392216⟩,
  ⟨4146782,4392032⟩,
  ⟨4146588,4391848⟩,
  ⟨4146395,4391664⟩,
  ⟨4146201,4391480⟩,
  ⟨4146007,4391296⟩,
  ⟨4145814,4391112⟩,
  ⟨4145620,4390928⟩
]

theorem screenA175400Block02336_02368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02336 screenA175400Boundary02368 screenA175400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2336 screenA175400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02368_02400 : List CellEndpoint := [
  ⟨4145427,4390745⟩,
  ⟨4145233,4390561⟩,
  ⟨4145040,4390378⟩,
  ⟨4144847,4390194⟩,
  ⟨4144653,4390011⟩,
  ⟨4144460,4389827⟩,
  ⟨4144267,4389644⟩,
  ⟨4144074,4389461⟩,
  ⟨4143881,4389278⟩,
  ⟨4143689,4389095⟩,
  ⟨4143496,4388912⟩,
  ⟨4143303,4388729⟩,
  ⟨4143111,4388546⟩,
  ⟨4142918,4388363⟩,
  ⟨4142726,4388181⟩,
  ⟨4142533,4387998⟩,
  ⟨4142341,4387816⟩,
  ⟨4142149,4387633⟩,
  ⟨4141956,4387451⟩,
  ⟨4141764,4387268⟩,
  ⟨4141572,4387086⟩,
  ⟨4141380,4386904⟩,
  ⟨4141189,4386722⟩,
  ⟨4140997,4386540⟩,
  ⟨4140805,4386358⟩,
  ⟨4140613,4386176⟩,
  ⟨4140422,4385994⟩,
  ⟨4140230,4385812⟩,
  ⟨4140039,4385630⟩,
  ⟨4139848,4385449⟩,
  ⟨4139656,4385267⟩,
  ⟨4139465,4385086⟩
]

theorem screenA175400Block02368_02400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02368 screenA175400Boundary02400 screenA175400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2368 screenA175400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02400_02432 : List CellEndpoint := [
  ⟨4139274,4384904⟩,
  ⟨4139083,4384723⟩,
  ⟨4138892,4384542⟩,
  ⟨4138701,4384360⟩,
  ⟨4138510,4384179⟩,
  ⟨4138319,4383998⟩,
  ⟨4138128,4383817⟩,
  ⟨4137938,4383636⟩,
  ⟨4137747,4383455⟩,
  ⟨4137557,4383274⟩,
  ⟨4137366,4383094⟩,
  ⟨4137176,4382913⟩,
  ⟨4136986,4382732⟩,
  ⟨4136795,4382552⟩,
  ⟨4136605,4382371⟩,
  ⟨4136415,4382191⟩,
  ⟨4136225,4382011⟩,
  ⟨4136035,4381830⟩,
  ⟨4135845,4381650⟩,
  ⟨4135655,4381470⟩,
  ⟨4135466,4381290⟩,
  ⟨4135276,4381110⟩,
  ⟨4135087,4380930⟩,
  ⟨4134897,4380750⟩,
  ⟨4134708,4380570⟩,
  ⟨4134518,4380390⟩,
  ⟨4134329,4380211⟩,
  ⟨4134140,4380031⟩,
  ⟨4133950,4379852⟩,
  ⟨4133761,4379672⟩,
  ⟨4133572,4379493⟩,
  ⟨4133383,4379313⟩
]

theorem screenA175400Block02400_02432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02400 screenA175400Boundary02432 screenA175400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2400 screenA175400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02432_02464 : List CellEndpoint := [
  ⟨4133194,4379134⟩,
  ⟨4133006,4378955⟩,
  ⟨4132817,4378776⟩,
  ⟨4132628,4378597⟩,
  ⟨4132440,4378418⟩,
  ⟨4132251,4378239⟩,
  ⟨4132063,4378060⟩,
  ⟨4131874,4377881⟩,
  ⟨4131686,4377702⟩,
  ⟨4131498,4377524⟩,
  ⟨4131309,4377345⟩,
  ⟨4131121,4377167⟩,
  ⟨4130933,4376988⟩,
  ⟨4130745,4376810⟩,
  ⟨4130557,4376631⟩,
  ⟨4130369,4376453⟩,
  ⟨4130182,4376275⟩,
  ⟨4129994,4376097⟩,
  ⟨4129806,4375919⟩,
  ⟨4129619,4375741⟩,
  ⟨4129431,4375563⟩,
  ⟨4129244,4375385⟩,
  ⟨4129056,4375207⟩,
  ⟨4128869,4375029⟩,
  ⟨4128682,4374852⟩,
  ⟨4128495,4374674⟩,
  ⟨4128308,4374497⟩,
  ⟨4128121,4374319⟩,
  ⟨4127934,4374142⟩,
  ⟨4127747,4373964⟩,
  ⟨4127560,4373787⟩,
  ⟨4127373,4373610⟩
]

theorem screenA175400Block02432_02464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02432 screenA175400Boundary02464 screenA175400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2432 screenA175400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02464_02496 : List CellEndpoint := [
  ⟨4127187,4373433⟩,
  ⟨4127000,4373256⟩,
  ⟨4126813,4373079⟩,
  ⟨4126627,4372902⟩,
  ⟨4126441,4372725⟩,
  ⟨4126254,4372548⟩,
  ⟨4126068,4372371⟩,
  ⟨4125882,4372195⟩,
  ⟨4125696,4372018⟩,
  ⟨4125509,4371841⟩,
  ⟨4125323,4371665⟩,
  ⟨4125138,4371488⟩,
  ⟨4124952,4371312⟩,
  ⟨4124766,4371136⟩,
  ⟨4124580,4370959⟩,
  ⟨4124394,4370783⟩,
  ⟨4124209,4370607⟩,
  ⟨4124023,4370431⟩,
  ⟨4123838,4370255⟩,
  ⟨4123652,4370079⟩,
  ⟨4123467,4369903⟩,
  ⟨4123282,4369728⟩,
  ⟨4123097,4369552⟩,
  ⟨4122912,4369376⟩,
  ⟨4122726,4369201⟩,
  ⟨4122541,4369025⟩,
  ⟨4122357,4368850⟩,
  ⟨4122172,4368674⟩,
  ⟨4121987,4368499⟩,
  ⟨4121802,4368324⟩,
  ⟨4121618,4368148⟩,
  ⟨4121433,4367973⟩
]

theorem screenA175400Block02464_02496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02464 screenA175400Boundary02496 screenA175400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2464 screenA175400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02496_02528 : List CellEndpoint := [
  ⟨4121248,4367798⟩,
  ⟨4121064,4367623⟩,
  ⟨4120880,4367448⟩,
  ⟨4120695,4367273⟩,
  ⟨4120511,4367098⟩,
  ⟨4120327,4366924⟩,
  ⟨4120143,4366749⟩,
  ⟨4119959,4366574⟩,
  ⟨4119775,4366400⟩,
  ⟨4119591,4366225⟩,
  ⟨4119407,4366051⟩,
  ⟨4119223,4365876⟩,
  ⟨4119039,4365702⟩,
  ⟨4118856,4365528⟩,
  ⟨4118672,4365354⟩,
  ⟨4118488,4365179⟩,
  ⟨4118305,4365005⟩,
  ⟨4118121,4364831⟩,
  ⟨4117938,4364657⟩,
  ⟨4117755,4364484⟩,
  ⟨4117572,4364310⟩,
  ⟨4117389,4364136⟩,
  ⟨4117205,4363962⟩,
  ⟨4117022,4363789⟩,
  ⟨4116839,4363615⟩,
  ⟨4116657,4363442⟩,
  ⟨4116474,4363268⟩,
  ⟨4116291,4363095⟩,
  ⟨4116108,4362921⟩,
  ⟨4115926,4362748⟩,
  ⟨4115743,4362575⟩,
  ⟨4115561,4362402⟩
]

theorem screenA175400Block02496_02528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02496 screenA175400Boundary02528 screenA175400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2496 screenA175400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02528_02560 : List CellEndpoint := [
  ⟨4115378,4362229⟩,
  ⟨4115196,4362056⟩,
  ⟨4115014,4361883⟩,
  ⟨4114831,4361710⟩,
  ⟨4114649,4361537⟩,
  ⟨4114467,4361364⟩,
  ⟨4114285,4361192⟩,
  ⟨4114103,4361019⟩,
  ⟨4113921,4360846⟩,
  ⟨4113739,4360674⟩,
  ⟨4113557,4360502⟩,
  ⟨4113376,4360329⟩,
  ⟨4113194,4360157⟩,
  ⟨4113012,4359985⟩,
  ⟨4112831,4359812⟩,
  ⟨4112649,4359640⟩,
  ⟨4112468,4359468⟩,
  ⟨4112287,4359296⟩,
  ⟨4112105,4359124⟩,
  ⟨4111924,4358952⟩,
  ⟨4111743,4358780⟩,
  ⟨4111562,4358609⟩,
  ⟨4111381,4358437⟩,
  ⟨4111200,4358265⟩,
  ⟨4111019,4358094⟩,
  ⟨4110838,4357922⟩,
  ⟨4110658,4357751⟩,
  ⟨4110477,4357579⟩,
  ⟨4110296,4357408⟩,
  ⟨4110116,4357237⟩,
  ⟨4109935,4357065⟩,
  ⟨4109755,4356894⟩
]

theorem screenA175400Block02528_02560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02528 screenA175400Boundary02560 screenA175400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2528 screenA175400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02048_02112 : List CellEndpoint := screenA175400Rows02048_02080++screenA175400Rows02080_02112
theorem screenA175400Block02048_02112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary02112 screenA175400Rows02048_02112 :=
  screenA175400Block02048_02080.append screenA175400Block02080_02112

def screenA175400Rows02112_02176 : List CellEndpoint := screenA175400Rows02112_02144++screenA175400Rows02144_02176
theorem screenA175400Block02112_02176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02112 screenA175400Boundary02176 screenA175400Rows02112_02176 :=
  screenA175400Block02112_02144.append screenA175400Block02144_02176

def screenA175400Rows02048_02176 : List CellEndpoint := screenA175400Rows02048_02112++screenA175400Rows02112_02176
theorem screenA175400Block02048_02176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary02176 screenA175400Rows02048_02176 :=
  screenA175400Block02048_02112.append screenA175400Block02112_02176

def screenA175400Rows02176_02240 : List CellEndpoint := screenA175400Rows02176_02208++screenA175400Rows02208_02240
theorem screenA175400Block02176_02240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02176 screenA175400Boundary02240 screenA175400Rows02176_02240 :=
  screenA175400Block02176_02208.append screenA175400Block02208_02240

def screenA175400Rows02240_02304 : List CellEndpoint := screenA175400Rows02240_02272++screenA175400Rows02272_02304
theorem screenA175400Block02240_02304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02240 screenA175400Boundary02304 screenA175400Rows02240_02304 :=
  screenA175400Block02240_02272.append screenA175400Block02272_02304

def screenA175400Rows02176_02304 : List CellEndpoint := screenA175400Rows02176_02240++screenA175400Rows02240_02304
theorem screenA175400Block02176_02304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02176 screenA175400Boundary02304 screenA175400Rows02176_02304 :=
  screenA175400Block02176_02240.append screenA175400Block02240_02304

def screenA175400Rows02048_02304 : List CellEndpoint := screenA175400Rows02048_02176++screenA175400Rows02176_02304
theorem screenA175400Block02048_02304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary02304 screenA175400Rows02048_02304 :=
  screenA175400Block02048_02176.append screenA175400Block02176_02304

def screenA175400Rows02304_02368 : List CellEndpoint := screenA175400Rows02304_02336++screenA175400Rows02336_02368
theorem screenA175400Block02304_02368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02304 screenA175400Boundary02368 screenA175400Rows02304_02368 :=
  screenA175400Block02304_02336.append screenA175400Block02336_02368

def screenA175400Rows02368_02432 : List CellEndpoint := screenA175400Rows02368_02400++screenA175400Rows02400_02432
theorem screenA175400Block02368_02432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02368 screenA175400Boundary02432 screenA175400Rows02368_02432 :=
  screenA175400Block02368_02400.append screenA175400Block02400_02432

def screenA175400Rows02304_02432 : List CellEndpoint := screenA175400Rows02304_02368++screenA175400Rows02368_02432
theorem screenA175400Block02304_02432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02304 screenA175400Boundary02432 screenA175400Rows02304_02432 :=
  screenA175400Block02304_02368.append screenA175400Block02368_02432

def screenA175400Rows02432_02496 : List CellEndpoint := screenA175400Rows02432_02464++screenA175400Rows02464_02496
theorem screenA175400Block02432_02496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02432 screenA175400Boundary02496 screenA175400Rows02432_02496 :=
  screenA175400Block02432_02464.append screenA175400Block02464_02496

def screenA175400Rows02496_02560 : List CellEndpoint := screenA175400Rows02496_02528++screenA175400Rows02528_02560
theorem screenA175400Block02496_02560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02496 screenA175400Boundary02560 screenA175400Rows02496_02560 :=
  screenA175400Block02496_02528.append screenA175400Block02528_02560

def screenA175400Rows02432_02560 : List CellEndpoint := screenA175400Rows02432_02496++screenA175400Rows02496_02560
theorem screenA175400Block02432_02560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02432 screenA175400Boundary02560 screenA175400Rows02432_02560 :=
  screenA175400Block02432_02496.append screenA175400Block02496_02560

def screenA175400Rows02304_02560 : List CellEndpoint := screenA175400Rows02304_02432++screenA175400Rows02432_02560
theorem screenA175400Block02304_02560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02304 screenA175400Boundary02560 screenA175400Rows02304_02560 :=
  screenA175400Block02304_02432.append screenA175400Block02432_02560

def screenA175400Rows02048_02560 : List CellEndpoint := screenA175400Rows02048_02304++screenA175400Rows02304_02560
theorem screenA175400Block02048_02560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary02560 screenA175400Rows02048_02560 :=
  screenA175400Block02048_02304.append screenA175400Block02304_02560

end V8.RealModel.ScreenGrid
