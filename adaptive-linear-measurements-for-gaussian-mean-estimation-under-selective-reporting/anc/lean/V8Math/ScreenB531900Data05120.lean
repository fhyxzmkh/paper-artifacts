import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows05120_05152 : List CellEndpoint := [
  ⟨4061181,4310782⟩,
  ⟨4061090,4310696⟩,
  ⟨4060999,4310610⟩,
  ⟨4060908,4310523⟩,
  ⟨4060817,4310437⟩,
  ⟨4060726,4310351⟩,
  ⟨4060634,4310264⟩,
  ⟨4060543,4310178⟩,
  ⟨4060452,4310092⟩,
  ⟨4060361,4310006⟩,
  ⟨4060270,4309919⟩,
  ⟨4060179,4309833⟩,
  ⟨4060088,4309747⟩,
  ⟨4059997,4309661⟩,
  ⟨4059906,4309575⟩,
  ⟨4059815,4309489⟩,
  ⟨4059724,4309402⟩,
  ⟨4059633,4309316⟩,
  ⟨4059543,4309230⟩,
  ⟨4059452,4309144⟩,
  ⟨4059361,4309058⟩,
  ⟨4059270,4308972⟩,
  ⟨4059179,4308886⟩,
  ⟨4059088,4308800⟩,
  ⟨4058997,4308714⟩,
  ⟨4058907,4308628⟩,
  ⟨4058816,4308542⟩,
  ⟨4058725,4308456⟩,
  ⟨4058634,4308370⟩,
  ⟨4058544,4308284⟩,
  ⟨4058453,4308198⟩,
  ⟨4058362,4308112⟩
]

theorem screenB531900Block05120_05152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary05152 screenB531900Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5120 screenB531900Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05152_05184 : List CellEndpoint := [
  ⟨4058272,4308026⟩,
  ⟨4058181,4307940⟩,
  ⟨4058090,4307855⟩,
  ⟨4058000,4307769⟩,
  ⟨4057909,4307683⟩,
  ⟨4057818,4307597⟩,
  ⟨4057728,4307511⟩,
  ⟨4057637,4307425⟩,
  ⟨4057547,4307340⟩,
  ⟨4057456,4307254⟩,
  ⟨4057366,4307168⟩,
  ⟨4057275,4307082⟩,
  ⟨4057185,4306997⟩,
  ⟨4057094,4306911⟩,
  ⟨4057004,4306825⟩,
  ⟨4056913,4306740⟩,
  ⟨4056823,4306654⟩,
  ⟨4056732,4306568⟩,
  ⟨4056642,4306483⟩,
  ⟨4056552,4306397⟩,
  ⟨4056461,4306312⟩,
  ⟨4056371,4306226⟩,
  ⟨4056280,4306141⟩,
  ⟨4056190,4306055⟩,
  ⟨4056100,4305969⟩,
  ⟨4056010,4305884⟩,
  ⟨4055919,4305798⟩,
  ⟨4055829,4305713⟩,
  ⟨4055739,4305627⟩,
  ⟨4055649,4305542⟩,
  ⟨4055558,4305457⟩,
  ⟨4055468,4305371⟩
]

theorem screenB531900Block05152_05184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05152 screenB531900Boundary05184 screenB531900Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5152 screenB531900Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05184_05216 : List CellEndpoint := [
  ⟨4055378,4305286⟩,
  ⟨4055288,4305200⟩,
  ⟨4055198,4305115⟩,
  ⟨4055107,4305030⟩,
  ⟨4055017,4304944⟩,
  ⟨4054927,4304859⟩,
  ⟨4054837,4304774⟩,
  ⟨4054747,4304688⟩,
  ⟨4054657,4304603⟩,
  ⟨4054567,4304518⟩,
  ⟨4054477,4304432⟩,
  ⟨4054387,4304347⟩,
  ⟨4054297,4304262⟩,
  ⟨4054207,4304177⟩,
  ⟨4054117,4304092⟩,
  ⟨4054027,4304006⟩,
  ⟨4053937,4303921⟩,
  ⟨4053847,4303836⟩,
  ⟨4053757,4303751⟩,
  ⟨4053667,4303666⟩,
  ⟨4053578,4303581⟩,
  ⟨4053488,4303496⟩,
  ⟨4053398,4303410⟩,
  ⟨4053308,4303325⟩,
  ⟨4053218,4303240⟩,
  ⟨4053128,4303155⟩,
  ⟨4053039,4303070⟩,
  ⟨4052949,4302985⟩,
  ⟨4052859,4302900⟩,
  ⟨4052769,4302815⟩,
  ⟨4052680,4302730⟩,
  ⟨4052590,4302645⟩
]

theorem screenB531900Block05184_05216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05184 screenB531900Boundary05216 screenB531900Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5184 screenB531900Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05216_05248 : List CellEndpoint := [
  ⟨4052500,4302560⟩,
  ⟨4052411,4302476⟩,
  ⟨4052321,4302391⟩,
  ⟨4052231,4302306⟩,
  ⟨4052142,4302221⟩,
  ⟨4052052,4302136⟩,
  ⟨4051962,4302051⟩,
  ⟨4051873,4301966⟩,
  ⟨4051783,4301881⟩,
  ⟨4051694,4301797⟩,
  ⟨4051604,4301712⟩,
  ⟨4051515,4301627⟩,
  ⟨4051425,4301542⟩,
  ⟨4051336,4301458⟩,
  ⟨4051246,4301373⟩,
  ⟨4051157,4301288⟩,
  ⟨4051067,4301203⟩,
  ⟨4050978,4301119⟩,
  ⟨4050889,4301034⟩,
  ⟨4050799,4300949⟩,
  ⟨4050710,4300865⟩,
  ⟨4050620,4300780⟩,
  ⟨4050531,4300696⟩,
  ⟨4050442,4300611⟩,
  ⟨4050352,4300526⟩,
  ⟨4050263,4300442⟩,
  ⟨4050174,4300357⟩,
  ⟨4050084,4300273⟩,
  ⟨4049995,4300188⟩,
  ⟨4049906,4300104⟩,
  ⟨4049817,4300019⟩,
  ⟨4049728,4299935⟩
]

theorem screenB531900Block05216_05248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05216 screenB531900Boundary05248 screenB531900Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5216 screenB531900Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05248_05280 : List CellEndpoint := [
  ⟨4049638,4299850⟩,
  ⟨4049549,4299766⟩,
  ⟨4049460,4299681⟩,
  ⟨4049371,4299597⟩,
  ⟨4049282,4299513⟩,
  ⟨4049193,4299428⟩,
  ⟨4049103,4299344⟩,
  ⟨4049014,4299259⟩,
  ⟨4048925,4299175⟩,
  ⟨4048836,4299091⟩,
  ⟨4048747,4299006⟩,
  ⟨4048658,4298922⟩,
  ⟨4048569,4298838⟩,
  ⟨4048480,4298754⟩,
  ⟨4048391,4298669⟩,
  ⟨4048302,4298585⟩,
  ⟨4048213,4298501⟩,
  ⟨4048124,4298417⟩,
  ⟨4048035,4298332⟩,
  ⟨4047946,4298248⟩,
  ⟨4047857,4298164⟩,
  ⟨4047769,4298080⟩,
  ⟨4047680,4297996⟩,
  ⟨4047591,4297912⟩,
  ⟨4047502,4297827⟩,
  ⟨4047413,4297743⟩,
  ⟨4047324,4297659⟩,
  ⟨4047236,4297575⟩,
  ⟨4047147,4297491⟩,
  ⟨4047058,4297407⟩,
  ⟨4046969,4297323⟩,
  ⟨4046881,4297239⟩
]

theorem screenB531900Block05248_05280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05248 screenB531900Boundary05280 screenB531900Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5248 screenB531900Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05280_05312 : List CellEndpoint := [
  ⟨4046792,4297155⟩,
  ⟨4046703,4297071⟩,
  ⟨4046615,4296987⟩,
  ⟨4046526,4296903⟩,
  ⟨4046437,4296819⟩,
  ⟨4046349,4296735⟩,
  ⟨4046260,4296651⟩,
  ⟨4046171,4296567⟩,
  ⟨4046083,4296484⟩,
  ⟨4045994,4296400⟩,
  ⟨4045906,4296316⟩,
  ⟨4045817,4296232⟩,
  ⟨4045728,4296148⟩,
  ⟨4045640,4296064⟩,
  ⟨4045551,4295980⟩,
  ⟨4045463,4295897⟩,
  ⟨4045374,4295813⟩,
  ⟨4045286,4295729⟩,
  ⟨4045198,4295645⟩,
  ⟨4045109,4295562⟩,
  ⟨4045021,4295478⟩,
  ⟨4044932,4295394⟩,
  ⟨4044844,4295311⟩,
  ⟨4044756,4295227⟩,
  ⟨4044667,4295143⟩,
  ⟨4044579,4295060⟩,
  ⟨4044491,4294976⟩,
  ⟨4044402,4294892⟩,
  ⟨4044314,4294809⟩,
  ⟨4044226,4294725⟩,
  ⟨4044137,4294642⟩,
  ⟨4044049,4294558⟩
]

theorem screenB531900Block05280_05312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05280 screenB531900Boundary05312 screenB531900Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5280 screenB531900Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05312_05344 : List CellEndpoint := [
  ⟨4043961,4294475⟩,
  ⟨4043873,4294391⟩,
  ⟨4043784,4294307⟩,
  ⟨4043696,4294224⟩,
  ⟨4043608,4294140⟩,
  ⟨4043520,4294057⟩,
  ⟨4043432,4293974⟩,
  ⟨4043344,4293890⟩,
  ⟨4043255,4293807⟩,
  ⟨4043167,4293723⟩,
  ⟨4043079,4293640⟩,
  ⟨4042991,4293556⟩,
  ⟨4042903,4293473⟩,
  ⟨4042815,4293390⟩,
  ⟨4042727,4293306⟩,
  ⟨4042639,4293223⟩,
  ⟨4042551,4293140⟩,
  ⟨4042463,4293056⟩,
  ⟨4042375,4292973⟩,
  ⟨4042287,4292890⟩,
  ⟨4042199,4292807⟩,
  ⟨4042111,4292723⟩,
  ⟨4042023,4292640⟩,
  ⟨4041935,4292557⟩,
  ⟨4041848,4292474⟩,
  ⟨4041760,4292391⟩,
  ⟨4041672,4292307⟩,
  ⟨4041584,4292224⟩,
  ⟨4041496,4292141⟩,
  ⟨4041408,4292058⟩,
  ⟨4041321,4291975⟩,
  ⟨4041233,4291892⟩
]

theorem screenB531900Block05312_05344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05312 screenB531900Boundary05344 screenB531900Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5312 screenB531900Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05344_05376 : List CellEndpoint := [
  ⟨4041145,4291809⟩,
  ⟨4041057,4291726⟩,
  ⟨4040970,4291642⟩,
  ⟨4040882,4291559⟩,
  ⟨4040794,4291476⟩,
  ⟨4040706,4291393⟩,
  ⟨4040619,4291310⟩,
  ⟨4040531,4291227⟩,
  ⟨4040443,4291144⟩,
  ⟨4040356,4291061⟩,
  ⟨4040268,4290978⟩,
  ⟨4040181,4290896⟩,
  ⟨4040093,4290813⟩,
  ⟨4040005,4290730⟩,
  ⟨4039918,4290647⟩,
  ⟨4039830,4290564⟩,
  ⟨4039743,4290481⟩,
  ⟨4039655,4290398⟩,
  ⟨4039568,4290315⟩,
  ⟨4039480,4290233⟩,
  ⟨4039393,4290150⟩,
  ⟨4039305,4290067⟩,
  ⟨4039218,4289984⟩,
  ⟨4039130,4289901⟩,
  ⟨4039043,4289819⟩,
  ⟨4038956,4289736⟩,
  ⟨4038868,4289653⟩,
  ⟨4038781,4289570⟩,
  ⟨4038693,4289488⟩,
  ⟨4038606,4289405⟩,
  ⟨4038519,4289322⟩,
  ⟨4038431,4289240⟩
]

theorem screenB531900Block05344_05376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05344 screenB531900Boundary05376 screenB531900Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5344 screenB531900Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05376_05408 : List CellEndpoint := [
  ⟨4038344,4289157⟩,
  ⟨4038257,4289074⟩,
  ⟨4038170,4288992⟩,
  ⟨4038082,4288909⟩,
  ⟨4037995,4288827⟩,
  ⟨4037908,4288744⟩,
  ⟨4037821,4288662⟩,
  ⟨4037733,4288579⟩,
  ⟨4037646,4288496⟩,
  ⟨4037559,4288414⟩,
  ⟨4037472,4288331⟩,
  ⟨4037385,4288249⟩,
  ⟨4037298,4288166⟩,
  ⟨4037210,4288084⟩,
  ⟨4037123,4288002⟩,
  ⟨4037036,4287919⟩,
  ⟨4036949,4287837⟩,
  ⟨4036862,4287754⟩,
  ⟨4036775,4287672⟩,
  ⟨4036688,4287590⟩,
  ⟨4036601,4287507⟩,
  ⟨4036514,4287425⟩,
  ⟨4036427,4287342⟩,
  ⟨4036340,4287260⟩,
  ⟨4036253,4287178⟩,
  ⟨4036166,4287096⟩,
  ⟨4036079,4287013⟩,
  ⟨4035992,4286931⟩,
  ⟨4035906,4286849⟩,
  ⟨4035819,4286767⟩,
  ⟨4035732,4286684⟩,
  ⟨4035645,4286602⟩
]

theorem screenB531900Block05376_05408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05376 screenB531900Boundary05408 screenB531900Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5376 screenB531900Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05408_05440 : List CellEndpoint := [
  ⟨4035558,4286520⟩,
  ⟨4035471,4286438⟩,
  ⟨4035384,4286356⟩,
  ⟨4035298,4286273⟩,
  ⟨4035211,4286191⟩,
  ⟨4035124,4286109⟩,
  ⟨4035037,4286027⟩,
  ⟨4034951,4285945⟩,
  ⟨4034864,4285863⟩,
  ⟨4034777,4285781⟩,
  ⟨4034690,4285699⟩,
  ⟨4034604,4285617⟩,
  ⟨4034517,4285535⟩,
  ⟨4034430,4285453⟩,
  ⟨4034344,4285371⟩,
  ⟨4034257,4285289⟩,
  ⟨4034171,4285207⟩,
  ⟨4034084,4285125⟩,
  ⟨4033997,4285043⟩,
  ⟨4033911,4284961⟩,
  ⟨4033824,4284879⟩,
  ⟨4033738,4284797⟩,
  ⟨4033651,4284715⟩,
  ⟨4033565,4284633⟩,
  ⟨4033478,4284551⟩,
  ⟨4033392,4284469⟩,
  ⟨4033305,4284387⟩,
  ⟨4033219,4284306⟩,
  ⟨4033132,4284224⟩,
  ⟨4033046,4284142⟩,
  ⟨4032960,4284060⟩,
  ⟨4032873,4283978⟩
]

theorem screenB531900Block05408_05440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05408 screenB531900Boundary05440 screenB531900Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5408 screenB531900Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05440_05472 : List CellEndpoint := [
  ⟨4032787,4283897⟩,
  ⟨4032700,4283815⟩,
  ⟨4032614,4283733⟩,
  ⟨4032528,4283652⟩,
  ⟨4032441,4283570⟩,
  ⟨4032355,4283488⟩,
  ⟨4032269,4283406⟩,
  ⟨4032182,4283325⟩,
  ⟨4032096,4283243⟩,
  ⟨4032010,4283161⟩,
  ⟨4031924,4283080⟩,
  ⟨4031837,4282998⟩,
  ⟨4031751,4282917⟩,
  ⟨4031665,4282835⟩,
  ⟨4031579,4282753⟩,
  ⟨4031493,4282672⟩,
  ⟨4031406,4282590⟩,
  ⟨4031320,4282509⟩,
  ⟨4031234,4282427⟩,
  ⟨4031148,4282346⟩,
  ⟨4031062,4282264⟩,
  ⟨4030976,4282183⟩,
  ⟨4030890,4282101⟩,
  ⟨4030804,4282020⟩,
  ⟨4030718,4281939⟩,
  ⟨4030632,4281857⟩,
  ⟨4030546,4281776⟩,
  ⟨4030460,4281694⟩,
  ⟨4030374,4281613⟩,
  ⟨4030288,4281532⟩,
  ⟨4030202,4281450⟩,
  ⟨4030116,4281369⟩
]

theorem screenB531900Block05440_05472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05440 screenB531900Boundary05472 screenB531900Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5440 screenB531900Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05472_05504 : List CellEndpoint := [
  ⟨4030030,4281287⟩,
  ⟨4029944,4281206⟩,
  ⟨4029858,4281125⟩,
  ⟨4029772,4281044⟩,
  ⟨4029686,4280962⟩,
  ⟨4029600,4280881⟩,
  ⟨4029515,4280800⟩,
  ⟨4029429,4280719⟩,
  ⟨4029343,4280637⟩,
  ⟨4029257,4280556⟩,
  ⟨4029171,4280475⟩,
  ⟨4029085,4280394⟩,
  ⟨4029000,4280313⟩,
  ⟨4028914,4280231⟩,
  ⟨4028828,4280150⟩,
  ⟨4028742,4280069⟩,
  ⟨4028657,4279988⟩,
  ⟨4028571,4279907⟩,
  ⟨4028485,4279826⟩,
  ⟨4028400,4279745⟩,
  ⟨4028314,4279664⟩,
  ⟨4028228,4279583⟩,
  ⟨4028143,4279502⟩,
  ⟨4028057,4279421⟩,
  ⟨4027972,4279340⟩,
  ⟨4027886,4279259⟩,
  ⟨4027800,4279178⟩,
  ⟨4027715,4279097⟩,
  ⟨4027629,4279016⟩,
  ⟨4027544,4278935⟩,
  ⟨4027458,4278854⟩,
  ⟨4027373,4278773⟩
]

theorem screenB531900Block05472_05504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05472 screenB531900Boundary05504 screenB531900Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5472 screenB531900Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05504_05536 : List CellEndpoint := [
  ⟨4027287,4278692⟩,
  ⟨4027202,4278611⟩,
  ⟨4027116,4278530⟩,
  ⟨4027031,4278449⟩,
  ⟨4026945,4278369⟩,
  ⟨4026860,4278288⟩,
  ⟨4026775,4278207⟩,
  ⟨4026689,4278126⟩,
  ⟨4026604,4278045⟩,
  ⟨4026519,4277965⟩,
  ⟨4026433,4277884⟩,
  ⟨4026348,4277803⟩,
  ⟨4026263,4277722⟩,
  ⟨4026177,4277642⟩,
  ⟨4026092,4277561⟩,
  ⟨4026007,4277480⟩,
  ⟨4025921,4277399⟩,
  ⟨4025836,4277319⟩,
  ⟨4025751,4277238⟩,
  ⟨4025666,4277157⟩,
  ⟨4025580,4277077⟩,
  ⟨4025495,4276996⟩,
  ⟨4025410,4276916⟩,
  ⟨4025325,4276835⟩,
  ⟨4025240,4276754⟩,
  ⟨4025155,4276674⟩,
  ⟨4025069,4276593⟩,
  ⟨4024984,4276513⟩,
  ⟨4024899,4276432⟩,
  ⟨4024814,4276352⟩,
  ⟨4024729,4276271⟩,
  ⟨4024644,4276191⟩
]

theorem screenB531900Block05504_05536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05504 screenB531900Boundary05536 screenB531900Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5504 screenB531900Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05536_05568 : List CellEndpoint := [
  ⟨4024559,4276110⟩,
  ⟨4024474,4276030⟩,
  ⟨4024389,4275949⟩,
  ⟨4024304,4275869⟩,
  ⟨4024219,4275788⟩,
  ⟨4024134,4275708⟩,
  ⟨4024049,4275628⟩,
  ⟨4023964,4275547⟩,
  ⟨4023879,4275467⟩,
  ⟨4023794,4275387⟩,
  ⟨4023709,4275306⟩,
  ⟨4023624,4275226⟩,
  ⟨4023539,4275146⟩,
  ⟨4023455,4275065⟩,
  ⟨4023370,4274985⟩,
  ⟨4023285,4274905⟩,
  ⟨4023200,4274824⟩,
  ⟨4023115,4274744⟩,
  ⟨4023030,4274664⟩,
  ⟨4022946,4274584⟩,
  ⟨4022861,4274503⟩,
  ⟨4022776,4274423⟩,
  ⟨4022691,4274343⟩,
  ⟨4022607,4274263⟩,
  ⟨4022522,4274183⟩,
  ⟨4022437,4274103⟩,
  ⟨4022352,4274022⟩,
  ⟨4022268,4273942⟩,
  ⟨4022183,4273862⟩,
  ⟨4022098,4273782⟩,
  ⟨4022014,4273702⟩,
  ⟨4021929,4273622⟩
]

theorem screenB531900Block05536_05568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05536 screenB531900Boundary05568 screenB531900Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5536 screenB531900Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05568_05600 : List CellEndpoint := [
  ⟨4021845,4273542⟩,
  ⟨4021760,4273462⟩,
  ⟨4021675,4273382⟩,
  ⟨4021591,4273302⟩,
  ⟨4021506,4273222⟩,
  ⟨4021422,4273142⟩,
  ⟨4021337,4273062⟩,
  ⟨4021253,4272982⟩,
  ⟨4021168,4272902⟩,
  ⟨4021084,4272822⟩,
  ⟨4020999,4272742⟩,
  ⟨4020915,4272662⟩,
  ⟨4020830,4272582⟩,
  ⟨4020746,4272502⟩,
  ⟨4020661,4272422⟩,
  ⟨4020577,4272343⟩,
  ⟨4020493,4272263⟩,
  ⟨4020408,4272183⟩,
  ⟨4020324,4272103⟩,
  ⟨4020239,4272023⟩,
  ⟨4020155,4271943⟩,
  ⟨4020071,4271864⟩,
  ⟨4019986,4271784⟩,
  ⟨4019902,4271704⟩,
  ⟨4019818,4271624⟩,
  ⟨4019734,4271545⟩,
  ⟨4019649,4271465⟩,
  ⟨4019565,4271385⟩,
  ⟨4019481,4271305⟩,
  ⟨4019397,4271226⟩,
  ⟨4019312,4271146⟩,
  ⟨4019228,4271066⟩
]

theorem screenB531900Block05568_05600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05568 screenB531900Boundary05600 screenB531900Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5568 screenB531900Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05600_05632 : List CellEndpoint := [
  ⟨4019144,4270987⟩,
  ⟨4019060,4270907⟩,
  ⟨4018976,4270828⟩,
  ⟨4018892,4270748⟩,
  ⟨4018807,4270668⟩,
  ⟨4018723,4270589⟩,
  ⟨4018639,4270509⟩,
  ⟨4018555,4270430⟩,
  ⟨4018471,4270350⟩,
  ⟨4018387,4270271⟩,
  ⟨4018303,4270191⟩,
  ⟨4018219,4270112⟩,
  ⟨4018135,4270032⟩,
  ⟨4018051,4269953⟩,
  ⟨4017967,4269873⟩,
  ⟨4017883,4269794⟩,
  ⟨4017799,4269714⟩,
  ⟨4017715,4269635⟩,
  ⟨4017631,4269555⟩,
  ⟨4017547,4269476⟩,
  ⟨4017463,4269397⟩,
  ⟨4017379,4269317⟩,
  ⟨4017295,4269238⟩,
  ⟨4017212,4269159⟩,
  ⟨4017128,4269079⟩,
  ⟨4017044,4269000⟩,
  ⟨4016960,4268921⟩,
  ⟨4016876,4268841⟩,
  ⟨4016792,4268762⟩,
  ⟨4016709,4268683⟩,
  ⟨4016625,4268603⟩,
  ⟨4016541,4268524⟩
]

theorem screenB531900Block05600_05632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05600 screenB531900Boundary05632 screenB531900Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5600 screenB531900Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05632_05664 : List CellEndpoint := [
  ⟨4016457,4268445⟩,
  ⟨4016374,4268366⟩,
  ⟨4016290,4268287⟩,
  ⟨4016206,4268207⟩,
  ⟨4016122,4268128⟩,
  ⟨4016039,4268049⟩,
  ⟨4015955,4267970⟩,
  ⟨4015871,4267891⟩,
  ⟨4015788,4267812⟩,
  ⟨4015704,4267732⟩,
  ⟨4015620,4267653⟩,
  ⟨4015537,4267574⟩,
  ⟨4015453,4267495⟩,
  ⟨4015370,4267416⟩,
  ⟨4015286,4267337⟩,
  ⟨4015202,4267258⟩,
  ⟨4015119,4267179⟩,
  ⟨4015035,4267100⟩,
  ⟨4014952,4267021⟩,
  ⟨4014868,4266942⟩,
  ⟨4014785,4266863⟩,
  ⟨4014701,4266784⟩,
  ⟨4014618,4266705⟩,
  ⟨4014534,4266626⟩,
  ⟨4014451,4266547⟩,
  ⟨4014368,4266468⟩,
  ⟨4014284,4266389⟩,
  ⟨4014201,4266310⟩,
  ⟨4014117,4266232⟩,
  ⟨4014034,4266153⟩,
  ⟨4013951,4266074⟩,
  ⟨4013867,4265995⟩
]

theorem screenB531900Block05632_05664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05632 screenB531900Boundary05664 screenB531900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5632 screenB531900Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05664_05696 : List CellEndpoint := [
  ⟨4013784,4265916⟩,
  ⟨4013701,4265837⟩,
  ⟨4013617,4265759⟩,
  ⟨4013534,4265680⟩,
  ⟨4013451,4265601⟩,
  ⟨4013367,4265522⟩,
  ⟨4013284,4265443⟩,
  ⟨4013201,4265365⟩,
  ⟨4013118,4265286⟩,
  ⟨4013035,4265207⟩,
  ⟨4012951,4265129⟩,
  ⟨4012868,4265050⟩,
  ⟨4012785,4264971⟩,
  ⟨4012702,4264893⟩,
  ⟨4012619,4264814⟩,
  ⟨4012536,4264735⟩,
  ⟨4012452,4264657⟩,
  ⟨4012369,4264578⟩,
  ⟨4012286,4264499⟩,
  ⟨4012203,4264421⟩,
  ⟨4012120,4264342⟩,
  ⟨4012037,4264264⟩,
  ⟨4011954,4264185⟩,
  ⟨4011871,4264107⟩,
  ⟨4011788,4264028⟩,
  ⟨4011705,4263949⟩,
  ⟨4011622,4263871⟩,
  ⟨4011539,4263792⟩,
  ⟨4011456,4263714⟩,
  ⟨4011373,4263636⟩,
  ⟨4011290,4263557⟩,
  ⟨4011207,4263479⟩
]

theorem screenB531900Block05664_05696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05664 screenB531900Boundary05696 screenB531900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5664 screenB531900Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05696_05728 : List CellEndpoint := [
  ⟨4011124,4263400⟩,
  ⟨4011041,4263322⟩,
  ⟨4010958,4263243⟩,
  ⟨4010875,4263165⟩,
  ⟨4010793,4263087⟩,
  ⟨4010710,4263008⟩,
  ⟨4010627,4262930⟩,
  ⟨4010544,4262852⟩,
  ⟨4010461,4262773⟩,
  ⟨4010378,4262695⟩,
  ⟨4010296,4262617⟩,
  ⟨4010213,4262538⟩,
  ⟨4010130,4262460⟩,
  ⟨4010047,4262382⟩,
  ⟨4009965,4262304⟩,
  ⟨4009882,4262225⟩,
  ⟨4009799,4262147⟩,
  ⟨4009716,4262069⟩,
  ⟨4009634,4261991⟩,
  ⟨4009551,4261912⟩,
  ⟨4009468,4261834⟩,
  ⟨4009386,4261756⟩,
  ⟨4009303,4261678⟩,
  ⟨4009221,4261600⟩,
  ⟨4009138,4261522⟩,
  ⟨4009055,4261444⟩,
  ⟨4008973,4261365⟩,
  ⟨4008890,4261287⟩,
  ⟨4008808,4261209⟩,
  ⟨4008725,4261131⟩,
  ⟨4008643,4261053⟩,
  ⟨4008560,4260975⟩
]

theorem screenB531900Block05696_05728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05696 screenB531900Boundary05728 screenB531900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5696 screenB531900Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05728_05760 : List CellEndpoint := [
  ⟨4008478,4260897⟩,
  ⟨4008395,4260819⟩,
  ⟨4008313,4260741⟩,
  ⟨4008230,4260663⟩,
  ⟨4008148,4260585⟩,
  ⟨4008065,4260507⟩,
  ⟨4007983,4260429⟩,
  ⟨4007900,4260351⟩,
  ⟨4007818,4260273⟩,
  ⟨4007736,4260195⟩,
  ⟨4007653,4260117⟩,
  ⟨4007571,4260039⟩,
  ⟨4007488,4259962⟩,
  ⟨4007406,4259884⟩,
  ⟨4007324,4259806⟩,
  ⟨4007241,4259728⟩,
  ⟨4007159,4259650⟩,
  ⟨4007077,4259572⟩,
  ⟨4006995,4259495⟩,
  ⟨4006912,4259417⟩,
  ⟨4006830,4259339⟩,
  ⟨4006748,4259261⟩,
  ⟨4006666,4259183⟩,
  ⟨4006583,4259106⟩,
  ⟨4006501,4259028⟩,
  ⟨4006419,4258950⟩,
  ⟨4006337,4258873⟩,
  ⟨4006255,4258795⟩,
  ⟨4006172,4258717⟩,
  ⟨4006090,4258639⟩,
  ⟨4006008,4258562⟩,
  ⟨4005926,4258484⟩
]

theorem screenB531900Block05728_05760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05728 screenB531900Boundary05760 screenB531900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5728 screenB531900Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05760_05792 : List CellEndpoint := [
  ⟨4005844,4258406⟩,
  ⟨4005762,4258329⟩,
  ⟨4005680,4258251⟩,
  ⟨4005598,4258174⟩,
  ⟨4005516,4258096⟩,
  ⟨4005434,4258018⟩,
  ⟨4005352,4257941⟩,
  ⟨4005270,4257863⟩,
  ⟨4005188,4257786⟩,
  ⟨4005106,4257708⟩,
  ⟨4005024,4257631⟩,
  ⟨4004942,4257553⟩,
  ⟨4004860,4257476⟩,
  ⟨4004778,4257398⟩,
  ⟨4004696,4257321⟩,
  ⟨4004614,4257243⟩,
  ⟨4004532,4257166⟩,
  ⟨4004450,4257088⟩,
  ⟨4004368,4257011⟩,
  ⟨4004287,4256934⟩,
  ⟨4004205,4256856⟩,
  ⟨4004123,4256779⟩,
  ⟨4004041,4256701⟩,
  ⟨4003959,4256624⟩,
  ⟨4003877,4256547⟩,
  ⟨4003796,4256469⟩,
  ⟨4003714,4256392⟩,
  ⟨4003632,4256315⟩,
  ⟨4003550,4256237⟩,
  ⟨4003469,4256160⟩,
  ⟨4003387,4256083⟩,
  ⟨4003305,4256006⟩
]

theorem screenB531900Block05760_05792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05760 screenB531900Boundary05792 screenB531900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5760 screenB531900Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05792_05824 : List CellEndpoint := [
  ⟨4003223,4255928⟩,
  ⟨4003142,4255851⟩,
  ⟨4003060,4255774⟩,
  ⟨4002978,4255697⟩,
  ⟨4002897,4255619⟩,
  ⟨4002815,4255542⟩,
  ⟨4002734,4255465⟩,
  ⟨4002652,4255388⟩,
  ⟨4002570,4255311⟩,
  ⟨4002489,4255234⟩,
  ⟨4002407,4255157⟩,
  ⟨4002326,4255079⟩,
  ⟨4002244,4255002⟩,
  ⟨4002163,4254925⟩,
  ⟨4002081,4254848⟩,
  ⟨4002000,4254771⟩,
  ⟨4001918,4254694⟩,
  ⟨4001837,4254617⟩,
  ⟨4001755,4254540⟩,
  ⟨4001674,4254463⟩,
  ⟨4001592,4254386⟩,
  ⟨4001511,4254309⟩,
  ⟨4001429,4254232⟩,
  ⟨4001348,4254155⟩,
  ⟨4001267,4254078⟩,
  ⟨4001185,4254001⟩,
  ⟨4001104,4253924⟩,
  ⟨4001022,4253847⟩,
  ⟨4000941,4253770⟩,
  ⟨4000860,4253693⟩,
  ⟨4000778,4253616⟩,
  ⟨4000697,4253540⟩
]

theorem screenB531900Block05792_05824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05792 screenB531900Boundary05824 screenB531900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5792 screenB531900Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05824_05856 : List CellEndpoint := [
  ⟨4000616,4253463⟩,
  ⟨4000535,4253386⟩,
  ⟨4000453,4253309⟩,
  ⟨4000372,4253232⟩,
  ⟨4000291,4253155⟩,
  ⟨4000210,4253078⟩,
  ⟨4000128,4253002⟩,
  ⟨4000047,4252925⟩,
  ⟨3999966,4252848⟩,
  ⟨3999885,4252771⟩,
  ⟨3999804,4252695⟩,
  ⟨3999722,4252618⟩,
  ⟨3999641,4252541⟩,
  ⟨3999560,4252464⟩,
  ⟨3999479,4252388⟩,
  ⟨3999398,4252311⟩,
  ⟨3999317,4252234⟩,
  ⟨3999236,4252158⟩,
  ⟨3999155,4252081⟩,
  ⟨3999074,4252004⟩,
  ⟨3998992,4251928⟩,
  ⟨3998911,4251851⟩,
  ⟨3998830,4251775⟩,
  ⟨3998749,4251698⟩,
  ⟨3998668,4251621⟩,
  ⟨3998587,4251545⟩,
  ⟨3998506,4251468⟩,
  ⟨3998425,4251392⟩,
  ⟨3998344,4251315⟩,
  ⟨3998264,4251239⟩,
  ⟨3998183,4251162⟩,
  ⟨3998102,4251086⟩
]

theorem screenB531900Block05824_05856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05824 screenB531900Boundary05856 screenB531900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5824 screenB531900Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05856_05888 : List CellEndpoint := [
  ⟨3998021,4251009⟩,
  ⟨3997940,4250933⟩,
  ⟨3997859,4250856⟩,
  ⟨3997778,4250780⟩,
  ⟨3997697,4250703⟩,
  ⟨3997616,4250627⟩,
  ⟨3997536,4250550⟩,
  ⟨3997455,4250474⟩,
  ⟨3997374,4250398⟩,
  ⟨3997293,4250321⟩,
  ⟨3997212,4250245⟩,
  ⟨3997132,4250169⟩,
  ⟨3997051,4250092⟩,
  ⟨3996970,4250016⟩,
  ⟨3996889,4249940⟩,
  ⟨3996809,4249863⟩,
  ⟨3996728,4249787⟩,
  ⟨3996647,4249711⟩,
  ⟨3996567,4249634⟩,
  ⟨3996486,4249558⟩,
  ⟨3996405,4249482⟩,
  ⟨3996325,4249406⟩,
  ⟨3996244,4249329⟩,
  ⟨3996163,4249253⟩,
  ⟨3996083,4249177⟩,
  ⟨3996002,4249101⟩,
  ⟨3995922,4249025⟩,
  ⟨3995841,4248948⟩,
  ⟨3995760,4248872⟩,
  ⟨3995680,4248796⟩,
  ⟨3995599,4248720⟩,
  ⟨3995519,4248644⟩
]

theorem screenB531900Block05856_05888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05856 screenB531900Boundary05888 screenB531900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5856 screenB531900Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05888_05920 : List CellEndpoint := [
  ⟨3995438,4248568⟩,
  ⟨3995358,4248492⟩,
  ⟨3995277,4248416⟩,
  ⟨3995197,4248339⟩,
  ⟨3995116,4248263⟩,
  ⟨3995036,4248187⟩,
  ⟨3994955,4248111⟩,
  ⟨3994875,4248035⟩,
  ⟨3994795,4247959⟩,
  ⟨3994714,4247883⟩,
  ⟨3994634,4247807⟩,
  ⟨3994553,4247731⟩,
  ⟨3994473,4247655⟩,
  ⟨3994393,4247579⟩,
  ⟨3994312,4247503⟩,
  ⟨3994232,4247427⟩,
  ⟨3994152,4247351⟩,
  ⟨3994071,4247276⟩,
  ⟨3993991,4247200⟩,
  ⟨3993911,4247124⟩,
  ⟨3993831,4247048⟩,
  ⟨3993750,4246972⟩,
  ⟨3993670,4246896⟩,
  ⟨3993590,4246820⟩,
  ⟨3993510,4246744⟩,
  ⟨3993429,4246669⟩,
  ⟨3993349,4246593⟩,
  ⟨3993269,4246517⟩,
  ⟨3993189,4246441⟩,
  ⟨3993109,4246365⟩,
  ⟨3993029,4246290⟩,
  ⟨3992948,4246214⟩
]

theorem screenB531900Block05888_05920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05888 screenB531900Boundary05920 screenB531900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5888 screenB531900Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05920_05952 : List CellEndpoint := [
  ⟨3992868,4246138⟩,
  ⟨3992788,4246062⟩,
  ⟨3992708,4245987⟩,
  ⟨3992628,4245911⟩,
  ⟨3992548,4245835⟩,
  ⟨3992468,4245760⟩,
  ⟨3992388,4245684⟩,
  ⟨3992308,4245608⟩,
  ⟨3992228,4245533⟩,
  ⟨3992148,4245457⟩,
  ⟨3992068,4245381⟩,
  ⟨3991988,4245306⟩,
  ⟨3991908,4245230⟩,
  ⟨3991828,4245155⟩,
  ⟨3991748,4245079⟩,
  ⟨3991668,4245003⟩,
  ⟨3991588,4244928⟩,
  ⟨3991508,4244852⟩,
  ⟨3991428,4244777⟩,
  ⟨3991348,4244701⟩,
  ⟨3991268,4244626⟩,
  ⟨3991188,4244550⟩,
  ⟨3991109,4244475⟩,
  ⟨3991029,4244399⟩,
  ⟨3990949,4244324⟩,
  ⟨3990869,4244248⟩,
  ⟨3990789,4244173⟩,
  ⟨3990709,4244098⟩,
  ⟨3990630,4244022⟩,
  ⟨3990550,4243947⟩,
  ⟨3990470,4243871⟩,
  ⟨3990390,4243796⟩
]

theorem screenB531900Block05920_05952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05920 screenB531900Boundary05952 screenB531900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5920 screenB531900Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05952_05984 : List CellEndpoint := [
  ⟨3990311,4243721⟩,
  ⟨3990231,4243645⟩,
  ⟨3990151,4243570⟩,
  ⟨3990071,4243495⟩,
  ⟨3989992,4243419⟩,
  ⟨3989912,4243344⟩,
  ⟨3989832,4243269⟩,
  ⟨3989753,4243193⟩,
  ⟨3989673,4243118⟩,
  ⟨3989593,4243043⟩,
  ⟨3989514,4242967⟩,
  ⟨3989434,4242892⟩,
  ⟨3989355,4242817⟩,
  ⟨3989275,4242742⟩,
  ⟨3989195,4242667⟩,
  ⟨3989116,4242591⟩,
  ⟨3989036,4242516⟩,
  ⟨3988957,4242441⟩,
  ⟨3988877,4242366⟩,
  ⟨3988798,4242291⟩,
  ⟨3988718,4242216⟩,
  ⟨3988639,4242140⟩,
  ⟨3988559,4242065⟩,
  ⟨3988480,4241990⟩,
  ⟨3988400,4241915⟩,
  ⟨3988321,4241840⟩,
  ⟨3988241,4241765⟩,
  ⟨3988162,4241690⟩,
  ⟨3988082,4241615⟩,
  ⟨3988003,4241540⟩,
  ⟨3987924,4241465⟩,
  ⟨3987844,4241390⟩
]

theorem screenB531900Block05952_05984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05952 screenB531900Boundary05984 screenB531900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5952 screenB531900Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05984_06016 : List CellEndpoint := [
  ⟨3987765,4241315⟩,
  ⟨3987686,4241240⟩,
  ⟨3987606,4241165⟩,
  ⟨3987527,4241090⟩,
  ⟨3987448,4241015⟩,
  ⟨3987368,4240940⟩,
  ⟨3987289,4240865⟩,
  ⟨3987210,4240790⟩,
  ⟨3987130,4240715⟩,
  ⟨3987051,4240640⟩,
  ⟨3986972,4240565⟩,
  ⟨3986893,4240490⟩,
  ⟨3986813,4240415⟩,
  ⟨3986734,4240341⟩,
  ⟨3986655,4240266⟩,
  ⟨3986576,4240191⟩,
  ⟨3986497,4240116⟩,
  ⟨3986418,4240041⟩,
  ⟨3986338,4239966⟩,
  ⟨3986259,4239892⟩,
  ⟨3986180,4239817⟩,
  ⟨3986101,4239742⟩,
  ⟨3986022,4239667⟩,
  ⟨3985943,4239593⟩,
  ⟨3985864,4239518⟩,
  ⟨3985785,4239443⟩,
  ⟨3985706,4239368⟩,
  ⟨3985627,4239294⟩,
  ⟨3985547,4239219⟩,
  ⟨3985468,4239144⟩,
  ⟨3985389,4239070⟩,
  ⟨3985310,4238995⟩
]

theorem screenB531900Block05984_06016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05984 screenB531900Boundary06016 screenB531900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 5984 screenB531900Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06016_06048 : List CellEndpoint := [
  ⟨3985231,4238920⟩,
  ⟨3985152,4238846⟩,
  ⟨3985073,4238771⟩,
  ⟨3984995,4238696⟩,
  ⟨3984916,4238622⟩,
  ⟨3984837,4238547⟩,
  ⟨3984758,4238473⟩,
  ⟨3984679,4238398⟩,
  ⟨3984600,4238324⟩,
  ⟨3984521,4238249⟩,
  ⟨3984442,4238175⟩,
  ⟨3984363,4238100⟩,
  ⟨3984284,4238025⟩,
  ⟨3984206,4237951⟩,
  ⟨3984127,4237876⟩,
  ⟨3984048,4237802⟩,
  ⟨3983969,4237728⟩,
  ⟨3983890,4237653⟩,
  ⟨3983812,4237579⟩,
  ⟨3983733,4237504⟩,
  ⟨3983654,4237430⟩,
  ⟨3983575,4237355⟩,
  ⟨3983497,4237281⟩,
  ⟨3983418,4237207⟩,
  ⟨3983339,4237132⟩,
  ⟨3983260,4237058⟩,
  ⟨3983182,4236983⟩,
  ⟨3983103,4236909⟩,
  ⟨3983024,4236835⟩,
  ⟨3982946,4236760⟩,
  ⟨3982867,4236686⟩,
  ⟨3982788,4236612⟩
]

theorem screenB531900Block06016_06048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06016 screenB531900Boundary06048 screenB531900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6016 screenB531900Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06048_06080 : List CellEndpoint := [
  ⟨3982710,4236538⟩,
  ⟨3982631,4236463⟩,
  ⟨3982553,4236389⟩,
  ⟨3982474,4236315⟩,
  ⟨3982395,4236240⟩,
  ⟨3982317,4236166⟩,
  ⟨3982238,4236092⟩,
  ⟨3982160,4236018⟩,
  ⟨3982081,4235944⟩,
  ⟨3982003,4235869⟩,
  ⟨3981924,4235795⟩,
  ⟨3981846,4235721⟩,
  ⟨3981767,4235647⟩,
  ⟨3981689,4235573⟩,
  ⟨3981610,4235499⟩,
  ⟨3981532,4235425⟩,
  ⟨3981453,4235350⟩,
  ⟨3981375,4235276⟩,
  ⟨3981297,4235202⟩,
  ⟨3981218,4235128⟩,
  ⟨3981140,4235054⟩,
  ⟨3981061,4234980⟩,
  ⟨3980983,4234906⟩,
  ⟨3980905,4234832⟩,
  ⟨3980826,4234758⟩,
  ⟨3980748,4234684⟩,
  ⟨3980670,4234610⟩,
  ⟨3980591,4234536⟩,
  ⟨3980513,4234462⟩,
  ⟨3980435,4234388⟩,
  ⟨3980356,4234314⟩,
  ⟨3980278,4234240⟩
]

theorem screenB531900Block06048_06080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06048 screenB531900Boundary06080 screenB531900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6048 screenB531900Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06080_06112 : List CellEndpoint := [
  ⟨3980200,4234166⟩,
  ⟨3980122,4234092⟩,
  ⟨3980043,4234018⟩,
  ⟨3979965,4233944⟩,
  ⟨3979887,4233870⟩,
  ⟨3979809,4233797⟩,
  ⟨3979731,4233723⟩,
  ⟨3979652,4233649⟩,
  ⟨3979574,4233575⟩,
  ⟨3979496,4233501⟩,
  ⟨3979418,4233427⟩,
  ⟨3979340,4233353⟩,
  ⟨3979262,4233280⟩,
  ⟨3979184,4233206⟩,
  ⟨3979106,4233132⟩,
  ⟨3979027,4233058⟩,
  ⟨3978949,4232985⟩,
  ⟨3978871,4232911⟩,
  ⟨3978793,4232837⟩,
  ⟨3978715,4232763⟩,
  ⟨3978637,4232690⟩,
  ⟨3978559,4232616⟩,
  ⟨3978481,4232542⟩,
  ⟨3978403,4232469⟩,
  ⟨3978325,4232395⟩,
  ⟨3978247,4232321⟩,
  ⟨3978169,4232248⟩,
  ⟨3978091,4232174⟩,
  ⟨3978013,4232100⟩,
  ⟨3977935,4232027⟩,
  ⟨3977858,4231953⟩,
  ⟨3977780,4231879⟩
]

theorem screenB531900Block06080_06112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06080 screenB531900Boundary06112 screenB531900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6080 screenB531900Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06112_06144 : List CellEndpoint := [
  ⟨3977702,4231806⟩,
  ⟨3977624,4231732⟩,
  ⟨3977546,4231659⟩,
  ⟨3977468,4231585⟩,
  ⟨3977390,4231512⟩,
  ⟨3977312,4231438⟩,
  ⟨3977235,4231365⟩,
  ⟨3977157,4231291⟩,
  ⟨3977079,4231218⟩,
  ⟨3977001,4231144⟩,
  ⟨3976923,4231071⟩,
  ⟨3976846,4230997⟩,
  ⟨3976768,4230924⟩,
  ⟨3976690,4230850⟩,
  ⟨3976612,4230777⟩,
  ⟨3976535,4230703⟩,
  ⟨3976457,4230630⟩,
  ⟨3976379,4230557⟩,
  ⟨3976302,4230483⟩,
  ⟨3976224,4230410⟩,
  ⟨3976146,4230336⟩,
  ⟨3976069,4230263⟩,
  ⟨3975991,4230190⟩,
  ⟨3975913,4230116⟩,
  ⟨3975836,4230043⟩,
  ⟨3975758,4229970⟩,
  ⟨3975680,4229896⟩,
  ⟨3975603,4229823⟩,
  ⟨3975525,4229750⟩,
  ⟨3975448,4229677⟩,
  ⟨3975370,4229603⟩,
  ⟨3975293,4229530⟩
]

theorem screenB531900Block06112_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06112 screenB531900Boundary06144 screenB531900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6112 screenB531900Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows05120_05184 : List CellEndpoint := screenB531900Rows05120_05152++screenB531900Rows05152_05184
theorem screenB531900Block05120_05184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary05184 screenB531900Rows05120_05184 :=
  screenB531900Block05120_05152.append screenB531900Block05152_05184

def screenB531900Rows05184_05248 : List CellEndpoint := screenB531900Rows05184_05216++screenB531900Rows05216_05248
theorem screenB531900Block05184_05248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05184 screenB531900Boundary05248 screenB531900Rows05184_05248 :=
  screenB531900Block05184_05216.append screenB531900Block05216_05248

def screenB531900Rows05120_05248 : List CellEndpoint := screenB531900Rows05120_05184++screenB531900Rows05184_05248
theorem screenB531900Block05120_05248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary05248 screenB531900Rows05120_05248 :=
  screenB531900Block05120_05184.append screenB531900Block05184_05248

def screenB531900Rows05248_05312 : List CellEndpoint := screenB531900Rows05248_05280++screenB531900Rows05280_05312
theorem screenB531900Block05248_05312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05248 screenB531900Boundary05312 screenB531900Rows05248_05312 :=
  screenB531900Block05248_05280.append screenB531900Block05280_05312

def screenB531900Rows05312_05376 : List CellEndpoint := screenB531900Rows05312_05344++screenB531900Rows05344_05376
theorem screenB531900Block05312_05376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05312 screenB531900Boundary05376 screenB531900Rows05312_05376 :=
  screenB531900Block05312_05344.append screenB531900Block05344_05376

def screenB531900Rows05248_05376 : List CellEndpoint := screenB531900Rows05248_05312++screenB531900Rows05312_05376
theorem screenB531900Block05248_05376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05248 screenB531900Boundary05376 screenB531900Rows05248_05376 :=
  screenB531900Block05248_05312.append screenB531900Block05312_05376

def screenB531900Rows05120_05376 : List CellEndpoint := screenB531900Rows05120_05248++screenB531900Rows05248_05376
theorem screenB531900Block05120_05376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary05376 screenB531900Rows05120_05376 :=
  screenB531900Block05120_05248.append screenB531900Block05248_05376

def screenB531900Rows05376_05440 : List CellEndpoint := screenB531900Rows05376_05408++screenB531900Rows05408_05440
theorem screenB531900Block05376_05440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05376 screenB531900Boundary05440 screenB531900Rows05376_05440 :=
  screenB531900Block05376_05408.append screenB531900Block05408_05440

def screenB531900Rows05440_05504 : List CellEndpoint := screenB531900Rows05440_05472++screenB531900Rows05472_05504
theorem screenB531900Block05440_05504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05440 screenB531900Boundary05504 screenB531900Rows05440_05504 :=
  screenB531900Block05440_05472.append screenB531900Block05472_05504

def screenB531900Rows05376_05504 : List CellEndpoint := screenB531900Rows05376_05440++screenB531900Rows05440_05504
theorem screenB531900Block05376_05504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05376 screenB531900Boundary05504 screenB531900Rows05376_05504 :=
  screenB531900Block05376_05440.append screenB531900Block05440_05504

def screenB531900Rows05504_05568 : List CellEndpoint := screenB531900Rows05504_05536++screenB531900Rows05536_05568
theorem screenB531900Block05504_05568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05504 screenB531900Boundary05568 screenB531900Rows05504_05568 :=
  screenB531900Block05504_05536.append screenB531900Block05536_05568

def screenB531900Rows05568_05632 : List CellEndpoint := screenB531900Rows05568_05600++screenB531900Rows05600_05632
theorem screenB531900Block05568_05632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05568 screenB531900Boundary05632 screenB531900Rows05568_05632 :=
  screenB531900Block05568_05600.append screenB531900Block05600_05632

def screenB531900Rows05504_05632 : List CellEndpoint := screenB531900Rows05504_05568++screenB531900Rows05568_05632
theorem screenB531900Block05504_05632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05504 screenB531900Boundary05632 screenB531900Rows05504_05632 :=
  screenB531900Block05504_05568.append screenB531900Block05568_05632

def screenB531900Rows05376_05632 : List CellEndpoint := screenB531900Rows05376_05504++screenB531900Rows05504_05632
theorem screenB531900Block05376_05632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05376 screenB531900Boundary05632 screenB531900Rows05376_05632 :=
  screenB531900Block05376_05504.append screenB531900Block05504_05632

def screenB531900Rows05120_05632 : List CellEndpoint := screenB531900Rows05120_05376++screenB531900Rows05376_05632
theorem screenB531900Block05120_05632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary05632 screenB531900Rows05120_05632 :=
  screenB531900Block05120_05376.append screenB531900Block05376_05632

def screenB531900Rows05632_05696 : List CellEndpoint := screenB531900Rows05632_05664++screenB531900Rows05664_05696
theorem screenB531900Block05632_05696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05632 screenB531900Boundary05696 screenB531900Rows05632_05696 :=
  screenB531900Block05632_05664.append screenB531900Block05664_05696

def screenB531900Rows05696_05760 : List CellEndpoint := screenB531900Rows05696_05728++screenB531900Rows05728_05760
theorem screenB531900Block05696_05760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05696 screenB531900Boundary05760 screenB531900Rows05696_05760 :=
  screenB531900Block05696_05728.append screenB531900Block05728_05760

def screenB531900Rows05632_05760 : List CellEndpoint := screenB531900Rows05632_05696++screenB531900Rows05696_05760
theorem screenB531900Block05632_05760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05632 screenB531900Boundary05760 screenB531900Rows05632_05760 :=
  screenB531900Block05632_05696.append screenB531900Block05696_05760

def screenB531900Rows05760_05824 : List CellEndpoint := screenB531900Rows05760_05792++screenB531900Rows05792_05824
theorem screenB531900Block05760_05824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05760 screenB531900Boundary05824 screenB531900Rows05760_05824 :=
  screenB531900Block05760_05792.append screenB531900Block05792_05824

def screenB531900Rows05824_05888 : List CellEndpoint := screenB531900Rows05824_05856++screenB531900Rows05856_05888
theorem screenB531900Block05824_05888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05824 screenB531900Boundary05888 screenB531900Rows05824_05888 :=
  screenB531900Block05824_05856.append screenB531900Block05856_05888

def screenB531900Rows05760_05888 : List CellEndpoint := screenB531900Rows05760_05824++screenB531900Rows05824_05888
theorem screenB531900Block05760_05888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05760 screenB531900Boundary05888 screenB531900Rows05760_05888 :=
  screenB531900Block05760_05824.append screenB531900Block05824_05888

def screenB531900Rows05632_05888 : List CellEndpoint := screenB531900Rows05632_05760++screenB531900Rows05760_05888
theorem screenB531900Block05632_05888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05632 screenB531900Boundary05888 screenB531900Rows05632_05888 :=
  screenB531900Block05632_05760.append screenB531900Block05760_05888

def screenB531900Rows05888_05952 : List CellEndpoint := screenB531900Rows05888_05920++screenB531900Rows05920_05952
theorem screenB531900Block05888_05952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05888 screenB531900Boundary05952 screenB531900Rows05888_05952 :=
  screenB531900Block05888_05920.append screenB531900Block05920_05952

def screenB531900Rows05952_06016 : List CellEndpoint := screenB531900Rows05952_05984++screenB531900Rows05984_06016
theorem screenB531900Block05952_06016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05952 screenB531900Boundary06016 screenB531900Rows05952_06016 :=
  screenB531900Block05952_05984.append screenB531900Block05984_06016

def screenB531900Rows05888_06016 : List CellEndpoint := screenB531900Rows05888_05952++screenB531900Rows05952_06016
theorem screenB531900Block05888_06016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05888 screenB531900Boundary06016 screenB531900Rows05888_06016 :=
  screenB531900Block05888_05952.append screenB531900Block05952_06016

def screenB531900Rows06016_06080 : List CellEndpoint := screenB531900Rows06016_06048++screenB531900Rows06048_06080
theorem screenB531900Block06016_06080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06016 screenB531900Boundary06080 screenB531900Rows06016_06080 :=
  screenB531900Block06016_06048.append screenB531900Block06048_06080

def screenB531900Rows06080_06144 : List CellEndpoint := screenB531900Rows06080_06112++screenB531900Rows06112_06144
theorem screenB531900Block06080_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06080 screenB531900Boundary06144 screenB531900Rows06080_06144 :=
  screenB531900Block06080_06112.append screenB531900Block06112_06144

def screenB531900Rows06016_06144 : List CellEndpoint := screenB531900Rows06016_06080++screenB531900Rows06080_06144
theorem screenB531900Block06016_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06016 screenB531900Boundary06144 screenB531900Rows06016_06144 :=
  screenB531900Block06016_06080.append screenB531900Block06080_06144

def screenB531900Rows05888_06144 : List CellEndpoint := screenB531900Rows05888_06016++screenB531900Rows06016_06144
theorem screenB531900Block05888_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05888 screenB531900Boundary06144 screenB531900Rows05888_06144 :=
  screenB531900Block05888_06016.append screenB531900Block06016_06144

def screenB531900Rows05632_06144 : List CellEndpoint := screenB531900Rows05632_05888++screenB531900Rows05888_06144
theorem screenB531900Block05632_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05632 screenB531900Boundary06144 screenB531900Rows05632_06144 :=
  screenB531900Block05632_05888.append screenB531900Block05888_06144

def screenB531900Rows05120_06144 : List CellEndpoint := screenB531900Rows05120_05632++screenB531900Rows05632_06144
theorem screenB531900Block05120_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary05120 screenB531900Boundary06144 screenB531900Rows05120_06144 :=
  screenB531900Block05120_05632.append screenB531900Block05632_06144

end V8.RealModel.ScreenGrid
