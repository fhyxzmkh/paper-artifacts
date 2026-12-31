import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows05120_05152 : List CellEndpoint := [
  ⟨3777318,4042831⟩,
  ⟨3777220,4042740⟩,
  ⟨3777123,4042648⟩,
  ⟨3777026,4042557⟩,
  ⟨3776928,4042465⟩,
  ⟨3776831,4042374⟩,
  ⟨3776734,4042282⟩,
  ⟨3776636,4042191⟩,
  ⟨3776539,4042099⟩,
  ⟨3776442,4042008⟩,
  ⟨3776345,4041916⟩,
  ⟨3776248,4041825⟩,
  ⟨3776150,4041734⟩,
  ⟨3776053,4041642⟩,
  ⟨3775956,4041551⟩,
  ⟨3775859,4041460⟩,
  ⟨3775762,4041368⟩,
  ⟨3775665,4041277⟩,
  ⟨3775568,4041186⟩,
  ⟨3775471,4041094⟩,
  ⟨3775374,4041003⟩,
  ⟨3775277,4040912⟩,
  ⟨3775180,4040821⟩,
  ⟨3775083,4040730⟩,
  ⟨3774986,4040638⟩,
  ⟨3774889,4040547⟩,
  ⟨3774792,4040456⟩,
  ⟨3774695,4040365⟩,
  ⟨3774598,4040274⟩,
  ⟨3774501,4040183⟩,
  ⟨3774404,4040092⟩,
  ⟨3774307,4040000⟩
]

theorem screenA175400Block05120_05152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary05152 screenA175400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5120 screenA175400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05152_05184 : List CellEndpoint := [
  ⟨3774210,4039909⟩,
  ⟨3774113,4039818⟩,
  ⟨3774017,4039727⟩,
  ⟨3773920,4039636⟩,
  ⟨3773823,4039545⟩,
  ⟨3773726,4039454⟩,
  ⟨3773630,4039363⟩,
  ⟨3773533,4039272⟩,
  ⟨3773436,4039182⟩,
  ⟨3773339,4039091⟩,
  ⟨3773243,4039000⟩,
  ⟨3773146,4038909⟩,
  ⟨3773049,4038818⟩,
  ⟨3772953,4038727⟩,
  ⟨3772856,4038636⟩,
  ⟨3772760,4038545⟩,
  ⟨3772663,4038455⟩,
  ⟨3772566,4038364⟩,
  ⟨3772470,4038273⟩,
  ⟨3772373,4038182⟩,
  ⟨3772277,4038092⟩,
  ⟨3772180,4038001⟩,
  ⟨3772084,4037910⟩,
  ⟨3771987,4037820⟩,
  ⟨3771891,4037729⟩,
  ⟨3771794,4037638⟩,
  ⟨3771698,4037548⟩,
  ⟨3771602,4037457⟩,
  ⟨3771505,4037366⟩,
  ⟨3771409,4037276⟩,
  ⟨3771312,4037185⟩,
  ⟨3771216,4037095⟩
]

theorem screenA175400Block05152_05184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05152 screenA175400Boundary05184 screenA175400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5152 screenA175400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05184_05216 : List CellEndpoint := [
  ⟨3771120,4037004⟩,
  ⟨3771023,4036913⟩,
  ⟨3770927,4036823⟩,
  ⟨3770831,4036732⟩,
  ⟨3770735,4036642⟩,
  ⟨3770638,4036551⟩,
  ⟨3770542,4036461⟩,
  ⟨3770446,4036371⟩,
  ⟨3770350,4036280⟩,
  ⟨3770254,4036190⟩,
  ⟨3770157,4036099⟩,
  ⟨3770061,4036009⟩,
  ⟨3769965,4035919⟩,
  ⟨3769869,4035828⟩,
  ⟨3769773,4035738⟩,
  ⟨3769677,4035648⟩,
  ⟨3769581,4035557⟩,
  ⟨3769485,4035467⟩,
  ⟨3769389,4035377⟩,
  ⟨3769293,4035286⟩,
  ⟨3769197,4035196⟩,
  ⟨3769101,4035106⟩,
  ⟨3769005,4035016⟩,
  ⟨3768909,4034926⟩,
  ⟨3768813,4034835⟩,
  ⟨3768717,4034745⟩,
  ⟨3768621,4034655⟩,
  ⟨3768525,4034565⟩,
  ⟨3768429,4034475⟩,
  ⟨3768333,4034385⟩,
  ⟨3768238,4034295⟩,
  ⟨3768142,4034205⟩
]

theorem screenA175400Block05184_05216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05184 screenA175400Boundary05216 screenA175400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5184 screenA175400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05216_05248 : List CellEndpoint := [
  ⟨3768046,4034114⟩,
  ⟨3767950,4034024⟩,
  ⟨3767854,4033934⟩,
  ⟨3767759,4033844⟩,
  ⟨3767663,4033754⟩,
  ⟨3767567,4033664⟩,
  ⟨3767471,4033574⟩,
  ⟨3767376,4033485⟩,
  ⟨3767280,4033395⟩,
  ⟨3767184,4033305⟩,
  ⟨3767089,4033215⟩,
  ⟨3766993,4033125⟩,
  ⟨3766897,4033035⟩,
  ⟨3766802,4032945⟩,
  ⟨3766706,4032855⟩,
  ⟨3766611,4032766⟩,
  ⟨3766515,4032676⟩,
  ⟨3766420,4032586⟩,
  ⟨3766324,4032496⟩,
  ⟨3766229,4032406⟩,
  ⟨3766133,4032317⟩,
  ⟨3766038,4032227⟩,
  ⟨3765942,4032137⟩,
  ⟨3765847,4032047⟩,
  ⟨3765751,4031958⟩,
  ⟨3765656,4031868⟩,
  ⟨3765561,4031778⟩,
  ⟨3765465,4031689⟩,
  ⟨3765370,4031599⟩,
  ⟨3765274,4031510⟩,
  ⟨3765179,4031420⟩,
  ⟨3765084,4031330⟩
]

theorem screenA175400Block05216_05248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05216 screenA175400Boundary05248 screenA175400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5216 screenA175400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05248_05280 : List CellEndpoint := [
  ⟨3764989,4031241⟩,
  ⟨3764893,4031151⟩,
  ⟨3764798,4031062⟩,
  ⟨3764703,4030972⟩,
  ⟨3764608,4030883⟩,
  ⟨3764512,4030793⟩,
  ⟨3764417,4030704⟩,
  ⟨3764322,4030614⟩,
  ⟨3764227,4030525⟩,
  ⟨3764132,4030435⟩,
  ⟨3764036,4030346⟩,
  ⟨3763941,4030257⟩,
  ⟨3763846,4030167⟩,
  ⟨3763751,4030078⟩,
  ⟨3763656,4029989⟩,
  ⟨3763561,4029899⟩,
  ⟨3763466,4029810⟩,
  ⟨3763371,4029721⟩,
  ⟨3763276,4029631⟩,
  ⟨3763181,4029542⟩,
  ⟨3763086,4029453⟩,
  ⟨3762991,4029364⟩,
  ⟨3762896,4029274⟩,
  ⟨3762801,4029185⟩,
  ⟨3762706,4029096⟩,
  ⟨3762611,4029007⟩,
  ⟨3762516,4028918⟩,
  ⟨3762422,4028828⟩,
  ⟨3762327,4028739⟩,
  ⟨3762232,4028650⟩,
  ⟨3762137,4028561⟩,
  ⟨3762042,4028472⟩
]

theorem screenA175400Block05248_05280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05248 screenA175400Boundary05280 screenA175400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5248 screenA175400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05280_05312 : List CellEndpoint := [
  ⟨3761948,4028383⟩,
  ⟨3761853,4028294⟩,
  ⟨3761758,4028205⟩,
  ⟨3761663,4028116⟩,
  ⟨3761569,4028027⟩,
  ⟨3761474,4027938⟩,
  ⟨3761379,4027849⟩,
  ⟨3761284,4027760⟩,
  ⟨3761190,4027671⟩,
  ⟨3761095,4027582⟩,
  ⟨3761000,4027493⟩,
  ⟨3760906,4027404⟩,
  ⟨3760811,4027315⟩,
  ⟨3760717,4027226⟩,
  ⟨3760622,4027137⟩,
  ⟨3760528,4027048⟩,
  ⟨3760433,4026960⟩,
  ⟨3760338,4026871⟩,
  ⟨3760244,4026782⟩,
  ⟨3760149,4026693⟩,
  ⟨3760055,4026604⟩,
  ⟨3759961,4026516⟩,
  ⟨3759866,4026427⟩,
  ⟨3759772,4026338⟩,
  ⟨3759677,4026249⟩,
  ⟨3759583,4026161⟩,
  ⟨3759488,4026072⟩,
  ⟨3759394,4025983⟩,
  ⟨3759300,4025895⟩,
  ⟨3759205,4025806⟩,
  ⟨3759111,4025717⟩,
  ⟨3759017,4025629⟩
]

theorem screenA175400Block05280_05312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05280 screenA175400Boundary05312 screenA175400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5280 screenA175400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05312_05344 : List CellEndpoint := [
  ⟨3758922,4025540⟩,
  ⟨3758828,4025452⟩,
  ⟨3758734,4025363⟩,
  ⟨3758640,4025275⟩,
  ⟨3758545,4025186⟩,
  ⟨3758451,4025098⟩,
  ⟨3758357,4025009⟩,
  ⟨3758263,4024921⟩,
  ⟨3758169,4024832⟩,
  ⟨3758075,4024744⟩,
  ⟨3757980,4024655⟩,
  ⟨3757886,4024567⟩,
  ⟨3757792,4024478⟩,
  ⟨3757698,4024390⟩,
  ⟨3757604,4024301⟩,
  ⟨3757510,4024213⟩,
  ⟨3757416,4024125⟩,
  ⟨3757322,4024036⟩,
  ⟨3757228,4023948⟩,
  ⟨3757134,4023860⟩,
  ⟨3757040,4023771⟩,
  ⟨3756946,4023683⟩,
  ⟨3756852,4023595⟩,
  ⟨3756758,4023507⟩,
  ⟨3756664,4023418⟩,
  ⟨3756570,4023330⟩,
  ⟨3756476,4023242⟩,
  ⟨3756383,4023154⟩,
  ⟨3756289,4023066⟩,
  ⟨3756195,4022977⟩,
  ⟨3756101,4022889⟩,
  ⟨3756007,4022801⟩
]

theorem screenA175400Block05312_05344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05312 screenA175400Boundary05344 screenA175400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5312 screenA175400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05344_05376 : List CellEndpoint := [
  ⟨3755913,4022713⟩,
  ⟨3755820,4022625⟩,
  ⟨3755726,4022537⟩,
  ⟨3755632,4022449⟩,
  ⟨3755538,4022361⟩,
  ⟨3755445,4022273⟩,
  ⟨3755351,4022185⟩,
  ⟨3755257,4022097⟩,
  ⟨3755164,4022009⟩,
  ⟨3755070,4021921⟩,
  ⟨3754976,4021833⟩,
  ⟨3754883,4021745⟩,
  ⟨3754789,4021657⟩,
  ⟨3754695,4021569⟩,
  ⟨3754602,4021481⟩,
  ⟨3754508,4021393⟩,
  ⟨3754415,4021305⟩,
  ⟨3754321,4021217⟩,
  ⟨3754228,4021129⟩,
  ⟨3754134,4021041⟩,
  ⟨3754041,4020954⟩,
  ⟨3753947,4020866⟩,
  ⟨3753854,4020778⟩,
  ⟨3753760,4020690⟩,
  ⟨3753667,4020602⟩,
  ⟨3753574,4020515⟩,
  ⟨3753480,4020427⟩,
  ⟨3753387,4020339⟩,
  ⟨3753293,4020251⟩,
  ⟨3753200,4020164⟩,
  ⟨3753107,4020076⟩,
  ⟨3753013,4019988⟩
]

theorem screenA175400Block05344_05376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05344 screenA175400Boundary05376 screenA175400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5344 screenA175400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05376_05408 : List CellEndpoint := [
  ⟨3752920,4019901⟩,
  ⟨3752827,4019813⟩,
  ⟨3752734,4019726⟩,
  ⟨3752640,4019638⟩,
  ⟨3752547,4019550⟩,
  ⟨3752454,4019463⟩,
  ⟨3752361,4019375⟩,
  ⟨3752267,4019288⟩,
  ⟨3752174,4019200⟩,
  ⟨3752081,4019113⟩,
  ⟨3751988,4019025⟩,
  ⟨3751895,4018938⟩,
  ⟨3751802,4018850⟩,
  ⟨3751709,4018763⟩,
  ⟨3751615,4018675⟩,
  ⟨3751522,4018588⟩,
  ⟨3751429,4018500⟩,
  ⟨3751336,4018413⟩,
  ⟨3751243,4018326⟩,
  ⟨3751150,4018238⟩,
  ⟨3751057,4018151⟩,
  ⟨3750964,4018063⟩,
  ⟨3750871,4017976⟩,
  ⟨3750778,4017889⟩,
  ⟨3750685,4017801⟩,
  ⟨3750592,4017714⟩,
  ⟨3750499,4017627⟩,
  ⟨3750407,4017540⟩,
  ⟨3750314,4017452⟩,
  ⟨3750221,4017365⟩,
  ⟨3750128,4017278⟩,
  ⟨3750035,4017191⟩
]

theorem screenA175400Block05376_05408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05376 screenA175400Boundary05408 screenA175400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5376 screenA175400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05408_05440 : List CellEndpoint := [
  ⟨3749942,4017104⟩,
  ⟨3749849,4017016⟩,
  ⟨3749757,4016929⟩,
  ⟨3749664,4016842⟩,
  ⟨3749571,4016755⟩,
  ⟨3749478,4016668⟩,
  ⟨3749386,4016581⟩,
  ⟨3749293,4016494⟩,
  ⟨3749200,4016407⟩,
  ⟨3749108,4016319⟩,
  ⟨3749015,4016232⟩,
  ⟨3748922,4016145⟩,
  ⟨3748830,4016058⟩,
  ⟨3748737,4015971⟩,
  ⟨3748644,4015884⟩,
  ⟨3748552,4015797⟩,
  ⟨3748459,4015710⟩,
  ⟨3748367,4015624⟩,
  ⟨3748274,4015537⟩,
  ⟨3748181,4015450⟩,
  ⟨3748089,4015363⟩,
  ⟨3747996,4015276⟩,
  ⟨3747904,4015189⟩,
  ⟨3747811,4015102⟩,
  ⟨3747719,4015015⟩,
  ⟨3747627,4014928⟩,
  ⟨3747534,4014842⟩,
  ⟨3747442,4014755⟩,
  ⟨3747349,4014668⟩,
  ⟨3747257,4014581⟩,
  ⟨3747164,4014495⟩,
  ⟨3747072,4014408⟩
]

theorem screenA175400Block05408_05440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05408 screenA175400Boundary05440 screenA175400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5408 screenA175400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05440_05472 : List CellEndpoint := [
  ⟨3746980,4014321⟩,
  ⟨3746887,4014234⟩,
  ⟨3746795,4014148⟩,
  ⟨3746703,4014061⟩,
  ⟨3746611,4013974⟩,
  ⟨3746518,4013888⟩,
  ⟨3746426,4013801⟩,
  ⟨3746334,4013714⟩,
  ⟨3746242,4013628⟩,
  ⟨3746149,4013541⟩,
  ⟨3746057,4013454⟩,
  ⟨3745965,4013368⟩,
  ⟨3745873,4013281⟩,
  ⟨3745781,4013195⟩,
  ⟨3745689,4013108⟩,
  ⟨3745596,4013022⟩,
  ⟨3745504,4012935⟩,
  ⟨3745412,4012849⟩,
  ⟨3745320,4012762⟩,
  ⟨3745228,4012676⟩,
  ⟨3745136,4012589⟩,
  ⟨3745044,4012503⟩,
  ⟨3744952,4012417⟩,
  ⟨3744860,4012330⟩,
  ⟨3744768,4012244⟩,
  ⟨3744676,4012157⟩,
  ⟨3744584,4012071⟩,
  ⟨3744492,4011985⟩,
  ⟨3744400,4011898⟩,
  ⟨3744308,4011812⟩,
  ⟨3744216,4011726⟩,
  ⟨3744124,4011639⟩
]

theorem screenA175400Block05440_05472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05440 screenA175400Boundary05472 screenA175400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5440 screenA175400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05472_05504 : List CellEndpoint := [
  ⟨3744033,4011553⟩,
  ⟨3743941,4011467⟩,
  ⟨3743849,4011381⟩,
  ⟨3743757,4011294⟩,
  ⟨3743665,4011208⟩,
  ⟨3743573,4011122⟩,
  ⟨3743482,4011036⟩,
  ⟨3743390,4010950⟩,
  ⟨3743298,4010863⟩,
  ⟨3743206,4010777⟩,
  ⟨3743115,4010691⟩,
  ⟨3743023,4010605⟩,
  ⟨3742931,4010519⟩,
  ⟨3742840,4010433⟩,
  ⟨3742748,4010347⟩,
  ⟨3742656,4010261⟩,
  ⟨3742565,4010175⟩,
  ⟨3742473,4010089⟩,
  ⟨3742381,4010003⟩,
  ⟨3742290,4009917⟩,
  ⟨3742198,4009831⟩,
  ⟨3742107,4009745⟩,
  ⟨3742015,4009659⟩,
  ⟨3741924,4009573⟩,
  ⟨3741832,4009487⟩,
  ⟨3741741,4009401⟩,
  ⟨3741649,4009315⟩,
  ⟨3741558,4009229⟩,
  ⟨3741466,4009143⟩,
  ⟨3741375,4009057⟩,
  ⟨3741283,4008971⟩,
  ⟨3741192,4008885⟩
]

theorem screenA175400Block05472_05504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05472 screenA175400Boundary05504 screenA175400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5472 screenA175400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05504_05536 : List CellEndpoint := [
  ⟨3741100,4008800⟩,
  ⟨3741009,4008714⟩,
  ⟨3740918,4008628⟩,
  ⟨3740826,4008542⟩,
  ⟨3740735,4008456⟩,
  ⟨3740644,4008371⟩,
  ⟨3740552,4008285⟩,
  ⟨3740461,4008199⟩,
  ⟨3740370,4008114⟩,
  ⟨3740278,4008028⟩,
  ⟨3740187,4007942⟩,
  ⟨3740096,4007856⟩,
  ⟨3740005,4007771⟩,
  ⟨3739913,4007685⟩,
  ⟨3739822,4007599⟩,
  ⟨3739731,4007514⟩,
  ⟨3739640,4007428⟩,
  ⟨3739549,4007343⟩,
  ⟨3739457,4007257⟩,
  ⟨3739366,4007172⟩,
  ⟨3739275,4007086⟩,
  ⟨3739184,4007000⟩,
  ⟨3739093,4006915⟩,
  ⟨3739002,4006829⟩,
  ⟨3738911,4006744⟩,
  ⟨3738820,4006658⟩,
  ⟨3738729,4006573⟩,
  ⟨3738638,4006487⟩,
  ⟨3738547,4006402⟩,
  ⟨3738456,4006317⟩,
  ⟨3738365,4006231⟩,
  ⟨3738274,4006146⟩
]

theorem screenA175400Block05504_05536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05504 screenA175400Boundary05536 screenA175400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5504 screenA175400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05536_05568 : List CellEndpoint := [
  ⟨3738183,4006060⟩,
  ⟨3738092,4005975⟩,
  ⟨3738001,4005890⟩,
  ⟨3737910,4005804⟩,
  ⟨3737819,4005719⟩,
  ⟨3737728,4005634⟩,
  ⟨3737638,4005548⟩,
  ⟨3737547,4005463⟩,
  ⟨3737456,4005378⟩,
  ⟨3737365,4005293⟩,
  ⟨3737274,4005207⟩,
  ⟨3737183,4005122⟩,
  ⟨3737093,4005037⟩,
  ⟨3737002,4004952⟩,
  ⟨3736911,4004866⟩,
  ⟨3736820,4004781⟩,
  ⟨3736730,4004696⟩,
  ⟨3736639,4004611⟩,
  ⟨3736548,4004526⟩,
  ⟨3736458,4004441⟩,
  ⟨3736367,4004356⟩,
  ⟨3736276,4004270⟩,
  ⟨3736186,4004185⟩,
  ⟨3736095,4004100⟩,
  ⟨3736004,4004015⟩,
  ⟨3735914,4003930⟩,
  ⟨3735823,4003845⟩,
  ⟨3735733,4003760⟩,
  ⟨3735642,4003675⟩,
  ⟨3735552,4003590⟩,
  ⟨3735461,4003505⟩,
  ⟨3735371,4003420⟩
]

theorem screenA175400Block05536_05568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05536 screenA175400Boundary05568 screenA175400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5536 screenA175400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05568_05600 : List CellEndpoint := [
  ⟨3735280,4003335⟩,
  ⟨3735190,4003250⟩,
  ⟨3735099,4003165⟩,
  ⟨3735009,4003081⟩,
  ⟨3734918,4002996⟩,
  ⟨3734828,4002911⟩,
  ⟨3734738,4002826⟩,
  ⟨3734647,4002741⟩,
  ⟨3734557,4002656⟩,
  ⟨3734466,4002571⟩,
  ⟨3734376,4002487⟩,
  ⟨3734286,4002402⟩,
  ⟨3734195,4002317⟩,
  ⟨3734105,4002232⟩,
  ⟨3734015,4002147⟩,
  ⟨3733925,4002063⟩,
  ⟨3733834,4001978⟩,
  ⟨3733744,4001893⟩,
  ⟨3733654,4001809⟩,
  ⟨3733564,4001724⟩,
  ⟨3733473,4001639⟩,
  ⟨3733383,4001555⟩,
  ⟨3733293,4001470⟩,
  ⟨3733203,4001385⟩,
  ⟨3733113,4001301⟩,
  ⟨3733023,4001216⟩,
  ⟨3732932,4001131⟩,
  ⟨3732842,4001047⟩,
  ⟨3732752,4000962⟩,
  ⟨3732662,4000878⟩,
  ⟨3732572,4000793⟩,
  ⟨3732482,4000709⟩
]

theorem screenA175400Block05568_05600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05568 screenA175400Boundary05600 screenA175400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5568 screenA175400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05600_05632 : List CellEndpoint := [
  ⟨3732392,4000624⟩,
  ⟨3732302,4000540⟩,
  ⟨3732212,4000455⟩,
  ⟨3732122,4000371⟩,
  ⟨3732032,4000286⟩,
  ⟨3731942,4000202⟩,
  ⟨3731852,4000117⟩,
  ⟨3731762,4000033⟩,
  ⟨3731672,3999949⟩,
  ⟨3731582,3999864⟩,
  ⟨3731492,3999780⟩,
  ⟨3731403,3999695⟩,
  ⟨3731313,3999611⟩,
  ⟨3731223,3999527⟩,
  ⟨3731133,3999442⟩,
  ⟨3731043,3999358⟩,
  ⟨3730953,3999274⟩,
  ⟨3730864,3999190⟩,
  ⟨3730774,3999105⟩,
  ⟨3730684,3999021⟩,
  ⟨3730594,3998937⟩,
  ⟨3730504,3998853⟩,
  ⟨3730415,3998768⟩,
  ⟨3730325,3998684⟩,
  ⟨3730235,3998600⟩,
  ⟨3730146,3998516⟩,
  ⟨3730056,3998432⟩,
  ⟨3729966,3998347⟩,
  ⟨3729877,3998263⟩,
  ⟨3729787,3998179⟩,
  ⟨3729697,3998095⟩,
  ⟨3729608,3998011⟩
]

theorem screenA175400Block05600_05632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05600 screenA175400Boundary05632 screenA175400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5600 screenA175400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05120_05184 : List CellEndpoint := screenA175400Rows05120_05152++screenA175400Rows05152_05184
theorem screenA175400Block05120_05184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary05184 screenA175400Rows05120_05184 :=
  screenA175400Block05120_05152.append screenA175400Block05152_05184

def screenA175400Rows05184_05248 : List CellEndpoint := screenA175400Rows05184_05216++screenA175400Rows05216_05248
theorem screenA175400Block05184_05248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05184 screenA175400Boundary05248 screenA175400Rows05184_05248 :=
  screenA175400Block05184_05216.append screenA175400Block05216_05248

def screenA175400Rows05120_05248 : List CellEndpoint := screenA175400Rows05120_05184++screenA175400Rows05184_05248
theorem screenA175400Block05120_05248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary05248 screenA175400Rows05120_05248 :=
  screenA175400Block05120_05184.append screenA175400Block05184_05248

def screenA175400Rows05248_05312 : List CellEndpoint := screenA175400Rows05248_05280++screenA175400Rows05280_05312
theorem screenA175400Block05248_05312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05248 screenA175400Boundary05312 screenA175400Rows05248_05312 :=
  screenA175400Block05248_05280.append screenA175400Block05280_05312

def screenA175400Rows05312_05376 : List CellEndpoint := screenA175400Rows05312_05344++screenA175400Rows05344_05376
theorem screenA175400Block05312_05376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05312 screenA175400Boundary05376 screenA175400Rows05312_05376 :=
  screenA175400Block05312_05344.append screenA175400Block05344_05376

def screenA175400Rows05248_05376 : List CellEndpoint := screenA175400Rows05248_05312++screenA175400Rows05312_05376
theorem screenA175400Block05248_05376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05248 screenA175400Boundary05376 screenA175400Rows05248_05376 :=
  screenA175400Block05248_05312.append screenA175400Block05312_05376

def screenA175400Rows05120_05376 : List CellEndpoint := screenA175400Rows05120_05248++screenA175400Rows05248_05376
theorem screenA175400Block05120_05376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary05376 screenA175400Rows05120_05376 :=
  screenA175400Block05120_05248.append screenA175400Block05248_05376

def screenA175400Rows05376_05440 : List CellEndpoint := screenA175400Rows05376_05408++screenA175400Rows05408_05440
theorem screenA175400Block05376_05440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05376 screenA175400Boundary05440 screenA175400Rows05376_05440 :=
  screenA175400Block05376_05408.append screenA175400Block05408_05440

def screenA175400Rows05440_05504 : List CellEndpoint := screenA175400Rows05440_05472++screenA175400Rows05472_05504
theorem screenA175400Block05440_05504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05440 screenA175400Boundary05504 screenA175400Rows05440_05504 :=
  screenA175400Block05440_05472.append screenA175400Block05472_05504

def screenA175400Rows05376_05504 : List CellEndpoint := screenA175400Rows05376_05440++screenA175400Rows05440_05504
theorem screenA175400Block05376_05504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05376 screenA175400Boundary05504 screenA175400Rows05376_05504 :=
  screenA175400Block05376_05440.append screenA175400Block05440_05504

def screenA175400Rows05504_05568 : List CellEndpoint := screenA175400Rows05504_05536++screenA175400Rows05536_05568
theorem screenA175400Block05504_05568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05504 screenA175400Boundary05568 screenA175400Rows05504_05568 :=
  screenA175400Block05504_05536.append screenA175400Block05536_05568

def screenA175400Rows05568_05632 : List CellEndpoint := screenA175400Rows05568_05600++screenA175400Rows05600_05632
theorem screenA175400Block05568_05632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05568 screenA175400Boundary05632 screenA175400Rows05568_05632 :=
  screenA175400Block05568_05600.append screenA175400Block05600_05632

def screenA175400Rows05504_05632 : List CellEndpoint := screenA175400Rows05504_05568++screenA175400Rows05568_05632
theorem screenA175400Block05504_05632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05504 screenA175400Boundary05632 screenA175400Rows05504_05632 :=
  screenA175400Block05504_05568.append screenA175400Block05568_05632

def screenA175400Rows05376_05632 : List CellEndpoint := screenA175400Rows05376_05504++screenA175400Rows05504_05632
theorem screenA175400Block05376_05632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05376 screenA175400Boundary05632 screenA175400Rows05376_05632 :=
  screenA175400Block05376_05504.append screenA175400Block05504_05632

def screenA175400Rows05120_05632 : List CellEndpoint := screenA175400Rows05120_05376++screenA175400Rows05376_05632
theorem screenA175400Block05120_05632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary05632 screenA175400Rows05120_05632 :=
  screenA175400Block05120_05376.append screenA175400Block05376_05632

end V8.RealModel.ScreenGrid
