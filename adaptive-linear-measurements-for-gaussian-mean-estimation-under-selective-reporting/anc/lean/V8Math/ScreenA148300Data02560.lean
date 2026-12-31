import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows02560_02592 : List CellEndpoint := [
  ⟨4070038,4319251⟩,
  ⟨4069856,4319079⟩,
  ⟨4069674,4318906⟩,
  ⟨4069492,4318734⟩,
  ⟨4069311,4318562⟩,
  ⟨4069129,4318390⟩,
  ⟨4068948,4318218⟩,
  ⟨4068766,4318046⟩,
  ⟨4068585,4317874⟩,
  ⟨4068403,4317702⟩,
  ⟨4068222,4317530⟩,
  ⟨4068041,4317358⟩,
  ⟨4067859,4317186⟩,
  ⟨4067678,4317015⟩,
  ⟨4067497,4316843⟩,
  ⟨4067316,4316672⟩,
  ⟨4067135,4316500⟩,
  ⟨4066954,4316329⟩,
  ⟨4066773,4316157⟩,
  ⟨4066593,4315986⟩,
  ⟨4066412,4315815⟩,
  ⟨4066231,4315643⟩,
  ⟨4066051,4315472⟩,
  ⟨4065870,4315301⟩,
  ⟨4065690,4315130⟩,
  ⟨4065509,4314959⟩,
  ⟨4065329,4314788⟩,
  ⟨4065149,4314618⟩,
  ⟨4064969,4314447⟩,
  ⟨4064788,4314276⟩,
  ⟨4064608,4314105⟩,
  ⟨4064428,4313935⟩
]

theorem screenA148300Block02560_02592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02560 screenA148300Boundary02592 screenA148300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2560 screenA148300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02592_02624 : List CellEndpoint := [
  ⟨4064248,4313764⟩,
  ⟨4064068,4313594⟩,
  ⟨4063889,4313423⟩,
  ⟨4063709,4313253⟩,
  ⟨4063529,4313083⟩,
  ⟨4063350,4312913⟩,
  ⟨4063170,4312742⟩,
  ⟨4062990,4312572⟩,
  ⟨4062811,4312402⟩,
  ⟨4062632,4312232⟩,
  ⟨4062452,4312062⟩,
  ⟨4062273,4311892⟩,
  ⟨4062094,4311723⟩,
  ⟨4061915,4311553⟩,
  ⟨4061736,4311383⟩,
  ⟨4061556,4311214⟩,
  ⟨4061378,4311044⟩,
  ⟨4061199,4310874⟩,
  ⟨4061020,4310705⟩,
  ⟨4060841,4310536⟩,
  ⟨4060662,4310366⟩,
  ⟨4060484,4310197⟩,
  ⟨4060305,4310028⟩,
  ⟨4060126,4309859⟩,
  ⟨4059948,4309689⟩,
  ⟨4059770,4309520⟩,
  ⟨4059591,4309351⟩,
  ⟨4059413,4309182⟩,
  ⟨4059235,4309014⟩,
  ⟨4059057,4308845⟩,
  ⟨4058878,4308676⟩,
  ⟨4058700,4308507⟩
]

theorem screenA148300Block02592_02624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02592 screenA148300Boundary02624 screenA148300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2592 screenA148300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02624_02656 : List CellEndpoint := [
  ⟨4058522,4308339⟩,
  ⟨4058344,4308170⟩,
  ⟨4058167,4308002⟩,
  ⟨4057989,4307833⟩,
  ⟨4057811,4307665⟩,
  ⟨4057633,4307496⟩,
  ⟨4057456,4307328⟩,
  ⟨4057278,4307160⟩,
  ⟨4057101,4306992⟩,
  ⟨4056923,4306824⟩,
  ⟨4056746,4306655⟩,
  ⟨4056569,4306487⟩,
  ⟨4056391,4306319⟩,
  ⟨4056214,4306152⟩,
  ⟨4056037,4305984⟩,
  ⟨4055860,4305816⟩,
  ⟨4055683,4305648⟩,
  ⟨4055506,4305481⟩,
  ⟨4055329,4305313⟩,
  ⟨4055152,4305145⟩,
  ⟨4054975,4304978⟩,
  ⟨4054799,4304811⟩,
  ⟨4054622,4304643⟩,
  ⟨4054445,4304476⟩,
  ⟨4054269,4304309⟩,
  ⟨4054092,4304141⟩,
  ⟨4053916,4303974⟩,
  ⟨4053740,4303807⟩,
  ⟨4053563,4303640⟩,
  ⟨4053387,4303473⟩,
  ⟨4053211,4303306⟩,
  ⟨4053035,4303139⟩
]

theorem screenA148300Block02624_02656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02624 screenA148300Boundary02656 screenA148300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2624 screenA148300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02656_02688 : List CellEndpoint := [
  ⟨4052859,4302973⟩,
  ⟨4052683,4302806⟩,
  ⟨4052507,4302639⟩,
  ⟨4052331,4302473⟩,
  ⟨4052155,4302306⟩,
  ⟨4051979,4302139⟩,
  ⟨4051803,4301973⟩,
  ⟨4051628,4301807⟩,
  ⟨4051452,4301640⟩,
  ⟨4051277,4301474⟩,
  ⟨4051101,4301308⟩,
  ⟨4050926,4301142⟩,
  ⟨4050750,4300975⟩,
  ⟨4050575,4300809⟩,
  ⟨4050400,4300643⟩,
  ⟨4050225,4300477⟩,
  ⟨4050050,4300312⟩,
  ⟨4049875,4300146⟩,
  ⟨4049700,4299980⟩,
  ⟨4049525,4299814⟩,
  ⟨4049350,4299648⟩,
  ⟨4049175,4299483⟩,
  ⟨4049000,4299317⟩,
  ⟨4048825,4299152⟩,
  ⟨4048651,4298986⟩,
  ⟨4048476,4298821⟩,
  ⟨4048302,4298656⟩,
  ⟨4048127,4298490⟩,
  ⟨4047953,4298325⟩,
  ⟨4047778,4298160⟩,
  ⟨4047604,4297995⟩,
  ⟨4047430,4297830⟩
]

theorem screenA148300Block02656_02688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02656 screenA148300Boundary02688 screenA148300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2656 screenA148300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02688_02720 : List CellEndpoint := [
  ⟨4047256,4297665⟩,
  ⟨4047081,4297500⟩,
  ⟨4046907,4297335⟩,
  ⟨4046733,4297170⟩,
  ⟨4046559,4297005⟩,
  ⟨4046386,4296841⟩,
  ⟨4046212,4296676⟩,
  ⟨4046038,4296511⟩,
  ⟨4045864,4296347⟩,
  ⟨4045691,4296182⟩,
  ⟨4045517,4296018⟩,
  ⟨4045343,4295853⟩,
  ⟨4045170,4295689⟩,
  ⟨4044996,4295525⟩,
  ⟨4044823,4295361⟩,
  ⟨4044650,4295196⟩,
  ⟨4044476,4295032⟩,
  ⟨4044303,4294868⟩,
  ⟨4044130,4294704⟩,
  ⟨4043957,4294540⟩,
  ⟨4043784,4294376⟩,
  ⟨4043611,4294213⟩,
  ⟨4043438,4294049⟩,
  ⟨4043265,4293885⟩,
  ⟨4043092,4293721⟩,
  ⟨4042920,4293558⟩,
  ⟨4042747,4293394⟩,
  ⟨4042574,4293231⟩,
  ⟨4042402,4293067⟩,
  ⟨4042229,4292904⟩,
  ⟨4042057,4292740⟩,
  ⟨4041884,4292577⟩
]

theorem screenA148300Block02688_02720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02688 screenA148300Boundary02720 screenA148300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2688 screenA148300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02720_02752 : List CellEndpoint := [
  ⟨4041712,4292414⟩,
  ⟨4041540,4292251⟩,
  ⟨4041367,4292088⟩,
  ⟨4041195,4291925⟩,
  ⟨4041023,4291762⟩,
  ⟨4040851,4291599⟩,
  ⟨4040679,4291436⟩,
  ⟨4040507,4291273⟩,
  ⟨4040335,4291110⟩,
  ⟨4040163,4290947⟩,
  ⟨4039992,4290785⟩,
  ⟨4039820,4290622⟩,
  ⟨4039648,4290459⟩,
  ⟨4039477,4290297⟩,
  ⟨4039305,4290134⟩,
  ⟨4039133,4289972⟩,
  ⟨4038962,4289809⟩,
  ⟨4038791,4289647⟩,
  ⟨4038619,4289485⟩,
  ⟨4038448,4289323⟩,
  ⟨4038277,4289160⟩,
  ⟨4038106,4288998⟩,
  ⟨4037934,4288836⟩,
  ⟨4037763,4288674⟩,
  ⟨4037592,4288512⟩,
  ⟨4037421,4288350⟩,
  ⟨4037251,4288189⟩,
  ⟨4037080,4288027⟩,
  ⟨4036909,4287865⟩,
  ⟨4036738,4287703⟩,
  ⟨4036568,4287542⟩,
  ⟨4036397,4287380⟩
]

theorem screenA148300Block02720_02752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02720 screenA148300Boundary02752 screenA148300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2720 screenA148300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02752_02784 : List CellEndpoint := [
  ⟨4036226,4287219⟩,
  ⟨4036056,4287057⟩,
  ⟨4035885,4286896⟩,
  ⟨4035715,4286734⟩,
  ⟨4035545,4286573⟩,
  ⟨4035374,4286412⟩,
  ⟨4035204,4286251⟩,
  ⟨4035034,4286090⟩,
  ⟨4034864,4285928⟩,
  ⟨4034694,4285767⟩,
  ⟨4034524,4285606⟩,
  ⟨4034354,4285445⟩,
  ⟨4034184,4285285⟩,
  ⟨4034014,4285124⟩,
  ⟨4033844,4284963⟩,
  ⟨4033675,4284802⟩,
  ⟨4033505,4284642⟩,
  ⟨4033335,4284481⟩,
  ⟨4033166,4284320⟩,
  ⟨4032996,4284160⟩,
  ⟨4032827,4283999⟩,
  ⟨4032657,4283839⟩,
  ⟨4032488,4283679⟩,
  ⟨4032319,4283518⟩,
  ⟨4032149,4283358⟩,
  ⟨4031980,4283198⟩,
  ⟨4031811,4283038⟩,
  ⟨4031642,4282878⟩,
  ⟨4031473,4282718⟩,
  ⟨4031304,4282558⟩,
  ⟨4031135,4282398⟩,
  ⟨4030966,4282238⟩
]

theorem screenA148300Block02752_02784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02752 screenA148300Boundary02784 screenA148300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2752 screenA148300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02784_02816 : List CellEndpoint := [
  ⟨4030798,4282078⟩,
  ⟨4030629,4281918⟩,
  ⟨4030460,4281758⟩,
  ⟨4030291,4281599⟩,
  ⟨4030123,4281439⟩,
  ⟨4029954,4281279⟩,
  ⟨4029786,4281120⟩,
  ⟨4029617,4280960⟩,
  ⟨4029449,4280801⟩,
  ⟨4029281,4280642⟩,
  ⟨4029112,4280482⟩,
  ⟨4028944,4280323⟩,
  ⟨4028776,4280164⟩,
  ⟨4028608,4280005⟩,
  ⟨4028440,4279846⟩,
  ⟨4028272,4279687⟩,
  ⟨4028104,4279528⟩,
  ⟨4027936,4279369⟩,
  ⟨4027768,4279210⟩,
  ⟨4027601,4279051⟩,
  ⟨4027433,4278892⟩,
  ⟨4027265,4278733⟩,
  ⟨4027097,4278575⟩,
  ⟨4026930,4278416⟩,
  ⟨4026762,4278257⟩,
  ⟨4026595,4278099⟩,
  ⟨4026428,4277940⟩,
  ⟨4026260,4277782⟩,
  ⟨4026093,4277623⟩,
  ⟨4025926,4277465⟩,
  ⟨4025758,4277307⟩,
  ⟨4025591,4277148⟩
]

theorem screenA148300Block02784_02816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02784 screenA148300Boundary02816 screenA148300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2784 screenA148300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02816_02848 : List CellEndpoint := [
  ⟨4025424,4276990⟩,
  ⟨4025257,4276832⟩,
  ⟨4025090,4276674⟩,
  ⟨4024923,4276516⟩,
  ⟨4024756,4276358⟩,
  ⟨4024590,4276200⟩,
  ⟨4024423,4276042⟩,
  ⟨4024256,4275884⟩,
  ⟨4024089,4275727⟩,
  ⟨4023923,4275569⟩,
  ⟨4023756,4275411⟩,
  ⟨4023590,4275253⟩,
  ⟨4023423,4275096⟩,
  ⟨4023257,4274938⟩,
  ⟨4023091,4274781⟩,
  ⟨4022924,4274623⟩,
  ⟨4022758,4274466⟩,
  ⟨4022592,4274309⟩,
  ⟨4022426,4274151⟩,
  ⟨4022260,4273994⟩,
  ⟨4022094,4273837⟩,
  ⟨4021928,4273680⟩,
  ⟨4021762,4273523⟩,
  ⟨4021596,4273366⟩,
  ⟨4021430,4273209⟩,
  ⟨4021264,4273052⟩,
  ⟨4021098,4272895⟩,
  ⟨4020933,4272738⟩,
  ⟨4020767,4272581⟩,
  ⟨4020602,4272425⟩,
  ⟨4020436,4272268⟩,
  ⟨4020271,4272111⟩
]

theorem screenA148300Block02816_02848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02816 screenA148300Boundary02848 screenA148300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2816 screenA148300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02848_02880 : List CellEndpoint := [
  ⟨4020105,4271955⟩,
  ⟨4019940,4271798⟩,
  ⟨4019775,4271642⟩,
  ⟨4019609,4271485⟩,
  ⟨4019444,4271329⟩,
  ⟨4019279,4271173⟩,
  ⟨4019114,4271016⟩,
  ⟨4018949,4270860⟩,
  ⟨4018784,4270704⟩,
  ⟨4018619,4270548⟩,
  ⟨4018454,4270392⟩,
  ⟨4018289,4270236⟩,
  ⟨4018124,4270080⟩,
  ⟨4017960,4269924⟩,
  ⟨4017795,4269768⟩,
  ⟨4017630,4269612⟩,
  ⟨4017466,4269456⟩,
  ⟨4017301,4269300⟩,
  ⟨4017137,4269145⟩,
  ⟨4016972,4268989⟩,
  ⟨4016808,4268833⟩,
  ⟨4016644,4268678⟩,
  ⟨4016479,4268522⟩,
  ⟨4016315,4268367⟩,
  ⟨4016151,4268212⟩,
  ⟨4015987,4268056⟩,
  ⟨4015823,4267901⟩,
  ⟨4015659,4267746⟩,
  ⟨4015495,4267590⟩,
  ⟨4015331,4267435⟩,
  ⟨4015167,4267280⟩,
  ⟨4015003,4267125⟩
]

theorem screenA148300Block02848_02880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02848 screenA148300Boundary02880 screenA148300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2848 screenA148300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02880_02912 : List CellEndpoint := [
  ⟨4014839,4266970⟩,
  ⟨4014676,4266815⟩,
  ⟨4014512,4266660⟩,
  ⟨4014348,4266505⟩,
  ⟨4014185,4266351⟩,
  ⟨4014021,4266196⟩,
  ⟨4013858,4266041⟩,
  ⟨4013694,4265886⟩,
  ⟨4013531,4265732⟩,
  ⟨4013368,4265577⟩,
  ⟨4013204,4265423⟩,
  ⟨4013041,4265268⟩,
  ⟨4012878,4265114⟩,
  ⟨4012715,4264959⟩,
  ⟨4012552,4264805⟩,
  ⟨4012389,4264651⟩,
  ⟨4012226,4264497⟩,
  ⟨4012063,4264342⟩,
  ⟨4011900,4264188⟩,
  ⟨4011737,4264034⟩,
  ⟨4011575,4263880⟩,
  ⟨4011412,4263726⟩,
  ⟨4011249,4263572⟩,
  ⟨4011087,4263418⟩,
  ⟨4010924,4263264⟩,
  ⟨4010762,4263111⟩,
  ⟨4010599,4262957⟩,
  ⟨4010437,4262803⟩,
  ⟨4010274,4262649⟩,
  ⟨4010112,4262496⟩,
  ⟨4009950,4262342⟩,
  ⟨4009788,4262189⟩
]

theorem screenA148300Block02880_02912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02880 screenA148300Boundary02912 screenA148300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2880 screenA148300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02912_02944 : List CellEndpoint := [
  ⟨4009625,4262035⟩,
  ⟨4009463,4261882⟩,
  ⟨4009301,4261729⟩,
  ⟨4009139,4261575⟩,
  ⟨4008977,4261422⟩,
  ⟨4008815,4261269⟩,
  ⟨4008654,4261116⟩,
  ⟨4008492,4260962⟩,
  ⟨4008330,4260809⟩,
  ⟨4008168,4260656⟩,
  ⟨4008007,4260503⟩,
  ⟨4007845,4260350⟩,
  ⟨4007683,4260197⟩,
  ⟨4007522,4260045⟩,
  ⟨4007360,4259892⟩,
  ⟨4007199,4259739⟩,
  ⟨4007038,4259586⟩,
  ⟨4006876,4259434⟩,
  ⟨4006715,4259281⟩,
  ⟨4006554,4259128⟩,
  ⟨4006393,4258976⟩,
  ⟨4006232,4258823⟩,
  ⟨4006071,4258671⟩,
  ⟨4005910,4258519⟩,
  ⟨4005749,4258366⟩,
  ⟨4005588,4258214⟩,
  ⟨4005427,4258062⟩,
  ⟨4005266,4257910⟩,
  ⟨4005105,4257757⟩,
  ⟨4004944,4257605⟩,
  ⟨4004784,4257453⟩,
  ⟨4004623,4257301⟩
]

theorem screenA148300Block02912_02944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02912 screenA148300Boundary02944 screenA148300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2912 screenA148300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02944_02976 : List CellEndpoint := [
  ⟨4004463,4257149⟩,
  ⟨4004302,4256997⟩,
  ⟨4004142,4256846⟩,
  ⟨4003981,4256694⟩,
  ⟨4003821,4256542⟩,
  ⟨4003660,4256390⟩,
  ⟨4003500,4256239⟩,
  ⟨4003340,4256087⟩,
  ⟨4003180,4255935⟩,
  ⟨4003020,4255784⟩,
  ⟨4002859,4255632⟩,
  ⟨4002699,4255481⟩,
  ⟨4002539,4255330⟩,
  ⟨4002379,4255178⟩,
  ⟨4002220,4255027⟩,
  ⟨4002060,4254876⟩,
  ⟨4001900,4254724⟩,
  ⟨4001740,4254573⟩,
  ⟨4001580,4254422⟩,
  ⟨4001421,4254271⟩,
  ⟨4001261,4254120⟩,
  ⟨4001102,4253969⟩,
  ⟨4000942,4253818⟩,
  ⟨4000783,4253667⟩,
  ⟨4000623,4253516⟩,
  ⟨4000464,4253366⟩,
  ⟨4000304,4253215⟩,
  ⟨4000145,4253064⟩,
  ⟨3999986,4252913⟩,
  ⟨3999827,4252763⟩,
  ⟨3999668,4252612⟩,
  ⟨3999509,4252462⟩
]

theorem screenA148300Block02944_02976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02944 screenA148300Boundary02976 screenA148300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2944 screenA148300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02976_03008 : List CellEndpoint := [
  ⟨3999350,4252311⟩,
  ⟨3999191,4252161⟩,
  ⟨3999032,4252010⟩,
  ⟨3998873,4251860⟩,
  ⟨3998714,4251710⟩,
  ⟨3998555,4251559⟩,
  ⟨3998396,4251409⟩,
  ⟨3998238,4251259⟩,
  ⟨3998079,4251109⟩,
  ⟨3997920,4250959⟩,
  ⟨3997762,4250809⟩,
  ⟨3997603,4250659⟩,
  ⟨3997445,4250509⟩,
  ⟨3997286,4250359⟩,
  ⟨3997128,4250209⟩,
  ⟨3996970,4250059⟩,
  ⟨3996811,4249910⟩,
  ⟨3996653,4249760⟩,
  ⟨3996495,4249610⟩,
  ⟨3996337,4249461⟩,
  ⟨3996179,4249311⟩,
  ⟨3996021,4249162⟩,
  ⟨3995863,4249012⟩,
  ⟨3995705,4248863⟩,
  ⟨3995547,4248713⟩,
  ⟨3995389,4248564⟩,
  ⟨3995231,4248415⟩,
  ⟨3995073,4248265⟩,
  ⟨3994916,4248116⟩,
  ⟨3994758,4247967⟩,
  ⟨3994600,4247818⟩,
  ⟨3994443,4247669⟩
]

theorem screenA148300Block02976_03008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02976 screenA148300Boundary03008 screenA148300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2976 screenA148300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03008_03040 : List CellEndpoint := [
  ⟨3994285,4247520⟩,
  ⟨3994128,4247371⟩,
  ⟨3993970,4247222⟩,
  ⟨3993813,4247073⟩,
  ⟨3993656,4246924⟩,
  ⟨3993498,4246775⟩,
  ⟨3993341,4246627⟩,
  ⟨3993184,4246478⟩,
  ⟨3993027,4246329⟩,
  ⟨3992870,4246181⟩,
  ⟨3992713,4246032⟩,
  ⟨3992556,4245883⟩,
  ⟨3992399,4245735⟩,
  ⟨3992242,4245586⟩,
  ⟨3992085,4245438⟩,
  ⟨3991928,4245290⟩,
  ⟨3991771,4245141⟩,
  ⟨3991614,4244993⟩,
  ⟨3991458,4244845⟩,
  ⟨3991301,4244697⟩,
  ⟨3991145,4244549⟩,
  ⟨3990988,4244400⟩,
  ⟨3990831,4244252⟩,
  ⟨3990675,4244104⟩,
  ⟨3990519,4243956⟩,
  ⟨3990362,4243809⟩,
  ⟨3990206,4243661⟩,
  ⟨3990050,4243513⟩,
  ⟨3989893,4243365⟩,
  ⟨3989737,4243217⟩,
  ⟨3989581,4243070⟩,
  ⟨3989425,4242922⟩
]

theorem screenA148300Block03008_03040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03008 screenA148300Boundary03040 screenA148300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3008 screenA148300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03040_03072 : List CellEndpoint := [
  ⟨3989269,4242774⟩,
  ⟨3989113,4242627⟩,
  ⟨3988957,4242479⟩,
  ⟨3988801,4242332⟩,
  ⟨3988645,4242184⟩,
  ⟨3988489,4242037⟩,
  ⟨3988334,4241890⟩,
  ⟨3988178,4241742⟩,
  ⟨3988022,4241595⟩,
  ⟨3987867,4241448⟩,
  ⟨3987711,4241301⟩,
  ⟨3987555,4241153⟩,
  ⟨3987400,4241006⟩,
  ⟨3987244,4240859⟩,
  ⟨3987089,4240712⟩,
  ⟨3986934,4240565⟩,
  ⟨3986778,4240418⟩,
  ⟨3986623,4240272⟩,
  ⟨3986468,4240125⟩,
  ⟨3986313,4239978⟩,
  ⟨3986158,4239831⟩,
  ⟨3986002,4239685⟩,
  ⟨3985847,4239538⟩,
  ⟨3985692,4239391⟩,
  ⟨3985537,4239245⟩,
  ⟨3985383,4239098⟩,
  ⟨3985228,4238952⟩,
  ⟨3985073,4238805⟩,
  ⟨3984918,4238659⟩,
  ⟨3984763,4238512⟩,
  ⟨3984609,4238366⟩,
  ⟨3984454,4238220⟩
]

theorem screenA148300Block03040_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03040 screenA148300Boundary03072 screenA148300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3040 screenA148300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02560_02624 : List CellEndpoint := screenA148300Rows02560_02592++screenA148300Rows02592_02624
theorem screenA148300Block02560_02624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02560 screenA148300Boundary02624 screenA148300Rows02560_02624 :=
  screenA148300Block02560_02592.append screenA148300Block02592_02624

def screenA148300Rows02624_02688 : List CellEndpoint := screenA148300Rows02624_02656++screenA148300Rows02656_02688
theorem screenA148300Block02624_02688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02624 screenA148300Boundary02688 screenA148300Rows02624_02688 :=
  screenA148300Block02624_02656.append screenA148300Block02656_02688

def screenA148300Rows02560_02688 : List CellEndpoint := screenA148300Rows02560_02624++screenA148300Rows02624_02688
theorem screenA148300Block02560_02688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02560 screenA148300Boundary02688 screenA148300Rows02560_02688 :=
  screenA148300Block02560_02624.append screenA148300Block02624_02688

def screenA148300Rows02688_02752 : List CellEndpoint := screenA148300Rows02688_02720++screenA148300Rows02720_02752
theorem screenA148300Block02688_02752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02688 screenA148300Boundary02752 screenA148300Rows02688_02752 :=
  screenA148300Block02688_02720.append screenA148300Block02720_02752

def screenA148300Rows02752_02816 : List CellEndpoint := screenA148300Rows02752_02784++screenA148300Rows02784_02816
theorem screenA148300Block02752_02816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02752 screenA148300Boundary02816 screenA148300Rows02752_02816 :=
  screenA148300Block02752_02784.append screenA148300Block02784_02816

def screenA148300Rows02688_02816 : List CellEndpoint := screenA148300Rows02688_02752++screenA148300Rows02752_02816
theorem screenA148300Block02688_02816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02688 screenA148300Boundary02816 screenA148300Rows02688_02816 :=
  screenA148300Block02688_02752.append screenA148300Block02752_02816

def screenA148300Rows02560_02816 : List CellEndpoint := screenA148300Rows02560_02688++screenA148300Rows02688_02816
theorem screenA148300Block02560_02816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02560 screenA148300Boundary02816 screenA148300Rows02560_02816 :=
  screenA148300Block02560_02688.append screenA148300Block02688_02816

def screenA148300Rows02816_02880 : List CellEndpoint := screenA148300Rows02816_02848++screenA148300Rows02848_02880
theorem screenA148300Block02816_02880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02816 screenA148300Boundary02880 screenA148300Rows02816_02880 :=
  screenA148300Block02816_02848.append screenA148300Block02848_02880

def screenA148300Rows02880_02944 : List CellEndpoint := screenA148300Rows02880_02912++screenA148300Rows02912_02944
theorem screenA148300Block02880_02944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02880 screenA148300Boundary02944 screenA148300Rows02880_02944 :=
  screenA148300Block02880_02912.append screenA148300Block02912_02944

def screenA148300Rows02816_02944 : List CellEndpoint := screenA148300Rows02816_02880++screenA148300Rows02880_02944
theorem screenA148300Block02816_02944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02816 screenA148300Boundary02944 screenA148300Rows02816_02944 :=
  screenA148300Block02816_02880.append screenA148300Block02880_02944

def screenA148300Rows02944_03008 : List CellEndpoint := screenA148300Rows02944_02976++screenA148300Rows02976_03008
theorem screenA148300Block02944_03008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02944 screenA148300Boundary03008 screenA148300Rows02944_03008 :=
  screenA148300Block02944_02976.append screenA148300Block02976_03008

def screenA148300Rows03008_03072 : List CellEndpoint := screenA148300Rows03008_03040++screenA148300Rows03040_03072
theorem screenA148300Block03008_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03008 screenA148300Boundary03072 screenA148300Rows03008_03072 :=
  screenA148300Block03008_03040.append screenA148300Block03040_03072

def screenA148300Rows02944_03072 : List CellEndpoint := screenA148300Rows02944_03008++screenA148300Rows03008_03072
theorem screenA148300Block02944_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02944 screenA148300Boundary03072 screenA148300Rows02944_03072 :=
  screenA148300Block02944_03008.append screenA148300Block03008_03072

def screenA148300Rows02816_03072 : List CellEndpoint := screenA148300Rows02816_02944++screenA148300Rows02944_03072
theorem screenA148300Block02816_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02816 screenA148300Boundary03072 screenA148300Rows02816_03072 :=
  screenA148300Block02816_02944.append screenA148300Block02944_03072

def screenA148300Rows02560_03072 : List CellEndpoint := screenA148300Rows02560_02816++screenA148300Rows02816_03072
theorem screenA148300Block02560_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02560 screenA148300Boundary03072 screenA148300Rows02560_03072 :=
  screenA148300Block02560_02816.append screenA148300Block02816_03072

end V8.RealModel.ScreenGrid
