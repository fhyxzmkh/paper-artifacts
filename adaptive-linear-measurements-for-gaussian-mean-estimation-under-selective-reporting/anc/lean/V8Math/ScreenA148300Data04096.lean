import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows04096_04128 : List CellEndpoint := [
  ⟨3845498,4107022⟩,
  ⟨3845378,4106909⟩,
  ⟨3845259,4106797⟩,
  ⟨3845139,4106684⟩,
  ⟨3845019,4106571⟩,
  ⟨3844900,4106458⟩,
  ⟨3844780,4106346⟩,
  ⟨3844661,4106233⟩,
  ⟨3844541,4106120⟩,
  ⟨3844422,4106008⟩,
  ⟨3844302,4105895⟩,
  ⟨3844183,4105783⟩,
  ⟨3844063,4105670⟩,
  ⟨3843944,4105558⟩,
  ⟨3843824,4105445⟩,
  ⟨3843705,4105333⟩,
  ⟨3843586,4105220⟩,
  ⟨3843466,4105108⟩,
  ⟨3843347,4104995⟩,
  ⟨3843228,4104883⟩,
  ⟨3843109,4104771⟩,
  ⟨3842990,4104658⟩,
  ⟨3842870,4104546⟩,
  ⟨3842751,4104434⟩,
  ⟨3842632,4104322⟩,
  ⟨3842513,4104209⟩,
  ⟨3842394,4104097⟩,
  ⟨3842275,4103985⟩,
  ⟨3842156,4103873⟩,
  ⟨3842037,4103761⟩,
  ⟨3841918,4103649⟩,
  ⟨3841799,4103537⟩
]

theorem screenA148300Block04096_04128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary04128 screenA148300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4096 screenA148300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04128_04160 : List CellEndpoint := [
  ⟨3841680,4103424⟩,
  ⟨3841561,4103312⟩,
  ⟨3841442,4103200⟩,
  ⟨3841323,4103088⟩,
  ⟨3841205,4102976⟩,
  ⟨3841086,4102865⟩,
  ⟨3840967,4102753⟩,
  ⟨3840848,4102641⟩,
  ⟨3840730,4102529⟩,
  ⟨3840611,4102417⟩,
  ⟨3840492,4102305⟩,
  ⟨3840374,4102193⟩,
  ⟨3840255,4102082⟩,
  ⟨3840136,4101970⟩,
  ⟨3840018,4101858⟩,
  ⟨3839899,4101747⟩,
  ⟨3839781,4101635⟩,
  ⟨3839662,4101523⟩,
  ⟨3839544,4101412⟩,
  ⟨3839425,4101300⟩,
  ⟨3839307,4101189⟩,
  ⟨3839189,4101077⟩,
  ⟨3839070,4100965⟩,
  ⟨3838952,4100854⟩,
  ⟨3838834,4100742⟩,
  ⟨3838715,4100631⟩,
  ⟨3838597,4100520⟩,
  ⟨3838479,4100408⟩,
  ⟨3838361,4100297⟩,
  ⟨3838242,4100185⟩,
  ⟨3838124,4100074⟩,
  ⟨3838006,4099963⟩
]

theorem screenA148300Block04128_04160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04128 screenA148300Boundary04160 screenA148300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4128 screenA148300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04160_04192 : List CellEndpoint := [
  ⟨3837888,4099852⟩,
  ⟨3837770,4099740⟩,
  ⟨3837652,4099629⟩,
  ⟨3837534,4099518⟩,
  ⟨3837416,4099407⟩,
  ⟨3837298,4099296⟩,
  ⟨3837180,4099184⟩,
  ⟨3837062,4099073⟩,
  ⟨3836944,4098962⟩,
  ⟨3836826,4098851⟩,
  ⟨3836708,4098740⟩,
  ⟨3836591,4098629⟩,
  ⟨3836473,4098518⟩,
  ⟨3836355,4098407⟩,
  ⟨3836237,4098296⟩,
  ⟨3836119,4098185⟩,
  ⟨3836002,4098074⟩,
  ⟨3835884,4097964⟩,
  ⟨3835766,4097853⟩,
  ⟨3835649,4097742⟩,
  ⟨3835531,4097631⟩,
  ⟨3835414,4097520⟩,
  ⟨3835296,4097410⟩,
  ⟨3835178,4097299⟩,
  ⟨3835061,4097188⟩,
  ⟨3834943,4097077⟩,
  ⟨3834826,4096967⟩,
  ⟨3834709,4096856⟩,
  ⟨3834591,4096745⟩,
  ⟨3834474,4096635⟩,
  ⟨3834356,4096524⟩,
  ⟨3834239,4096414⟩
]

theorem screenA148300Block04160_04192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04160 screenA148300Boundary04192 screenA148300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4160 screenA148300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04192_04224 : List CellEndpoint := [
  ⟨3834122,4096303⟩,
  ⟨3834004,4096193⟩,
  ⟨3833887,4096082⟩,
  ⟨3833770,4095972⟩,
  ⟨3833653,4095861⟩,
  ⟨3833536,4095751⟩,
  ⟨3833418,4095641⟩,
  ⟨3833301,4095530⟩,
  ⟨3833184,4095420⟩,
  ⟨3833067,4095310⟩,
  ⟨3832950,4095199⟩,
  ⟨3832833,4095089⟩,
  ⟨3832716,4094979⟩,
  ⟨3832599,4094869⟩,
  ⟨3832482,4094759⟩,
  ⟨3832365,4094648⟩,
  ⟨3832248,4094538⟩,
  ⟨3832131,4094428⟩,
  ⟨3832014,4094318⟩,
  ⟨3831897,4094208⟩,
  ⟨3831781,4094098⟩,
  ⟨3831664,4093988⟩,
  ⟨3831547,4093878⟩,
  ⟨3831430,4093768⟩,
  ⟨3831314,4093658⟩,
  ⟨3831197,4093548⟩,
  ⟨3831080,4093438⟩,
  ⟨3830964,4093328⟩,
  ⟨3830847,4093218⟩,
  ⟨3830730,4093109⟩,
  ⟨3830614,4092999⟩,
  ⟨3830497,4092889⟩
]

theorem screenA148300Block04192_04224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04192 screenA148300Boundary04224 screenA148300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4192 screenA148300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04224_04256 : List CellEndpoint := [
  ⟨3830381,4092779⟩,
  ⟨3830264,4092669⟩,
  ⟨3830148,4092560⟩,
  ⟨3830031,4092450⟩,
  ⟨3829915,4092340⟩,
  ⟨3829798,4092231⟩,
  ⟨3829682,4092121⟩,
  ⟨3829566,4092012⟩,
  ⟨3829449,4091902⟩,
  ⟨3829333,4091792⟩,
  ⟨3829217,4091683⟩,
  ⟨3829100,4091573⟩,
  ⟨3828984,4091464⟩,
  ⟨3828868,4091354⟩,
  ⟨3828752,4091245⟩,
  ⟨3828636,4091136⟩,
  ⟨3828520,4091026⟩,
  ⟨3828403,4090917⟩,
  ⟨3828287,4090807⟩,
  ⟨3828171,4090698⟩,
  ⟨3828055,4090589⟩,
  ⟨3827939,4090480⟩,
  ⟨3827823,4090370⟩,
  ⟨3827707,4090261⟩,
  ⟨3827591,4090152⟩,
  ⟨3827475,4090043⟩,
  ⟨3827359,4089934⟩,
  ⟨3827244,4089824⟩,
  ⟨3827128,4089715⟩,
  ⟨3827012,4089606⟩,
  ⟨3826896,4089497⟩,
  ⟨3826780,4089388⟩
]

theorem screenA148300Block04224_04256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04224 screenA148300Boundary04256 screenA148300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4224 screenA148300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04256_04288 : List CellEndpoint := [
  ⟨3826665,4089279⟩,
  ⟨3826549,4089170⟩,
  ⟨3826433,4089061⟩,
  ⟨3826317,4088952⟩,
  ⟨3826202,4088843⟩,
  ⟨3826086,4088734⟩,
  ⟨3825971,4088625⟩,
  ⟨3825855,4088517⟩,
  ⟨3825739,4088408⟩,
  ⟨3825624,4088299⟩,
  ⟨3825508,4088190⟩,
  ⟨3825393,4088081⟩,
  ⟨3825277,4087973⟩,
  ⟨3825162,4087864⟩,
  ⟨3825047,4087755⟩,
  ⟨3824931,4087646⟩,
  ⟨3824816,4087538⟩,
  ⟨3824700,4087429⟩,
  ⟨3824585,4087321⟩,
  ⟨3824470,4087212⟩,
  ⟨3824355,4087103⟩,
  ⟨3824239,4086995⟩,
  ⟨3824124,4086886⟩,
  ⟨3824009,4086778⟩,
  ⟨3823894,4086669⟩,
  ⟨3823779,4086561⟩,
  ⟨3823663,4086452⟩,
  ⟨3823548,4086344⟩,
  ⟨3823433,4086236⟩,
  ⟨3823318,4086127⟩,
  ⟨3823203,4086019⟩,
  ⟨3823088,4085911⟩
]

theorem screenA148300Block04256_04288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04256 screenA148300Boundary04288 screenA148300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4256 screenA148300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04288_04320 : List CellEndpoint := [
  ⟨3822973,4085802⟩,
  ⟨3822858,4085694⟩,
  ⟨3822743,4085586⟩,
  ⟨3822628,4085478⟩,
  ⟨3822513,4085369⟩,
  ⟨3822398,4085261⟩,
  ⟨3822284,4085153⟩,
  ⟨3822169,4085045⟩,
  ⟨3822054,4084937⟩,
  ⟨3821939,4084829⟩,
  ⟨3821824,4084721⟩,
  ⟨3821710,4084613⟩,
  ⟨3821595,4084505⟩,
  ⟨3821480,4084397⟩,
  ⟨3821366,4084289⟩,
  ⟨3821251,4084181⟩,
  ⟨3821136,4084073⟩,
  ⟨3821022,4083965⟩,
  ⟨3820907,4083857⟩,
  ⟨3820793,4083749⟩,
  ⟨3820678,4083641⟩,
  ⟨3820564,4083533⟩,
  ⟨3820449,4083426⟩,
  ⟨3820335,4083318⟩,
  ⟨3820220,4083210⟩,
  ⟨3820106,4083102⟩,
  ⟨3819992,4082995⟩,
  ⟨3819877,4082887⟩,
  ⟨3819763,4082779⟩,
  ⟨3819649,4082672⟩,
  ⟨3819534,4082564⟩,
  ⟨3819420,4082456⟩
]

theorem screenA148300Block04288_04320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04288 screenA148300Boundary04320 screenA148300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4288 screenA148300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04320_04352 : List CellEndpoint := [
  ⟨3819306,4082349⟩,
  ⟨3819191,4082241⟩,
  ⟨3819077,4082134⟩,
  ⟨3818963,4082026⟩,
  ⟨3818849,4081919⟩,
  ⟨3818735,4081811⟩,
  ⟨3818621,4081704⟩,
  ⟨3818507,4081597⟩,
  ⟨3818393,4081489⟩,
  ⟨3818279,4081382⟩,
  ⟨3818165,4081274⟩,
  ⟨3818051,4081167⟩,
  ⟨3817937,4081060⟩,
  ⟨3817823,4080953⟩,
  ⟨3817709,4080845⟩,
  ⟨3817595,4080738⟩,
  ⟨3817481,4080631⟩,
  ⟨3817367,4080524⟩,
  ⟨3817253,4080416⟩,
  ⟨3817140,4080309⟩,
  ⟨3817026,4080202⟩,
  ⟨3816912,4080095⟩,
  ⟨3816798,4079988⟩,
  ⟨3816685,4079881⟩,
  ⟨3816571,4079774⟩,
  ⟨3816457,4079667⟩,
  ⟨3816344,4079560⟩,
  ⟨3816230,4079453⟩,
  ⟨3816116,4079346⟩,
  ⟨3816003,4079239⟩,
  ⟨3815889,4079132⟩,
  ⟨3815776,4079025⟩
]

theorem screenA148300Block04320_04352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04320 screenA148300Boundary04352 screenA148300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4320 screenA148300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04352_04384 : List CellEndpoint := [
  ⟨3815662,4078918⟩,
  ⟨3815549,4078811⟩,
  ⟨3815435,4078705⟩,
  ⟨3815322,4078598⟩,
  ⟨3815208,4078491⟩,
  ⟨3815095,4078384⟩,
  ⟨3814982,4078278⟩,
  ⟨3814868,4078171⟩,
  ⟨3814755,4078064⟩,
  ⟨3814642,4077958⟩,
  ⟨3814528,4077851⟩,
  ⟨3814415,4077744⟩,
  ⟨3814302,4077638⟩,
  ⟨3814189,4077531⟩,
  ⟨3814076,4077425⟩,
  ⟨3813962,4077318⟩,
  ⟨3813849,4077212⟩,
  ⟨3813736,4077105⟩,
  ⟨3813623,4076999⟩,
  ⟨3813510,4076892⟩,
  ⟨3813397,4076786⟩,
  ⟨3813284,4076679⟩,
  ⟨3813171,4076573⟩,
  ⟨3813058,4076467⟩,
  ⟨3812945,4076360⟩,
  ⟨3812832,4076254⟩,
  ⟨3812719,4076148⟩,
  ⟨3812606,4076041⟩,
  ⟨3812494,4075935⟩,
  ⟨3812381,4075829⟩,
  ⟨3812268,4075723⟩,
  ⟨3812155,4075616⟩
]

theorem screenA148300Block04352_04384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04352 screenA148300Boundary04384 screenA148300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4352 screenA148300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04384_04416 : List CellEndpoint := [
  ⟨3812042,4075510⟩,
  ⟨3811930,4075404⟩,
  ⟨3811817,4075298⟩,
  ⟨3811704,4075192⟩,
  ⟨3811591,4075086⟩,
  ⟨3811479,4074980⟩,
  ⟨3811366,4074874⟩,
  ⟨3811254,4074768⟩,
  ⟨3811141,4074662⟩,
  ⟨3811028,4074556⟩,
  ⟨3810916,4074450⟩,
  ⟨3810803,4074344⟩,
  ⟨3810691,4074238⟩,
  ⟨3810578,4074132⟩,
  ⟨3810466,4074026⟩,
  ⟨3810353,4073920⟩,
  ⟨3810241,4073815⟩,
  ⟨3810129,4073709⟩,
  ⟨3810016,4073603⟩,
  ⟨3809904,4073497⟩,
  ⟨3809792,4073392⟩,
  ⟨3809679,4073286⟩,
  ⟨3809567,4073180⟩,
  ⟨3809455,4073075⟩,
  ⟨3809343,4072969⟩,
  ⟨3809230,4072863⟩,
  ⟨3809118,4072758⟩,
  ⟨3809006,4072652⟩,
  ⟨3808894,4072547⟩,
  ⟨3808782,4072441⟩,
  ⟨3808670,4072335⟩,
  ⟨3808558,4072230⟩
]

theorem screenA148300Block04384_04416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04384 screenA148300Boundary04416 screenA148300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4384 screenA148300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04416_04448 : List CellEndpoint := [
  ⟨3808446,4072124⟩,
  ⟨3808334,4072019⟩,
  ⟨3808221,4071914⟩,
  ⟨3808110,4071808⟩,
  ⟨3807998,4071703⟩,
  ⟨3807886,4071597⟩,
  ⟨3807774,4071492⟩,
  ⟨3807662,4071387⟩,
  ⟨3807550,4071281⟩,
  ⟨3807438,4071176⟩,
  ⟨3807326,4071071⟩,
  ⟨3807214,4070966⟩,
  ⟨3807103,4070860⟩,
  ⟨3806991,4070755⟩,
  ⟨3806879,4070650⟩,
  ⟨3806767,4070545⟩,
  ⟨3806656,4070440⟩,
  ⟨3806544,4070335⟩,
  ⟨3806432,4070230⟩,
  ⟨3806321,4070125⟩,
  ⟨3806209,4070020⟩,
  ⟨3806098,4069914⟩,
  ⟨3805986,4069809⟩,
  ⟨3805875,4069704⟩,
  ⟨3805763,4069600⟩,
  ⟨3805651,4069495⟩,
  ⟨3805540,4069390⟩,
  ⟨3805429,4069285⟩,
  ⟨3805317,4069180⟩,
  ⟨3805206,4069075⟩,
  ⟨3805094,4068970⟩,
  ⟨3804983,4068865⟩
]

theorem screenA148300Block04416_04448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04416 screenA148300Boundary04448 screenA148300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4416 screenA148300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04448_04480 : List CellEndpoint := [
  ⟨3804872,4068761⟩,
  ⟨3804760,4068656⟩,
  ⟨3804649,4068551⟩,
  ⟨3804538,4068446⟩,
  ⟨3804427,4068342⟩,
  ⟨3804315,4068237⟩,
  ⟨3804204,4068132⟩,
  ⟨3804093,4068028⟩,
  ⟨3803982,4067923⟩,
  ⟨3803871,4067818⟩,
  ⟨3803759,4067714⟩,
  ⟨3803648,4067609⟩,
  ⟨3803537,4067505⟩,
  ⟨3803426,4067400⟩,
  ⟨3803315,4067296⟩,
  ⟨3803204,4067191⟩,
  ⟨3803093,4067087⟩,
  ⟨3802982,4066982⟩,
  ⟨3802871,4066878⟩,
  ⟨3802760,4066774⟩,
  ⟨3802649,4066669⟩,
  ⟨3802539,4066565⟩,
  ⟨3802428,4066460⟩,
  ⟨3802317,4066356⟩,
  ⟨3802206,4066252⟩,
  ⟨3802095,4066148⟩,
  ⟨3801985,4066043⟩,
  ⟨3801874,4065939⟩,
  ⟨3801763,4065835⟩,
  ⟨3801652,4065731⟩,
  ⟨3801542,4065627⟩,
  ⟨3801431,4065522⟩
]

theorem screenA148300Block04448_04480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04448 screenA148300Boundary04480 screenA148300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4448 screenA148300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04480_04512 : List CellEndpoint := [
  ⟨3801320,4065418⟩,
  ⟨3801210,4065314⟩,
  ⟨3801099,4065210⟩,
  ⟨3800989,4065106⟩,
  ⟨3800878,4065002⟩,
  ⟨3800767,4064898⟩,
  ⟨3800657,4064794⟩,
  ⟨3800546,4064690⟩,
  ⟨3800436,4064586⟩,
  ⟨3800326,4064482⟩,
  ⟨3800215,4064378⟩,
  ⟨3800105,4064274⟩,
  ⟨3799994,4064171⟩,
  ⟨3799884,4064067⟩,
  ⟨3799774,4063963⟩,
  ⟨3799663,4063859⟩,
  ⟨3799553,4063755⟩,
  ⟨3799443,4063651⟩,
  ⟨3799333,4063548⟩,
  ⟨3799222,4063444⟩,
  ⟨3799112,4063340⟩,
  ⟨3799002,4063237⟩,
  ⟨3798892,4063133⟩,
  ⟨3798782,4063029⟩,
  ⟨3798671,4062926⟩,
  ⟨3798561,4062822⟩,
  ⟨3798451,4062718⟩,
  ⟨3798341,4062615⟩,
  ⟨3798231,4062511⟩,
  ⟨3798121,4062408⟩,
  ⟨3798011,4062304⟩,
  ⟨3797901,4062201⟩
]

theorem screenA148300Block04480_04512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04480 screenA148300Boundary04512 screenA148300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4480 screenA148300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04512_04544 : List CellEndpoint := [
  ⟨3797791,4062097⟩,
  ⟨3797681,4061994⟩,
  ⟨3797571,4061891⟩,
  ⟨3797462,4061787⟩,
  ⟨3797352,4061684⟩,
  ⟨3797242,4061580⟩,
  ⟨3797132,4061477⟩,
  ⟨3797022,4061374⟩,
  ⟨3796912,4061270⟩,
  ⟨3796803,4061167⟩,
  ⟨3796693,4061064⟩,
  ⟨3796583,4060961⟩,
  ⟨3796474,4060857⟩,
  ⟨3796364,4060754⟩,
  ⟨3796254,4060651⟩,
  ⟨3796145,4060548⟩,
  ⟨3796035,4060445⟩,
  ⟨3795925,4060342⟩,
  ⟨3795816,4060239⟩,
  ⟨3795706,4060136⟩,
  ⟨3795597,4060033⟩,
  ⟨3795487,4059929⟩,
  ⟨3795378,4059826⟩,
  ⟨3795268,4059723⟩,
  ⟨3795159,4059621⟩,
  ⟨3795049,4059518⟩,
  ⟨3794940,4059415⟩,
  ⟨3794831,4059312⟩,
  ⟨3794721,4059209⟩,
  ⟨3794612,4059106⟩,
  ⟨3794503,4059003⟩,
  ⟨3794393,4058900⟩
]

theorem screenA148300Block04512_04544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04512 screenA148300Boundary04544 screenA148300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4512 screenA148300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04544_04576 : List CellEndpoint := [
  ⟨3794284,4058798⟩,
  ⟨3794175,4058695⟩,
  ⟨3794066,4058592⟩,
  ⟨3793956,4058489⟩,
  ⟨3793847,4058386⟩,
  ⟨3793738,4058284⟩,
  ⟨3793629,4058181⟩,
  ⟨3793520,4058078⟩,
  ⟨3793411,4057976⟩,
  ⟨3793302,4057873⟩,
  ⟨3793193,4057771⟩,
  ⟨3793084,4057668⟩,
  ⟨3792975,4057565⟩,
  ⟨3792866,4057463⟩,
  ⟨3792757,4057360⟩,
  ⟨3792648,4057258⟩,
  ⟨3792539,4057155⟩,
  ⟨3792430,4057053⟩,
  ⟨3792321,4056950⟩,
  ⟨3792212,4056848⟩,
  ⟨3792103,4056746⟩,
  ⟨3791994,4056643⟩,
  ⟨3791886,4056541⟩,
  ⟨3791777,4056439⟩,
  ⟨3791668,4056336⟩,
  ⟨3791559,4056234⟩,
  ⟨3791451,4056132⟩,
  ⟨3791342,4056029⟩,
  ⟨3791233,4055927⟩,
  ⟨3791125,4055825⟩,
  ⟨3791016,4055723⟩,
  ⟨3790907,4055621⟩
]

theorem screenA148300Block04544_04576 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04544 screenA148300Boundary04576 screenA148300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4544 screenA148300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04576_04608 : List CellEndpoint := [
  ⟨3790799,4055518⟩,
  ⟨3790690,4055416⟩,
  ⟨3790582,4055314⟩,
  ⟨3790473,4055212⟩,
  ⟨3790364,4055110⟩,
  ⟨3790256,4055008⟩,
  ⟨3790147,4054906⟩,
  ⟨3790039,4054804⟩,
  ⟨3789931,4054702⟩,
  ⟨3789822,4054600⟩,
  ⟨3789714,4054498⟩,
  ⟨3789605,4054396⟩,
  ⟨3789497,4054294⟩,
  ⟨3789389,4054192⟩,
  ⟨3789280,4054090⟩,
  ⟨3789172,4053988⟩,
  ⟨3789064,4053886⟩,
  ⟨3788956,4053785⟩,
  ⟨3788847,4053683⟩,
  ⟨3788739,4053581⟩,
  ⟨3788631,4053479⟩,
  ⟨3788523,4053378⟩,
  ⟨3788415,4053276⟩,
  ⟨3788307,4053174⟩,
  ⟨3788199,4053072⟩,
  ⟨3788090,4052971⟩,
  ⟨3787982,4052869⟩,
  ⟨3787874,4052768⟩,
  ⟨3787766,4052666⟩,
  ⟨3787658,4052564⟩,
  ⟨3787550,4052463⟩,
  ⟨3787442,4052361⟩
]

theorem screenA148300Block04576_04608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04576 screenA148300Boundary04608 screenA148300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 4576 screenA148300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows04096_04160 : List CellEndpoint := screenA148300Rows04096_04128++screenA148300Rows04128_04160
theorem screenA148300Block04096_04160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary04160 screenA148300Rows04096_04160 :=
  screenA148300Block04096_04128.append screenA148300Block04128_04160

def screenA148300Rows04160_04224 : List CellEndpoint := screenA148300Rows04160_04192++screenA148300Rows04192_04224
theorem screenA148300Block04160_04224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04160 screenA148300Boundary04224 screenA148300Rows04160_04224 :=
  screenA148300Block04160_04192.append screenA148300Block04192_04224

def screenA148300Rows04096_04224 : List CellEndpoint := screenA148300Rows04096_04160++screenA148300Rows04160_04224
theorem screenA148300Block04096_04224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary04224 screenA148300Rows04096_04224 :=
  screenA148300Block04096_04160.append screenA148300Block04160_04224

def screenA148300Rows04224_04288 : List CellEndpoint := screenA148300Rows04224_04256++screenA148300Rows04256_04288
theorem screenA148300Block04224_04288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04224 screenA148300Boundary04288 screenA148300Rows04224_04288 :=
  screenA148300Block04224_04256.append screenA148300Block04256_04288

def screenA148300Rows04288_04352 : List CellEndpoint := screenA148300Rows04288_04320++screenA148300Rows04320_04352
theorem screenA148300Block04288_04352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04288 screenA148300Boundary04352 screenA148300Rows04288_04352 :=
  screenA148300Block04288_04320.append screenA148300Block04320_04352

def screenA148300Rows04224_04352 : List CellEndpoint := screenA148300Rows04224_04288++screenA148300Rows04288_04352
theorem screenA148300Block04224_04352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04224 screenA148300Boundary04352 screenA148300Rows04224_04352 :=
  screenA148300Block04224_04288.append screenA148300Block04288_04352

def screenA148300Rows04096_04352 : List CellEndpoint := screenA148300Rows04096_04224++screenA148300Rows04224_04352
theorem screenA148300Block04096_04352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary04352 screenA148300Rows04096_04352 :=
  screenA148300Block04096_04224.append screenA148300Block04224_04352

def screenA148300Rows04352_04416 : List CellEndpoint := screenA148300Rows04352_04384++screenA148300Rows04384_04416
theorem screenA148300Block04352_04416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04352 screenA148300Boundary04416 screenA148300Rows04352_04416 :=
  screenA148300Block04352_04384.append screenA148300Block04384_04416

def screenA148300Rows04416_04480 : List CellEndpoint := screenA148300Rows04416_04448++screenA148300Rows04448_04480
theorem screenA148300Block04416_04480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04416 screenA148300Boundary04480 screenA148300Rows04416_04480 :=
  screenA148300Block04416_04448.append screenA148300Block04448_04480

def screenA148300Rows04352_04480 : List CellEndpoint := screenA148300Rows04352_04416++screenA148300Rows04416_04480
theorem screenA148300Block04352_04480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04352 screenA148300Boundary04480 screenA148300Rows04352_04480 :=
  screenA148300Block04352_04416.append screenA148300Block04416_04480

def screenA148300Rows04480_04544 : List CellEndpoint := screenA148300Rows04480_04512++screenA148300Rows04512_04544
theorem screenA148300Block04480_04544 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04480 screenA148300Boundary04544 screenA148300Rows04480_04544 :=
  screenA148300Block04480_04512.append screenA148300Block04512_04544

def screenA148300Rows04544_04608 : List CellEndpoint := screenA148300Rows04544_04576++screenA148300Rows04576_04608
theorem screenA148300Block04544_04608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04544 screenA148300Boundary04608 screenA148300Rows04544_04608 :=
  screenA148300Block04544_04576.append screenA148300Block04576_04608

def screenA148300Rows04480_04608 : List CellEndpoint := screenA148300Rows04480_04544++screenA148300Rows04544_04608
theorem screenA148300Block04480_04608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04480 screenA148300Boundary04608 screenA148300Rows04480_04608 :=
  screenA148300Block04480_04544.append screenA148300Block04544_04608

def screenA148300Rows04352_04608 : List CellEndpoint := screenA148300Rows04352_04480++screenA148300Rows04480_04608
theorem screenA148300Block04352_04608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04352 screenA148300Boundary04608 screenA148300Rows04352_04608 :=
  screenA148300Block04352_04480.append screenA148300Block04480_04608

def screenA148300Rows04096_04608 : List CellEndpoint := screenA148300Rows04096_04352++screenA148300Rows04352_04608
theorem screenA148300Block04096_04608 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary04608 screenA148300Rows04096_04608 :=
  screenA148300Block04096_04352.append screenA148300Block04352_04608

end V8.RealModel.ScreenGrid
