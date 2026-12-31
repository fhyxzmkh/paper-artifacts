import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows12288_12320 : List CellEndpoint := [
  ⟨3232461,3540339⟩,
  ⟨3232413,3540296⟩,
  ⟨3232364,3540253⟩,
  ⟨3232316,3540210⟩,
  ⟨3232268,3540167⟩,
  ⟨3232219,3540124⟩,
  ⟨3232171,3540081⟩,
  ⟨3232123,3540038⟩,
  ⟨3232074,3539995⟩,
  ⟨3232026,3539952⟩,
  ⟨3231978,3539909⟩,
  ⟨3231929,3539866⟩,
  ⟨3231881,3539823⟩,
  ⟨3231833,3539780⟩,
  ⟨3231784,3539738⟩,
  ⟨3231736,3539695⟩,
  ⟨3231688,3539652⟩,
  ⟨3231640,3539609⟩,
  ⟨3231591,3539566⟩,
  ⟨3231543,3539523⟩,
  ⟨3231495,3539480⟩,
  ⟨3231446,3539437⟩,
  ⟨3231398,3539394⟩,
  ⟨3231350,3539351⟩,
  ⟨3231302,3539309⟩,
  ⟨3231253,3539266⟩,
  ⟨3231205,3539223⟩,
  ⟨3231157,3539180⟩,
  ⟨3231109,3539137⟩,
  ⟨3231060,3539094⟩,
  ⟨3231012,3539051⟩,
  ⟨3230964,3539008⟩
]

theorem screenA135500Block12288_12320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary12320 screenA135500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12288 screenA135500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12320_12352 : List CellEndpoint := [
  ⟨3230916,3538966⟩,
  ⟨3230867,3538923⟩,
  ⟨3230819,3538880⟩,
  ⟨3230771,3538837⟩,
  ⟨3230723,3538794⟩,
  ⟨3230674,3538751⟩,
  ⟨3230626,3538709⟩,
  ⟨3230578,3538666⟩,
  ⟨3230530,3538623⟩,
  ⟨3230481,3538580⟩,
  ⟨3230433,3538537⟩,
  ⟨3230385,3538494⟩,
  ⟨3230337,3538452⟩,
  ⟨3230289,3538409⟩,
  ⟨3230240,3538366⟩,
  ⟨3230192,3538323⟩,
  ⟨3230144,3538280⟩,
  ⟨3230096,3538238⟩,
  ⟨3230048,3538195⟩,
  ⟨3229999,3538152⟩,
  ⟨3229951,3538109⟩,
  ⟨3229903,3538066⟩,
  ⟨3229855,3538024⟩,
  ⟨3229807,3537981⟩,
  ⟨3229758,3537938⟩,
  ⟨3229710,3537895⟩,
  ⟨3229662,3537852⟩,
  ⟨3229614,3537810⟩,
  ⟨3229566,3537767⟩,
  ⟨3229518,3537724⟩,
  ⟨3229469,3537681⟩,
  ⟨3229421,3537639⟩
]

theorem screenA135500Block12320_12352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12320 screenA135500Boundary12352 screenA135500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12320 screenA135500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12352_12384 : List CellEndpoint := [
  ⟨3229373,3537596⟩,
  ⟨3229325,3537553⟩,
  ⟨3229277,3537510⟩,
  ⟨3229229,3537468⟩,
  ⟨3229181,3537425⟩,
  ⟨3229132,3537382⟩,
  ⟨3229084,3537339⟩,
  ⟨3229036,3537297⟩,
  ⟨3228988,3537254⟩,
  ⟨3228940,3537211⟩,
  ⟨3228892,3537168⟩,
  ⟨3228844,3537126⟩,
  ⟨3228796,3537083⟩,
  ⟨3228747,3537040⟩,
  ⟨3228699,3536998⟩,
  ⟨3228651,3536955⟩,
  ⟨3228603,3536912⟩,
  ⟨3228555,3536869⟩,
  ⟨3228507,3536827⟩,
  ⟨3228459,3536784⟩,
  ⟨3228411,3536741⟩,
  ⟨3228363,3536699⟩,
  ⟨3228315,3536656⟩,
  ⟨3228266,3536613⟩,
  ⟨3228218,3536571⟩,
  ⟨3228170,3536528⟩,
  ⟨3228122,3536485⟩,
  ⟨3228074,3536442⟩,
  ⟨3228026,3536400⟩,
  ⟨3227978,3536357⟩,
  ⟨3227930,3536314⟩,
  ⟨3227882,3536272⟩
]

theorem screenA135500Block12352_12384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12352 screenA135500Boundary12384 screenA135500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12352 screenA135500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12384_12416 : List CellEndpoint := [
  ⟨3227834,3536229⟩,
  ⟨3227786,3536186⟩,
  ⟨3227738,3536144⟩,
  ⟨3227690,3536101⟩,
  ⟨3227642,3536059⟩,
  ⟨3227593,3536016⟩,
  ⟨3227545,3535973⟩,
  ⟨3227497,3535931⟩,
  ⟨3227449,3535888⟩,
  ⟨3227401,3535845⟩,
  ⟨3227353,3535803⟩,
  ⟨3227305,3535760⟩,
  ⟨3227257,3535717⟩,
  ⟨3227209,3535675⟩,
  ⟨3227161,3535632⟩,
  ⟨3227113,3535590⟩,
  ⟨3227065,3535547⟩,
  ⟨3227017,3535504⟩,
  ⟨3226969,3535462⟩,
  ⟨3226921,3535419⟩,
  ⟨3226873,3535377⟩,
  ⟨3226825,3535334⟩,
  ⟨3226777,3535291⟩,
  ⟨3226729,3535249⟩,
  ⟨3226681,3535206⟩,
  ⟨3226633,3535164⟩,
  ⟨3226585,3535121⟩,
  ⟨3226537,3535078⟩,
  ⟨3226489,3535036⟩,
  ⟨3226441,3534993⟩,
  ⟨3226393,3534951⟩,
  ⟨3226345,3534908⟩
]

theorem screenA135500Block12384_12416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12384 screenA135500Boundary12416 screenA135500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12384 screenA135500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12416_12448 : List CellEndpoint := [
  ⟨3226297,3534866⟩,
  ⟨3226249,3534823⟩,
  ⟨3226201,3534780⟩,
  ⟨3226153,3534738⟩,
  ⟨3226105,3534695⟩,
  ⟨3226057,3534653⟩,
  ⟨3226009,3534610⟩,
  ⟨3225961,3534568⟩,
  ⟨3225914,3534525⟩,
  ⟨3225866,3534483⟩,
  ⟨3225818,3534440⟩,
  ⟨3225770,3534397⟩,
  ⟨3225722,3534355⟩,
  ⟨3225674,3534312⟩,
  ⟨3225626,3534270⟩,
  ⟨3225578,3534227⟩,
  ⟨3225530,3534185⟩,
  ⟨3225482,3534142⟩,
  ⟨3225434,3534100⟩,
  ⟨3225386,3534057⟩,
  ⟨3225338,3534015⟩,
  ⟨3225290,3533972⟩,
  ⟨3225243,3533930⟩,
  ⟨3225195,3533887⟩,
  ⟨3225147,3533845⟩,
  ⟨3225099,3533802⟩,
  ⟨3225051,3533760⟩,
  ⟨3225003,3533717⟩,
  ⟨3224955,3533675⟩,
  ⟨3224907,3533632⟩,
  ⟨3224859,3533590⟩,
  ⟨3224811,3533547⟩
]

theorem screenA135500Block12416_12448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12416 screenA135500Boundary12448 screenA135500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12416 screenA135500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12448_12480 : List CellEndpoint := [
  ⟨3224764,3533505⟩,
  ⟨3224716,3533462⟩,
  ⟨3224668,3533420⟩,
  ⟨3224620,3533378⟩,
  ⟨3224572,3533335⟩,
  ⟨3224524,3533293⟩,
  ⟨3224476,3533250⟩,
  ⟨3224429,3533208⟩,
  ⟨3224381,3533165⟩,
  ⟨3224333,3533123⟩,
  ⟨3224285,3533080⟩,
  ⟨3224237,3533038⟩,
  ⟨3224189,3532995⟩,
  ⟨3224141,3532953⟩,
  ⟨3224094,3532911⟩,
  ⟨3224046,3532868⟩,
  ⟨3223998,3532826⟩,
  ⟨3223950,3532783⟩,
  ⟨3223902,3532741⟩,
  ⟨3223854,3532698⟩,
  ⟨3223807,3532656⟩,
  ⟨3223759,3532614⟩,
  ⟨3223711,3532571⟩,
  ⟨3223663,3532529⟩,
  ⟨3223615,3532486⟩,
  ⟨3223568,3532444⟩,
  ⟨3223520,3532402⟩,
  ⟨3223472,3532359⟩,
  ⟨3223424,3532317⟩,
  ⟨3223376,3532274⟩,
  ⟨3223329,3532232⟩,
  ⟨3223281,3532190⟩
]

theorem screenA135500Block12448_12480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12448 screenA135500Boundary12480 screenA135500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12448 screenA135500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12480_12512 : List CellEndpoint := [
  ⟨3223233,3532147⟩,
  ⟨3223185,3532105⟩,
  ⟨3223137,3532063⟩,
  ⟨3223090,3532020⟩,
  ⟨3223042,3531978⟩,
  ⟨3222994,3531936⟩,
  ⟨3222946,3531893⟩,
  ⟨3222899,3531851⟩,
  ⟨3222851,3531808⟩,
  ⟨3222803,3531766⟩,
  ⟨3222755,3531724⟩,
  ⟨3222708,3531681⟩,
  ⟨3222660,3531639⟩,
  ⟨3222612,3531597⟩,
  ⟨3222564,3531554⟩,
  ⟨3222517,3531512⟩,
  ⟨3222469,3531470⟩,
  ⟨3222421,3531427⟩,
  ⟨3222373,3531385⟩,
  ⟨3222326,3531343⟩,
  ⟨3222278,3531300⟩,
  ⟨3222230,3531258⟩,
  ⟨3222182,3531216⟩,
  ⟨3222135,3531173⟩,
  ⟨3222087,3531131⟩,
  ⟨3222039,3531089⟩,
  ⟨3221992,3531047⟩,
  ⟨3221944,3531004⟩,
  ⟨3221896,3530962⟩,
  ⟨3221848,3530920⟩,
  ⟨3221801,3530877⟩,
  ⟨3221753,3530835⟩
]

theorem screenA135500Block12480_12512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12480 screenA135500Boundary12512 screenA135500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12480 screenA135500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12512_12544 : List CellEndpoint := [
  ⟨3221705,3530793⟩,
  ⟨3221658,3530751⟩,
  ⟨3221610,3530708⟩,
  ⟨3221562,3530666⟩,
  ⟨3221515,3530624⟩,
  ⟨3221467,3530581⟩,
  ⟨3221419,3530539⟩,
  ⟨3221372,3530497⟩,
  ⟨3221324,3530455⟩,
  ⟨3221276,3530412⟩,
  ⟨3221229,3530370⟩,
  ⟨3221181,3530328⟩,
  ⟨3221133,3530286⟩,
  ⟨3221086,3530243⟩,
  ⟨3221038,3530201⟩,
  ⟨3220990,3530159⟩,
  ⟨3220943,3530117⟩,
  ⟨3220895,3530074⟩,
  ⟨3220847,3530032⟩,
  ⟨3220800,3529990⟩,
  ⟨3220752,3529948⟩,
  ⟨3220704,3529906⟩,
  ⟨3220657,3529863⟩,
  ⟨3220609,3529821⟩,
  ⟨3220561,3529779⟩,
  ⟨3220514,3529737⟩,
  ⟨3220466,3529694⟩,
  ⟨3220419,3529652⟩,
  ⟨3220371,3529610⟩,
  ⟨3220323,3529568⟩,
  ⟨3220276,3529526⟩,
  ⟨3220228,3529483⟩
]

theorem screenA135500Block12512_12544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12512 screenA135500Boundary12544 screenA135500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12512 screenA135500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12544_12576 : List CellEndpoint := [
  ⟨3220180,3529441⟩,
  ⟨3220133,3529399⟩,
  ⟨3220085,3529357⟩,
  ⟨3220038,3529315⟩,
  ⟨3219990,3529273⟩,
  ⟨3219942,3529230⟩,
  ⟨3219895,3529188⟩,
  ⟨3219847,3529146⟩,
  ⟨3219800,3529104⟩,
  ⟨3219752,3529062⟩,
  ⟨3219705,3529020⟩,
  ⟨3219657,3528977⟩,
  ⟨3219609,3528935⟩,
  ⟨3219562,3528893⟩,
  ⟨3219514,3528851⟩,
  ⟨3219467,3528809⟩,
  ⟨3219419,3528767⟩,
  ⟨3219372,3528724⟩,
  ⟨3219324,3528682⟩,
  ⟨3219277,3528640⟩,
  ⟨3219229,3528598⟩,
  ⟨3219181,3528556⟩,
  ⟨3219134,3528514⟩,
  ⟨3219086,3528472⟩,
  ⟨3219039,3528430⟩,
  ⟨3218991,3528387⟩,
  ⟨3218944,3528345⟩,
  ⟨3218896,3528303⟩,
  ⟨3218849,3528261⟩,
  ⟨3218801,3528219⟩,
  ⟨3218754,3528177⟩,
  ⟨3218706,3528135⟩
]

theorem screenA135500Block12544_12576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12544 screenA135500Boundary12576 screenA135500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12544 screenA135500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12576_12608 : List CellEndpoint := [
  ⟨3218659,3528093⟩,
  ⟨3218611,3528051⟩,
  ⟨3218564,3528009⟩,
  ⟨3218516,3527966⟩,
  ⟨3218469,3527924⟩,
  ⟨3218421,3527882⟩,
  ⟨3218374,3527840⟩,
  ⟨3218326,3527798⟩,
  ⟨3218279,3527756⟩,
  ⟨3218231,3527714⟩,
  ⟨3218184,3527672⟩,
  ⟨3218136,3527630⟩,
  ⟨3218089,3527588⟩,
  ⟨3218041,3527546⟩,
  ⟨3217994,3527504⟩,
  ⟨3217946,3527462⟩,
  ⟨3217899,3527420⟩,
  ⟨3217851,3527378⟩,
  ⟨3217804,3527335⟩,
  ⟨3217756,3527293⟩,
  ⟨3217709,3527251⟩,
  ⟨3217662,3527209⟩,
  ⟨3217614,3527167⟩,
  ⟨3217567,3527125⟩,
  ⟨3217519,3527083⟩,
  ⟨3217472,3527041⟩,
  ⟨3217424,3526999⟩,
  ⟨3217377,3526957⟩,
  ⟨3217329,3526915⟩,
  ⟨3217282,3526873⟩,
  ⟨3217235,3526831⟩,
  ⟨3217187,3526789⟩
]

theorem screenA135500Block12576_12608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12576 screenA135500Boundary12608 screenA135500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12576 screenA135500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12608_12640 : List CellEndpoint := [
  ⟨3217140,3526747⟩,
  ⟨3217092,3526705⟩,
  ⟨3217045,3526663⟩,
  ⟨3216997,3526621⟩,
  ⟨3216950,3526579⟩,
  ⟨3216903,3526537⟩,
  ⟨3216855,3526495⟩,
  ⟨3216808,3526453⟩,
  ⟨3216760,3526411⟩,
  ⟨3216713,3526369⟩,
  ⟨3216666,3526327⟩,
  ⟨3216618,3526285⟩,
  ⟨3216571,3526243⟩,
  ⟨3216523,3526201⟩,
  ⟨3216476,3526159⟩,
  ⟨3216429,3526117⟩,
  ⟨3216381,3526075⟩,
  ⟨3216334,3526033⟩,
  ⟨3216287,3525992⟩,
  ⟨3216239,3525950⟩,
  ⟨3216192,3525908⟩,
  ⟨3216144,3525866⟩,
  ⟨3216097,3525824⟩,
  ⟨3216050,3525782⟩,
  ⟨3216002,3525740⟩,
  ⟨3215955,3525698⟩,
  ⟨3215908,3525656⟩,
  ⟨3215860,3525614⟩,
  ⟨3215813,3525572⟩,
  ⟨3215766,3525530⟩,
  ⟨3215718,3525488⟩,
  ⟨3215671,3525446⟩
]

theorem screenA135500Block12608_12640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12608 screenA135500Boundary12640 screenA135500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12608 screenA135500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12640_12672 : List CellEndpoint := [
  ⟨3215624,3525405⟩,
  ⟨3215576,3525363⟩,
  ⟨3215529,3525321⟩,
  ⟨3215482,3525279⟩,
  ⟨3215434,3525237⟩,
  ⟨3215387,3525195⟩,
  ⟨3215340,3525153⟩,
  ⟨3215292,3525111⟩,
  ⟨3215245,3525069⟩,
  ⟨3215198,3525027⟩,
  ⟨3215150,3524986⟩,
  ⟨3215103,3524944⟩,
  ⟨3215056,3524902⟩,
  ⟨3215008,3524860⟩,
  ⟨3214961,3524818⟩,
  ⟨3214914,3524776⟩,
  ⟨3214866,3524734⟩,
  ⟨3214819,3524692⟩,
  ⟨3214772,3524651⟩,
  ⟨3214725,3524609⟩,
  ⟨3214677,3524567⟩,
  ⟨3214630,3524525⟩,
  ⟨3214583,3524483⟩,
  ⟨3214535,3524441⟩,
  ⟨3214488,3524399⟩,
  ⟨3214441,3524358⟩,
  ⟨3214394,3524316⟩,
  ⟨3214346,3524274⟩,
  ⟨3214299,3524232⟩,
  ⟨3214252,3524190⟩,
  ⟨3214205,3524148⟩,
  ⟨3214157,3524107⟩
]

theorem screenA135500Block12640_12672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12640 screenA135500Boundary12672 screenA135500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12640 screenA135500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12672_12704 : List CellEndpoint := [
  ⟨3214110,3524065⟩,
  ⟨3214063,3524023⟩,
  ⟨3214016,3523981⟩,
  ⟨3213968,3523939⟩,
  ⟨3213921,3523898⟩,
  ⟨3213874,3523856⟩,
  ⟨3213827,3523814⟩,
  ⟨3213779,3523772⟩,
  ⟨3213732,3523730⟩,
  ⟨3213685,3523689⟩,
  ⟨3213638,3523647⟩,
  ⟨3213591,3523605⟩,
  ⟨3213543,3523563⟩,
  ⟨3213496,3523521⟩,
  ⟨3213449,3523480⟩,
  ⟨3213402,3523438⟩,
  ⟨3213354,3523396⟩,
  ⟨3213307,3523354⟩,
  ⟨3213260,3523313⟩,
  ⟨3213213,3523271⟩,
  ⟨3213166,3523229⟩,
  ⟨3213119,3523187⟩,
  ⟨3213071,3523146⟩,
  ⟨3213024,3523104⟩,
  ⟨3212977,3523062⟩,
  ⟨3212930,3523020⟩,
  ⟨3212883,3522979⟩,
  ⟨3212835,3522937⟩,
  ⟨3212788,3522895⟩,
  ⟨3212741,3522853⟩,
  ⟨3212694,3522812⟩,
  ⟨3212647,3522770⟩
]

theorem screenA135500Block12672_12704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12672 screenA135500Boundary12704 screenA135500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12672 screenA135500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12704_12736 : List CellEndpoint := [
  ⟨3212600,3522728⟩,
  ⟨3212553,3522686⟩,
  ⟨3212505,3522645⟩,
  ⟨3212458,3522603⟩,
  ⟨3212411,3522561⟩,
  ⟨3212364,3522519⟩,
  ⟨3212317,3522478⟩,
  ⟨3212270,3522436⟩,
  ⟨3212223,3522394⟩,
  ⟨3212175,3522353⟩,
  ⟨3212128,3522311⟩,
  ⟨3212081,3522269⟩,
  ⟨3212034,3522228⟩,
  ⟨3211987,3522186⟩,
  ⟨3211940,3522144⟩,
  ⟨3211893,3522103⟩,
  ⟨3211846,3522061⟩,
  ⟨3211798,3522019⟩,
  ⟨3211751,3521977⟩,
  ⟨3211704,3521936⟩,
  ⟨3211657,3521894⟩,
  ⟨3211610,3521852⟩,
  ⟨3211563,3521811⟩,
  ⟨3211516,3521769⟩,
  ⟨3211469,3521727⟩,
  ⟨3211422,3521686⟩,
  ⟨3211375,3521644⟩,
  ⟨3211327,3521602⟩,
  ⟨3211280,3521561⟩,
  ⟨3211233,3521519⟩,
  ⟨3211186,3521478⟩,
  ⟨3211139,3521436⟩
]

theorem screenA135500Block12704_12736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12704 screenA135500Boundary12736 screenA135500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12704 screenA135500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12736_12768 : List CellEndpoint := [
  ⟨3211092,3521394⟩,
  ⟨3211045,3521353⟩,
  ⟨3210998,3521311⟩,
  ⟨3210951,3521269⟩,
  ⟨3210904,3521228⟩,
  ⟨3210857,3521186⟩,
  ⟨3210810,3521145⟩,
  ⟨3210763,3521103⟩,
  ⟨3210716,3521061⟩,
  ⟨3210669,3521020⟩,
  ⟨3210622,3520978⟩,
  ⟨3210575,3520936⟩,
  ⟨3210527,3520895⟩,
  ⟨3210480,3520853⟩,
  ⟨3210433,3520812⟩,
  ⟨3210386,3520770⟩,
  ⟨3210339,3520728⟩,
  ⟨3210292,3520687⟩,
  ⟨3210245,3520645⟩,
  ⟨3210198,3520604⟩,
  ⟨3210151,3520562⟩,
  ⟨3210104,3520521⟩,
  ⟨3210057,3520479⟩,
  ⟨3210010,3520437⟩,
  ⟨3209963,3520396⟩,
  ⟨3209916,3520354⟩,
  ⟨3209869,3520313⟩,
  ⟨3209822,3520271⟩,
  ⟨3209775,3520230⟩,
  ⟨3209728,3520188⟩,
  ⟨3209681,3520146⟩,
  ⟨3209634,3520105⟩
]

theorem screenA135500Block12736_12768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12736 screenA135500Boundary12768 screenA135500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12736 screenA135500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12768_12800 : List CellEndpoint := [
  ⟨3209587,3520063⟩,
  ⟨3209540,3520022⟩,
  ⟨3209493,3519980⟩,
  ⟨3209446,3519939⟩,
  ⟨3209399,3519897⟩,
  ⟨3209352,3519856⟩,
  ⟨3209305,3519814⟩,
  ⟨3209259,3519773⟩,
  ⟨3209212,3519731⟩,
  ⟨3209165,3519690⟩,
  ⟨3209118,3519648⟩,
  ⟨3209071,3519607⟩,
  ⟨3209024,3519565⟩,
  ⟨3208977,3519523⟩,
  ⟨3208930,3519482⟩,
  ⟨3208883,3519440⟩,
  ⟨3208836,3519399⟩,
  ⟨3208789,3519357⟩,
  ⟨3208742,3519316⟩,
  ⟨3208695,3519274⟩,
  ⟨3208648,3519233⟩,
  ⟨3208601,3519192⟩,
  ⟨3208554,3519150⟩,
  ⟨3208507,3519109⟩,
  ⟨3208460,3519067⟩,
  ⟨3208414,3519026⟩,
  ⟨3208367,3518984⟩,
  ⟨3208320,3518943⟩,
  ⟨3208273,3518901⟩,
  ⟨3208226,3518860⟩,
  ⟨3208179,3518818⟩,
  ⟨3208132,3518777⟩
]

theorem screenA135500Block12768_12800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12768 screenA135500Boundary12800 screenA135500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12768 screenA135500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12288_12352 : List CellEndpoint := screenA135500Rows12288_12320++screenA135500Rows12320_12352
theorem screenA135500Block12288_12352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary12352 screenA135500Rows12288_12352 :=
  screenA135500Block12288_12320.append screenA135500Block12320_12352

def screenA135500Rows12352_12416 : List CellEndpoint := screenA135500Rows12352_12384++screenA135500Rows12384_12416
theorem screenA135500Block12352_12416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12352 screenA135500Boundary12416 screenA135500Rows12352_12416 :=
  screenA135500Block12352_12384.append screenA135500Block12384_12416

def screenA135500Rows12288_12416 : List CellEndpoint := screenA135500Rows12288_12352++screenA135500Rows12352_12416
theorem screenA135500Block12288_12416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary12416 screenA135500Rows12288_12416 :=
  screenA135500Block12288_12352.append screenA135500Block12352_12416

def screenA135500Rows12416_12480 : List CellEndpoint := screenA135500Rows12416_12448++screenA135500Rows12448_12480
theorem screenA135500Block12416_12480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12416 screenA135500Boundary12480 screenA135500Rows12416_12480 :=
  screenA135500Block12416_12448.append screenA135500Block12448_12480

def screenA135500Rows12480_12544 : List CellEndpoint := screenA135500Rows12480_12512++screenA135500Rows12512_12544
theorem screenA135500Block12480_12544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12480 screenA135500Boundary12544 screenA135500Rows12480_12544 :=
  screenA135500Block12480_12512.append screenA135500Block12512_12544

def screenA135500Rows12416_12544 : List CellEndpoint := screenA135500Rows12416_12480++screenA135500Rows12480_12544
theorem screenA135500Block12416_12544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12416 screenA135500Boundary12544 screenA135500Rows12416_12544 :=
  screenA135500Block12416_12480.append screenA135500Block12480_12544

def screenA135500Rows12288_12544 : List CellEndpoint := screenA135500Rows12288_12416++screenA135500Rows12416_12544
theorem screenA135500Block12288_12544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary12544 screenA135500Rows12288_12544 :=
  screenA135500Block12288_12416.append screenA135500Block12416_12544

def screenA135500Rows12544_12608 : List CellEndpoint := screenA135500Rows12544_12576++screenA135500Rows12576_12608
theorem screenA135500Block12544_12608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12544 screenA135500Boundary12608 screenA135500Rows12544_12608 :=
  screenA135500Block12544_12576.append screenA135500Block12576_12608

def screenA135500Rows12608_12672 : List CellEndpoint := screenA135500Rows12608_12640++screenA135500Rows12640_12672
theorem screenA135500Block12608_12672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12608 screenA135500Boundary12672 screenA135500Rows12608_12672 :=
  screenA135500Block12608_12640.append screenA135500Block12640_12672

def screenA135500Rows12544_12672 : List CellEndpoint := screenA135500Rows12544_12608++screenA135500Rows12608_12672
theorem screenA135500Block12544_12672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12544 screenA135500Boundary12672 screenA135500Rows12544_12672 :=
  screenA135500Block12544_12608.append screenA135500Block12608_12672

def screenA135500Rows12672_12736 : List CellEndpoint := screenA135500Rows12672_12704++screenA135500Rows12704_12736
theorem screenA135500Block12672_12736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12672 screenA135500Boundary12736 screenA135500Rows12672_12736 :=
  screenA135500Block12672_12704.append screenA135500Block12704_12736

def screenA135500Rows12736_12800 : List CellEndpoint := screenA135500Rows12736_12768++screenA135500Rows12768_12800
theorem screenA135500Block12736_12800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12736 screenA135500Boundary12800 screenA135500Rows12736_12800 :=
  screenA135500Block12736_12768.append screenA135500Block12768_12800

def screenA135500Rows12672_12800 : List CellEndpoint := screenA135500Rows12672_12736++screenA135500Rows12736_12800
theorem screenA135500Block12672_12800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12672 screenA135500Boundary12800 screenA135500Rows12672_12800 :=
  screenA135500Block12672_12736.append screenA135500Block12736_12800

def screenA135500Rows12544_12800 : List CellEndpoint := screenA135500Rows12544_12672++screenA135500Rows12672_12800
theorem screenA135500Block12544_12800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12544 screenA135500Boundary12800 screenA135500Rows12544_12800 :=
  screenA135500Block12544_12672.append screenA135500Block12672_12800

def screenA135500Rows12288_12800 : List CellEndpoint := screenA135500Rows12288_12544++screenA135500Rows12544_12800
theorem screenA135500Block12288_12800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary12800 screenA135500Rows12288_12800 :=
  screenA135500Block12288_12544.append screenA135500Block12544_12800

end V8.RealModel.ScreenGrid
