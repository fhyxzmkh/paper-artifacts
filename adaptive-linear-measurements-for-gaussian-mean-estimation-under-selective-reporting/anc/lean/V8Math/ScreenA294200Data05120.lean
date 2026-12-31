import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows05120_05152 : List CellEndpoint := [
  ⟨3909877,4167711⟩,
  ⟨3909783,4167622⟩,
  ⟨3909689,4167533⟩,
  ⟨3909594,4167444⟩,
  ⟨3909500,4167355⟩,
  ⟨3909406,4167266⟩,
  ⟨3909312,4167177⟩,
  ⟨3909217,4167088⟩,
  ⟨3909123,4166999⟩,
  ⟨3909029,4166910⟩,
  ⟨3908935,4166821⟩,
  ⟨3908841,4166732⟩,
  ⟨3908746,4166643⟩,
  ⟨3908652,4166554⟩,
  ⟨3908558,4166466⟩,
  ⟨3908464,4166377⟩,
  ⟨3908370,4166288⟩,
  ⟨3908276,4166199⟩,
  ⟨3908182,4166110⟩,
  ⟨3908088,4166022⟩,
  ⟨3907994,4165933⟩,
  ⟨3907900,4165844⟩,
  ⟨3907806,4165755⟩,
  ⟨3907712,4165667⟩,
  ⟨3907618,4165578⟩,
  ⟨3907524,4165489⟩,
  ⟨3907430,4165401⟩,
  ⟨3907336,4165312⟩,
  ⟨3907242,4165223⟩,
  ⟨3907148,4165135⟩,
  ⟨3907054,4165046⟩,
  ⟨3906960,4164957⟩
]

theorem screenA294200Block05120_05152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary05152 screenA294200Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5120 screenA294200Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05152_05184 : List CellEndpoint := [
  ⟨3906866,4164869⟩,
  ⟨3906773,4164780⟩,
  ⟨3906679,4164692⟩,
  ⟨3906585,4164603⟩,
  ⟨3906491,4164515⟩,
  ⟨3906397,4164426⟩,
  ⟨3906304,4164338⟩,
  ⟨3906210,4164249⟩,
  ⟨3906116,4164161⟩,
  ⟨3906022,4164072⟩,
  ⟨3905929,4163984⟩,
  ⟨3905835,4163896⟩,
  ⟨3905741,4163807⟩,
  ⟨3905648,4163719⟩,
  ⟨3905554,4163630⟩,
  ⟨3905461,4163542⟩,
  ⟨3905367,4163454⟩,
  ⟨3905273,4163365⟩,
  ⟨3905180,4163277⟩,
  ⟨3905086,4163189⟩,
  ⟨3904993,4163101⟩,
  ⟨3904899,4163012⟩,
  ⟨3904806,4162924⟩,
  ⟨3904712,4162836⟩,
  ⟨3904619,4162748⟩,
  ⟨3904525,4162659⟩,
  ⟨3904432,4162571⟩,
  ⟨3904339,4162483⟩,
  ⟨3904245,4162395⟩,
  ⟨3904152,4162307⟩,
  ⟨3904059,4162219⟩,
  ⟨3903965,4162131⟩
]

theorem screenA294200Block05152_05184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05152 screenA294200Boundary05184 screenA294200Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5152 screenA294200Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05184_05216 : List CellEndpoint := [
  ⟨3903872,4162043⟩,
  ⟨3903779,4161954⟩,
  ⟨3903685,4161866⟩,
  ⟨3903592,4161778⟩,
  ⟨3903499,4161690⟩,
  ⟨3903405,4161602⟩,
  ⟨3903312,4161514⟩,
  ⟨3903219,4161426⟩,
  ⟨3903126,4161338⟩,
  ⟨3903033,4161250⟩,
  ⟨3902939,4161163⟩,
  ⟨3902846,4161075⟩,
  ⟨3902753,4160987⟩,
  ⟨3902660,4160899⟩,
  ⟨3902567,4160811⟩,
  ⟨3902474,4160723⟩,
  ⟨3902381,4160635⟩,
  ⟨3902288,4160547⟩,
  ⟨3902195,4160460⟩,
  ⟨3902102,4160372⟩,
  ⟨3902009,4160284⟩,
  ⟨3901916,4160196⟩,
  ⟨3901823,4160109⟩,
  ⟨3901730,4160021⟩,
  ⟨3901637,4159933⟩,
  ⟨3901544,4159845⟩,
  ⟨3901451,4159758⟩,
  ⟨3901358,4159670⟩,
  ⟨3901265,4159582⟩,
  ⟨3901172,4159495⟩,
  ⟨3901079,4159407⟩,
  ⟨3900987,4159320⟩
]

theorem screenA294200Block05184_05216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05184 screenA294200Boundary05216 screenA294200Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5184 screenA294200Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05216_05248 : List CellEndpoint := [
  ⟨3900894,4159232⟩,
  ⟨3900801,4159144⟩,
  ⟨3900708,4159057⟩,
  ⟨3900615,4158969⟩,
  ⟨3900523,4158882⟩,
  ⟨3900430,4158794⟩,
  ⟨3900337,4158707⟩,
  ⟨3900244,4158619⟩,
  ⟨3900152,4158532⟩,
  ⟨3900059,4158444⟩,
  ⟨3899966,4158357⟩,
  ⟨3899874,4158269⟩,
  ⟨3899781,4158182⟩,
  ⟨3899688,4158095⟩,
  ⟨3899596,4158007⟩,
  ⟨3899503,4157920⟩,
  ⟨3899411,4157832⟩,
  ⟨3899318,4157745⟩,
  ⟨3899226,4157658⟩,
  ⟨3899133,4157570⟩,
  ⟨3899041,4157483⟩,
  ⟨3898948,4157396⟩,
  ⟨3898856,4157309⟩,
  ⟨3898763,4157221⟩,
  ⟨3898671,4157134⟩,
  ⟨3898578,4157047⟩,
  ⟨3898486,4156960⟩,
  ⟨3898393,4156872⟩,
  ⟨3898301,4156785⟩,
  ⟨3898209,4156698⟩,
  ⟨3898116,4156611⟩,
  ⟨3898024,4156524⟩
]

theorem screenA294200Block05216_05248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05216 screenA294200Boundary05248 screenA294200Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5216 screenA294200Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05248_05280 : List CellEndpoint := [
  ⟨3897932,4156437⟩,
  ⟨3897839,4156350⟩,
  ⟨3897747,4156263⟩,
  ⟨3897655,4156175⟩,
  ⟨3897563,4156088⟩,
  ⟨3897470,4156001⟩,
  ⟨3897378,4155914⟩,
  ⟨3897286,4155827⟩,
  ⟨3897194,4155740⟩,
  ⟨3897101,4155653⟩,
  ⟨3897009,4155566⟩,
  ⟨3896917,4155479⟩,
  ⟨3896825,4155393⟩,
  ⟨3896733,4155306⟩,
  ⟨3896641,4155219⟩,
  ⟨3896549,4155132⟩,
  ⟨3896457,4155045⟩,
  ⟨3896365,4154958⟩,
  ⟨3896273,4154871⟩,
  ⟨3896181,4154784⟩,
  ⟨3896089,4154698⟩,
  ⟨3895997,4154611⟩,
  ⟨3895905,4154524⟩,
  ⟨3895813,4154437⟩,
  ⟨3895721,4154350⟩,
  ⟨3895629,4154264⟩,
  ⟨3895537,4154177⟩,
  ⟨3895445,4154090⟩,
  ⟨3895353,4154004⟩,
  ⟨3895261,4153917⟩,
  ⟨3895169,4153830⟩,
  ⟨3895077,4153744⟩
]

theorem screenA294200Block05248_05280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05248 screenA294200Boundary05280 screenA294200Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5248 screenA294200Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05280_05312 : List CellEndpoint := [
  ⟨3894986,4153657⟩,
  ⟨3894894,4153570⟩,
  ⟨3894802,4153484⟩,
  ⟨3894710,4153397⟩,
  ⟨3894618,4153310⟩,
  ⟨3894527,4153224⟩,
  ⟨3894435,4153137⟩,
  ⟨3894343,4153051⟩,
  ⟨3894252,4152964⟩,
  ⟨3894160,4152878⟩,
  ⟨3894068,4152791⟩,
  ⟨3893977,4152705⟩,
  ⟨3893885,4152618⟩,
  ⟨3893793,4152532⟩,
  ⟨3893702,4152445⟩,
  ⟨3893610,4152359⟩,
  ⟨3893519,4152273⟩,
  ⟨3893427,4152186⟩,
  ⟨3893335,4152100⟩,
  ⟨3893244,4152014⟩,
  ⟨3893152,4151927⟩,
  ⟨3893061,4151841⟩,
  ⟨3892969,4151755⟩,
  ⟨3892878,4151668⟩,
  ⟨3892786,4151582⟩,
  ⟨3892695,4151496⟩,
  ⟨3892604,4151409⟩,
  ⟨3892512,4151323⟩,
  ⟨3892421,4151237⟩,
  ⟨3892329,4151151⟩,
  ⟨3892238,4151064⟩,
  ⟨3892147,4150978⟩
]

theorem screenA294200Block05280_05312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05280 screenA294200Boundary05312 screenA294200Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5280 screenA294200Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05312_05344 : List CellEndpoint := [
  ⟨3892055,4150892⟩,
  ⟨3891964,4150806⟩,
  ⟨3891873,4150720⟩,
  ⟨3891781,4150634⟩,
  ⟨3891690,4150548⟩,
  ⟨3891599,4150462⟩,
  ⟨3891508,4150375⟩,
  ⟨3891416,4150289⟩,
  ⟨3891325,4150203⟩,
  ⟨3891234,4150117⟩,
  ⟨3891143,4150031⟩,
  ⟨3891052,4149945⟩,
  ⟨3890961,4149859⟩,
  ⟨3890869,4149773⟩,
  ⟨3890778,4149687⟩,
  ⟨3890687,4149601⟩,
  ⟨3890596,4149515⟩,
  ⟨3890505,4149429⟩,
  ⟨3890414,4149344⟩,
  ⟨3890323,4149258⟩,
  ⟨3890232,4149172⟩,
  ⟨3890141,4149086⟩,
  ⟨3890050,4149000⟩,
  ⟨3889959,4148914⟩,
  ⟨3889868,4148828⟩,
  ⟨3889777,4148743⟩,
  ⟨3889686,4148657⟩,
  ⟨3889595,4148571⟩,
  ⟨3889504,4148485⟩,
  ⟨3889413,4148400⟩,
  ⟨3889322,4148314⟩,
  ⟨3889232,4148228⟩
]

theorem screenA294200Block05312_05344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05312 screenA294200Boundary05344 screenA294200Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5312 screenA294200Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05344_05376 : List CellEndpoint := [
  ⟨3889141,4148142⟩,
  ⟨3889050,4148057⟩,
  ⟨3888959,4147971⟩,
  ⟨3888868,4147885⟩,
  ⟨3888777,4147800⟩,
  ⟨3888687,4147714⟩,
  ⟨3888596,4147628⟩,
  ⟨3888505,4147543⟩,
  ⟨3888414,4147457⟩,
  ⟨3888324,4147372⟩,
  ⟨3888233,4147286⟩,
  ⟨3888142,4147201⟩,
  ⟨3888052,4147115⟩,
  ⟨3887961,4147029⟩,
  ⟨3887870,4146944⟩,
  ⟨3887780,4146858⟩,
  ⟨3887689,4146773⟩,
  ⟨3887599,4146688⟩,
  ⟨3887508,4146602⟩,
  ⟨3887417,4146517⟩,
  ⟨3887327,4146431⟩,
  ⟨3887236,4146346⟩,
  ⟨3887146,4146260⟩,
  ⟨3887055,4146175⟩,
  ⟨3886965,4146090⟩,
  ⟨3886874,4146004⟩,
  ⟨3886784,4145919⟩,
  ⟨3886693,4145834⟩,
  ⟨3886603,4145748⟩,
  ⟨3886513,4145663⟩,
  ⟨3886422,4145578⟩,
  ⟨3886332,4145493⟩
]

theorem screenA294200Block05344_05376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05344 screenA294200Boundary05376 screenA294200Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5344 screenA294200Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05376_05408 : List CellEndpoint := [
  ⟨3886241,4145407⟩,
  ⟨3886151,4145322⟩,
  ⟨3886061,4145237⟩,
  ⟨3885970,4145152⟩,
  ⟨3885880,4145066⟩,
  ⟨3885790,4144981⟩,
  ⟨3885699,4144896⟩,
  ⟨3885609,4144811⟩,
  ⟨3885519,4144726⟩,
  ⟨3885429,4144641⟩,
  ⟨3885339,4144556⟩,
  ⟨3885248,4144471⟩,
  ⟨3885158,4144385⟩,
  ⟨3885068,4144300⟩,
  ⟨3884978,4144215⟩,
  ⟨3884888,4144130⟩,
  ⟨3884797,4144045⟩,
  ⟨3884707,4143960⟩,
  ⟨3884617,4143875⟩,
  ⟨3884527,4143790⟩,
  ⟨3884437,4143705⟩,
  ⟨3884347,4143620⟩,
  ⟨3884257,4143535⟩,
  ⟨3884167,4143451⟩,
  ⟨3884077,4143366⟩,
  ⟨3883987,4143281⟩,
  ⟨3883897,4143196⟩,
  ⟨3883807,4143111⟩,
  ⟨3883717,4143026⟩,
  ⟨3883627,4142941⟩,
  ⟨3883537,4142857⟩,
  ⟨3883447,4142772⟩
]

theorem screenA294200Block05376_05408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05376 screenA294200Boundary05408 screenA294200Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5376 screenA294200Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05408_05440 : List CellEndpoint := [
  ⟨3883357,4142687⟩,
  ⟨3883267,4142602⟩,
  ⟨3883178,4142517⟩,
  ⟨3883088,4142433⟩,
  ⟨3882998,4142348⟩,
  ⟨3882908,4142263⟩,
  ⟨3882818,4142178⟩,
  ⟨3882729,4142094⟩,
  ⟨3882639,4142009⟩,
  ⟨3882549,4141924⟩,
  ⟨3882459,4141840⟩,
  ⟨3882369,4141755⟩,
  ⟨3882280,4141670⟩,
  ⟨3882190,4141586⟩,
  ⟨3882100,4141501⟩,
  ⟨3882011,4141417⟩,
  ⟨3881921,4141332⟩,
  ⟨3881831,4141248⟩,
  ⟨3881742,4141163⟩,
  ⟨3881652,4141079⟩,
  ⟨3881563,4140994⟩,
  ⟨3881473,4140909⟩,
  ⟨3881383,4140825⟩,
  ⟨3881294,4140741⟩,
  ⟨3881204,4140656⟩,
  ⟨3881115,4140572⟩,
  ⟨3881025,4140487⟩,
  ⟨3880936,4140403⟩,
  ⟨3880846,4140318⟩,
  ⟨3880757,4140234⟩,
  ⟨3880667,4140150⟩,
  ⟨3880578,4140065⟩
]

theorem screenA294200Block05408_05440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05408 screenA294200Boundary05440 screenA294200Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5408 screenA294200Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05440_05472 : List CellEndpoint := [
  ⟨3880488,4139981⟩,
  ⟨3880399,4139897⟩,
  ⟨3880310,4139812⟩,
  ⟨3880220,4139728⟩,
  ⟨3880131,4139644⟩,
  ⟨3880042,4139559⟩,
  ⟨3879952,4139475⟩,
  ⟨3879863,4139391⟩,
  ⟨3879774,4139307⟩,
  ⟨3879684,4139222⟩,
  ⟨3879595,4139138⟩,
  ⟨3879506,4139054⟩,
  ⟨3879416,4138970⟩,
  ⟨3879327,4138886⟩,
  ⟨3879238,4138802⟩,
  ⟨3879149,4138717⟩,
  ⟨3879060,4138633⟩,
  ⟨3878970,4138549⟩,
  ⟨3878881,4138465⟩,
  ⟨3878792,4138381⟩,
  ⟨3878703,4138297⟩,
  ⟨3878614,4138213⟩,
  ⟨3878525,4138129⟩,
  ⟨3878436,4138045⟩,
  ⟨3878346,4137961⟩,
  ⟨3878257,4137877⟩,
  ⟨3878168,4137793⟩,
  ⟨3878079,4137709⟩,
  ⟨3877990,4137625⟩,
  ⟨3877901,4137541⟩,
  ⟨3877812,4137457⟩,
  ⟨3877723,4137373⟩
]

theorem screenA294200Block05440_05472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05440 screenA294200Boundary05472 screenA294200Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5440 screenA294200Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05472_05504 : List CellEndpoint := [
  ⟨3877634,4137289⟩,
  ⟨3877545,4137205⟩,
  ⟨3877456,4137121⟩,
  ⟨3877368,4137038⟩,
  ⟨3877279,4136954⟩,
  ⟨3877190,4136870⟩,
  ⟨3877101,4136786⟩,
  ⟨3877012,4136702⟩,
  ⟨3876923,4136619⟩,
  ⟨3876834,4136535⟩,
  ⟨3876745,4136451⟩,
  ⟨3876657,4136367⟩,
  ⟨3876568,4136284⟩,
  ⟨3876479,4136200⟩,
  ⟨3876390,4136116⟩,
  ⟨3876302,4136032⟩,
  ⟨3876213,4135949⟩,
  ⟨3876124,4135865⟩,
  ⟨3876035,4135781⟩,
  ⟨3875947,4135698⟩,
  ⟨3875858,4135614⟩,
  ⟨3875769,4135530⟩,
  ⟨3875681,4135447⟩,
  ⟨3875592,4135363⟩,
  ⟨3875503,4135280⟩,
  ⟨3875415,4135196⟩,
  ⟨3875326,4135113⟩,
  ⟨3875238,4135029⟩,
  ⟨3875149,4134946⟩,
  ⟨3875061,4134862⟩,
  ⟨3874972,4134779⟩,
  ⟨3874884,4134695⟩
]

theorem screenA294200Block05472_05504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05472 screenA294200Boundary05504 screenA294200Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5472 screenA294200Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05504_05536 : List CellEndpoint := [
  ⟨3874795,4134612⟩,
  ⟨3874707,4134528⟩,
  ⟨3874618,4134445⟩,
  ⟨3874530,4134361⟩,
  ⟨3874441,4134278⟩,
  ⟨3874353,4134195⟩,
  ⟨3874264,4134111⟩,
  ⟨3874176,4134028⟩,
  ⟨3874087,4133944⟩,
  ⟨3873999,4133861⟩,
  ⟨3873911,4133778⟩,
  ⟨3873822,4133694⟩,
  ⟨3873734,4133611⟩,
  ⟨3873646,4133528⟩,
  ⟨3873557,4133445⟩,
  ⟨3873469,4133361⟩,
  ⟨3873381,4133278⟩,
  ⟨3873293,4133195⟩,
  ⟨3873204,4133112⟩,
  ⟨3873116,4133028⟩,
  ⟨3873028,4132945⟩,
  ⟨3872940,4132862⟩,
  ⟨3872851,4132779⟩,
  ⟨3872763,4132696⟩,
  ⟨3872675,4132613⟩,
  ⟨3872587,4132530⟩,
  ⟨3872499,4132446⟩,
  ⟨3872411,4132363⟩,
  ⟨3872323,4132280⟩,
  ⟨3872234,4132197⟩,
  ⟨3872146,4132114⟩,
  ⟨3872058,4132031⟩
]

theorem screenA294200Block05504_05536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05504 screenA294200Boundary05536 screenA294200Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5504 screenA294200Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05536_05568 : List CellEndpoint := [
  ⟨3871970,4131948⟩,
  ⟨3871882,4131865⟩,
  ⟨3871794,4131782⟩,
  ⟨3871706,4131699⟩,
  ⟨3871618,4131616⟩,
  ⟨3871530,4131533⟩,
  ⟨3871442,4131450⟩,
  ⟨3871354,4131367⟩,
  ⟨3871266,4131284⟩,
  ⟨3871178,4131201⟩,
  ⟨3871091,4131119⟩,
  ⟨3871003,4131036⟩,
  ⟨3870915,4130953⟩,
  ⟨3870827,4130870⟩,
  ⟨3870739,4130787⟩,
  ⟨3870651,4130704⟩,
  ⟨3870563,4130621⟩,
  ⟨3870476,4130539⟩,
  ⟨3870388,4130456⟩,
  ⟨3870300,4130373⟩,
  ⟨3870212,4130290⟩,
  ⟨3870124,4130208⟩,
  ⟨3870037,4130125⟩,
  ⟨3869949,4130042⟩,
  ⟨3869861,4129959⟩,
  ⟨3869773,4129877⟩,
  ⟨3869686,4129794⟩,
  ⟨3869598,4129711⟩,
  ⟨3869510,4129629⟩,
  ⟨3869423,4129546⟩,
  ⟨3869335,4129463⟩,
  ⟨3869248,4129381⟩
]

theorem screenA294200Block05536_05568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05536 screenA294200Boundary05568 screenA294200Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5536 screenA294200Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05568_05600 : List CellEndpoint := [
  ⟨3869160,4129298⟩,
  ⟨3869072,4129216⟩,
  ⟨3868985,4129133⟩,
  ⟨3868897,4129051⟩,
  ⟨3868810,4128968⟩,
  ⟨3868722,4128885⟩,
  ⟨3868635,4128803⟩,
  ⟨3868547,4128720⟩,
  ⟨3868460,4128638⟩,
  ⟨3868372,4128555⟩,
  ⟨3868285,4128473⟩,
  ⟨3868197,4128391⟩,
  ⟨3868110,4128308⟩,
  ⟨3868022,4128226⟩,
  ⟨3867935,4128143⟩,
  ⟨3867847,4128061⟩,
  ⟨3867760,4127978⟩,
  ⟨3867673,4127896⟩,
  ⟨3867585,4127814⟩,
  ⟨3867498,4127731⟩,
  ⟨3867411,4127649⟩,
  ⟨3867323,4127567⟩,
  ⟨3867236,4127484⟩,
  ⟨3867149,4127402⟩,
  ⟨3867061,4127320⟩,
  ⟨3866974,4127238⟩,
  ⟨3866887,4127155⟩,
  ⟨3866800,4127073⟩,
  ⟨3866713,4126991⟩,
  ⟨3866625,4126909⟩,
  ⟨3866538,4126826⟩,
  ⟨3866451,4126744⟩
]

theorem screenA294200Block05568_05600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05568 screenA294200Boundary05600 screenA294200Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5568 screenA294200Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05600_05632 : List CellEndpoint := [
  ⟨3866364,4126662⟩,
  ⟨3866277,4126580⟩,
  ⟨3866189,4126498⟩,
  ⟨3866102,4126416⟩,
  ⟨3866015,4126334⟩,
  ⟨3865928,4126251⟩,
  ⟨3865841,4126169⟩,
  ⟨3865754,4126087⟩,
  ⟨3865667,4126005⟩,
  ⟨3865580,4125923⟩,
  ⟨3865493,4125841⟩,
  ⟨3865406,4125759⟩,
  ⟨3865319,4125677⟩,
  ⟨3865232,4125595⟩,
  ⟨3865145,4125513⟩,
  ⟨3865058,4125431⟩,
  ⟨3864971,4125349⟩,
  ⟨3864884,4125267⟩,
  ⟨3864797,4125185⟩,
  ⟨3864710,4125103⟩,
  ⟨3864623,4125021⟩,
  ⟨3864536,4124939⟩,
  ⟨3864450,4124858⟩,
  ⟨3864363,4124776⟩,
  ⟨3864276,4124694⟩,
  ⟨3864189,4124612⟩,
  ⟨3864102,4124530⟩,
  ⟨3864016,4124448⟩,
  ⟨3863929,4124367⟩,
  ⟨3863842,4124285⟩,
  ⟨3863755,4124203⟩,
  ⟨3863668,4124121⟩
]

theorem screenA294200Block05600_05632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05600 screenA294200Boundary05632 screenA294200Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5600 screenA294200Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05120_05184 : List CellEndpoint := screenA294200Rows05120_05152++screenA294200Rows05152_05184
theorem screenA294200Block05120_05184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary05184 screenA294200Rows05120_05184 :=
  screenA294200Block05120_05152.append screenA294200Block05152_05184

def screenA294200Rows05184_05248 : List CellEndpoint := screenA294200Rows05184_05216++screenA294200Rows05216_05248
theorem screenA294200Block05184_05248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05184 screenA294200Boundary05248 screenA294200Rows05184_05248 :=
  screenA294200Block05184_05216.append screenA294200Block05216_05248

def screenA294200Rows05120_05248 : List CellEndpoint := screenA294200Rows05120_05184++screenA294200Rows05184_05248
theorem screenA294200Block05120_05248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary05248 screenA294200Rows05120_05248 :=
  screenA294200Block05120_05184.append screenA294200Block05184_05248

def screenA294200Rows05248_05312 : List CellEndpoint := screenA294200Rows05248_05280++screenA294200Rows05280_05312
theorem screenA294200Block05248_05312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05248 screenA294200Boundary05312 screenA294200Rows05248_05312 :=
  screenA294200Block05248_05280.append screenA294200Block05280_05312

def screenA294200Rows05312_05376 : List CellEndpoint := screenA294200Rows05312_05344++screenA294200Rows05344_05376
theorem screenA294200Block05312_05376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05312 screenA294200Boundary05376 screenA294200Rows05312_05376 :=
  screenA294200Block05312_05344.append screenA294200Block05344_05376

def screenA294200Rows05248_05376 : List CellEndpoint := screenA294200Rows05248_05312++screenA294200Rows05312_05376
theorem screenA294200Block05248_05376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05248 screenA294200Boundary05376 screenA294200Rows05248_05376 :=
  screenA294200Block05248_05312.append screenA294200Block05312_05376

def screenA294200Rows05120_05376 : List CellEndpoint := screenA294200Rows05120_05248++screenA294200Rows05248_05376
theorem screenA294200Block05120_05376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary05376 screenA294200Rows05120_05376 :=
  screenA294200Block05120_05248.append screenA294200Block05248_05376

def screenA294200Rows05376_05440 : List CellEndpoint := screenA294200Rows05376_05408++screenA294200Rows05408_05440
theorem screenA294200Block05376_05440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05376 screenA294200Boundary05440 screenA294200Rows05376_05440 :=
  screenA294200Block05376_05408.append screenA294200Block05408_05440

def screenA294200Rows05440_05504 : List CellEndpoint := screenA294200Rows05440_05472++screenA294200Rows05472_05504
theorem screenA294200Block05440_05504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05440 screenA294200Boundary05504 screenA294200Rows05440_05504 :=
  screenA294200Block05440_05472.append screenA294200Block05472_05504

def screenA294200Rows05376_05504 : List CellEndpoint := screenA294200Rows05376_05440++screenA294200Rows05440_05504
theorem screenA294200Block05376_05504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05376 screenA294200Boundary05504 screenA294200Rows05376_05504 :=
  screenA294200Block05376_05440.append screenA294200Block05440_05504

def screenA294200Rows05504_05568 : List CellEndpoint := screenA294200Rows05504_05536++screenA294200Rows05536_05568
theorem screenA294200Block05504_05568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05504 screenA294200Boundary05568 screenA294200Rows05504_05568 :=
  screenA294200Block05504_05536.append screenA294200Block05536_05568

def screenA294200Rows05568_05632 : List CellEndpoint := screenA294200Rows05568_05600++screenA294200Rows05600_05632
theorem screenA294200Block05568_05632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05568 screenA294200Boundary05632 screenA294200Rows05568_05632 :=
  screenA294200Block05568_05600.append screenA294200Block05600_05632

def screenA294200Rows05504_05632 : List CellEndpoint := screenA294200Rows05504_05568++screenA294200Rows05568_05632
theorem screenA294200Block05504_05632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05504 screenA294200Boundary05632 screenA294200Rows05504_05632 :=
  screenA294200Block05504_05568.append screenA294200Block05568_05632

def screenA294200Rows05376_05632 : List CellEndpoint := screenA294200Rows05376_05504++screenA294200Rows05504_05632
theorem screenA294200Block05376_05632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05376 screenA294200Boundary05632 screenA294200Rows05376_05632 :=
  screenA294200Block05376_05504.append screenA294200Block05504_05632

def screenA294200Rows05120_05632 : List CellEndpoint := screenA294200Rows05120_05376++screenA294200Rows05376_05632
theorem screenA294200Block05120_05632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary05632 screenA294200Rows05120_05632 :=
  screenA294200Block05120_05376.append screenA294200Block05376_05632

end V8.RealModel.ScreenGrid
