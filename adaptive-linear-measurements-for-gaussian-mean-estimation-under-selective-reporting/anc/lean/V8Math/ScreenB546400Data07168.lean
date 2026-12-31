import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows07168_07200 : List CellEndpoint := [
  ⟨3907702,4165780⟩,
  ⟨3907635,4165717⟩,
  ⟨3907567,4165653⟩,
  ⟨3907500,4165590⟩,
  ⟨3907432,4165526⟩,
  ⟨3907364,4165462⟩,
  ⟨3907297,4165399⟩,
  ⟨3907229,4165335⟩,
  ⟨3907162,4165272⟩,
  ⟨3907094,4165208⟩,
  ⟨3907027,4165144⟩,
  ⟨3906959,4165081⟩,
  ⟨3906892,4165017⟩,
  ⟨3906824,4164954⟩,
  ⟨3906757,4164890⟩,
  ⟨3906689,4164827⟩,
  ⟨3906622,4164763⟩,
  ⟨3906554,4164700⟩,
  ⟨3906487,4164636⟩,
  ⟨3906419,4164573⟩,
  ⟨3906352,4164509⟩,
  ⟨3906285,4164446⟩,
  ⟨3906217,4164382⟩,
  ⟨3906150,4164319⟩,
  ⟨3906082,4164255⟩,
  ⟨3906015,4164192⟩,
  ⟨3905947,4164128⟩,
  ⟨3905880,4164065⟩,
  ⟨3905813,4164001⟩,
  ⟨3905745,4163938⟩,
  ⟨3905678,4163875⟩,
  ⟨3905611,4163811⟩
]

theorem screenB546400Block07168_07200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary07200 screenB546400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7168 screenB546400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07200_07232 : List CellEndpoint := [
  ⟨3905543,4163748⟩,
  ⟨3905476,4163684⟩,
  ⟨3905409,4163621⟩,
  ⟨3905341,4163558⟩,
  ⟨3905274,4163494⟩,
  ⟨3905207,4163431⟩,
  ⟨3905139,4163368⟩,
  ⟨3905072,4163304⟩,
  ⟨3905005,4163241⟩,
  ⟨3904937,4163178⟩,
  ⟨3904870,4163114⟩,
  ⟨3904803,4163051⟩,
  ⟨3904736,4162988⟩,
  ⟨3904668,4162924⟩,
  ⟨3904601,4162861⟩,
  ⟨3904534,4162798⟩,
  ⟨3904467,4162735⟩,
  ⟨3904400,4162671⟩,
  ⟨3904332,4162608⟩,
  ⟨3904265,4162545⟩,
  ⟨3904198,4162482⟩,
  ⟨3904131,4162418⟩,
  ⟨3904064,4162355⟩,
  ⟨3903997,4162292⟩,
  ⟨3903929,4162229⟩,
  ⟨3903862,4162166⟩,
  ⟨3903795,4162102⟩,
  ⟨3903728,4162039⟩,
  ⟨3903661,4161976⟩,
  ⟨3903594,4161913⟩,
  ⟨3903527,4161850⟩,
  ⟨3903460,4161787⟩
]

theorem screenB546400Block07200_07232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07200 screenB546400Boundary07232 screenB546400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7200 screenB546400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07232_07264 : List CellEndpoint := [
  ⟨3903392,4161723⟩,
  ⟨3903325,4161660⟩,
  ⟨3903258,4161597⟩,
  ⟨3903191,4161534⟩,
  ⟨3903124,4161471⟩,
  ⟨3903057,4161408⟩,
  ⟨3902990,4161345⟩,
  ⟨3902923,4161282⟩,
  ⟨3902856,4161219⟩,
  ⟨3902789,4161155⟩,
  ⟨3902722,4161092⟩,
  ⟨3902655,4161029⟩,
  ⟨3902588,4160966⟩,
  ⟨3902521,4160903⟩,
  ⟨3902454,4160840⟩,
  ⟨3902387,4160777⟩,
  ⟨3902320,4160714⟩,
  ⟨3902253,4160651⟩,
  ⟨3902186,4160588⟩,
  ⟨3902119,4160525⟩,
  ⟨3902052,4160462⟩,
  ⟨3901985,4160399⟩,
  ⟨3901919,4160336⟩,
  ⟨3901852,4160273⟩,
  ⟨3901785,4160210⟩,
  ⟨3901718,4160147⟩,
  ⟨3901651,4160084⟩,
  ⟨3901584,4160021⟩,
  ⟨3901517,4159959⟩,
  ⟨3901450,4159896⟩,
  ⟨3901384,4159833⟩,
  ⟨3901317,4159770⟩
]

theorem screenB546400Block07232_07264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07232 screenB546400Boundary07264 screenB546400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7232 screenB546400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07264_07296 : List CellEndpoint := [
  ⟨3901250,4159707⟩,
  ⟨3901183,4159644⟩,
  ⟨3901116,4159581⟩,
  ⟨3901049,4159518⟩,
  ⟨3900983,4159455⟩,
  ⟨3900916,4159393⟩,
  ⟨3900849,4159330⟩,
  ⟨3900782,4159267⟩,
  ⟨3900716,4159204⟩,
  ⟨3900649,4159141⟩,
  ⟨3900582,4159078⟩,
  ⟨3900515,4159016⟩,
  ⟨3900449,4158953⟩,
  ⟨3900382,4158890⟩,
  ⟨3900315,4158827⟩,
  ⟨3900248,4158765⟩,
  ⟨3900182,4158702⟩,
  ⟨3900115,4158639⟩,
  ⟨3900048,4158576⟩,
  ⟨3899982,4158513⟩,
  ⟨3899915,4158451⟩,
  ⟨3899848,4158388⟩,
  ⟨3899782,4158325⟩,
  ⟨3899715,4158263⟩,
  ⟨3899648,4158200⟩,
  ⟨3899582,4158137⟩,
  ⟨3899515,4158074⟩,
  ⟨3899448,4158012⟩,
  ⟨3899382,4157949⟩,
  ⟨3899315,4157886⟩,
  ⟨3899249,4157824⟩,
  ⟨3899182,4157761⟩
]

theorem screenB546400Block07264_07296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07264 screenB546400Boundary07296 screenB546400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7264 screenB546400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07296_07328 : List CellEndpoint := [
  ⟨3899115,4157699⟩,
  ⟨3899049,4157636⟩,
  ⟨3898982,4157573⟩,
  ⟨3898916,4157511⟩,
  ⟨3898849,4157448⟩,
  ⟨3898783,4157385⟩,
  ⟨3898716,4157323⟩,
  ⟨3898650,4157260⟩,
  ⟨3898583,4157198⟩,
  ⟨3898517,4157135⟩,
  ⟨3898450,4157072⟩,
  ⟨3898384,4157010⟩,
  ⟨3898317,4156947⟩,
  ⟨3898251,4156885⟩,
  ⟨3898184,4156822⟩,
  ⟨3898118,4156760⟩,
  ⟨3898051,4156697⟩,
  ⟨3897985,4156635⟩,
  ⟨3897918,4156572⟩,
  ⟨3897852,4156510⟩,
  ⟨3897786,4156447⟩,
  ⟨3897719,4156385⟩,
  ⟨3897653,4156322⟩,
  ⟨3897586,4156260⟩,
  ⟨3897520,4156197⟩,
  ⟨3897454,4156135⟩,
  ⟨3897387,4156072⟩,
  ⟨3897321,4156010⟩,
  ⟨3897254,4155948⟩,
  ⟨3897188,4155885⟩,
  ⟨3897122,4155823⟩,
  ⟨3897055,4155760⟩
]

theorem screenB546400Block07296_07328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07296 screenB546400Boundary07328 screenB546400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7296 screenB546400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07328_07360 : List CellEndpoint := [
  ⟨3896989,4155698⟩,
  ⟨3896923,4155636⟩,
  ⟨3896857,4155573⟩,
  ⟨3896790,4155511⟩,
  ⟨3896724,4155448⟩,
  ⟨3896658,4155386⟩,
  ⟨3896591,4155324⟩,
  ⟨3896525,4155261⟩,
  ⟨3896459,4155199⟩,
  ⟨3896393,4155137⟩,
  ⟨3896326,4155074⟩,
  ⟨3896260,4155012⟩,
  ⟨3896194,4154950⟩,
  ⟨3896128,4154888⟩,
  ⟨3896061,4154825⟩,
  ⟨3895995,4154763⟩,
  ⟨3895929,4154701⟩,
  ⟨3895863,4154638⟩,
  ⟨3895797,4154576⟩,
  ⟨3895730,4154514⟩,
  ⟨3895664,4154452⟩,
  ⟨3895598,4154389⟩,
  ⟨3895532,4154327⟩,
  ⟨3895466,4154265⟩,
  ⟨3895400,4154203⟩,
  ⟨3895334,4154141⟩,
  ⟨3895267,4154078⟩,
  ⟨3895201,4154016⟩,
  ⟨3895135,4153954⟩,
  ⟨3895069,4153892⟩,
  ⟨3895003,4153830⟩,
  ⟨3894937,4153767⟩
]

theorem screenB546400Block07328_07360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07328 screenB546400Boundary07360 screenB546400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7328 screenB546400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07360_07392 : List CellEndpoint := [
  ⟨3894871,4153705⟩,
  ⟨3894805,4153643⟩,
  ⟨3894739,4153581⟩,
  ⟨3894673,4153519⟩,
  ⟨3894607,4153457⟩,
  ⟨3894541,4153395⟩,
  ⟨3894475,4153333⟩,
  ⟨3894409,4153270⟩,
  ⟨3894343,4153208⟩,
  ⟨3894277,4153146⟩,
  ⟨3894211,4153084⟩,
  ⟨3894145,4153022⟩,
  ⟨3894079,4152960⟩,
  ⟨3894013,4152898⟩,
  ⟨3893947,4152836⟩,
  ⟨3893881,4152774⟩,
  ⟨3893815,4152712⟩,
  ⟨3893749,4152650⟩,
  ⟨3893683,4152588⟩,
  ⟨3893617,4152526⟩,
  ⟨3893551,4152464⟩,
  ⟨3893485,4152402⟩,
  ⟨3893419,4152340⟩,
  ⟨3893353,4152278⟩,
  ⟨3893287,4152216⟩,
  ⟨3893222,4152154⟩,
  ⟨3893156,4152092⟩,
  ⟨3893090,4152030⟩,
  ⟨3893024,4151968⟩,
  ⟨3892958,4151906⟩,
  ⟨3892892,4151844⟩,
  ⟨3892827,4151782⟩
]

theorem screenB546400Block07360_07392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07360 screenB546400Boundary07392 screenB546400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7360 screenB546400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07392_07424 : List CellEndpoint := [
  ⟨3892761,4151720⟩,
  ⟨3892695,4151658⟩,
  ⟨3892629,4151597⟩,
  ⟨3892563,4151535⟩,
  ⟨3892497,4151473⟩,
  ⟨3892432,4151411⟩,
  ⟨3892366,4151349⟩,
  ⟨3892300,4151287⟩,
  ⟨3892234,4151225⟩,
  ⟨3892169,4151164⟩,
  ⟨3892103,4151102⟩,
  ⟨3892037,4151040⟩,
  ⟨3891971,4150978⟩,
  ⟨3891906,4150916⟩,
  ⟨3891840,4150854⟩,
  ⟨3891774,4150793⟩,
  ⟨3891709,4150731⟩,
  ⟨3891643,4150669⟩,
  ⟨3891577,4150607⟩,
  ⟨3891511,4150545⟩,
  ⟨3891446,4150484⟩,
  ⟨3891380,4150422⟩,
  ⟨3891314,4150360⟩,
  ⟨3891249,4150299⟩,
  ⟨3891183,4150237⟩,
  ⟨3891117,4150175⟩,
  ⟨3891052,4150113⟩,
  ⟨3890986,4150052⟩,
  ⟨3890921,4149990⟩,
  ⟨3890855,4149928⟩,
  ⟨3890789,4149867⟩,
  ⟨3890724,4149805⟩
]

theorem screenB546400Block07392_07424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07392 screenB546400Boundary07424 screenB546400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7392 screenB546400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07424_07456 : List CellEndpoint := [
  ⟨3890658,4149743⟩,
  ⟨3890593,4149682⟩,
  ⟨3890527,4149620⟩,
  ⟨3890462,4149558⟩,
  ⟨3890396,4149497⟩,
  ⟨3890330,4149435⟩,
  ⟨3890265,4149373⟩,
  ⟨3890199,4149312⟩,
  ⟨3890134,4149250⟩,
  ⟨3890068,4149188⟩,
  ⟨3890003,4149127⟩,
  ⟨3889937,4149065⟩,
  ⟨3889872,4149004⟩,
  ⟨3889806,4148942⟩,
  ⟨3889741,4148881⟩,
  ⟨3889675,4148819⟩,
  ⟨3889610,4148757⟩,
  ⟨3889545,4148696⟩,
  ⟨3889479,4148634⟩,
  ⟨3889414,4148573⟩,
  ⟨3889348,4148511⟩,
  ⟨3889283,4148450⟩,
  ⟨3889217,4148388⟩,
  ⟨3889152,4148327⟩,
  ⟨3889087,4148265⟩,
  ⟨3889021,4148204⟩,
  ⟨3888956,4148142⟩,
  ⟨3888890,4148081⟩,
  ⟨3888825,4148019⟩,
  ⟨3888760,4147958⟩,
  ⟨3888694,4147897⟩,
  ⟨3888629,4147835⟩
]

theorem screenB546400Block07424_07456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07424 screenB546400Boundary07456 screenB546400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7424 screenB546400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07456_07488 : List CellEndpoint := [
  ⟨3888564,4147774⟩,
  ⟨3888498,4147712⟩,
  ⟨3888433,4147651⟩,
  ⟨3888368,4147589⟩,
  ⟨3888302,4147528⟩,
  ⟨3888237,4147467⟩,
  ⟨3888172,4147405⟩,
  ⟨3888107,4147344⟩,
  ⟨3888041,4147282⟩,
  ⟨3887976,4147221⟩,
  ⟨3887911,4147160⟩,
  ⟨3887845,4147098⟩,
  ⟨3887780,4147037⟩,
  ⟨3887715,4146976⟩,
  ⟨3887650,4146914⟩,
  ⟨3887585,4146853⟩,
  ⟨3887519,4146792⟩,
  ⟨3887454,4146730⟩,
  ⟨3887389,4146669⟩,
  ⟨3887324,4146608⟩,
  ⟨3887259,4146547⟩,
  ⟨3887193,4146485⟩,
  ⟨3887128,4146424⟩,
  ⟨3887063,4146363⟩,
  ⟨3886998,4146301⟩,
  ⟨3886933,4146240⟩,
  ⟨3886868,4146179⟩,
  ⟨3886802,4146118⟩,
  ⟨3886737,4146057⟩,
  ⟨3886672,4145995⟩,
  ⟨3886607,4145934⟩,
  ⟨3886542,4145873⟩
]

theorem screenB546400Block07456_07488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07456 screenB546400Boundary07488 screenB546400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7456 screenB546400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07488_07520 : List CellEndpoint := [
  ⟨3886477,4145812⟩,
  ⟨3886412,4145751⟩,
  ⟨3886347,4145689⟩,
  ⟨3886282,4145628⟩,
  ⟨3886217,4145567⟩,
  ⟨3886152,4145506⟩,
  ⟨3886086,4145445⟩,
  ⟨3886021,4145384⟩,
  ⟨3885956,4145322⟩,
  ⟨3885891,4145261⟩,
  ⟨3885826,4145200⟩,
  ⟨3885761,4145139⟩,
  ⟨3885696,4145078⟩,
  ⟨3885631,4145017⟩,
  ⟨3885566,4144956⟩,
  ⟨3885501,4144895⟩,
  ⟨3885436,4144834⟩,
  ⟨3885371,4144772⟩,
  ⟨3885307,4144711⟩,
  ⟨3885242,4144650⟩,
  ⟨3885177,4144589⟩,
  ⟨3885112,4144528⟩,
  ⟨3885047,4144467⟩,
  ⟨3884982,4144406⟩,
  ⟨3884917,4144345⟩,
  ⟨3884852,4144284⟩,
  ⟨3884787,4144223⟩,
  ⟨3884722,4144162⟩,
  ⟨3884657,4144101⟩,
  ⟨3884592,4144040⟩,
  ⟨3884528,4143979⟩,
  ⟨3884463,4143918⟩
]

theorem screenB546400Block07488_07520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07488 screenB546400Boundary07520 screenB546400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7488 screenB546400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07520_07552 : List CellEndpoint := [
  ⟨3884398,4143857⟩,
  ⟨3884333,4143796⟩,
  ⟨3884268,4143735⟩,
  ⟨3884203,4143674⟩,
  ⟨3884138,4143614⟩,
  ⟨3884074,4143553⟩,
  ⟨3884009,4143492⟩,
  ⟨3883944,4143431⟩,
  ⟨3883879,4143370⟩,
  ⟨3883814,4143309⟩,
  ⟨3883750,4143248⟩,
  ⟨3883685,4143187⟩,
  ⟨3883620,4143126⟩,
  ⟨3883555,4143065⟩,
  ⟨3883491,4143005⟩,
  ⟨3883426,4142944⟩,
  ⟨3883361,4142883⟩,
  ⟨3883296,4142822⟩,
  ⟨3883232,4142761⟩,
  ⟨3883167,4142700⟩,
  ⟨3883102,4142640⟩,
  ⟨3883038,4142579⟩,
  ⟨3882973,4142518⟩,
  ⟨3882908,4142457⟩,
  ⟨3882843,4142396⟩,
  ⟨3882779,4142336⟩,
  ⟨3882714,4142275⟩,
  ⟨3882649,4142214⟩,
  ⟨3882585,4142153⟩,
  ⟨3882520,4142093⟩,
  ⟨3882456,4142032⟩,
  ⟨3882391,4141971⟩
]

theorem screenB546400Block07520_07552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07520 screenB546400Boundary07552 screenB546400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7520 screenB546400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07552_07584 : List CellEndpoint := [
  ⟨3882326,4141910⟩,
  ⟨3882262,4141850⟩,
  ⟨3882197,4141789⟩,
  ⟨3882132,4141728⟩,
  ⟨3882068,4141668⟩,
  ⟨3882003,4141607⟩,
  ⟨3881939,4141546⟩,
  ⟨3881874,4141485⟩,
  ⟨3881810,4141425⟩,
  ⟨3881745,4141364⟩,
  ⟨3881681,4141303⟩,
  ⟨3881616,4141243⟩,
  ⟨3881551,4141182⟩,
  ⟨3881487,4141122⟩,
  ⟨3881422,4141061⟩,
  ⟨3881358,4141000⟩,
  ⟨3881293,4140940⟩,
  ⟨3881229,4140879⟩,
  ⟨3881164,4140818⟩,
  ⟨3881100,4140758⟩,
  ⟨3881035,4140697⟩,
  ⟨3880971,4140637⟩,
  ⟨3880907,4140576⟩,
  ⟨3880842,4140516⟩,
  ⟨3880778,4140455⟩,
  ⟨3880713,4140394⟩,
  ⟨3880649,4140334⟩,
  ⟨3880584,4140273⟩,
  ⟨3880520,4140213⟩,
  ⟨3880456,4140152⟩,
  ⟨3880391,4140092⟩,
  ⟨3880327,4140031⟩
]

theorem screenB546400Block07552_07584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07552 screenB546400Boundary07584 screenB546400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7552 screenB546400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07584_07616 : List CellEndpoint := [
  ⟨3880262,4139971⟩,
  ⟨3880198,4139910⟩,
  ⟨3880134,4139850⟩,
  ⟨3880069,4139789⟩,
  ⟨3880005,4139729⟩,
  ⟨3879941,4139668⟩,
  ⟨3879876,4139608⟩,
  ⟨3879812,4139548⟩,
  ⟨3879748,4139487⟩,
  ⟨3879683,4139427⟩,
  ⟨3879619,4139366⟩,
  ⟨3879555,4139306⟩,
  ⟨3879490,4139245⟩,
  ⟨3879426,4139185⟩,
  ⟨3879362,4139125⟩,
  ⟨3879298,4139064⟩,
  ⟨3879233,4139004⟩,
  ⟨3879169,4138943⟩,
  ⟨3879105,4138883⟩,
  ⟨3879041,4138823⟩,
  ⟨3878976,4138762⟩,
  ⟨3878912,4138702⟩,
  ⟨3878848,4138642⟩,
  ⟨3878784,4138581⟩,
  ⟨3878719,4138521⟩,
  ⟨3878655,4138461⟩,
  ⟨3878591,4138400⟩,
  ⟨3878527,4138340⟩,
  ⟨3878463,4138280⟩,
  ⟨3878398,4138219⟩,
  ⟨3878334,4138159⟩,
  ⟨3878270,4138099⟩
]

theorem screenB546400Block07584_07616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07584 screenB546400Boundary07616 screenB546400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7584 screenB546400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07616_07648 : List CellEndpoint := [
  ⟨3878206,4138039⟩,
  ⟨3878142,4137978⟩,
  ⟨3878078,4137918⟩,
  ⟨3878014,4137858⟩,
  ⟨3877950,4137798⟩,
  ⟨3877885,4137737⟩,
  ⟨3877821,4137677⟩,
  ⟨3877757,4137617⟩,
  ⟨3877693,4137557⟩,
  ⟨3877629,4137497⟩,
  ⟨3877565,4137436⟩,
  ⟨3877501,4137376⟩,
  ⟨3877437,4137316⟩,
  ⟨3877373,4137256⟩,
  ⟨3877309,4137196⟩,
  ⟨3877245,4137135⟩,
  ⟨3877181,4137075⟩,
  ⟨3877117,4137015⟩,
  ⟨3877053,4136955⟩,
  ⟨3876989,4136895⟩,
  ⟨3876925,4136835⟩,
  ⟨3876861,4136775⟩,
  ⟨3876797,4136714⟩,
  ⟨3876733,4136654⟩,
  ⟨3876669,4136594⟩,
  ⟨3876605,4136534⟩,
  ⟨3876541,4136474⟩,
  ⟨3876477,4136414⟩,
  ⟨3876413,4136354⟩,
  ⟨3876349,4136294⟩,
  ⟨3876285,4136234⟩,
  ⟨3876221,4136174⟩
]

theorem screenB546400Block07616_07648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07616 screenB546400Boundary07648 screenB546400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7616 screenB546400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07648_07680 : List CellEndpoint := [
  ⟨3876157,4136114⟩,
  ⟨3876093,4136054⟩,
  ⟨3876029,4135994⟩,
  ⟨3875965,4135934⟩,
  ⟨3875901,4135874⟩,
  ⟨3875838,4135814⟩,
  ⟨3875774,4135754⟩,
  ⟨3875710,4135694⟩,
  ⟨3875646,4135634⟩,
  ⟨3875582,4135574⟩,
  ⟨3875518,4135514⟩,
  ⟨3875454,4135454⟩,
  ⟨3875391,4135394⟩,
  ⟨3875327,4135334⟩,
  ⟨3875263,4135274⟩,
  ⟨3875199,4135214⟩,
  ⟨3875135,4135154⟩,
  ⟨3875071,4135094⟩,
  ⟨3875008,4135034⟩,
  ⟨3874944,4134974⟩,
  ⟨3874880,4134914⟩,
  ⟨3874816,4134854⟩,
  ⟨3874753,4134795⟩,
  ⟨3874689,4134735⟩,
  ⟨3874625,4134675⟩,
  ⟨3874561,4134615⟩,
  ⟨3874498,4134555⟩,
  ⟨3874434,4134495⟩,
  ⟨3874370,4134435⟩,
  ⟨3874307,4134376⟩,
  ⟨3874243,4134316⟩,
  ⟨3874179,4134256⟩
]

theorem screenB546400Block07648_07680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07648 screenB546400Boundary07680 screenB546400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7648 screenB546400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07680_07712 : List CellEndpoint := [
  ⟨3874115,4134196⟩,
  ⟨3874052,4134136⟩,
  ⟨3873988,4134076⟩,
  ⟨3873924,4134017⟩,
  ⟨3873861,4133957⟩,
  ⟨3873797,4133897⟩,
  ⟨3873733,4133837⟩,
  ⟨3873670,4133777⟩,
  ⟨3873606,4133718⟩,
  ⟨3873543,4133658⟩,
  ⟨3873479,4133598⟩,
  ⟨3873415,4133538⟩,
  ⟨3873352,4133479⟩,
  ⟨3873288,4133419⟩,
  ⟨3873225,4133359⟩,
  ⟨3873161,4133300⟩,
  ⟨3873097,4133240⟩,
  ⟨3873034,4133180⟩,
  ⟨3872970,4133120⟩,
  ⟨3872907,4133061⟩,
  ⟨3872843,4133001⟩,
  ⟨3872780,4132941⟩,
  ⟨3872716,4132882⟩,
  ⟨3872653,4132822⟩,
  ⟨3872589,4132762⟩,
  ⟨3872526,4132703⟩,
  ⟨3872462,4132643⟩,
  ⟨3872399,4132584⟩,
  ⟨3872335,4132524⟩,
  ⟨3872272,4132464⟩,
  ⟨3872208,4132405⟩,
  ⟨3872145,4132345⟩
]

theorem screenB546400Block07680_07712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07680 screenB546400Boundary07712 screenB546400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7680 screenB546400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07712_07744 : List CellEndpoint := [
  ⟨3872081,4132286⟩,
  ⟨3872018,4132226⟩,
  ⟨3871954,4132166⟩,
  ⟨3871891,4132107⟩,
  ⟨3871827,4132047⟩,
  ⟨3871764,4131988⟩,
  ⟨3871701,4131928⟩,
  ⟨3871637,4131869⟩,
  ⟨3871574,4131809⟩,
  ⟨3871510,4131749⟩,
  ⟨3871447,4131690⟩,
  ⟨3871384,4131630⟩,
  ⟨3871320,4131571⟩,
  ⟨3871257,4131511⟩,
  ⟨3871193,4131452⟩,
  ⟨3871130,4131392⟩,
  ⟨3871067,4131333⟩,
  ⟨3871003,4131273⟩,
  ⟨3870940,4131214⟩,
  ⟨3870877,4131155⟩,
  ⟨3870813,4131095⟩,
  ⟨3870750,4131036⟩,
  ⟨3870687,4130976⟩,
  ⟨3870623,4130917⟩,
  ⟨3870560,4130857⟩,
  ⟨3870497,4130798⟩,
  ⟨3870434,4130738⟩,
  ⟨3870370,4130679⟩,
  ⟨3870307,4130620⟩,
  ⟨3870244,4130560⟩,
  ⟨3870181,4130501⟩,
  ⟨3870117,4130442⟩
]

theorem screenB546400Block07712_07744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07712 screenB546400Boundary07744 screenB546400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7712 screenB546400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07744_07776 : List CellEndpoint := [
  ⟨3870054,4130382⟩,
  ⟨3869991,4130323⟩,
  ⟨3869928,4130263⟩,
  ⟨3869864,4130204⟩,
  ⟨3869801,4130145⟩,
  ⟨3869738,4130085⟩,
  ⟨3869675,4130026⟩,
  ⟨3869612,4129967⟩,
  ⟨3869548,4129907⟩,
  ⟨3869485,4129848⟩,
  ⟨3869422,4129789⟩,
  ⟨3869359,4129729⟩,
  ⟨3869296,4129670⟩,
  ⟨3869233,4129611⟩,
  ⟨3869169,4129552⟩,
  ⟨3869106,4129492⟩,
  ⟨3869043,4129433⟩,
  ⟨3868980,4129374⟩,
  ⟨3868917,4129315⟩,
  ⟨3868854,4129255⟩,
  ⟨3868791,4129196⟩,
  ⟨3868728,4129137⟩,
  ⟨3868665,4129078⟩,
  ⟨3868602,4129018⟩,
  ⟨3868538,4128959⟩,
  ⟨3868475,4128900⟩,
  ⟨3868412,4128841⟩,
  ⟨3868349,4128782⟩,
  ⟨3868286,4128722⟩,
  ⟨3868223,4128663⟩,
  ⟨3868160,4128604⟩,
  ⟨3868097,4128545⟩
]

theorem screenB546400Block07744_07776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07744 screenB546400Boundary07776 screenB546400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7744 screenB546400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07776_07808 : List CellEndpoint := [
  ⟨3868034,4128486⟩,
  ⟨3867971,4128427⟩,
  ⟨3867908,4128368⟩,
  ⟨3867845,4128308⟩,
  ⟨3867782,4128249⟩,
  ⟨3867719,4128190⟩,
  ⟨3867656,4128131⟩,
  ⟨3867593,4128072⟩,
  ⟨3867530,4128013⟩,
  ⟨3867467,4127954⟩,
  ⟨3867404,4127895⟩,
  ⟨3867342,4127836⟩,
  ⟨3867279,4127776⟩,
  ⟨3867216,4127717⟩,
  ⟨3867153,4127658⟩,
  ⟨3867090,4127599⟩,
  ⟨3867027,4127540⟩,
  ⟨3866964,4127481⟩,
  ⟨3866901,4127422⟩,
  ⟨3866838,4127363⟩,
  ⟨3866775,4127304⟩,
  ⟨3866713,4127245⟩,
  ⟨3866650,4127186⟩,
  ⟨3866587,4127127⟩,
  ⟨3866524,4127068⟩,
  ⟨3866461,4127009⟩,
  ⟨3866398,4126950⟩,
  ⟨3866336,4126891⟩,
  ⟨3866273,4126832⟩,
  ⟨3866210,4126773⟩,
  ⟨3866147,4126714⟩,
  ⟨3866084,4126655⟩
]

theorem screenB546400Block07776_07808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07776 screenB546400Boundary07808 screenB546400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7776 screenB546400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07808_07840 : List CellEndpoint := [
  ⟨3866022,4126596⟩,
  ⟨3865959,4126538⟩,
  ⟨3865896,4126479⟩,
  ⟨3865833,4126420⟩,
  ⟨3865770,4126361⟩,
  ⟨3865708,4126302⟩,
  ⟨3865645,4126243⟩,
  ⟨3865582,4126184⟩,
  ⟨3865519,4126125⟩,
  ⟨3865457,4126066⟩,
  ⟨3865394,4126007⟩,
  ⟨3865331,4125949⟩,
  ⟨3865269,4125890⟩,
  ⟨3865206,4125831⟩,
  ⟨3865143,4125772⟩,
  ⟨3865080,4125713⟩,
  ⟨3865018,4125654⟩,
  ⟨3864955,4125596⟩,
  ⟨3864892,4125537⟩,
  ⟨3864830,4125478⟩,
  ⟨3864767,4125419⟩,
  ⟨3864705,4125360⟩,
  ⟨3864642,4125302⟩,
  ⟨3864579,4125243⟩,
  ⟨3864517,4125184⟩,
  ⟨3864454,4125125⟩,
  ⟨3864391,4125067⟩,
  ⟨3864329,4125008⟩,
  ⟨3864266,4124949⟩,
  ⟨3864204,4124890⟩,
  ⟨3864141,4124832⟩,
  ⟨3864078,4124773⟩
]

theorem screenB546400Block07808_07840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07808 screenB546400Boundary07840 screenB546400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7808 screenB546400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07840_07872 : List CellEndpoint := [
  ⟨3864016,4124714⟩,
  ⟨3863953,4124655⟩,
  ⟨3863891,4124597⟩,
  ⟨3863828,4124538⟩,
  ⟨3863766,4124479⟩,
  ⟨3863703,4124421⟩,
  ⟨3863640,4124362⟩,
  ⟨3863578,4124303⟩,
  ⟨3863515,4124245⟩,
  ⟨3863453,4124186⟩,
  ⟨3863390,4124127⟩,
  ⟨3863328,4124069⟩,
  ⟨3863265,4124010⟩,
  ⟨3863203,4123951⟩,
  ⟨3863140,4123893⟩,
  ⟨3863078,4123834⟩,
  ⟨3863016,4123775⟩,
  ⟨3862953,4123717⟩,
  ⟨3862891,4123658⟩,
  ⟨3862828,4123600⟩,
  ⟨3862766,4123541⟩,
  ⟨3862703,4123483⟩,
  ⟨3862641,4123424⟩,
  ⟨3862578,4123365⟩,
  ⟨3862516,4123307⟩,
  ⟨3862454,4123248⟩,
  ⟨3862391,4123190⟩,
  ⟨3862329,4123131⟩,
  ⟨3862267,4123073⟩,
  ⟨3862204,4123014⟩,
  ⟨3862142,4122956⟩,
  ⟨3862079,4122897⟩
]

theorem screenB546400Block07840_07872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07840 screenB546400Boundary07872 screenB546400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7840 screenB546400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07872_07904 : List CellEndpoint := [
  ⟨3862017,4122839⟩,
  ⟨3861955,4122780⟩,
  ⟨3861892,4122722⟩,
  ⟨3861830,4122663⟩,
  ⟨3861768,4122605⟩,
  ⟨3861705,4122546⟩,
  ⟨3861643,4122488⟩,
  ⟨3861581,4122429⟩,
  ⟨3861519,4122371⟩,
  ⟨3861456,4122312⟩,
  ⟨3861394,4122254⟩,
  ⟨3861332,4122195⟩,
  ⟨3861269,4122137⟩,
  ⟨3861207,4122079⟩,
  ⟨3861145,4122020⟩,
  ⟨3861083,4121962⟩,
  ⟨3861020,4121903⟩,
  ⟨3860958,4121845⟩,
  ⟨3860896,4121787⟩,
  ⟨3860834,4121728⟩,
  ⟨3860771,4121670⟩,
  ⟨3860709,4121612⟩,
  ⟨3860647,4121553⟩,
  ⟨3860585,4121495⟩,
  ⟨3860523,4121436⟩,
  ⟨3860461,4121378⟩,
  ⟨3860398,4121320⟩,
  ⟨3860336,4121261⟩,
  ⟨3860274,4121203⟩,
  ⟨3860212,4121145⟩,
  ⟨3860150,4121087⟩,
  ⟨3860088,4121028⟩
]

theorem screenB546400Block07872_07904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07872 screenB546400Boundary07904 screenB546400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7872 screenB546400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07904_07936 : List CellEndpoint := [
  ⟨3860025,4120970⟩,
  ⟨3859963,4120912⟩,
  ⟨3859901,4120853⟩,
  ⟨3859839,4120795⟩,
  ⟨3859777,4120737⟩,
  ⟨3859715,4120679⟩,
  ⟨3859653,4120620⟩,
  ⟨3859591,4120562⟩,
  ⟨3859529,4120504⟩,
  ⟨3859467,4120446⟩,
  ⟨3859404,4120387⟩,
  ⟨3859342,4120329⟩,
  ⟨3859280,4120271⟩,
  ⟨3859218,4120213⟩,
  ⟨3859156,4120155⟩,
  ⟨3859094,4120096⟩,
  ⟨3859032,4120038⟩,
  ⟨3858970,4119980⟩,
  ⟨3858908,4119922⟩,
  ⟨3858846,4119864⟩,
  ⟨3858784,4119805⟩,
  ⟨3858722,4119747⟩,
  ⟨3858660,4119689⟩,
  ⟨3858598,4119631⟩,
  ⟨3858536,4119573⟩,
  ⟨3858474,4119515⟩,
  ⟨3858412,4119457⟩,
  ⟨3858350,4119399⟩,
  ⟨3858288,4119340⟩,
  ⟨3858226,4119282⟩,
  ⟨3858165,4119224⟩,
  ⟨3858103,4119166⟩
]

theorem screenB546400Block07904_07936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07904 screenB546400Boundary07936 screenB546400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7904 screenB546400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07936_07968 : List CellEndpoint := [
  ⟨3858041,4119108⟩,
  ⟨3857979,4119050⟩,
  ⟨3857917,4118992⟩,
  ⟨3857855,4118934⟩,
  ⟨3857793,4118876⟩,
  ⟨3857731,4118818⟩,
  ⟨3857669,4118760⟩,
  ⟨3857607,4118702⟩,
  ⟨3857545,4118644⟩,
  ⟨3857484,4118586⟩,
  ⟨3857422,4118528⟩,
  ⟨3857360,4118470⟩,
  ⟨3857298,4118412⟩,
  ⟨3857236,4118354⟩,
  ⟨3857174,4118296⟩,
  ⟨3857113,4118238⟩,
  ⟨3857051,4118180⟩,
  ⟨3856989,4118122⟩,
  ⟨3856927,4118064⟩,
  ⟨3856865,4118006⟩,
  ⟨3856804,4117948⟩,
  ⟨3856742,4117890⟩,
  ⟨3856680,4117832⟩,
  ⟨3856618,4117774⟩,
  ⟨3856556,4117716⟩,
  ⟨3856495,4117658⟩,
  ⟨3856433,4117600⟩,
  ⟨3856371,4117542⟩,
  ⟨3856309,4117484⟩,
  ⟨3856248,4117427⟩,
  ⟨3856186,4117369⟩,
  ⟨3856124,4117311⟩
]

theorem screenB546400Block07936_07968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07936 screenB546400Boundary07968 screenB546400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7936 screenB546400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07968_08000 : List CellEndpoint := [
  ⟨3856063,4117253⟩,
  ⟨3856001,4117195⟩,
  ⟨3855939,4117137⟩,
  ⟨3855877,4117079⟩,
  ⟨3855816,4117022⟩,
  ⟨3855754,4116964⟩,
  ⟨3855692,4116906⟩,
  ⟨3855631,4116848⟩,
  ⟨3855569,4116790⟩,
  ⟨3855507,4116732⟩,
  ⟨3855446,4116675⟩,
  ⟨3855384,4116617⟩,
  ⟨3855323,4116559⟩,
  ⟨3855261,4116501⟩,
  ⟨3855199,4116443⟩,
  ⟨3855138,4116386⟩,
  ⟨3855076,4116328⟩,
  ⟨3855014,4116270⟩,
  ⟨3854953,4116212⟩,
  ⟨3854891,4116155⟩,
  ⟨3854830,4116097⟩,
  ⟨3854768,4116039⟩,
  ⟨3854707,4115981⟩,
  ⟨3854645,4115924⟩,
  ⟨3854584,4115866⟩,
  ⟨3854522,4115808⟩,
  ⟨3854460,4115751⟩,
  ⟨3854399,4115693⟩,
  ⟨3854337,4115635⟩,
  ⟨3854276,4115577⟩,
  ⟨3854214,4115520⟩,
  ⟨3854153,4115462⟩
]

theorem screenB546400Block07968_08000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07968 screenB546400Boundary08000 screenB546400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 7968 screenB546400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08000_08032 : List CellEndpoint := [
  ⟨3854091,4115404⟩,
  ⟨3854030,4115347⟩,
  ⟨3853968,4115289⟩,
  ⟨3853907,4115232⟩,
  ⟨3853845,4115174⟩,
  ⟨3853784,4115116⟩,
  ⟨3853723,4115059⟩,
  ⟨3853661,4115001⟩,
  ⟨3853600,4114943⟩,
  ⟨3853538,4114886⟩,
  ⟨3853477,4114828⟩,
  ⟨3853415,4114771⟩,
  ⟨3853354,4114713⟩,
  ⟨3853293,4114655⟩,
  ⟨3853231,4114598⟩,
  ⟨3853170,4114540⟩,
  ⟨3853108,4114483⟩,
  ⟨3853047,4114425⟩,
  ⟨3852986,4114368⟩,
  ⟨3852924,4114310⟩,
  ⟨3852863,4114253⟩,
  ⟨3852802,4114195⟩,
  ⟨3852740,4114138⟩,
  ⟨3852679,4114080⟩,
  ⟨3852617,4114022⟩,
  ⟨3852556,4113965⟩,
  ⟨3852495,4113907⟩,
  ⟨3852434,4113850⟩,
  ⟨3852372,4113793⟩,
  ⟨3852311,4113735⟩,
  ⟨3852250,4113678⟩,
  ⟨3852188,4113620⟩
]

theorem screenB546400Block08000_08032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08000 screenB546400Boundary08032 screenB546400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8000 screenB546400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08032_08064 : List CellEndpoint := [
  ⟨3852127,4113563⟩,
  ⟨3852066,4113505⟩,
  ⟨3852004,4113448⟩,
  ⟨3851943,4113390⟩,
  ⟨3851882,4113333⟩,
  ⟨3851821,4113275⟩,
  ⟨3851759,4113218⟩,
  ⟨3851698,4113161⟩,
  ⟨3851637,4113103⟩,
  ⟨3851576,4113046⟩,
  ⟨3851514,4112988⟩,
  ⟨3851453,4112931⟩,
  ⟨3851392,4112874⟩,
  ⟨3851331,4112816⟩,
  ⟨3851270,4112759⟩,
  ⟨3851208,4112702⟩,
  ⟨3851147,4112644⟩,
  ⟨3851086,4112587⟩,
  ⟨3851025,4112530⟩,
  ⟨3850964,4112472⟩,
  ⟨3850903,4112415⟩,
  ⟨3850841,4112358⟩,
  ⟨3850780,4112300⟩,
  ⟨3850719,4112243⟩,
  ⟨3850658,4112186⟩,
  ⟨3850597,4112128⟩,
  ⟨3850536,4112071⟩,
  ⟨3850475,4112014⟩,
  ⟨3850413,4111956⟩,
  ⟨3850352,4111899⟩,
  ⟨3850291,4111842⟩,
  ⟨3850230,4111785⟩
]

theorem screenB546400Block08032_08064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08032 screenB546400Boundary08064 screenB546400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8032 screenB546400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08064_08096 : List CellEndpoint := [
  ⟨3850169,4111727⟩,
  ⟨3850108,4111670⟩,
  ⟨3850047,4111613⟩,
  ⟨3849986,4111556⟩,
  ⟨3849925,4111498⟩,
  ⟨3849864,4111441⟩,
  ⟨3849803,4111384⟩,
  ⟨3849742,4111327⟩,
  ⟨3849681,4111270⟩,
  ⟨3849620,4111212⟩,
  ⟨3849559,4111155⟩,
  ⟨3849498,4111098⟩,
  ⟨3849437,4111041⟩,
  ⟨3849376,4110984⟩,
  ⟨3849315,4110927⟩,
  ⟨3849254,4110869⟩,
  ⟨3849193,4110812⟩,
  ⟨3849132,4110755⟩,
  ⟨3849071,4110698⟩,
  ⟨3849010,4110641⟩,
  ⟨3848949,4110584⟩,
  ⟨3848888,4110527⟩,
  ⟨3848827,4110469⟩,
  ⟨3848766,4110412⟩,
  ⟨3848705,4110355⟩,
  ⟨3848644,4110298⟩,
  ⟨3848583,4110241⟩,
  ⟨3848522,4110184⟩,
  ⟨3848461,4110127⟩,
  ⟨3848400,4110070⟩,
  ⟨3848340,4110013⟩,
  ⟨3848279,4109956⟩
]

theorem screenB546400Block08064_08096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08064 screenB546400Boundary08096 screenB546400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8064 screenB546400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08096_08128 : List CellEndpoint := [
  ⟨3848218,4109899⟩,
  ⟨3848157,4109842⟩,
  ⟨3848096,4109785⟩,
  ⟨3848035,4109728⟩,
  ⟨3847974,4109671⟩,
  ⟨3847914,4109614⟩,
  ⟨3847853,4109557⟩,
  ⟨3847792,4109500⟩,
  ⟨3847731,4109443⟩,
  ⟨3847670,4109386⟩,
  ⟨3847609,4109329⟩,
  ⟨3847549,4109272⟩,
  ⟨3847488,4109215⟩,
  ⟨3847427,4109158⟩,
  ⟨3847366,4109101⟩,
  ⟨3847306,4109044⟩,
  ⟨3847245,4108987⟩,
  ⟨3847184,4108930⟩,
  ⟨3847123,4108873⟩,
  ⟨3847062,4108816⟩,
  ⟨3847002,4108759⟩,
  ⟨3846941,4108702⟩,
  ⟨3846880,4108645⟩,
  ⟨3846820,4108588⟩,
  ⟨3846759,4108531⟩,
  ⟨3846698,4108475⟩,
  ⟨3846637,4108418⟩,
  ⟨3846577,4108361⟩,
  ⟨3846516,4108304⟩,
  ⟨3846455,4108247⟩,
  ⟨3846395,4108190⟩,
  ⟨3846334,4108133⟩
]

theorem screenB546400Block08096_08128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08096 screenB546400Boundary08128 screenB546400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8096 screenB546400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08128_08160 : List CellEndpoint := [
  ⟨3846273,4108076⟩,
  ⟨3846213,4108020⟩,
  ⟨3846152,4107963⟩,
  ⟨3846091,4107906⟩,
  ⟨3846031,4107849⟩,
  ⟨3845970,4107792⟩,
  ⟨3845909,4107736⟩,
  ⟨3845849,4107679⟩,
  ⟨3845788,4107622⟩,
  ⟨3845728,4107565⟩,
  ⟨3845667,4107508⟩,
  ⟨3845606,4107452⟩,
  ⟨3845546,4107395⟩,
  ⟨3845485,4107338⟩,
  ⟨3845425,4107281⟩,
  ⟨3845364,4107225⟩,
  ⟨3845304,4107168⟩,
  ⟨3845243,4107111⟩,
  ⟨3845182,4107054⟩,
  ⟨3845122,4106998⟩,
  ⟨3845061,4106941⟩,
  ⟨3845001,4106884⟩,
  ⟨3844940,4106827⟩,
  ⟨3844880,4106771⟩,
  ⟨3844819,4106714⟩,
  ⟨3844759,4106657⟩,
  ⟨3844698,4106601⟩,
  ⟨3844638,4106544⟩,
  ⟨3844577,4106487⟩,
  ⟨3844517,4106431⟩,
  ⟨3844456,4106374⟩,
  ⟨3844396,4106317⟩
]

theorem screenB546400Block08128_08160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08128 screenB546400Boundary08160 screenB546400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8128 screenB546400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows08160_08192 : List CellEndpoint := [
  ⟨3844335,4106261⟩,
  ⟨3844275,4106204⟩,
  ⟨3844214,4106147⟩,
  ⟨3844154,4106091⟩,
  ⟨3844093,4106034⟩,
  ⟨3844033,4105978⟩,
  ⟨3843973,4105921⟩,
  ⟨3843912,4105864⟩,
  ⟨3843852,4105808⟩,
  ⟨3843791,4105751⟩,
  ⟨3843731,4105695⟩,
  ⟨3843670,4105638⟩,
  ⟨3843610,4105581⟩,
  ⟨3843550,4105525⟩,
  ⟨3843489,4105468⟩,
  ⟨3843429,4105412⟩,
  ⟨3843368,4105355⟩,
  ⟨3843308,4105299⟩,
  ⟨3843248,4105242⟩,
  ⟨3843187,4105186⟩,
  ⟨3843127,4105129⟩,
  ⟨3843067,4105073⟩,
  ⟨3843006,4105016⟩,
  ⟨3842946,4104960⟩,
  ⟨3842886,4104903⟩,
  ⟨3842825,4104847⟩,
  ⟨3842765,4104790⟩,
  ⟨3842705,4104734⟩,
  ⟨3842645,4104677⟩,
  ⟨3842584,4104621⟩,
  ⟨3842524,4104564⟩,
  ⟨3842464,4104508⟩
]

theorem screenB546400Block08160_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08160 screenB546400Boundary08192 screenB546400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 8160 screenB546400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows07168_07232 : List CellEndpoint := screenB546400Rows07168_07200++screenB546400Rows07200_07232
theorem screenB546400Block07168_07232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary07232 screenB546400Rows07168_07232 :=
  screenB546400Block07168_07200.append screenB546400Block07200_07232

def screenB546400Rows07232_07296 : List CellEndpoint := screenB546400Rows07232_07264++screenB546400Rows07264_07296
theorem screenB546400Block07232_07296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07232 screenB546400Boundary07296 screenB546400Rows07232_07296 :=
  screenB546400Block07232_07264.append screenB546400Block07264_07296

def screenB546400Rows07168_07296 : List CellEndpoint := screenB546400Rows07168_07232++screenB546400Rows07232_07296
theorem screenB546400Block07168_07296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary07296 screenB546400Rows07168_07296 :=
  screenB546400Block07168_07232.append screenB546400Block07232_07296

def screenB546400Rows07296_07360 : List CellEndpoint := screenB546400Rows07296_07328++screenB546400Rows07328_07360
theorem screenB546400Block07296_07360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07296 screenB546400Boundary07360 screenB546400Rows07296_07360 :=
  screenB546400Block07296_07328.append screenB546400Block07328_07360

def screenB546400Rows07360_07424 : List CellEndpoint := screenB546400Rows07360_07392++screenB546400Rows07392_07424
theorem screenB546400Block07360_07424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07360 screenB546400Boundary07424 screenB546400Rows07360_07424 :=
  screenB546400Block07360_07392.append screenB546400Block07392_07424

def screenB546400Rows07296_07424 : List CellEndpoint := screenB546400Rows07296_07360++screenB546400Rows07360_07424
theorem screenB546400Block07296_07424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07296 screenB546400Boundary07424 screenB546400Rows07296_07424 :=
  screenB546400Block07296_07360.append screenB546400Block07360_07424

def screenB546400Rows07168_07424 : List CellEndpoint := screenB546400Rows07168_07296++screenB546400Rows07296_07424
theorem screenB546400Block07168_07424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary07424 screenB546400Rows07168_07424 :=
  screenB546400Block07168_07296.append screenB546400Block07296_07424

def screenB546400Rows07424_07488 : List CellEndpoint := screenB546400Rows07424_07456++screenB546400Rows07456_07488
theorem screenB546400Block07424_07488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07424 screenB546400Boundary07488 screenB546400Rows07424_07488 :=
  screenB546400Block07424_07456.append screenB546400Block07456_07488

def screenB546400Rows07488_07552 : List CellEndpoint := screenB546400Rows07488_07520++screenB546400Rows07520_07552
theorem screenB546400Block07488_07552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07488 screenB546400Boundary07552 screenB546400Rows07488_07552 :=
  screenB546400Block07488_07520.append screenB546400Block07520_07552

def screenB546400Rows07424_07552 : List CellEndpoint := screenB546400Rows07424_07488++screenB546400Rows07488_07552
theorem screenB546400Block07424_07552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07424 screenB546400Boundary07552 screenB546400Rows07424_07552 :=
  screenB546400Block07424_07488.append screenB546400Block07488_07552

def screenB546400Rows07552_07616 : List CellEndpoint := screenB546400Rows07552_07584++screenB546400Rows07584_07616
theorem screenB546400Block07552_07616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07552 screenB546400Boundary07616 screenB546400Rows07552_07616 :=
  screenB546400Block07552_07584.append screenB546400Block07584_07616

def screenB546400Rows07616_07680 : List CellEndpoint := screenB546400Rows07616_07648++screenB546400Rows07648_07680
theorem screenB546400Block07616_07680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07616 screenB546400Boundary07680 screenB546400Rows07616_07680 :=
  screenB546400Block07616_07648.append screenB546400Block07648_07680

def screenB546400Rows07552_07680 : List CellEndpoint := screenB546400Rows07552_07616++screenB546400Rows07616_07680
theorem screenB546400Block07552_07680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07552 screenB546400Boundary07680 screenB546400Rows07552_07680 :=
  screenB546400Block07552_07616.append screenB546400Block07616_07680

def screenB546400Rows07424_07680 : List CellEndpoint := screenB546400Rows07424_07552++screenB546400Rows07552_07680
theorem screenB546400Block07424_07680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07424 screenB546400Boundary07680 screenB546400Rows07424_07680 :=
  screenB546400Block07424_07552.append screenB546400Block07552_07680

def screenB546400Rows07168_07680 : List CellEndpoint := screenB546400Rows07168_07424++screenB546400Rows07424_07680
theorem screenB546400Block07168_07680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary07680 screenB546400Rows07168_07680 :=
  screenB546400Block07168_07424.append screenB546400Block07424_07680

def screenB546400Rows07680_07744 : List CellEndpoint := screenB546400Rows07680_07712++screenB546400Rows07712_07744
theorem screenB546400Block07680_07744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07680 screenB546400Boundary07744 screenB546400Rows07680_07744 :=
  screenB546400Block07680_07712.append screenB546400Block07712_07744

def screenB546400Rows07744_07808 : List CellEndpoint := screenB546400Rows07744_07776++screenB546400Rows07776_07808
theorem screenB546400Block07744_07808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07744 screenB546400Boundary07808 screenB546400Rows07744_07808 :=
  screenB546400Block07744_07776.append screenB546400Block07776_07808

def screenB546400Rows07680_07808 : List CellEndpoint := screenB546400Rows07680_07744++screenB546400Rows07744_07808
theorem screenB546400Block07680_07808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07680 screenB546400Boundary07808 screenB546400Rows07680_07808 :=
  screenB546400Block07680_07744.append screenB546400Block07744_07808

def screenB546400Rows07808_07872 : List CellEndpoint := screenB546400Rows07808_07840++screenB546400Rows07840_07872
theorem screenB546400Block07808_07872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07808 screenB546400Boundary07872 screenB546400Rows07808_07872 :=
  screenB546400Block07808_07840.append screenB546400Block07840_07872

def screenB546400Rows07872_07936 : List CellEndpoint := screenB546400Rows07872_07904++screenB546400Rows07904_07936
theorem screenB546400Block07872_07936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07872 screenB546400Boundary07936 screenB546400Rows07872_07936 :=
  screenB546400Block07872_07904.append screenB546400Block07904_07936

def screenB546400Rows07808_07936 : List CellEndpoint := screenB546400Rows07808_07872++screenB546400Rows07872_07936
theorem screenB546400Block07808_07936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07808 screenB546400Boundary07936 screenB546400Rows07808_07936 :=
  screenB546400Block07808_07872.append screenB546400Block07872_07936

def screenB546400Rows07680_07936 : List CellEndpoint := screenB546400Rows07680_07808++screenB546400Rows07808_07936
theorem screenB546400Block07680_07936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07680 screenB546400Boundary07936 screenB546400Rows07680_07936 :=
  screenB546400Block07680_07808.append screenB546400Block07808_07936

def screenB546400Rows07936_08000 : List CellEndpoint := screenB546400Rows07936_07968++screenB546400Rows07968_08000
theorem screenB546400Block07936_08000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07936 screenB546400Boundary08000 screenB546400Rows07936_08000 :=
  screenB546400Block07936_07968.append screenB546400Block07968_08000

def screenB546400Rows08000_08064 : List CellEndpoint := screenB546400Rows08000_08032++screenB546400Rows08032_08064
theorem screenB546400Block08000_08064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08000 screenB546400Boundary08064 screenB546400Rows08000_08064 :=
  screenB546400Block08000_08032.append screenB546400Block08032_08064

def screenB546400Rows07936_08064 : List CellEndpoint := screenB546400Rows07936_08000++screenB546400Rows08000_08064
theorem screenB546400Block07936_08064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07936 screenB546400Boundary08064 screenB546400Rows07936_08064 :=
  screenB546400Block07936_08000.append screenB546400Block08000_08064

def screenB546400Rows08064_08128 : List CellEndpoint := screenB546400Rows08064_08096++screenB546400Rows08096_08128
theorem screenB546400Block08064_08128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08064 screenB546400Boundary08128 screenB546400Rows08064_08128 :=
  screenB546400Block08064_08096.append screenB546400Block08096_08128

def screenB546400Rows08128_08192 : List CellEndpoint := screenB546400Rows08128_08160++screenB546400Rows08160_08192
theorem screenB546400Block08128_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08128 screenB546400Boundary08192 screenB546400Rows08128_08192 :=
  screenB546400Block08128_08160.append screenB546400Block08160_08192

def screenB546400Rows08064_08192 : List CellEndpoint := screenB546400Rows08064_08128++screenB546400Rows08128_08192
theorem screenB546400Block08064_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08064 screenB546400Boundary08192 screenB546400Rows08064_08192 :=
  screenB546400Block08064_08128.append screenB546400Block08128_08192

def screenB546400Rows07936_08192 : List CellEndpoint := screenB546400Rows07936_08064++screenB546400Rows08064_08192
theorem screenB546400Block07936_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07936 screenB546400Boundary08192 screenB546400Rows07936_08192 :=
  screenB546400Block07936_08064.append screenB546400Block08064_08192

def screenB546400Rows07680_08192 : List CellEndpoint := screenB546400Rows07680_07936++screenB546400Rows07936_08192
theorem screenB546400Block07680_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07680 screenB546400Boundary08192 screenB546400Rows07680_08192 :=
  screenB546400Block07680_07936.append screenB546400Block07936_08192

def screenB546400Rows07168_08192 : List CellEndpoint := screenB546400Rows07168_07680++screenB546400Rows07680_08192
theorem screenB546400Block07168_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary07168 screenB546400Boundary08192 screenB546400Rows07168_08192 :=
  screenB546400Block07168_07680.append screenB546400Block07680_08192

end V8.RealModel.ScreenGrid
