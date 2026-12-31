import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows07168_07200 : List CellEndpoint := [
  ⟨3910397,4168317⟩,
  ⟨3910330,4168254⟩,
  ⟨3910262,4168190⟩,
  ⟨3910194,4168126⟩,
  ⟨3910127,4168063⟩,
  ⟨3910059,4167999⟩,
  ⟨3909992,4167936⟩,
  ⟨3909924,4167872⟩,
  ⟨3909857,4167809⟩,
  ⟨3909789,4167745⟩,
  ⟨3909722,4167681⟩,
  ⟨3909654,4167618⟩,
  ⟨3909587,4167554⟩,
  ⟨3909519,4167491⟩,
  ⟨3909452,4167427⟩,
  ⟨3909385,4167364⟩,
  ⟨3909317,4167300⟩,
  ⟨3909250,4167237⟩,
  ⟨3909182,4167173⟩,
  ⟨3909115,4167110⟩,
  ⟨3909048,4167047⟩,
  ⟨3908980,4166983⟩,
  ⟨3908913,4166920⟩,
  ⟨3908845,4166856⟩,
  ⟨3908778,4166793⟩,
  ⟨3908711,4166729⟩,
  ⟨3908643,4166666⟩,
  ⟨3908576,4166603⟩,
  ⟨3908509,4166539⟩,
  ⟨3908441,4166476⟩,
  ⟨3908374,4166412⟩,
  ⟨3908307,4166349⟩
]

theorem screenB552400Block07168_07200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary07200 screenB552400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7168 screenB552400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07200_07232 : List CellEndpoint := [
  ⟨3908239,4166286⟩,
  ⟨3908172,4166222⟩,
  ⟨3908105,4166159⟩,
  ⟨3908038,4166096⟩,
  ⟨3907970,4166032⟩,
  ⟨3907903,4165969⟩,
  ⟨3907836,4165906⟩,
  ⟨3907769,4165842⟩,
  ⟨3907701,4165779⟩,
  ⟨3907634,4165716⟩,
  ⟨3907567,4165653⟩,
  ⟨3907500,4165589⟩,
  ⟨3907432,4165526⟩,
  ⟨3907365,4165463⟩,
  ⟨3907298,4165399⟩,
  ⟨3907231,4165336⟩,
  ⟨3907164,4165273⟩,
  ⟨3907097,4165210⟩,
  ⟨3907029,4165147⟩,
  ⟨3906962,4165083⟩,
  ⟨3906895,4165020⟩,
  ⟨3906828,4164957⟩,
  ⟨3906761,4164894⟩,
  ⟨3906694,4164831⟩,
  ⟨3906627,4164767⟩,
  ⟨3906560,4164704⟩,
  ⟨3906493,4164641⟩,
  ⟨3906425,4164578⟩,
  ⟨3906358,4164515⟩,
  ⟨3906291,4164452⟩,
  ⟨3906224,4164389⟩,
  ⟨3906157,4164325⟩
]

theorem screenB552400Block07200_07232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07200 screenB552400Boundary07232 screenB552400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7200 screenB552400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07232_07264 : List CellEndpoint := [
  ⟨3906090,4164262⟩,
  ⟨3906023,4164199⟩,
  ⟨3905956,4164136⟩,
  ⟨3905889,4164073⟩,
  ⟨3905822,4164010⟩,
  ⟨3905755,4163947⟩,
  ⟨3905688,4163884⟩,
  ⟨3905621,4163821⟩,
  ⟨3905554,4163758⟩,
  ⟨3905487,4163695⟩,
  ⟨3905420,4163632⟩,
  ⟨3905353,4163569⟩,
  ⟨3905286,4163506⟩,
  ⟨3905219,4163443⟩,
  ⟨3905152,4163380⟩,
  ⟨3905086,4163317⟩,
  ⟨3905019,4163254⟩,
  ⟨3904952,4163191⟩,
  ⟨3904885,4163128⟩,
  ⟨3904818,4163065⟩,
  ⟨3904751,4163002⟩,
  ⟨3904684,4162939⟩,
  ⟨3904617,4162876⟩,
  ⟨3904550,4162813⟩,
  ⟨3904484,4162750⟩,
  ⟨3904417,4162687⟩,
  ⟨3904350,4162624⟩,
  ⟨3904283,4162561⟩,
  ⟨3904216,4162498⟩,
  ⟨3904149,4162436⟩,
  ⟨3904083,4162373⟩,
  ⟨3904016,4162310⟩
]

theorem screenB552400Block07232_07264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07232 screenB552400Boundary07264 screenB552400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7232 screenB552400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07264_07296 : List CellEndpoint := [
  ⟨3903949,4162247⟩,
  ⟨3903882,4162184⟩,
  ⟨3903816,4162121⟩,
  ⟨3903749,4162058⟩,
  ⟨3903682,4161996⟩,
  ⟨3903615,4161933⟩,
  ⟨3903549,4161870⟩,
  ⟨3903482,4161807⟩,
  ⟨3903415,4161744⟩,
  ⟨3903348,4161682⟩,
  ⟨3903282,4161619⟩,
  ⟨3903215,4161556⟩,
  ⟨3903148,4161493⟩,
  ⟨3903082,4161431⟩,
  ⟨3903015,4161368⟩,
  ⟨3902948,4161305⟩,
  ⟨3902882,4161242⟩,
  ⟨3902815,4161180⟩,
  ⟨3902748,4161117⟩,
  ⟨3902682,4161054⟩,
  ⟨3902615,4160991⟩,
  ⟨3902549,4160929⟩,
  ⟨3902482,4160866⟩,
  ⟨3902415,4160803⟩,
  ⟨3902349,4160741⟩,
  ⟨3902282,4160678⟩,
  ⟨3902216,4160615⟩,
  ⟨3902149,4160553⟩,
  ⟨3902082,4160490⟩,
  ⟨3902016,4160428⟩,
  ⟨3901949,4160365⟩,
  ⟨3901883,4160302⟩
]

theorem screenB552400Block07264_07296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07264 screenB552400Boundary07296 screenB552400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7264 screenB552400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07296_07328 : List CellEndpoint := [
  ⟨3901816,4160240⟩,
  ⟨3901750,4160177⟩,
  ⟨3901683,4160114⟩,
  ⟨3901617,4160052⟩,
  ⟨3901550,4159989⟩,
  ⟨3901484,4159927⟩,
  ⟨3901417,4159864⟩,
  ⟨3901351,4159802⟩,
  ⟨3901284,4159739⟩,
  ⟨3901218,4159677⟩,
  ⟨3901151,4159614⟩,
  ⟨3901085,4159551⟩,
  ⟨3901019,4159489⟩,
  ⟨3900952,4159426⟩,
  ⟨3900886,4159364⟩,
  ⟨3900819,4159301⟩,
  ⟨3900753,4159239⟩,
  ⟨3900687,4159176⟩,
  ⟨3900620,4159114⟩,
  ⟨3900554,4159052⟩,
  ⟨3900487,4158989⟩,
  ⟨3900421,4158927⟩,
  ⟨3900355,4158864⟩,
  ⟨3900288,4158802⟩,
  ⟨3900222,4158739⟩,
  ⟨3900156,4158677⟩,
  ⟨3900089,4158615⟩,
  ⟨3900023,4158552⟩,
  ⟨3899957,4158490⟩,
  ⟨3899890,4158427⟩,
  ⟨3899824,4158365⟩,
  ⟨3899758,4158303⟩
]

theorem screenB552400Block07296_07328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07296 screenB552400Boundary07328 screenB552400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7296 screenB552400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07328_07360 : List CellEndpoint := [
  ⟨3899692,4158240⟩,
  ⟨3899625,4158178⟩,
  ⟨3899559,4158116⟩,
  ⟨3899493,4158053⟩,
  ⟨3899427,4157991⟩,
  ⟨3899360,4157929⟩,
  ⟨3899294,4157866⟩,
  ⟨3899228,4157804⟩,
  ⟨3899162,4157742⟩,
  ⟨3899095,4157679⟩,
  ⟨3899029,4157617⟩,
  ⟨3898963,4157555⟩,
  ⟨3898897,4157492⟩,
  ⟨3898831,4157430⟩,
  ⟨3898765,4157368⟩,
  ⟨3898698,4157306⟩,
  ⟨3898632,4157243⟩,
  ⟨3898566,4157181⟩,
  ⟨3898500,4157119⟩,
  ⟨3898434,4157057⟩,
  ⟨3898368,4156995⟩,
  ⟨3898302,4156932⟩,
  ⟨3898235,4156870⟩,
  ⟨3898169,4156808⟩,
  ⟨3898103,4156746⟩,
  ⟨3898037,4156684⟩,
  ⟨3897971,4156621⟩,
  ⟨3897905,4156559⟩,
  ⟨3897839,4156497⟩,
  ⟨3897773,4156435⟩,
  ⟨3897707,4156373⟩,
  ⟨3897641,4156311⟩
]

theorem screenB552400Block07328_07360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07328 screenB552400Boundary07360 screenB552400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7328 screenB552400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07360_07392 : List CellEndpoint := [
  ⟨3897575,4156249⟩,
  ⟨3897509,4156187⟩,
  ⟨3897443,4156124⟩,
  ⟨3897377,4156062⟩,
  ⟨3897311,4156000⟩,
  ⟨3897245,4155938⟩,
  ⟨3897179,4155876⟩,
  ⟨3897113,4155814⟩,
  ⟨3897047,4155752⟩,
  ⟨3896981,4155690⟩,
  ⟨3896915,4155628⟩,
  ⟨3896849,4155566⟩,
  ⟨3896783,4155504⟩,
  ⟨3896717,4155442⟩,
  ⟨3896651,4155380⟩,
  ⟨3896585,4155318⟩,
  ⟨3896519,4155256⟩,
  ⟨3896454,4155194⟩,
  ⟨3896388,4155132⟩,
  ⟨3896322,4155070⟩,
  ⟨3896256,4155008⟩,
  ⟨3896190,4154946⟩,
  ⟨3896124,4154884⟩,
  ⟨3896058,4154822⟩,
  ⟨3895993,4154760⟩,
  ⟨3895927,4154698⟩,
  ⟨3895861,4154636⟩,
  ⟨3895795,4154574⟩,
  ⟨3895729,4154512⟩,
  ⟨3895663,4154451⟩,
  ⟨3895598,4154389⟩,
  ⟨3895532,4154327⟩
]

theorem screenB552400Block07360_07392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07360 screenB552400Boundary07392 screenB552400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7360 screenB552400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07392_07424 : List CellEndpoint := [
  ⟨3895466,4154265⟩,
  ⟨3895400,4154203⟩,
  ⟨3895335,4154141⟩,
  ⟨3895269,4154079⟩,
  ⟨3895203,4154017⟩,
  ⟨3895137,4153956⟩,
  ⟨3895072,4153894⟩,
  ⟨3895006,4153832⟩,
  ⟨3894940,4153770⟩,
  ⟨3894874,4153708⟩,
  ⟨3894809,4153647⟩,
  ⟨3894743,4153585⟩,
  ⟨3894677,4153523⟩,
  ⟨3894612,4153461⟩,
  ⟨3894546,4153399⟩,
  ⟨3894480,4153338⟩,
  ⟨3894415,4153276⟩,
  ⟨3894349,4153214⟩,
  ⟨3894283,4153152⟩,
  ⟨3894218,4153091⟩,
  ⟨3894152,4153029⟩,
  ⟨3894087,4152967⟩,
  ⟨3894021,4152905⟩,
  ⟨3893955,4152844⟩,
  ⟨3893890,4152782⟩,
  ⟨3893824,4152720⟩,
  ⟨3893759,4152659⟩,
  ⟨3893693,4152597⟩,
  ⟨3893628,4152535⟩,
  ⟨3893562,4152474⟩,
  ⟨3893496,4152412⟩,
  ⟨3893431,4152350⟩
]

theorem screenB552400Block07392_07424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07392 screenB552400Boundary07424 screenB552400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7392 screenB552400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07424_07456 : List CellEndpoint := [
  ⟨3893365,4152289⟩,
  ⟨3893300,4152227⟩,
  ⟨3893234,4152166⟩,
  ⟨3893169,4152104⟩,
  ⟨3893103,4152042⟩,
  ⟨3893038,4151981⟩,
  ⟨3892972,4151919⟩,
  ⟨3892907,4151858⟩,
  ⟨3892841,4151796⟩,
  ⟨3892776,4151734⟩,
  ⟨3892710,4151673⟩,
  ⟨3892645,4151611⟩,
  ⟨3892580,4151550⟩,
  ⟨3892514,4151488⟩,
  ⟨3892449,4151427⟩,
  ⟨3892383,4151365⟩,
  ⟨3892318,4151304⟩,
  ⟨3892253,4151242⟩,
  ⟨3892187,4151181⟩,
  ⟨3892122,4151119⟩,
  ⟨3892056,4151058⟩,
  ⟨3891991,4150996⟩,
  ⟨3891926,4150935⟩,
  ⟨3891860,4150873⟩,
  ⟨3891795,4150812⟩,
  ⟨3891730,4150750⟩,
  ⟨3891664,4150689⟩,
  ⟨3891599,4150627⟩,
  ⟨3891534,4150566⟩,
  ⟨3891468,4150505⟩,
  ⟨3891403,4150443⟩,
  ⟨3891338,4150382⟩
]

theorem screenB552400Block07424_07456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07424 screenB552400Boundary07456 screenB552400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7424 screenB552400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07456_07488 : List CellEndpoint := [
  ⟨3891272,4150320⟩,
  ⟨3891207,4150259⟩,
  ⟨3891142,4150198⟩,
  ⟨3891077,4150136⟩,
  ⟨3891011,4150075⟩,
  ⟨3890946,4150013⟩,
  ⟨3890881,4149952⟩,
  ⟨3890816,4149891⟩,
  ⟨3890750,4149829⟩,
  ⟨3890685,4149768⟩,
  ⟨3890620,4149707⟩,
  ⟨3890555,4149645⟩,
  ⟨3890489,4149584⟩,
  ⟨3890424,4149523⟩,
  ⟨3890359,4149462⟩,
  ⟨3890294,4149400⟩,
  ⟨3890229,4149339⟩,
  ⟨3890164,4149278⟩,
  ⟨3890098,4149216⟩,
  ⟨3890033,4149155⟩,
  ⟨3889968,4149094⟩,
  ⟨3889903,4149033⟩,
  ⟨3889838,4148971⟩,
  ⟨3889773,4148910⟩,
  ⟨3889708,4148849⟩,
  ⟨3889643,4148788⟩,
  ⟨3889577,4148727⟩,
  ⟨3889512,4148665⟩,
  ⟨3889447,4148604⟩,
  ⟨3889382,4148543⟩,
  ⟨3889317,4148482⟩,
  ⟨3889252,4148421⟩
]

theorem screenB552400Block07456_07488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07456 screenB552400Boundary07488 screenB552400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7456 screenB552400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07488_07520 : List CellEndpoint := [
  ⟨3889187,4148359⟩,
  ⟨3889122,4148298⟩,
  ⟨3889057,4148237⟩,
  ⟨3888992,4148176⟩,
  ⟨3888927,4148115⟩,
  ⟨3888862,4148054⟩,
  ⟨3888797,4147993⟩,
  ⟨3888732,4147932⟩,
  ⟨3888667,4147870⟩,
  ⟨3888602,4147809⟩,
  ⟨3888537,4147748⟩,
  ⟨3888472,4147687⟩,
  ⟨3888407,4147626⟩,
  ⟨3888342,4147565⟩,
  ⟨3888277,4147504⟩,
  ⟨3888212,4147443⟩,
  ⟨3888147,4147382⟩,
  ⟨3888082,4147321⟩,
  ⟨3888018,4147260⟩,
  ⟨3887953,4147199⟩,
  ⟨3887888,4147138⟩,
  ⟨3887823,4147077⟩,
  ⟨3887758,4147016⟩,
  ⟨3887693,4146955⟩,
  ⟨3887628,4146894⟩,
  ⟨3887563,4146833⟩,
  ⟨3887499,4146772⟩,
  ⟨3887434,4146711⟩,
  ⟨3887369,4146650⟩,
  ⟨3887304,4146589⟩,
  ⟨3887239,4146528⟩,
  ⟨3887174,4146467⟩
]

theorem screenB552400Block07488_07520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07488 screenB552400Boundary07520 screenB552400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7488 screenB552400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07520_07552 : List CellEndpoint := [
  ⟨3887110,4146406⟩,
  ⟨3887045,4146345⟩,
  ⟨3886980,4146284⟩,
  ⟨3886915,4146223⟩,
  ⟨3886850,4146163⟩,
  ⟨3886786,4146102⟩,
  ⟨3886721,4146041⟩,
  ⟨3886656,4145980⟩,
  ⟨3886591,4145919⟩,
  ⟨3886527,4145858⟩,
  ⟨3886462,4145797⟩,
  ⟨3886397,4145736⟩,
  ⟨3886332,4145676⟩,
  ⟨3886268,4145615⟩,
  ⟨3886203,4145554⟩,
  ⟨3886138,4145493⟩,
  ⟨3886074,4145432⟩,
  ⟨3886009,4145371⟩,
  ⟨3885944,4145311⟩,
  ⟨3885880,4145250⟩,
  ⟨3885815,4145189⟩,
  ⟨3885750,4145128⟩,
  ⟨3885686,4145068⟩,
  ⟨3885621,4145007⟩,
  ⟨3885556,4144946⟩,
  ⟨3885492,4144885⟩,
  ⟨3885427,4144825⟩,
  ⟨3885363,4144764⟩,
  ⟨3885298,4144703⟩,
  ⟨3885233,4144642⟩,
  ⟨3885169,4144582⟩,
  ⟨3885104,4144521⟩
]

theorem screenB552400Block07520_07552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07520 screenB552400Boundary07552 screenB552400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7520 screenB552400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07552_07584 : List CellEndpoint := [
  ⟨3885040,4144460⟩,
  ⟨3884975,4144400⟩,
  ⟨3884911,4144339⟩,
  ⟨3884846,4144278⟩,
  ⟨3884782,4144218⟩,
  ⟨3884717,4144157⟩,
  ⟨3884652,4144096⟩,
  ⟨3884588,4144036⟩,
  ⟨3884523,4143975⟩,
  ⟨3884459,4143914⟩,
  ⟨3884394,4143854⟩,
  ⟨3884330,4143793⟩,
  ⟨3884265,4143733⟩,
  ⟨3884201,4143672⟩,
  ⟨3884137,4143611⟩,
  ⟨3884072,4143551⟩,
  ⟨3884008,4143490⟩,
  ⟨3883943,4143430⟩,
  ⟨3883879,4143369⟩,
  ⟨3883814,4143308⟩,
  ⟨3883750,4143248⟩,
  ⟨3883685,4143187⟩,
  ⟨3883621,4143127⟩,
  ⟨3883557,4143066⟩,
  ⟨3883492,4143006⟩,
  ⟨3883428,4142945⟩,
  ⟨3883363,4142885⟩,
  ⟨3883299,4142824⟩,
  ⟨3883235,4142764⟩,
  ⟨3883170,4142703⟩,
  ⟨3883106,4142643⟩,
  ⟨3883042,4142582⟩
]

theorem screenB552400Block07552_07584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07552 screenB552400Boundary07584 screenB552400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7552 screenB552400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07584_07616 : List CellEndpoint := [
  ⟨3882977,4142522⟩,
  ⟨3882913,4142461⟩,
  ⟨3882849,4142401⟩,
  ⟨3882784,4142340⟩,
  ⟨3882720,4142280⟩,
  ⟨3882656,4142220⟩,
  ⟨3882591,4142159⟩,
  ⟨3882527,4142099⟩,
  ⟨3882463,4142038⟩,
  ⟨3882399,4141978⟩,
  ⟨3882334,4141918⟩,
  ⟨3882270,4141857⟩,
  ⟨3882206,4141797⟩,
  ⟨3882142,4141736⟩,
  ⟨3882077,4141676⟩,
  ⟨3882013,4141616⟩,
  ⟨3881949,4141555⟩,
  ⟨3881885,4141495⟩,
  ⟨3881821,4141435⟩,
  ⟨3881756,4141374⟩,
  ⟨3881692,4141314⟩,
  ⟨3881628,4141254⟩,
  ⟨3881564,4141193⟩,
  ⟨3881500,4141133⟩,
  ⟨3881435,4141073⟩,
  ⟨3881371,4141013⟩,
  ⟨3881307,4140952⟩,
  ⟨3881243,4140892⟩,
  ⟨3881179,4140832⟩,
  ⟨3881115,4140771⟩,
  ⟨3881051,4140711⟩,
  ⟨3880987,4140651⟩
]

theorem screenB552400Block07584_07616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07584 screenB552400Boundary07616 screenB552400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7584 screenB552400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07616_07648 : List CellEndpoint := [
  ⟨3880922,4140591⟩,
  ⟨3880858,4140530⟩,
  ⟨3880794,4140470⟩,
  ⟨3880730,4140410⟩,
  ⟨3880666,4140350⟩,
  ⟨3880602,4140290⟩,
  ⟨3880538,4140229⟩,
  ⟨3880474,4140169⟩,
  ⟨3880410,4140109⟩,
  ⟨3880346,4140049⟩,
  ⟨3880282,4139989⟩,
  ⟨3880218,4139929⟩,
  ⟨3880154,4139868⟩,
  ⟨3880090,4139808⟩,
  ⟨3880026,4139748⟩,
  ⟨3879962,4139688⟩,
  ⟨3879898,4139628⟩,
  ⟨3879834,4139568⟩,
  ⟨3879770,4139508⟩,
  ⟨3879706,4139448⟩,
  ⟨3879642,4139387⟩,
  ⟨3879578,4139327⟩,
  ⟨3879514,4139267⟩,
  ⟨3879450,4139207⟩,
  ⟨3879386,4139147⟩,
  ⟨3879322,4139087⟩,
  ⟨3879258,4139027⟩,
  ⟨3879194,4138967⟩,
  ⟨3879131,4138907⟩,
  ⟨3879067,4138847⟩,
  ⟨3879003,4138787⟩,
  ⟨3878939,4138727⟩
]

theorem screenB552400Block07616_07648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07616 screenB552400Boundary07648 screenB552400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7616 screenB552400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07648_07680 : List CellEndpoint := [
  ⟨3878875,4138667⟩,
  ⟨3878811,4138607⟩,
  ⟨3878747,4138547⟩,
  ⟨3878684,4138487⟩,
  ⟨3878620,4138427⟩,
  ⟨3878556,4138367⟩,
  ⟨3878492,4138307⟩,
  ⟨3878428,4138247⟩,
  ⟨3878364,4138187⟩,
  ⟨3878301,4138127⟩,
  ⟨3878237,4138067⟩,
  ⟨3878173,4138007⟩,
  ⟨3878109,4137947⟩,
  ⟨3878045,4137887⟩,
  ⟨3877982,4137827⟩,
  ⟨3877918,4137768⟩,
  ⟨3877854,4137708⟩,
  ⟨3877790,4137648⟩,
  ⟨3877727,4137588⟩,
  ⟨3877663,4137528⟩,
  ⟨3877599,4137468⟩,
  ⟨3877535,4137408⟩,
  ⟨3877472,4137348⟩,
  ⟨3877408,4137289⟩,
  ⟨3877344,4137229⟩,
  ⟨3877281,4137169⟩,
  ⟨3877217,4137109⟩,
  ⟨3877153,4137049⟩,
  ⟨3877090,4136989⟩,
  ⟨3877026,4136930⟩,
  ⟨3876962,4136870⟩,
  ⟨3876899,4136810⟩
]

theorem screenB552400Block07648_07680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07648 screenB552400Boundary07680 screenB552400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7648 screenB552400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07680_07712 : List CellEndpoint := [
  ⟨3876835,4136750⟩,
  ⟨3876771,4136691⟩,
  ⟨3876708,4136631⟩,
  ⟨3876644,4136571⟩,
  ⟨3876581,4136511⟩,
  ⟨3876517,4136451⟩,
  ⟨3876453,4136392⟩,
  ⟨3876390,4136332⟩,
  ⟨3876326,4136272⟩,
  ⟨3876263,4136213⟩,
  ⟨3876199,4136153⟩,
  ⟨3876135,4136093⟩,
  ⟨3876072,4136033⟩,
  ⟨3876008,4135974⟩,
  ⟨3875945,4135914⟩,
  ⟨3875881,4135854⟩,
  ⟨3875818,4135795⟩,
  ⟨3875754,4135735⟩,
  ⟨3875691,4135675⟩,
  ⟨3875627,4135616⟩,
  ⟨3875564,4135556⟩,
  ⟨3875500,4135496⟩,
  ⟨3875437,4135437⟩,
  ⟨3875373,4135377⟩,
  ⟨3875310,4135318⟩,
  ⟨3875246,4135258⟩,
  ⟨3875183,4135198⟩,
  ⟨3875119,4135139⟩,
  ⟨3875056,4135079⟩,
  ⟨3874993,4135020⟩,
  ⟨3874929,4134960⟩,
  ⟨3874866,4134900⟩
]

theorem screenB552400Block07680_07712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07680 screenB552400Boundary07712 screenB552400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7680 screenB552400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07712_07744 : List CellEndpoint := [
  ⟨3874802,4134841⟩,
  ⟨3874739,4134781⟩,
  ⟨3874675,4134722⟩,
  ⟨3874612,4134662⟩,
  ⟨3874549,4134603⟩,
  ⟨3874485,4134543⟩,
  ⟨3874422,4134484⟩,
  ⟨3874359,4134424⟩,
  ⟨3874295,4134365⟩,
  ⟨3874232,4134305⟩,
  ⟨3874169,4134246⟩,
  ⟨3874105,4134186⟩,
  ⟨3874042,4134127⟩,
  ⟨3873979,4134067⟩,
  ⟨3873915,4134008⟩,
  ⟨3873852,4133948⟩,
  ⟨3873789,4133889⟩,
  ⟨3873725,4133829⟩,
  ⟨3873662,4133770⟩,
  ⟨3873599,4133710⟩,
  ⟨3873536,4133651⟩,
  ⟨3873472,4133592⟩,
  ⟨3873409,4133532⟩,
  ⟨3873346,4133473⟩,
  ⟨3873283,4133413⟩,
  ⟨3873219,4133354⟩,
  ⟨3873156,4133295⟩,
  ⟨3873093,4133235⟩,
  ⟨3873030,4133176⟩,
  ⟨3872966,4133117⟩,
  ⟨3872903,4133057⟩,
  ⟨3872840,4132998⟩
]

theorem screenB552400Block07712_07744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07712 screenB552400Boundary07744 screenB552400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7712 screenB552400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07744_07776 : List CellEndpoint := [
  ⟨3872777,4132939⟩,
  ⟨3872714,4132879⟩,
  ⟨3872651,4132820⟩,
  ⟨3872587,4132761⟩,
  ⟨3872524,4132701⟩,
  ⟨3872461,4132642⟩,
  ⟨3872398,4132583⟩,
  ⟨3872335,4132523⟩,
  ⟨3872272,4132464⟩,
  ⟨3872208,4132405⟩,
  ⟨3872145,4132346⟩,
  ⟨3872082,4132286⟩,
  ⟨3872019,4132227⟩,
  ⟨3871956,4132168⟩,
  ⟨3871893,4132108⟩,
  ⟨3871830,4132049⟩,
  ⟨3871767,4131990⟩,
  ⟨3871704,4131931⟩,
  ⟨3871641,4131872⟩,
  ⟨3871578,4131812⟩,
  ⟨3871515,4131753⟩,
  ⟨3871452,4131694⟩,
  ⟨3871389,4131635⟩,
  ⟨3871325,4131576⟩,
  ⟨3871262,4131516⟩,
  ⟨3871199,4131457⟩,
  ⟨3871136,4131398⟩,
  ⟨3871073,4131339⟩,
  ⟨3871010,4131280⟩,
  ⟨3870947,4131221⟩,
  ⟨3870884,4131162⟩,
  ⟨3870822,4131102⟩
]

theorem screenB552400Block07744_07776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07744 screenB552400Boundary07776 screenB552400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7744 screenB552400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07776_07808 : List CellEndpoint := [
  ⟨3870759,4131043⟩,
  ⟨3870696,4130984⟩,
  ⟨3870633,4130925⟩,
  ⟨3870570,4130866⟩,
  ⟨3870507,4130807⟩,
  ⟨3870444,4130748⟩,
  ⟨3870381,4130689⟩,
  ⟨3870318,4130630⟩,
  ⟨3870255,4130571⟩,
  ⟨3870192,4130511⟩,
  ⟨3870129,4130452⟩,
  ⟨3870066,4130393⟩,
  ⟨3870003,4130334⟩,
  ⟨3869941,4130275⟩,
  ⟨3869878,4130216⟩,
  ⟨3869815,4130157⟩,
  ⟨3869752,4130098⟩,
  ⟨3869689,4130039⟩,
  ⟨3869626,4129980⟩,
  ⟨3869564,4129921⟩,
  ⟨3869501,4129862⟩,
  ⟨3869438,4129803⟩,
  ⟨3869375,4129744⟩,
  ⟨3869312,4129685⟩,
  ⟨3869249,4129626⟩,
  ⟨3869187,4129567⟩,
  ⟨3869124,4129509⟩,
  ⟨3869061,4129450⟩,
  ⟨3868998,4129391⟩,
  ⟨3868936,4129332⟩,
  ⟨3868873,4129273⟩,
  ⟨3868810,4129214⟩
]

theorem screenB552400Block07776_07808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07776 screenB552400Boundary07808 screenB552400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7776 screenB552400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07808_07840 : List CellEndpoint := [
  ⟨3868747,4129155⟩,
  ⟨3868685,4129096⟩,
  ⟨3868622,4129037⟩,
  ⟨3868559,4128978⟩,
  ⟨3868496,4128919⟩,
  ⟨3868434,4128861⟩,
  ⟨3868371,4128802⟩,
  ⟨3868308,4128743⟩,
  ⟨3868246,4128684⟩,
  ⟨3868183,4128625⟩,
  ⟨3868120,4128566⟩,
  ⟨3868058,4128508⟩,
  ⟨3867995,4128449⟩,
  ⟨3867932,4128390⟩,
  ⟨3867870,4128331⟩,
  ⟨3867807,4128272⟩,
  ⟨3867744,4128213⟩,
  ⟨3867682,4128155⟩,
  ⟨3867619,4128096⟩,
  ⟨3867557,4128037⟩,
  ⟨3867494,4127978⟩,
  ⟨3867431,4127920⟩,
  ⟨3867369,4127861⟩,
  ⟨3867306,4127802⟩,
  ⟨3867244,4127743⟩,
  ⟨3867181,4127685⟩,
  ⟨3867119,4127626⟩,
  ⟨3867056,4127567⟩,
  ⟨3866993,4127508⟩,
  ⟨3866931,4127450⟩,
  ⟨3866868,4127391⟩,
  ⟨3866806,4127332⟩
]

theorem screenB552400Block07808_07840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07808 screenB552400Boundary07840 screenB552400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7808 screenB552400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07840_07872 : List CellEndpoint := [
  ⟨3866743,4127274⟩,
  ⟨3866681,4127215⟩,
  ⟨3866618,4127156⟩,
  ⟨3866556,4127098⟩,
  ⟨3866493,4127039⟩,
  ⟨3866431,4126980⟩,
  ⟨3866368,4126922⟩,
  ⟨3866306,4126863⟩,
  ⟨3866243,4126804⟩,
  ⟨3866181,4126746⟩,
  ⟨3866118,4126687⟩,
  ⟨3866056,4126629⟩,
  ⟨3865994,4126570⟩,
  ⟨3865931,4126511⟩,
  ⟨3865869,4126453⟩,
  ⟨3865806,4126394⟩,
  ⟨3865744,4126336⟩,
  ⟨3865682,4126277⟩,
  ⟨3865619,4126218⟩,
  ⟨3865557,4126160⟩,
  ⟨3865494,4126101⟩,
  ⟨3865432,4126043⟩,
  ⟨3865370,4125984⟩,
  ⟨3865307,4125926⟩,
  ⟨3865245,4125867⟩,
  ⟨3865183,4125809⟩,
  ⟨3865120,4125750⟩,
  ⟨3865058,4125692⟩,
  ⟨3864996,4125633⟩,
  ⟨3864933,4125575⟩,
  ⟨3864871,4125516⟩,
  ⟨3864809,4125458⟩
]

theorem screenB552400Block07840_07872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07840 screenB552400Boundary07872 screenB552400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7840 screenB552400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07872_07904 : List CellEndpoint := [
  ⟨3864746,4125399⟩,
  ⟨3864684,4125341⟩,
  ⟨3864622,4125282⟩,
  ⟨3864559,4125224⟩,
  ⟨3864497,4125165⟩,
  ⟨3864435,4125107⟩,
  ⟨3864373,4125049⟩,
  ⟨3864310,4124990⟩,
  ⟨3864248,4124932⟩,
  ⟨3864186,4124873⟩,
  ⟨3864124,4124815⟩,
  ⟨3864061,4124756⟩,
  ⟨3863999,4124698⟩,
  ⟨3863937,4124640⟩,
  ⟨3863875,4124581⟩,
  ⟨3863812,4124523⟩,
  ⟨3863750,4124465⟩,
  ⟨3863688,4124406⟩,
  ⟨3863626,4124348⟩,
  ⟨3863564,4124290⟩,
  ⟨3863502,4124231⟩,
  ⟨3863439,4124173⟩,
  ⟨3863377,4124115⟩,
  ⟨3863315,4124056⟩,
  ⟨3863253,4123998⟩,
  ⟨3863191,4123940⟩,
  ⟨3863129,4123881⟩,
  ⟨3863067,4123823⟩,
  ⟨3863004,4123765⟩,
  ⟨3862942,4123706⟩,
  ⟨3862880,4123648⟩,
  ⟨3862818,4123590⟩
]

theorem screenB552400Block07872_07904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07872 screenB552400Boundary07904 screenB552400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7872 screenB552400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07904_07936 : List CellEndpoint := [
  ⟨3862756,4123532⟩,
  ⟨3862694,4123473⟩,
  ⟨3862632,4123415⟩,
  ⟨3862570,4123357⟩,
  ⟨3862508,4123299⟩,
  ⟨3862446,4123240⟩,
  ⟨3862384,4123182⟩,
  ⟨3862322,4123124⟩,
  ⟨3862260,4123066⟩,
  ⟨3862198,4123008⟩,
  ⟨3862136,4122949⟩,
  ⟨3862073,4122891⟩,
  ⟨3862011,4122833⟩,
  ⟨3861949,4122775⟩,
  ⟨3861888,4122717⟩,
  ⟨3861826,4122659⟩,
  ⟨3861764,4122600⟩,
  ⟨3861702,4122542⟩,
  ⟨3861640,4122484⟩,
  ⟨3861578,4122426⟩,
  ⟨3861516,4122368⟩,
  ⟨3861454,4122310⟩,
  ⟨3861392,4122252⟩,
  ⟨3861330,4122193⟩,
  ⟨3861268,4122135⟩,
  ⟨3861206,4122077⟩,
  ⟨3861144,4122019⟩,
  ⟨3861082,4121961⟩,
  ⟨3861020,4121903⟩,
  ⟨3860958,4121845⟩,
  ⟨3860897,4121787⟩,
  ⟨3860835,4121729⟩
]

theorem screenB552400Block07904_07936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07904 screenB552400Boundary07936 screenB552400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7904 screenB552400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07936_07968 : List CellEndpoint := [
  ⟨3860773,4121671⟩,
  ⟨3860711,4121613⟩,
  ⟨3860649,4121555⟩,
  ⟨3860587,4121497⟩,
  ⟨3860525,4121439⟩,
  ⟨3860464,4121381⟩,
  ⟨3860402,4121323⟩,
  ⟨3860340,4121265⟩,
  ⟨3860278,4121207⟩,
  ⟨3860216,4121149⟩,
  ⟨3860154,4121091⟩,
  ⟨3860093,4121033⟩,
  ⟨3860031,4120975⟩,
  ⟨3859969,4120917⟩,
  ⟨3859907,4120859⟩,
  ⟨3859846,4120801⟩,
  ⟨3859784,4120743⟩,
  ⟨3859722,4120685⟩,
  ⟨3859660,4120627⟩,
  ⟨3859599,4120569⟩,
  ⟨3859537,4120511⟩,
  ⟨3859475,4120453⟩,
  ⟨3859413,4120395⟩,
  ⟨3859352,4120338⟩,
  ⟨3859290,4120280⟩,
  ⟨3859228,4120222⟩,
  ⟨3859167,4120164⟩,
  ⟨3859105,4120106⟩,
  ⟨3859043,4120048⟩,
  ⟨3858981,4119990⟩,
  ⟨3858920,4119932⟩,
  ⟨3858858,4119875⟩
]

theorem screenB552400Block07936_07968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07936 screenB552400Boundary07968 screenB552400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7936 screenB552400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07968_08000 : List CellEndpoint := [
  ⟨3858796,4119817⟩,
  ⟨3858735,4119759⟩,
  ⟨3858673,4119701⟩,
  ⟨3858612,4119643⟩,
  ⟨3858550,4119585⟩,
  ⟨3858488,4119528⟩,
  ⟨3858427,4119470⟩,
  ⟨3858365,4119412⟩,
  ⟨3858303,4119354⟩,
  ⟨3858242,4119296⟩,
  ⟨3858180,4119239⟩,
  ⟨3858119,4119181⟩,
  ⟨3858057,4119123⟩,
  ⟨3857996,4119065⟩,
  ⟨3857934,4119008⟩,
  ⟨3857872,4118950⟩,
  ⟨3857811,4118892⟩,
  ⟨3857749,4118834⟩,
  ⟨3857688,4118777⟩,
  ⟨3857626,4118719⟩,
  ⟨3857565,4118661⟩,
  ⟨3857503,4118604⟩,
  ⟨3857442,4118546⟩,
  ⟨3857380,4118488⟩,
  ⟨3857319,4118431⟩,
  ⟨3857257,4118373⟩,
  ⟨3857196,4118315⟩,
  ⟨3857134,4118258⟩,
  ⟨3857073,4118200⟩,
  ⟨3857011,4118142⟩,
  ⟨3856950,4118085⟩,
  ⟨3856888,4118027⟩
]

theorem screenB552400Block07968_08000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07968 screenB552400Boundary08000 screenB552400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 7968 screenB552400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08000_08032 : List CellEndpoint := [
  ⟨3856827,4117969⟩,
  ⟨3856765,4117912⟩,
  ⟨3856704,4117854⟩,
  ⟨3856642,4117796⟩,
  ⟨3856581,4117739⟩,
  ⟨3856520,4117681⟩,
  ⟨3856458,4117624⟩,
  ⟨3856397,4117566⟩,
  ⟨3856335,4117508⟩,
  ⟨3856274,4117451⟩,
  ⟨3856213,4117393⟩,
  ⟨3856151,4117336⟩,
  ⟨3856090,4117278⟩,
  ⟨3856029,4117221⟩,
  ⟨3855967,4117163⟩,
  ⟨3855906,4117106⟩,
  ⟨3855844,4117048⟩,
  ⟨3855783,4116991⟩,
  ⟨3855722,4116933⟩,
  ⟨3855660,4116876⟩,
  ⟨3855599,4116818⟩,
  ⟨3855538,4116761⟩,
  ⟨3855477,4116703⟩,
  ⟨3855415,4116646⟩,
  ⟨3855354,4116588⟩,
  ⟨3855293,4116531⟩,
  ⟨3855231,4116473⟩,
  ⟨3855170,4116416⟩,
  ⟨3855109,4116358⟩,
  ⟨3855048,4116301⟩,
  ⟨3854986,4116243⟩,
  ⟨3854925,4116186⟩
]

theorem screenB552400Block08000_08032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08000 screenB552400Boundary08032 screenB552400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8000 screenB552400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08032_08064 : List CellEndpoint := [
  ⟨3854864,4116129⟩,
  ⟨3854803,4116071⟩,
  ⟨3854741,4116014⟩,
  ⟨3854680,4115956⟩,
  ⟨3854619,4115899⟩,
  ⟨3854558,4115842⟩,
  ⟨3854497,4115784⟩,
  ⟨3854435,4115727⟩,
  ⟨3854374,4115669⟩,
  ⟨3854313,4115612⟩,
  ⟨3854252,4115555⟩,
  ⟨3854191,4115497⟩,
  ⟨3854130,4115440⟩,
  ⟨3854068,4115383⟩,
  ⟨3854007,4115325⟩,
  ⟨3853946,4115268⟩,
  ⟨3853885,4115211⟩,
  ⟨3853824,4115153⟩,
  ⟨3853763,4115096⟩,
  ⟨3853702,4115039⟩,
  ⟨3853640,4114981⟩,
  ⟨3853579,4114924⟩,
  ⟨3853518,4114867⟩,
  ⟨3853457,4114810⟩,
  ⟨3853396,4114752⟩,
  ⟨3853335,4114695⟩,
  ⟨3853274,4114638⟩,
  ⟨3853213,4114580⟩,
  ⟨3853152,4114523⟩,
  ⟨3853091,4114466⟩,
  ⟨3853030,4114409⟩,
  ⟨3852969,4114352⟩
]

theorem screenB552400Block08032_08064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08032 screenB552400Boundary08064 screenB552400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8032 screenB552400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08064_08096 : List CellEndpoint := [
  ⟨3852908,4114294⟩,
  ⟨3852847,4114237⟩,
  ⟨3852786,4114180⟩,
  ⟨3852725,4114123⟩,
  ⟨3852664,4114066⟩,
  ⟨3852603,4114008⟩,
  ⟨3852542,4113951⟩,
  ⟨3852481,4113894⟩,
  ⟨3852420,4113837⟩,
  ⟨3852359,4113780⟩,
  ⟨3852298,4113722⟩,
  ⟨3852237,4113665⟩,
  ⟨3852176,4113608⟩,
  ⟨3852115,4113551⟩,
  ⟨3852054,4113494⟩,
  ⟨3851993,4113437⟩,
  ⟨3851932,4113380⟩,
  ⟨3851871,4113323⟩,
  ⟨3851810,4113265⟩,
  ⟨3851749,4113208⟩,
  ⟨3851689,4113151⟩,
  ⟨3851628,4113094⟩,
  ⟨3851567,4113037⟩,
  ⟨3851506,4112980⟩,
  ⟨3851445,4112923⟩,
  ⟨3851384,4112866⟩,
  ⟨3851323,4112809⟩,
  ⟨3851262,4112752⟩,
  ⟨3851202,4112695⟩,
  ⟨3851141,4112638⟩,
  ⟨3851080,4112581⟩,
  ⟨3851019,4112524⟩
]

theorem screenB552400Block08064_08096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08064 screenB552400Boundary08096 screenB552400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8064 screenB552400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08096_08128 : List CellEndpoint := [
  ⟨3850958,4112467⟩,
  ⟨3850897,4112410⟩,
  ⟨3850836,4112353⟩,
  ⟨3850776,4112296⟩,
  ⟨3850715,4112239⟩,
  ⟨3850654,4112182⟩,
  ⟨3850593,4112125⟩,
  ⟨3850532,4112068⟩,
  ⟨3850472,4112011⟩,
  ⟨3850411,4111954⟩,
  ⟨3850350,4111897⟩,
  ⟨3850289,4111840⟩,
  ⟨3850229,4111783⟩,
  ⟨3850168,4111726⟩,
  ⟨3850107,4111669⟩,
  ⟨3850046,4111612⟩,
  ⟨3849986,4111555⟩,
  ⟨3849925,4111498⟩,
  ⟨3849864,4111441⟩,
  ⟨3849804,4111385⟩,
  ⟨3849743,4111328⟩,
  ⟨3849682,4111271⟩,
  ⟨3849621,4111214⟩,
  ⟨3849561,4111157⟩,
  ⟨3849500,4111100⟩,
  ⟨3849439,4111043⟩,
  ⟨3849379,4110986⟩,
  ⟨3849318,4110930⟩,
  ⟨3849258,4110873⟩,
  ⟨3849197,4110816⟩,
  ⟨3849136,4110759⟩,
  ⟨3849076,4110702⟩
]

theorem screenB552400Block08096_08128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08096 screenB552400Boundary08128 screenB552400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8096 screenB552400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08128_08160 : List CellEndpoint := [
  ⟨3849015,4110645⟩,
  ⟨3848954,4110589⟩,
  ⟨3848894,4110532⟩,
  ⟨3848833,4110475⟩,
  ⟨3848773,4110418⟩,
  ⟨3848712,4110361⟩,
  ⟨3848651,4110305⟩,
  ⟨3848591,4110248⟩,
  ⟨3848530,4110191⟩,
  ⟨3848470,4110134⟩,
  ⟨3848409,4110078⟩,
  ⟨3848349,4110021⟩,
  ⟨3848288,4109964⟩,
  ⟨3848227,4109907⟩,
  ⟨3848167,4109851⟩,
  ⟨3848106,4109794⟩,
  ⟨3848046,4109737⟩,
  ⟨3847985,4109681⟩,
  ⟨3847925,4109624⟩,
  ⟨3847864,4109567⟩,
  ⟨3847804,4109510⟩,
  ⟨3847743,4109454⟩,
  ⟨3847683,4109397⟩,
  ⟨3847622,4109340⟩,
  ⟨3847562,4109284⟩,
  ⟨3847502,4109227⟩,
  ⟨3847441,4109170⟩,
  ⟨3847381,4109114⟩,
  ⟨3847320,4109057⟩,
  ⟨3847260,4109001⟩,
  ⟨3847199,4108944⟩,
  ⟨3847139,4108887⟩
]

theorem screenB552400Block08128_08160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08128 screenB552400Boundary08160 screenB552400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8128 screenB552400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08160_08192 : List CellEndpoint := [
  ⟨3847079,4108831⟩,
  ⟨3847018,4108774⟩,
  ⟨3846958,4108717⟩,
  ⟨3846897,4108661⟩,
  ⟨3846837,4108604⟩,
  ⟨3846777,4108548⟩,
  ⟨3846716,4108491⟩,
  ⟨3846656,4108435⟩,
  ⟨3846595,4108378⟩,
  ⟨3846535,4108321⟩,
  ⟨3846475,4108265⟩,
  ⟨3846414,4108208⟩,
  ⟨3846354,4108152⟩,
  ⟨3846294,4108095⟩,
  ⟨3846233,4108039⟩,
  ⟨3846173,4107982⟩,
  ⟨3846113,4107926⟩,
  ⟨3846052,4107869⟩,
  ⟨3845992,4107813⟩,
  ⟨3845932,4107756⟩,
  ⟨3845872,4107700⟩,
  ⟨3845811,4107643⟩,
  ⟨3845751,4107587⟩,
  ⟨3845691,4107530⟩,
  ⟨3845630,4107474⟩,
  ⟨3845570,4107417⟩,
  ⟨3845510,4107361⟩,
  ⟨3845450,4107304⟩,
  ⟨3845390,4107248⟩,
  ⟨3845329,4107192⟩,
  ⟨3845269,4107135⟩,
  ⟨3845209,4107079⟩
]

theorem screenB552400Block08160_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08160 screenB552400Boundary08192 screenB552400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8160 screenB552400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows07168_07232 : List CellEndpoint := screenB552400Rows07168_07200++screenB552400Rows07200_07232
theorem screenB552400Block07168_07232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary07232 screenB552400Rows07168_07232 :=
  screenB552400Block07168_07200.append screenB552400Block07200_07232

def screenB552400Rows07232_07296 : List CellEndpoint := screenB552400Rows07232_07264++screenB552400Rows07264_07296
theorem screenB552400Block07232_07296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07232 screenB552400Boundary07296 screenB552400Rows07232_07296 :=
  screenB552400Block07232_07264.append screenB552400Block07264_07296

def screenB552400Rows07168_07296 : List CellEndpoint := screenB552400Rows07168_07232++screenB552400Rows07232_07296
theorem screenB552400Block07168_07296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary07296 screenB552400Rows07168_07296 :=
  screenB552400Block07168_07232.append screenB552400Block07232_07296

def screenB552400Rows07296_07360 : List CellEndpoint := screenB552400Rows07296_07328++screenB552400Rows07328_07360
theorem screenB552400Block07296_07360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07296 screenB552400Boundary07360 screenB552400Rows07296_07360 :=
  screenB552400Block07296_07328.append screenB552400Block07328_07360

def screenB552400Rows07360_07424 : List CellEndpoint := screenB552400Rows07360_07392++screenB552400Rows07392_07424
theorem screenB552400Block07360_07424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07360 screenB552400Boundary07424 screenB552400Rows07360_07424 :=
  screenB552400Block07360_07392.append screenB552400Block07392_07424

def screenB552400Rows07296_07424 : List CellEndpoint := screenB552400Rows07296_07360++screenB552400Rows07360_07424
theorem screenB552400Block07296_07424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07296 screenB552400Boundary07424 screenB552400Rows07296_07424 :=
  screenB552400Block07296_07360.append screenB552400Block07360_07424

def screenB552400Rows07168_07424 : List CellEndpoint := screenB552400Rows07168_07296++screenB552400Rows07296_07424
theorem screenB552400Block07168_07424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary07424 screenB552400Rows07168_07424 :=
  screenB552400Block07168_07296.append screenB552400Block07296_07424

def screenB552400Rows07424_07488 : List CellEndpoint := screenB552400Rows07424_07456++screenB552400Rows07456_07488
theorem screenB552400Block07424_07488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07424 screenB552400Boundary07488 screenB552400Rows07424_07488 :=
  screenB552400Block07424_07456.append screenB552400Block07456_07488

def screenB552400Rows07488_07552 : List CellEndpoint := screenB552400Rows07488_07520++screenB552400Rows07520_07552
theorem screenB552400Block07488_07552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07488 screenB552400Boundary07552 screenB552400Rows07488_07552 :=
  screenB552400Block07488_07520.append screenB552400Block07520_07552

def screenB552400Rows07424_07552 : List CellEndpoint := screenB552400Rows07424_07488++screenB552400Rows07488_07552
theorem screenB552400Block07424_07552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07424 screenB552400Boundary07552 screenB552400Rows07424_07552 :=
  screenB552400Block07424_07488.append screenB552400Block07488_07552

def screenB552400Rows07552_07616 : List CellEndpoint := screenB552400Rows07552_07584++screenB552400Rows07584_07616
theorem screenB552400Block07552_07616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07552 screenB552400Boundary07616 screenB552400Rows07552_07616 :=
  screenB552400Block07552_07584.append screenB552400Block07584_07616

def screenB552400Rows07616_07680 : List CellEndpoint := screenB552400Rows07616_07648++screenB552400Rows07648_07680
theorem screenB552400Block07616_07680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07616 screenB552400Boundary07680 screenB552400Rows07616_07680 :=
  screenB552400Block07616_07648.append screenB552400Block07648_07680

def screenB552400Rows07552_07680 : List CellEndpoint := screenB552400Rows07552_07616++screenB552400Rows07616_07680
theorem screenB552400Block07552_07680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07552 screenB552400Boundary07680 screenB552400Rows07552_07680 :=
  screenB552400Block07552_07616.append screenB552400Block07616_07680

def screenB552400Rows07424_07680 : List CellEndpoint := screenB552400Rows07424_07552++screenB552400Rows07552_07680
theorem screenB552400Block07424_07680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07424 screenB552400Boundary07680 screenB552400Rows07424_07680 :=
  screenB552400Block07424_07552.append screenB552400Block07552_07680

def screenB552400Rows07168_07680 : List CellEndpoint := screenB552400Rows07168_07424++screenB552400Rows07424_07680
theorem screenB552400Block07168_07680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary07680 screenB552400Rows07168_07680 :=
  screenB552400Block07168_07424.append screenB552400Block07424_07680

def screenB552400Rows07680_07744 : List CellEndpoint := screenB552400Rows07680_07712++screenB552400Rows07712_07744
theorem screenB552400Block07680_07744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07680 screenB552400Boundary07744 screenB552400Rows07680_07744 :=
  screenB552400Block07680_07712.append screenB552400Block07712_07744

def screenB552400Rows07744_07808 : List CellEndpoint := screenB552400Rows07744_07776++screenB552400Rows07776_07808
theorem screenB552400Block07744_07808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07744 screenB552400Boundary07808 screenB552400Rows07744_07808 :=
  screenB552400Block07744_07776.append screenB552400Block07776_07808

def screenB552400Rows07680_07808 : List CellEndpoint := screenB552400Rows07680_07744++screenB552400Rows07744_07808
theorem screenB552400Block07680_07808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07680 screenB552400Boundary07808 screenB552400Rows07680_07808 :=
  screenB552400Block07680_07744.append screenB552400Block07744_07808

def screenB552400Rows07808_07872 : List CellEndpoint := screenB552400Rows07808_07840++screenB552400Rows07840_07872
theorem screenB552400Block07808_07872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07808 screenB552400Boundary07872 screenB552400Rows07808_07872 :=
  screenB552400Block07808_07840.append screenB552400Block07840_07872

def screenB552400Rows07872_07936 : List CellEndpoint := screenB552400Rows07872_07904++screenB552400Rows07904_07936
theorem screenB552400Block07872_07936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07872 screenB552400Boundary07936 screenB552400Rows07872_07936 :=
  screenB552400Block07872_07904.append screenB552400Block07904_07936

def screenB552400Rows07808_07936 : List CellEndpoint := screenB552400Rows07808_07872++screenB552400Rows07872_07936
theorem screenB552400Block07808_07936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07808 screenB552400Boundary07936 screenB552400Rows07808_07936 :=
  screenB552400Block07808_07872.append screenB552400Block07872_07936

def screenB552400Rows07680_07936 : List CellEndpoint := screenB552400Rows07680_07808++screenB552400Rows07808_07936
theorem screenB552400Block07680_07936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07680 screenB552400Boundary07936 screenB552400Rows07680_07936 :=
  screenB552400Block07680_07808.append screenB552400Block07808_07936

def screenB552400Rows07936_08000 : List CellEndpoint := screenB552400Rows07936_07968++screenB552400Rows07968_08000
theorem screenB552400Block07936_08000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07936 screenB552400Boundary08000 screenB552400Rows07936_08000 :=
  screenB552400Block07936_07968.append screenB552400Block07968_08000

def screenB552400Rows08000_08064 : List CellEndpoint := screenB552400Rows08000_08032++screenB552400Rows08032_08064
theorem screenB552400Block08000_08064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08000 screenB552400Boundary08064 screenB552400Rows08000_08064 :=
  screenB552400Block08000_08032.append screenB552400Block08032_08064

def screenB552400Rows07936_08064 : List CellEndpoint := screenB552400Rows07936_08000++screenB552400Rows08000_08064
theorem screenB552400Block07936_08064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07936 screenB552400Boundary08064 screenB552400Rows07936_08064 :=
  screenB552400Block07936_08000.append screenB552400Block08000_08064

def screenB552400Rows08064_08128 : List CellEndpoint := screenB552400Rows08064_08096++screenB552400Rows08096_08128
theorem screenB552400Block08064_08128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08064 screenB552400Boundary08128 screenB552400Rows08064_08128 :=
  screenB552400Block08064_08096.append screenB552400Block08096_08128

def screenB552400Rows08128_08192 : List CellEndpoint := screenB552400Rows08128_08160++screenB552400Rows08160_08192
theorem screenB552400Block08128_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08128 screenB552400Boundary08192 screenB552400Rows08128_08192 :=
  screenB552400Block08128_08160.append screenB552400Block08160_08192

def screenB552400Rows08064_08192 : List CellEndpoint := screenB552400Rows08064_08128++screenB552400Rows08128_08192
theorem screenB552400Block08064_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08064 screenB552400Boundary08192 screenB552400Rows08064_08192 :=
  screenB552400Block08064_08128.append screenB552400Block08128_08192

def screenB552400Rows07936_08192 : List CellEndpoint := screenB552400Rows07936_08064++screenB552400Rows08064_08192
theorem screenB552400Block07936_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07936 screenB552400Boundary08192 screenB552400Rows07936_08192 :=
  screenB552400Block07936_08064.append screenB552400Block08064_08192

def screenB552400Rows07680_08192 : List CellEndpoint := screenB552400Rows07680_07936++screenB552400Rows07936_08192
theorem screenB552400Block07680_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07680 screenB552400Boundary08192 screenB552400Rows07680_08192 :=
  screenB552400Block07680_07936.append screenB552400Block07936_08192

def screenB552400Rows07168_08192 : List CellEndpoint := screenB552400Rows07168_07680++screenB552400Rows07680_08192
theorem screenB552400Block07168_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary07168 screenB552400Boundary08192 screenB552400Rows07168_08192 :=
  screenB552400Block07168_07680.append screenB552400Block07680_08192

end V8.RealModel.ScreenGrid
