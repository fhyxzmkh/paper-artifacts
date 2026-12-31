import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows09216_09248 : List CellEndpoint := [
  ⟨3794708,4059889⟩,
  ⟨3794654,4059838⟩,
  ⟨3794599,4059788⟩,
  ⟨3794545,4059737⟩,
  ⟨3794491,4059686⟩,
  ⟨3794436,4059636⟩,
  ⟨3794382,4059585⟩,
  ⟨3794328,4059535⟩,
  ⟨3794273,4059484⟩,
  ⟨3794219,4059433⟩,
  ⟨3794165,4059383⟩,
  ⟨3794110,4059332⟩,
  ⟨3794056,4059281⟩,
  ⟨3794002,4059231⟩,
  ⟨3793947,4059180⟩,
  ⟨3793893,4059130⟩,
  ⟨3793839,4059079⟩,
  ⟨3793784,4059028⟩,
  ⟨3793730,4058978⟩,
  ⟨3793676,4058927⟩,
  ⟨3793621,4058877⟩,
  ⟨3793567,4058826⟩,
  ⟨3793513,4058776⟩,
  ⟨3793459,4058725⟩,
  ⟨3793404,4058674⟩,
  ⟨3793350,4058624⟩,
  ⟨3793296,4058573⟩,
  ⟨3793242,4058523⟩,
  ⟨3793187,4058472⟩,
  ⟨3793133,4058422⟩,
  ⟨3793079,4058371⟩,
  ⟨3793025,4058321⟩
]

theorem screenB570600Block09216_09248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary09248 screenB570600Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9216 screenB570600Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09248_09280 : List CellEndpoint := [
  ⟨3792970,4058270⟩,
  ⟨3792916,4058220⟩,
  ⟨3792862,4058169⟩,
  ⟨3792808,4058119⟩,
  ⟨3792754,4058068⟩,
  ⟨3792699,4058018⟩,
  ⟨3792645,4057967⟩,
  ⟨3792591,4057917⟩,
  ⟨3792537,4057866⟩,
  ⟨3792483,4057816⟩,
  ⟨3792428,4057765⟩,
  ⟨3792374,4057715⟩,
  ⟨3792320,4057664⟩,
  ⟨3792266,4057614⟩,
  ⟨3792212,4057563⟩,
  ⟨3792158,4057513⟩,
  ⟨3792103,4057463⟩,
  ⟨3792049,4057412⟩,
  ⟨3791995,4057362⟩,
  ⟨3791941,4057311⟩,
  ⟨3791887,4057261⟩,
  ⟨3791833,4057210⟩,
  ⟨3791779,4057160⟩,
  ⟨3791724,4057110⟩,
  ⟨3791670,4057059⟩,
  ⟨3791616,4057009⟩,
  ⟨3791562,4056958⟩,
  ⟨3791508,4056908⟩,
  ⟨3791454,4056858⟩,
  ⟨3791400,4056807⟩,
  ⟨3791346,4056757⟩,
  ⟨3791292,4056707⟩
]

theorem screenB570600Block09248_09280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09248 screenB570600Boundary09280 screenB570600Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9248 screenB570600Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09280_09312 : List CellEndpoint := [
  ⟨3791238,4056656⟩,
  ⟨3791184,4056606⟩,
  ⟨3791130,4056555⟩,
  ⟨3791075,4056505⟩,
  ⟨3791021,4056455⟩,
  ⟨3790967,4056404⟩,
  ⟨3790913,4056354⟩,
  ⟨3790859,4056304⟩,
  ⟨3790805,4056253⟩,
  ⟨3790751,4056203⟩,
  ⟨3790697,4056153⟩,
  ⟨3790643,4056103⟩,
  ⟨3790589,4056052⟩,
  ⟨3790535,4056002⟩,
  ⟨3790481,4055952⟩,
  ⟨3790427,4055901⟩,
  ⟨3790373,4055851⟩,
  ⟨3790319,4055801⟩,
  ⟨3790265,4055751⟩,
  ⟨3790211,4055700⟩,
  ⟨3790157,4055650⟩,
  ⟨3790103,4055600⟩,
  ⟨3790049,4055549⟩,
  ⟨3789995,4055499⟩,
  ⟨3789941,4055449⟩,
  ⟨3789887,4055399⟩,
  ⟨3789833,4055348⟩,
  ⟨3789779,4055298⟩,
  ⟨3789726,4055248⟩,
  ⟨3789672,4055198⟩,
  ⟨3789618,4055148⟩,
  ⟨3789564,4055097⟩
]

theorem screenB570600Block09280_09312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09280 screenB570600Boundary09312 screenB570600Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9280 screenB570600Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09312_09344 : List CellEndpoint := [
  ⟨3789510,4055047⟩,
  ⟨3789456,4054997⟩,
  ⟨3789402,4054947⟩,
  ⟨3789348,4054897⟩,
  ⟨3789294,4054846⟩,
  ⟨3789240,4054796⟩,
  ⟨3789186,4054746⟩,
  ⟨3789133,4054696⟩,
  ⟨3789079,4054646⟩,
  ⟨3789025,4054596⟩,
  ⟨3788971,4054545⟩,
  ⟨3788917,4054495⟩,
  ⟨3788863,4054445⟩,
  ⟨3788809,4054395⟩,
  ⟨3788755,4054345⟩,
  ⟨3788702,4054295⟩,
  ⟨3788648,4054245⟩,
  ⟨3788594,4054194⟩,
  ⟨3788540,4054144⟩,
  ⟨3788486,4054094⟩,
  ⟨3788432,4054044⟩,
  ⟨3788379,4053994⟩,
  ⟨3788325,4053944⟩,
  ⟨3788271,4053894⟩,
  ⟨3788217,4053844⟩,
  ⟨3788163,4053794⟩,
  ⟨3788110,4053744⟩,
  ⟨3788056,4053693⟩,
  ⟨3788002,4053643⟩,
  ⟨3787948,4053593⟩,
  ⟨3787894,4053543⟩,
  ⟨3787841,4053493⟩
]

theorem screenB570600Block09312_09344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09312 screenB570600Boundary09344 screenB570600Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9312 screenB570600Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09344_09376 : List CellEndpoint := [
  ⟨3787787,4053443⟩,
  ⟨3787733,4053393⟩,
  ⟨3787679,4053343⟩,
  ⟨3787626,4053293⟩,
  ⟨3787572,4053243⟩,
  ⟨3787518,4053193⟩,
  ⟨3787464,4053143⟩,
  ⟨3787411,4053093⟩,
  ⟨3787357,4053043⟩,
  ⟨3787303,4052993⟩,
  ⟨3787250,4052943⟩,
  ⟨3787196,4052893⟩,
  ⟨3787142,4052843⟩,
  ⟨3787088,4052793⟩,
  ⟨3787035,4052743⟩,
  ⟨3786981,4052693⟩,
  ⟨3786927,4052643⟩,
  ⟨3786874,4052593⟩,
  ⟨3786820,4052543⟩,
  ⟨3786766,4052493⟩,
  ⟨3786713,4052443⟩,
  ⟨3786659,4052393⟩,
  ⟨3786605,4052343⟩,
  ⟨3786552,4052293⟩,
  ⟨3786498,4052243⟩,
  ⟨3786444,4052193⟩,
  ⟨3786391,4052143⟩,
  ⟨3786337,4052094⟩,
  ⟨3786283,4052044⟩,
  ⟨3786230,4051994⟩,
  ⟨3786176,4051944⟩,
  ⟨3786123,4051894⟩
]

theorem screenB570600Block09344_09376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09344 screenB570600Boundary09376 screenB570600Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9344 screenB570600Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09376_09408 : List CellEndpoint := [
  ⟨3786069,4051844⟩,
  ⟨3786015,4051794⟩,
  ⟨3785962,4051744⟩,
  ⟨3785908,4051694⟩,
  ⟨3785855,4051644⟩,
  ⟨3785801,4051595⟩,
  ⟨3785747,4051545⟩,
  ⟨3785694,4051495⟩,
  ⟨3785640,4051445⟩,
  ⟨3785587,4051395⟩,
  ⟨3785533,4051345⟩,
  ⟨3785480,4051295⟩,
  ⟨3785426,4051246⟩,
  ⟨3785372,4051196⟩,
  ⟨3785319,4051146⟩,
  ⟨3785265,4051096⟩,
  ⟨3785212,4051046⟩,
  ⟨3785158,4050996⟩,
  ⟨3785105,4050947⟩,
  ⟨3785051,4050897⟩,
  ⟨3784998,4050847⟩,
  ⟨3784944,4050797⟩,
  ⟨3784891,4050747⟩,
  ⟨3784837,4050698⟩,
  ⟨3784784,4050648⟩,
  ⟨3784730,4050598⟩,
  ⟨3784677,4050548⟩,
  ⟨3784623,4050499⟩,
  ⟨3784570,4050449⟩,
  ⟨3784516,4050399⟩,
  ⟨3784463,4050349⟩,
  ⟨3784409,4050299⟩
]

theorem screenB570600Block09376_09408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09376 screenB570600Boundary09408 screenB570600Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9376 screenB570600Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09408_09440 : List CellEndpoint := [
  ⟨3784356,4050250⟩,
  ⟨3784302,4050200⟩,
  ⟨3784249,4050150⟩,
  ⟨3784195,4050101⟩,
  ⟨3784142,4050051⟩,
  ⟨3784089,4050001⟩,
  ⟨3784035,4049951⟩,
  ⟨3783982,4049902⟩,
  ⟨3783928,4049852⟩,
  ⟨3783875,4049802⟩,
  ⟨3783822,4049753⟩,
  ⟨3783768,4049703⟩,
  ⟨3783715,4049653⟩,
  ⟨3783661,4049603⟩,
  ⟨3783608,4049554⟩,
  ⟨3783555,4049504⟩,
  ⟨3783501,4049454⟩,
  ⟨3783448,4049405⟩,
  ⟨3783394,4049355⟩,
  ⟨3783341,4049305⟩,
  ⟨3783288,4049256⟩,
  ⟨3783234,4049206⟩,
  ⟨3783181,4049157⟩,
  ⟨3783128,4049107⟩,
  ⟨3783074,4049057⟩,
  ⟨3783021,4049008⟩,
  ⟨3782968,4048958⟩,
  ⟨3782914,4048908⟩,
  ⟨3782861,4048859⟩,
  ⟨3782808,4048809⟩,
  ⟨3782754,4048760⟩,
  ⟨3782701,4048710⟩
]

theorem screenB570600Block09408_09440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09408 screenB570600Boundary09440 screenB570600Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9408 screenB570600Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09440_09472 : List CellEndpoint := [
  ⟨3782648,4048660⟩,
  ⟨3782594,4048611⟩,
  ⟨3782541,4048561⟩,
  ⟨3782488,4048512⟩,
  ⟨3782434,4048462⟩,
  ⟨3782381,4048412⟩,
  ⟨3782328,4048363⟩,
  ⟨3782275,4048313⟩,
  ⟨3782221,4048264⟩,
  ⟨3782168,4048214⟩,
  ⟨3782115,4048165⟩,
  ⟨3782062,4048115⟩,
  ⟨3782008,4048066⟩,
  ⟨3781955,4048016⟩,
  ⟨3781902,4047966⟩,
  ⟨3781849,4047917⟩,
  ⟨3781795,4047867⟩,
  ⟨3781742,4047818⟩,
  ⟨3781689,4047768⟩,
  ⟨3781636,4047719⟩,
  ⟨3781582,4047669⟩,
  ⟨3781529,4047620⟩,
  ⟨3781476,4047570⟩,
  ⟨3781423,4047521⟩,
  ⟨3781370,4047471⟩,
  ⟨3781316,4047422⟩,
  ⟨3781263,4047372⟩,
  ⟨3781210,4047323⟩,
  ⟨3781157,4047274⟩,
  ⟨3781104,4047224⟩,
  ⟨3781050,4047175⟩,
  ⟨3780997,4047125⟩
]

theorem screenB570600Block09440_09472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09440 screenB570600Boundary09472 screenB570600Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9440 screenB570600Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09472_09504 : List CellEndpoint := [
  ⟨3780944,4047076⟩,
  ⟨3780891,4047026⟩,
  ⟨3780838,4046977⟩,
  ⟨3780785,4046927⟩,
  ⟨3780732,4046878⟩,
  ⟨3780678,4046829⟩,
  ⟨3780625,4046779⟩,
  ⟨3780572,4046730⟩,
  ⟨3780519,4046680⟩,
  ⟨3780466,4046631⟩,
  ⟨3780413,4046582⟩,
  ⟨3780360,4046532⟩,
  ⟨3780307,4046483⟩,
  ⟨3780253,4046433⟩,
  ⟨3780200,4046384⟩,
  ⟨3780147,4046335⟩,
  ⟨3780094,4046285⟩,
  ⟨3780041,4046236⟩,
  ⟨3779988,4046187⟩,
  ⟨3779935,4046137⟩,
  ⟨3779882,4046088⟩,
  ⟨3779829,4046038⟩,
  ⟨3779776,4045989⟩,
  ⟨3779723,4045940⟩,
  ⟨3779670,4045890⟩,
  ⟨3779617,4045841⟩,
  ⟨3779564,4045792⟩,
  ⟨3779511,4045742⟩,
  ⟨3779457,4045693⟩,
  ⟨3779404,4045644⟩,
  ⟨3779351,4045595⟩,
  ⟨3779298,4045545⟩
]

theorem screenB570600Block09472_09504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09472 screenB570600Boundary09504 screenB570600Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9472 screenB570600Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09504_09536 : List CellEndpoint := [
  ⟨3779245,4045496⟩,
  ⟨3779192,4045447⟩,
  ⟨3779139,4045397⟩,
  ⟨3779086,4045348⟩,
  ⟨3779033,4045299⟩,
  ⟨3778980,4045250⟩,
  ⟨3778927,4045200⟩,
  ⟨3778874,4045151⟩,
  ⟨3778821,4045102⟩,
  ⟨3778768,4045052⟩,
  ⟨3778715,4045003⟩,
  ⟨3778663,4044954⟩,
  ⟨3778610,4044905⟩,
  ⟨3778557,4044856⟩,
  ⟨3778504,4044806⟩,
  ⟨3778451,4044757⟩,
  ⟨3778398,4044708⟩,
  ⟨3778345,4044659⟩,
  ⟨3778292,4044609⟩,
  ⟨3778239,4044560⟩,
  ⟨3778186,4044511⟩,
  ⟨3778133,4044462⟩,
  ⟨3778080,4044413⟩,
  ⟨3778027,4044363⟩,
  ⟨3777974,4044314⟩,
  ⟨3777922,4044265⟩,
  ⟨3777869,4044216⟩,
  ⟨3777816,4044167⟩,
  ⟨3777763,4044118⟩,
  ⟨3777710,4044068⟩,
  ⟨3777657,4044019⟩,
  ⟨3777604,4043970⟩
]

theorem screenB570600Block09504_09536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09504 screenB570600Boundary09536 screenB570600Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9504 screenB570600Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09536_09568 : List CellEndpoint := [
  ⟨3777551,4043921⟩,
  ⟨3777499,4043872⟩,
  ⟨3777446,4043823⟩,
  ⟨3777393,4043773⟩,
  ⟨3777340,4043724⟩,
  ⟨3777287,4043675⟩,
  ⟨3777234,4043626⟩,
  ⟨3777181,4043577⟩,
  ⟨3777129,4043528⟩,
  ⟨3777076,4043479⟩,
  ⟨3777023,4043430⟩,
  ⟨3776970,4043381⟩,
  ⟨3776917,4043331⟩,
  ⟨3776865,4043282⟩,
  ⟨3776812,4043233⟩,
  ⟨3776759,4043184⟩,
  ⟨3776706,4043135⟩,
  ⟨3776653,4043086⟩,
  ⟨3776601,4043037⟩,
  ⟨3776548,4042988⟩,
  ⟨3776495,4042939⟩,
  ⟨3776442,4042890⟩,
  ⟨3776389,4042841⟩,
  ⟨3776337,4042792⟩,
  ⟨3776284,4042743⟩,
  ⟨3776231,4042694⟩,
  ⟨3776178,4042645⟩,
  ⟨3776126,4042596⟩,
  ⟨3776073,4042547⟩,
  ⟨3776020,4042498⟩,
  ⟨3775968,4042449⟩,
  ⟨3775915,4042400⟩
]

theorem screenB570600Block09536_09568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09536 screenB570600Boundary09568 screenB570600Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9536 screenB570600Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09568_09600 : List CellEndpoint := [
  ⟨3775862,4042351⟩,
  ⟨3775809,4042302⟩,
  ⟨3775757,4042253⟩,
  ⟨3775704,4042204⟩,
  ⟨3775651,4042155⟩,
  ⟨3775599,4042106⟩,
  ⟨3775546,4042057⟩,
  ⟨3775493,4042008⟩,
  ⟨3775441,4041959⟩,
  ⟨3775388,4041910⟩,
  ⟨3775335,4041861⟩,
  ⟨3775283,4041812⟩,
  ⟨3775230,4041763⟩,
  ⟨3775177,4041714⟩,
  ⟨3775125,4041665⟩,
  ⟨3775072,4041616⟩,
  ⟨3775019,4041567⟩,
  ⟨3774967,4041518⟩,
  ⟨3774914,4041469⟩,
  ⟨3774861,4041420⟩,
  ⟨3774809,4041372⟩,
  ⟨3774756,4041323⟩,
  ⟨3774704,4041274⟩,
  ⟨3774651,4041225⟩,
  ⟨3774598,4041176⟩,
  ⟨3774546,4041127⟩,
  ⟨3774493,4041078⟩,
  ⟨3774441,4041029⟩,
  ⟨3774388,4040980⟩,
  ⟨3774335,4040932⟩,
  ⟨3774283,4040883⟩,
  ⟨3774230,4040834⟩
]

theorem screenB570600Block09568_09600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09568 screenB570600Boundary09600 screenB570600Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9568 screenB570600Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09600_09632 : List CellEndpoint := [
  ⟨3774178,4040785⟩,
  ⟨3774125,4040736⟩,
  ⟨3774072,4040687⟩,
  ⟨3774020,4040638⟩,
  ⟨3773967,4040590⟩,
  ⟨3773915,4040541⟩,
  ⟨3773862,4040492⟩,
  ⟨3773810,4040443⟩,
  ⟨3773757,4040394⟩,
  ⟨3773705,4040345⟩,
  ⟨3773652,4040297⟩,
  ⟨3773600,4040248⟩,
  ⟨3773547,4040199⟩,
  ⟨3773495,4040150⟩,
  ⟨3773442,4040101⟩,
  ⟨3773390,4040053⟩,
  ⟨3773337,4040004⟩,
  ⟨3773285,4039955⟩,
  ⟨3773232,4039906⟩,
  ⟨3773180,4039858⟩,
  ⟨3773127,4039809⟩,
  ⟨3773075,4039760⟩,
  ⟨3773022,4039711⟩,
  ⟨3772970,4039663⟩,
  ⟨3772917,4039614⟩,
  ⟨3772865,4039565⟩,
  ⟨3772812,4039516⟩,
  ⟨3772760,4039468⟩,
  ⟨3772707,4039419⟩,
  ⟨3772655,4039370⟩,
  ⟨3772602,4039321⟩,
  ⟨3772550,4039273⟩
]

theorem screenB570600Block09600_09632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09600 screenB570600Boundary09632 screenB570600Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9600 screenB570600Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09632_09664 : List CellEndpoint := [
  ⟨3772498,4039224⟩,
  ⟨3772445,4039175⟩,
  ⟨3772393,4039127⟩,
  ⟨3772340,4039078⟩,
  ⟨3772288,4039029⟩,
  ⟨3772235,4038980⟩,
  ⟨3772183,4038932⟩,
  ⟨3772131,4038883⟩,
  ⟨3772078,4038834⟩,
  ⟨3772026,4038786⟩,
  ⟨3771973,4038737⟩,
  ⟨3771921,4038688⟩,
  ⟨3771869,4038640⟩,
  ⟨3771816,4038591⟩,
  ⟨3771764,4038543⟩,
  ⟨3771712,4038494⟩,
  ⟨3771659,4038445⟩,
  ⟨3771607,4038397⟩,
  ⟨3771555,4038348⟩,
  ⟨3771502,4038299⟩,
  ⟨3771450,4038251⟩,
  ⟨3771398,4038202⟩,
  ⟨3771345,4038154⟩,
  ⟨3771293,4038105⟩,
  ⟨3771241,4038056⟩,
  ⟨3771188,4038008⟩,
  ⟨3771136,4037959⟩,
  ⟨3771084,4037911⟩,
  ⟨3771031,4037862⟩,
  ⟨3770979,4037813⟩,
  ⟨3770927,4037765⟩,
  ⟨3770874,4037716⟩
]

theorem screenB570600Block09632_09664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09632 screenB570600Boundary09664 screenB570600Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9632 screenB570600Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09664_09696 : List CellEndpoint := [
  ⟨3770822,4037668⟩,
  ⟨3770770,4037619⟩,
  ⟨3770718,4037571⟩,
  ⟨3770665,4037522⟩,
  ⟨3770613,4037473⟩,
  ⟨3770561,4037425⟩,
  ⟨3770508,4037376⟩,
  ⟨3770456,4037328⟩,
  ⟨3770404,4037279⟩,
  ⟨3770352,4037231⟩,
  ⟨3770299,4037182⟩,
  ⟨3770247,4037134⟩,
  ⟨3770195,4037085⟩,
  ⟨3770143,4037037⟩,
  ⟨3770091,4036988⟩,
  ⟨3770038,4036940⟩,
  ⟨3769986,4036891⟩,
  ⟨3769934,4036843⟩,
  ⟨3769882,4036794⟩,
  ⟨3769830,4036746⟩,
  ⟨3769777,4036697⟩,
  ⟨3769725,4036649⟩,
  ⟨3769673,4036600⟩,
  ⟨3769621,4036552⟩,
  ⟨3769569,4036503⟩,
  ⟨3769516,4036455⟩,
  ⟨3769464,4036407⟩,
  ⟨3769412,4036358⟩,
  ⟨3769360,4036310⟩,
  ⟨3769308,4036261⟩,
  ⟨3769256,4036213⟩,
  ⟨3769203,4036164⟩
]

theorem screenB570600Block09664_09696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09664 screenB570600Boundary09696 screenB570600Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9664 screenB570600Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09696_09728 : List CellEndpoint := [
  ⟨3769151,4036116⟩,
  ⟨3769099,4036068⟩,
  ⟨3769047,4036019⟩,
  ⟨3768995,4035971⟩,
  ⟨3768943,4035922⟩,
  ⟨3768891,4035874⟩,
  ⟨3768839,4035825⟩,
  ⟨3768787,4035777⟩,
  ⟨3768734,4035729⟩,
  ⟨3768682,4035680⟩,
  ⟨3768630,4035632⟩,
  ⟨3768578,4035584⟩,
  ⟨3768526,4035535⟩,
  ⟨3768474,4035487⟩,
  ⟨3768422,4035438⟩,
  ⟨3768370,4035390⟩,
  ⟨3768318,4035342⟩,
  ⟨3768266,4035293⟩,
  ⟨3768214,4035245⟩,
  ⟨3768162,4035197⟩,
  ⟨3768110,4035148⟩,
  ⟨3768058,4035100⟩,
  ⟨3768005,4035052⟩,
  ⟨3767953,4035003⟩,
  ⟨3767901,4034955⟩,
  ⟨3767849,4034907⟩,
  ⟨3767797,4034859⟩,
  ⟨3767745,4034810⟩,
  ⟨3767693,4034762⟩,
  ⟨3767641,4034714⟩,
  ⟨3767589,4034665⟩,
  ⟨3767537,4034617⟩
]

theorem screenB570600Block09696_09728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09696 screenB570600Boundary09728 screenB570600Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9696 screenB570600Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09728_09760 : List CellEndpoint := [
  ⟨3767485,4034569⟩,
  ⟨3767433,4034520⟩,
  ⟨3767381,4034472⟩,
  ⟨3767329,4034424⟩,
  ⟨3767277,4034376⟩,
  ⟨3767225,4034327⟩,
  ⟨3767173,4034279⟩,
  ⟨3767121,4034231⟩,
  ⟨3767069,4034183⟩,
  ⟨3767017,4034134⟩,
  ⟨3766965,4034086⟩,
  ⟨3766914,4034038⟩,
  ⟨3766862,4033990⟩,
  ⟨3766810,4033942⟩,
  ⟨3766758,4033893⟩,
  ⟨3766706,4033845⟩,
  ⟨3766654,4033797⟩,
  ⟨3766602,4033749⟩,
  ⟨3766550,4033700⟩,
  ⟨3766498,4033652⟩,
  ⟨3766446,4033604⟩,
  ⟨3766394,4033556⟩,
  ⟨3766342,4033508⟩,
  ⟨3766290,4033460⟩,
  ⟨3766238,4033411⟩,
  ⟨3766187,4033363⟩,
  ⟨3766135,4033315⟩,
  ⟨3766083,4033267⟩,
  ⟨3766031,4033219⟩,
  ⟨3765979,4033171⟩,
  ⟨3765927,4033122⟩,
  ⟨3765875,4033074⟩
]

theorem screenB570600Block09728_09760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09728 screenB570600Boundary09760 screenB570600Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9728 screenB570600Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09760_09792 : List CellEndpoint := [
  ⟨3765823,4033026⟩,
  ⟨3765772,4032978⟩,
  ⟨3765720,4032930⟩,
  ⟨3765668,4032882⟩,
  ⟨3765616,4032834⟩,
  ⟨3765564,4032786⟩,
  ⟨3765512,4032737⟩,
  ⟨3765460,4032689⟩,
  ⟨3765409,4032641⟩,
  ⟨3765357,4032593⟩,
  ⟨3765305,4032545⟩,
  ⟨3765253,4032497⟩,
  ⟨3765201,4032449⟩,
  ⟨3765150,4032401⟩,
  ⟨3765098,4032353⟩,
  ⟨3765046,4032305⟩,
  ⟨3764994,4032257⟩,
  ⟨3764942,4032208⟩,
  ⟨3764891,4032160⟩,
  ⟨3764839,4032112⟩,
  ⟨3764787,4032064⟩,
  ⟨3764735,4032016⟩,
  ⟨3764683,4031968⟩,
  ⟨3764632,4031920⟩,
  ⟨3764580,4031872⟩,
  ⟨3764528,4031824⟩,
  ⟨3764476,4031776⟩,
  ⟨3764425,4031728⟩,
  ⟨3764373,4031680⟩,
  ⟨3764321,4031632⟩,
  ⟨3764269,4031584⟩,
  ⟨3764218,4031536⟩
]

theorem screenB570600Block09760_09792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09760 screenB570600Boundary09792 screenB570600Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9760 screenB570600Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09792_09824 : List CellEndpoint := [
  ⟨3764166,4031488⟩,
  ⟨3764114,4031440⟩,
  ⟨3764063,4031392⟩,
  ⟨3764011,4031344⟩,
  ⟨3763959,4031296⟩,
  ⟨3763908,4031248⟩,
  ⟨3763856,4031200⟩,
  ⟨3763804,4031152⟩,
  ⟨3763752,4031104⟩,
  ⟨3763701,4031056⟩,
  ⟨3763649,4031008⟩,
  ⟨3763597,4030960⟩,
  ⟨3763546,4030912⟩,
  ⟨3763494,4030865⟩,
  ⟨3763442,4030817⟩,
  ⟨3763391,4030769⟩,
  ⟨3763339,4030721⟩,
  ⟨3763287,4030673⟩,
  ⟨3763236,4030625⟩,
  ⟨3763184,4030577⟩,
  ⟨3763133,4030529⟩,
  ⟨3763081,4030481⟩,
  ⟨3763029,4030433⟩,
  ⟨3762978,4030385⟩,
  ⟨3762926,4030337⟩,
  ⟨3762874,4030290⟩,
  ⟨3762823,4030242⟩,
  ⟨3762771,4030194⟩,
  ⟨3762720,4030146⟩,
  ⟨3762668,4030098⟩,
  ⟨3762616,4030050⟩,
  ⟨3762565,4030002⟩
]

theorem screenB570600Block09792_09824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09792 screenB570600Boundary09824 screenB570600Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9792 screenB570600Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09824_09856 : List CellEndpoint := [
  ⟨3762513,4029954⟩,
  ⟨3762462,4029907⟩,
  ⟨3762410,4029859⟩,
  ⟨3762359,4029811⟩,
  ⟨3762307,4029763⟩,
  ⟨3762256,4029715⟩,
  ⟨3762204,4029667⟩,
  ⟨3762152,4029620⟩,
  ⟨3762101,4029572⟩,
  ⟨3762049,4029524⟩,
  ⟨3761998,4029476⟩,
  ⟨3761946,4029428⟩,
  ⟨3761895,4029381⟩,
  ⟨3761843,4029333⟩,
  ⟨3761792,4029285⟩,
  ⟨3761740,4029237⟩,
  ⟨3761689,4029189⟩,
  ⟨3761637,4029142⟩,
  ⟨3761586,4029094⟩,
  ⟨3761534,4029046⟩,
  ⟨3761483,4028998⟩,
  ⟨3761431,4028950⟩,
  ⟨3761380,4028903⟩,
  ⟨3761328,4028855⟩,
  ⟨3761277,4028807⟩,
  ⟨3761225,4028759⟩,
  ⟨3761174,4028712⟩,
  ⟨3761122,4028664⟩,
  ⟨3761071,4028616⟩,
  ⟨3761020,4028569⟩,
  ⟨3760968,4028521⟩,
  ⟨3760917,4028473⟩
]

theorem screenB570600Block09824_09856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09824 screenB570600Boundary09856 screenB570600Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9824 screenB570600Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09856_09888 : List CellEndpoint := [
  ⟨3760865,4028425⟩,
  ⟨3760814,4028378⟩,
  ⟨3760762,4028330⟩,
  ⟨3760711,4028282⟩,
  ⟨3760659,4028235⟩,
  ⟨3760608,4028187⟩,
  ⟨3760557,4028139⟩,
  ⟨3760505,4028091⟩,
  ⟨3760454,4028044⟩,
  ⟨3760402,4027996⟩,
  ⟨3760351,4027948⟩,
  ⟨3760300,4027901⟩,
  ⟨3760248,4027853⟩,
  ⟨3760197,4027805⟩,
  ⟨3760145,4027758⟩,
  ⟨3760094,4027710⟩,
  ⟨3760043,4027662⟩,
  ⟨3759991,4027615⟩,
  ⟨3759940,4027567⟩,
  ⟨3759888,4027520⟩,
  ⟨3759837,4027472⟩,
  ⟨3759786,4027424⟩,
  ⟨3759734,4027377⟩,
  ⟨3759683,4027329⟩,
  ⟨3759632,4027281⟩,
  ⟨3759580,4027234⟩,
  ⟨3759529,4027186⟩,
  ⟨3759478,4027139⟩,
  ⟨3759426,4027091⟩,
  ⟨3759375,4027043⟩,
  ⟨3759324,4026996⟩,
  ⟨3759272,4026948⟩
]

theorem screenB570600Block09856_09888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09856 screenB570600Boundary09888 screenB570600Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9856 screenB570600Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09888_09920 : List CellEndpoint := [
  ⟨3759221,4026901⟩,
  ⟨3759170,4026853⟩,
  ⟨3759118,4026806⟩,
  ⟨3759067,4026758⟩,
  ⟨3759016,4026710⟩,
  ⟨3758964,4026663⟩,
  ⟨3758913,4026615⟩,
  ⟨3758862,4026568⟩,
  ⟨3758811,4026520⟩,
  ⟨3758759,4026473⟩,
  ⟨3758708,4026425⟩,
  ⟨3758657,4026378⟩,
  ⟨3758606,4026330⟩,
  ⟨3758554,4026283⟩,
  ⟨3758503,4026235⟩,
  ⟨3758452,4026187⟩,
  ⟨3758401,4026140⟩,
  ⟨3758349,4026092⟩,
  ⟨3758298,4026045⟩,
  ⟨3758247,4025997⟩,
  ⟨3758196,4025950⟩,
  ⟨3758144,4025902⟩,
  ⟨3758093,4025855⟩,
  ⟨3758042,4025808⟩,
  ⟨3757991,4025760⟩,
  ⟨3757940,4025713⟩,
  ⟨3757888,4025665⟩,
  ⟨3757837,4025618⟩,
  ⟨3757786,4025570⟩,
  ⟨3757735,4025523⟩,
  ⟨3757684,4025475⟩,
  ⟨3757632,4025428⟩
]

theorem screenB570600Block09888_09920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09888 screenB570600Boundary09920 screenB570600Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9888 screenB570600Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09920_09952 : List CellEndpoint := [
  ⟨3757581,4025380⟩,
  ⟨3757530,4025333⟩,
  ⟨3757479,4025285⟩,
  ⟨3757428,4025238⟩,
  ⟨3757377,4025191⟩,
  ⟨3757326,4025143⟩,
  ⟨3757274,4025096⟩,
  ⟨3757223,4025048⟩,
  ⟨3757172,4025001⟩,
  ⟨3757121,4024954⟩,
  ⟨3757070,4024906⟩,
  ⟨3757019,4024859⟩,
  ⟨3756968,4024811⟩,
  ⟨3756916,4024764⟩,
  ⟨3756865,4024717⟩,
  ⟨3756814,4024669⟩,
  ⟨3756763,4024622⟩,
  ⟨3756712,4024574⟩,
  ⟨3756661,4024527⟩,
  ⟨3756610,4024480⟩,
  ⟨3756559,4024432⟩,
  ⟨3756508,4024385⟩,
  ⟨3756457,4024338⟩,
  ⟨3756406,4024290⟩,
  ⟨3756355,4024243⟩,
  ⟨3756303,4024196⟩,
  ⟨3756252,4024148⟩,
  ⟨3756201,4024101⟩,
  ⟨3756150,4024054⟩,
  ⟨3756099,4024006⟩,
  ⟨3756048,4023959⟩,
  ⟨3755997,4023912⟩
]

theorem screenB570600Block09920_09952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09920 screenB570600Boundary09952 screenB570600Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9920 screenB570600Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09952_09984 : List CellEndpoint := [
  ⟨3755946,4023864⟩,
  ⟨3755895,4023817⟩,
  ⟨3755844,4023770⟩,
  ⟨3755793,4023723⟩,
  ⟨3755742,4023675⟩,
  ⟨3755691,4023628⟩,
  ⟨3755640,4023581⟩,
  ⟨3755589,4023533⟩,
  ⟨3755538,4023486⟩,
  ⟨3755487,4023439⟩,
  ⟨3755436,4023392⟩,
  ⟨3755385,4023344⟩,
  ⟨3755334,4023297⟩,
  ⟨3755283,4023250⟩,
  ⟨3755232,4023203⟩,
  ⟨3755181,4023155⟩,
  ⟨3755130,4023108⟩,
  ⟨3755079,4023061⟩,
  ⟨3755028,4023014⟩,
  ⟨3754977,4022966⟩,
  ⟨3754926,4022919⟩,
  ⟨3754876,4022872⟩,
  ⟨3754825,4022825⟩,
  ⟨3754774,4022778⟩,
  ⟨3754723,4022730⟩,
  ⟨3754672,4022683⟩,
  ⟨3754621,4022636⟩,
  ⟨3754570,4022589⟩,
  ⟨3754519,4022542⟩,
  ⟨3754468,4022494⟩,
  ⟨3754417,4022447⟩,
  ⟨3754366,4022400⟩
]

theorem screenB570600Block09952_09984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09952 screenB570600Boundary09984 screenB570600Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9952 screenB570600Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09984_10016 : List CellEndpoint := [
  ⟨3754315,4022353⟩,
  ⟨3754264,4022306⟩,
  ⟨3754214,4022259⟩,
  ⟨3754163,4022211⟩,
  ⟨3754112,4022164⟩,
  ⟨3754061,4022117⟩,
  ⟨3754010,4022070⟩,
  ⟨3753959,4022023⟩,
  ⟨3753908,4021976⟩,
  ⟨3753857,4021929⟩,
  ⟨3753806,4021881⟩,
  ⟨3753756,4021834⟩,
  ⟨3753705,4021787⟩,
  ⟨3753654,4021740⟩,
  ⟨3753603,4021693⟩,
  ⟨3753552,4021646⟩,
  ⟨3753501,4021599⟩,
  ⟨3753451,4021552⟩,
  ⟨3753400,4021505⟩,
  ⟨3753349,4021457⟩,
  ⟨3753298,4021410⟩,
  ⟨3753247,4021363⟩,
  ⟨3753196,4021316⟩,
  ⟨3753146,4021269⟩,
  ⟨3753095,4021222⟩,
  ⟨3753044,4021175⟩,
  ⟨3752993,4021128⟩,
  ⟨3752942,4021081⟩,
  ⟨3752892,4021034⟩,
  ⟨3752841,4020987⟩,
  ⟨3752790,4020940⟩,
  ⟨3752739,4020893⟩
]

theorem screenB570600Block09984_10016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09984 screenB570600Boundary10016 screenB570600Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9984 screenB570600Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10016_10048 : List CellEndpoint := [
  ⟨3752688,4020846⟩,
  ⟨3752638,4020799⟩,
  ⟨3752587,4020752⟩,
  ⟨3752536,4020705⟩,
  ⟨3752485,4020658⟩,
  ⟨3752435,4020611⟩,
  ⟨3752384,4020564⟩,
  ⟨3752333,4020517⟩,
  ⟨3752282,4020470⟩,
  ⟨3752232,4020423⟩,
  ⟨3752181,4020376⟩,
  ⟨3752130,4020329⟩,
  ⟨3752080,4020282⟩,
  ⟨3752029,4020235⟩,
  ⟨3751978,4020188⟩,
  ⟨3751927,4020141⟩,
  ⟨3751877,4020094⟩,
  ⟨3751826,4020047⟩,
  ⟨3751775,4020000⟩,
  ⟨3751725,4019953⟩,
  ⟨3751674,4019906⟩,
  ⟨3751623,4019859⟩,
  ⟨3751573,4019812⟩,
  ⟨3751522,4019765⟩,
  ⟨3751471,4019718⟩,
  ⟨3751421,4019671⟩,
  ⟨3751370,4019624⟩,
  ⟨3751319,4019577⟩,
  ⟨3751269,4019530⟩,
  ⟨3751218,4019483⟩,
  ⟨3751167,4019437⟩,
  ⟨3751117,4019390⟩
]

theorem screenB570600Block10016_10048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10016 screenB570600Boundary10048 screenB570600Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10016 screenB570600Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10048_10080 : List CellEndpoint := [
  ⟨3751066,4019343⟩,
  ⟨3751015,4019296⟩,
  ⟨3750965,4019249⟩,
  ⟨3750914,4019202⟩,
  ⟨3750864,4019155⟩,
  ⟨3750813,4019108⟩,
  ⟨3750762,4019061⟩,
  ⟨3750712,4019015⟩,
  ⟨3750661,4018968⟩,
  ⟨3750610,4018921⟩,
  ⟨3750560,4018874⟩,
  ⟨3750509,4018827⟩,
  ⟨3750459,4018780⟩,
  ⟨3750408,4018733⟩,
  ⟨3750358,4018687⟩,
  ⟨3750307,4018640⟩,
  ⟨3750256,4018593⟩,
  ⟨3750206,4018546⟩,
  ⟨3750155,4018499⟩,
  ⟨3750105,4018452⟩,
  ⟨3750054,4018406⟩,
  ⟨3750004,4018359⟩,
  ⟨3749953,4018312⟩,
  ⟨3749903,4018265⟩,
  ⟨3749852,4018218⟩,
  ⟨3749802,4018172⟩,
  ⟨3749751,4018125⟩,
  ⟨3749701,4018078⟩,
  ⟨3749650,4018031⟩,
  ⟨3749599,4017984⟩,
  ⟨3749549,4017938⟩,
  ⟨3749498,4017891⟩
]

theorem screenB570600Block10048_10080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10048 screenB570600Boundary10080 screenB570600Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10048 screenB570600Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10080_10112 : List CellEndpoint := [
  ⟨3749448,4017844⟩,
  ⟨3749398,4017797⟩,
  ⟨3749347,4017751⟩,
  ⟨3749297,4017704⟩,
  ⟨3749246,4017657⟩,
  ⟨3749196,4017610⟩,
  ⟨3749145,4017564⟩,
  ⟨3749095,4017517⟩,
  ⟨3749044,4017470⟩,
  ⟨3748994,4017423⟩,
  ⟨3748943,4017377⟩,
  ⟨3748893,4017330⟩,
  ⟨3748842,4017283⟩,
  ⟨3748792,4017236⟩,
  ⟨3748741,4017190⟩,
  ⟨3748691,4017143⟩,
  ⟨3748641,4017096⟩,
  ⟨3748590,4017050⟩,
  ⟨3748540,4017003⟩,
  ⟨3748489,4016956⟩,
  ⟨3748439,4016910⟩,
  ⟨3748388,4016863⟩,
  ⟨3748338,4016816⟩,
  ⟨3748288,4016770⟩,
  ⟨3748237,4016723⟩,
  ⟨3748187,4016676⟩,
  ⟨3748136,4016630⟩,
  ⟨3748086,4016583⟩,
  ⟨3748036,4016536⟩,
  ⟨3747985,4016490⟩,
  ⟨3747935,4016443⟩,
  ⟨3747884,4016396⟩
]

theorem screenB570600Block10080_10112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10080 screenB570600Boundary10112 screenB570600Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10080 screenB570600Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10112_10144 : List CellEndpoint := [
  ⟨3747834,4016350⟩,
  ⟨3747784,4016303⟩,
  ⟨3747733,4016256⟩,
  ⟨3747683,4016210⟩,
  ⟨3747633,4016163⟩,
  ⟨3747582,4016117⟩,
  ⟨3747532,4016070⟩,
  ⟨3747481,4016023⟩,
  ⟨3747431,4015977⟩,
  ⟨3747381,4015930⟩,
  ⟨3747330,4015884⟩,
  ⟨3747280,4015837⟩,
  ⟨3747230,4015790⟩,
  ⟨3747179,4015744⟩,
  ⟨3747129,4015697⟩,
  ⟨3747079,4015651⟩,
  ⟨3747028,4015604⟩,
  ⟨3746978,4015557⟩,
  ⟨3746928,4015511⟩,
  ⟨3746878,4015464⟩,
  ⟨3746827,4015418⟩,
  ⟨3746777,4015371⟩,
  ⟨3746727,4015325⟩,
  ⟨3746676,4015278⟩,
  ⟨3746626,4015232⟩,
  ⟨3746576,4015185⟩,
  ⟨3746526,4015139⟩,
  ⟨3746475,4015092⟩,
  ⟨3746425,4015046⟩,
  ⟨3746375,4014999⟩,
  ⟨3746325,4014952⟩,
  ⟨3746274,4014906⟩
]

theorem screenB570600Block10112_10144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10112 screenB570600Boundary10144 screenB570600Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10112 screenB570600Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10144_10176 : List CellEndpoint := [
  ⟨3746224,4014859⟩,
  ⟨3746174,4014813⟩,
  ⟨3746124,4014766⟩,
  ⟨3746073,4014720⟩,
  ⟨3746023,4014674⟩,
  ⟨3745973,4014627⟩,
  ⟨3745923,4014581⟩,
  ⟨3745873,4014534⟩,
  ⟨3745822,4014488⟩,
  ⟨3745772,4014441⟩,
  ⟨3745722,4014395⟩,
  ⟨3745672,4014348⟩,
  ⟨3745621,4014302⟩,
  ⟨3745571,4014255⟩,
  ⟨3745521,4014209⟩,
  ⟨3745471,4014162⟩,
  ⟨3745421,4014116⟩,
  ⟨3745371,4014070⟩,
  ⟨3745320,4014023⟩,
  ⟨3745270,4013977⟩,
  ⟨3745220,4013930⟩,
  ⟨3745170,4013884⟩,
  ⟨3745120,4013837⟩,
  ⟨3745070,4013791⟩,
  ⟨3745019,4013745⟩,
  ⟨3744969,4013698⟩,
  ⟨3744919,4013652⟩,
  ⟨3744869,4013605⟩,
  ⟨3744819,4013559⟩,
  ⟨3744769,4013513⟩,
  ⟨3744719,4013466⟩,
  ⟨3744669,4013420⟩
]

theorem screenB570600Block10144_10176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10144 screenB570600Boundary10176 screenB570600Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10144 screenB570600Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10176_10208 : List CellEndpoint := [
  ⟨3744618,4013373⟩,
  ⟨3744568,4013327⟩,
  ⟨3744518,4013281⟩,
  ⟨3744468,4013234⟩,
  ⟨3744418,4013188⟩,
  ⟨3744368,4013142⟩,
  ⟨3744318,4013095⟩,
  ⟨3744268,4013049⟩,
  ⟨3744218,4013003⟩,
  ⟨3744168,4012956⟩,
  ⟨3744118,4012910⟩,
  ⟨3744067,4012864⟩,
  ⟨3744017,4012817⟩,
  ⟨3743967,4012771⟩,
  ⟨3743917,4012725⟩,
  ⟨3743867,4012678⟩,
  ⟨3743817,4012632⟩,
  ⟨3743767,4012586⟩,
  ⟨3743717,4012539⟩,
  ⟨3743667,4012493⟩,
  ⟨3743617,4012447⟩,
  ⟨3743567,4012401⟩,
  ⟨3743517,4012354⟩,
  ⟨3743467,4012308⟩,
  ⟨3743417,4012262⟩,
  ⟨3743367,4012215⟩,
  ⟨3743317,4012169⟩,
  ⟨3743267,4012123⟩,
  ⟨3743217,4012077⟩,
  ⟨3743167,4012030⟩,
  ⟨3743117,4011984⟩,
  ⟨3743067,4011938⟩
]

theorem screenB570600Block10176_10208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10176 screenB570600Boundary10208 screenB570600Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10176 screenB570600Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10208_10240 : List CellEndpoint := [
  ⟨3743017,4011892⟩,
  ⟨3742967,4011845⟩,
  ⟨3742917,4011799⟩,
  ⟨3742867,4011753⟩,
  ⟨3742817,4011707⟩,
  ⟨3742767,4011661⟩,
  ⟨3742717,4011614⟩,
  ⟨3742667,4011568⟩,
  ⟨3742617,4011522⟩,
  ⟨3742567,4011476⟩,
  ⟨3742517,4011429⟩,
  ⟨3742467,4011383⟩,
  ⟨3742417,4011337⟩,
  ⟨3742367,4011291⟩,
  ⟨3742318,4011245⟩,
  ⟨3742268,4011198⟩,
  ⟨3742218,4011152⟩,
  ⟨3742168,4011106⟩,
  ⟨3742118,4011060⟩,
  ⟨3742068,4011014⟩,
  ⟨3742018,4010968⟩,
  ⟨3741968,4010921⟩,
  ⟨3741918,4010875⟩,
  ⟨3741868,4010829⟩,
  ⟨3741818,4010783⟩,
  ⟨3741769,4010737⟩,
  ⟨3741719,4010691⟩,
  ⟨3741669,4010645⟩,
  ⟨3741619,4010598⟩,
  ⟨3741569,4010552⟩,
  ⟨3741519,4010506⟩,
  ⟨3741469,4010460⟩
]

theorem screenB570600Block10208_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10208 screenB570600Boundary10240 screenB570600Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10208 screenB570600Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09216_09280 : List CellEndpoint := screenB570600Rows09216_09248++screenB570600Rows09248_09280
theorem screenB570600Block09216_09280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary09280 screenB570600Rows09216_09280 :=
  screenB570600Block09216_09248.append screenB570600Block09248_09280

def screenB570600Rows09280_09344 : List CellEndpoint := screenB570600Rows09280_09312++screenB570600Rows09312_09344
theorem screenB570600Block09280_09344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09280 screenB570600Boundary09344 screenB570600Rows09280_09344 :=
  screenB570600Block09280_09312.append screenB570600Block09312_09344

def screenB570600Rows09216_09344 : List CellEndpoint := screenB570600Rows09216_09280++screenB570600Rows09280_09344
theorem screenB570600Block09216_09344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary09344 screenB570600Rows09216_09344 :=
  screenB570600Block09216_09280.append screenB570600Block09280_09344

def screenB570600Rows09344_09408 : List CellEndpoint := screenB570600Rows09344_09376++screenB570600Rows09376_09408
theorem screenB570600Block09344_09408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09344 screenB570600Boundary09408 screenB570600Rows09344_09408 :=
  screenB570600Block09344_09376.append screenB570600Block09376_09408

def screenB570600Rows09408_09472 : List CellEndpoint := screenB570600Rows09408_09440++screenB570600Rows09440_09472
theorem screenB570600Block09408_09472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09408 screenB570600Boundary09472 screenB570600Rows09408_09472 :=
  screenB570600Block09408_09440.append screenB570600Block09440_09472

def screenB570600Rows09344_09472 : List CellEndpoint := screenB570600Rows09344_09408++screenB570600Rows09408_09472
theorem screenB570600Block09344_09472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09344 screenB570600Boundary09472 screenB570600Rows09344_09472 :=
  screenB570600Block09344_09408.append screenB570600Block09408_09472

def screenB570600Rows09216_09472 : List CellEndpoint := screenB570600Rows09216_09344++screenB570600Rows09344_09472
theorem screenB570600Block09216_09472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary09472 screenB570600Rows09216_09472 :=
  screenB570600Block09216_09344.append screenB570600Block09344_09472

def screenB570600Rows09472_09536 : List CellEndpoint := screenB570600Rows09472_09504++screenB570600Rows09504_09536
theorem screenB570600Block09472_09536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09472 screenB570600Boundary09536 screenB570600Rows09472_09536 :=
  screenB570600Block09472_09504.append screenB570600Block09504_09536

def screenB570600Rows09536_09600 : List CellEndpoint := screenB570600Rows09536_09568++screenB570600Rows09568_09600
theorem screenB570600Block09536_09600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09536 screenB570600Boundary09600 screenB570600Rows09536_09600 :=
  screenB570600Block09536_09568.append screenB570600Block09568_09600

def screenB570600Rows09472_09600 : List CellEndpoint := screenB570600Rows09472_09536++screenB570600Rows09536_09600
theorem screenB570600Block09472_09600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09472 screenB570600Boundary09600 screenB570600Rows09472_09600 :=
  screenB570600Block09472_09536.append screenB570600Block09536_09600

def screenB570600Rows09600_09664 : List CellEndpoint := screenB570600Rows09600_09632++screenB570600Rows09632_09664
theorem screenB570600Block09600_09664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09600 screenB570600Boundary09664 screenB570600Rows09600_09664 :=
  screenB570600Block09600_09632.append screenB570600Block09632_09664

def screenB570600Rows09664_09728 : List CellEndpoint := screenB570600Rows09664_09696++screenB570600Rows09696_09728
theorem screenB570600Block09664_09728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09664 screenB570600Boundary09728 screenB570600Rows09664_09728 :=
  screenB570600Block09664_09696.append screenB570600Block09696_09728

def screenB570600Rows09600_09728 : List CellEndpoint := screenB570600Rows09600_09664++screenB570600Rows09664_09728
theorem screenB570600Block09600_09728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09600 screenB570600Boundary09728 screenB570600Rows09600_09728 :=
  screenB570600Block09600_09664.append screenB570600Block09664_09728

def screenB570600Rows09472_09728 : List CellEndpoint := screenB570600Rows09472_09600++screenB570600Rows09600_09728
theorem screenB570600Block09472_09728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09472 screenB570600Boundary09728 screenB570600Rows09472_09728 :=
  screenB570600Block09472_09600.append screenB570600Block09600_09728

def screenB570600Rows09216_09728 : List CellEndpoint := screenB570600Rows09216_09472++screenB570600Rows09472_09728
theorem screenB570600Block09216_09728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary09728 screenB570600Rows09216_09728 :=
  screenB570600Block09216_09472.append screenB570600Block09472_09728

def screenB570600Rows09728_09792 : List CellEndpoint := screenB570600Rows09728_09760++screenB570600Rows09760_09792
theorem screenB570600Block09728_09792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09728 screenB570600Boundary09792 screenB570600Rows09728_09792 :=
  screenB570600Block09728_09760.append screenB570600Block09760_09792

def screenB570600Rows09792_09856 : List CellEndpoint := screenB570600Rows09792_09824++screenB570600Rows09824_09856
theorem screenB570600Block09792_09856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09792 screenB570600Boundary09856 screenB570600Rows09792_09856 :=
  screenB570600Block09792_09824.append screenB570600Block09824_09856

def screenB570600Rows09728_09856 : List CellEndpoint := screenB570600Rows09728_09792++screenB570600Rows09792_09856
theorem screenB570600Block09728_09856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09728 screenB570600Boundary09856 screenB570600Rows09728_09856 :=
  screenB570600Block09728_09792.append screenB570600Block09792_09856

def screenB570600Rows09856_09920 : List CellEndpoint := screenB570600Rows09856_09888++screenB570600Rows09888_09920
theorem screenB570600Block09856_09920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09856 screenB570600Boundary09920 screenB570600Rows09856_09920 :=
  screenB570600Block09856_09888.append screenB570600Block09888_09920

def screenB570600Rows09920_09984 : List CellEndpoint := screenB570600Rows09920_09952++screenB570600Rows09952_09984
theorem screenB570600Block09920_09984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09920 screenB570600Boundary09984 screenB570600Rows09920_09984 :=
  screenB570600Block09920_09952.append screenB570600Block09952_09984

def screenB570600Rows09856_09984 : List CellEndpoint := screenB570600Rows09856_09920++screenB570600Rows09920_09984
theorem screenB570600Block09856_09984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09856 screenB570600Boundary09984 screenB570600Rows09856_09984 :=
  screenB570600Block09856_09920.append screenB570600Block09920_09984

def screenB570600Rows09728_09984 : List CellEndpoint := screenB570600Rows09728_09856++screenB570600Rows09856_09984
theorem screenB570600Block09728_09984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09728 screenB570600Boundary09984 screenB570600Rows09728_09984 :=
  screenB570600Block09728_09856.append screenB570600Block09856_09984

def screenB570600Rows09984_10048 : List CellEndpoint := screenB570600Rows09984_10016++screenB570600Rows10016_10048
theorem screenB570600Block09984_10048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09984 screenB570600Boundary10048 screenB570600Rows09984_10048 :=
  screenB570600Block09984_10016.append screenB570600Block10016_10048

def screenB570600Rows10048_10112 : List CellEndpoint := screenB570600Rows10048_10080++screenB570600Rows10080_10112
theorem screenB570600Block10048_10112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10048 screenB570600Boundary10112 screenB570600Rows10048_10112 :=
  screenB570600Block10048_10080.append screenB570600Block10080_10112

def screenB570600Rows09984_10112 : List CellEndpoint := screenB570600Rows09984_10048++screenB570600Rows10048_10112
theorem screenB570600Block09984_10112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09984 screenB570600Boundary10112 screenB570600Rows09984_10112 :=
  screenB570600Block09984_10048.append screenB570600Block10048_10112

def screenB570600Rows10112_10176 : List CellEndpoint := screenB570600Rows10112_10144++screenB570600Rows10144_10176
theorem screenB570600Block10112_10176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10112 screenB570600Boundary10176 screenB570600Rows10112_10176 :=
  screenB570600Block10112_10144.append screenB570600Block10144_10176

def screenB570600Rows10176_10240 : List CellEndpoint := screenB570600Rows10176_10208++screenB570600Rows10208_10240
theorem screenB570600Block10176_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10176 screenB570600Boundary10240 screenB570600Rows10176_10240 :=
  screenB570600Block10176_10208.append screenB570600Block10208_10240

def screenB570600Rows10112_10240 : List CellEndpoint := screenB570600Rows10112_10176++screenB570600Rows10176_10240
theorem screenB570600Block10112_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10112 screenB570600Boundary10240 screenB570600Rows10112_10240 :=
  screenB570600Block10112_10176.append screenB570600Block10176_10240

def screenB570600Rows09984_10240 : List CellEndpoint := screenB570600Rows09984_10112++screenB570600Rows10112_10240
theorem screenB570600Block09984_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09984 screenB570600Boundary10240 screenB570600Rows09984_10240 :=
  screenB570600Block09984_10112.append screenB570600Block10112_10240

def screenB570600Rows09728_10240 : List CellEndpoint := screenB570600Rows09728_09984++screenB570600Rows09984_10240
theorem screenB570600Block09728_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09728 screenB570600Boundary10240 screenB570600Rows09728_10240 :=
  screenB570600Block09728_09984.append screenB570600Block09984_10240

def screenB570600Rows09216_10240 : List CellEndpoint := screenB570600Rows09216_09728++screenB570600Rows09728_10240
theorem screenB570600Block09216_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09216 screenB570600Boundary10240 screenB570600Rows09216_10240 :=
  screenB570600Block09216_09728.append screenB570600Block09728_10240

end V8.RealModel.ScreenGrid
