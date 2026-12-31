import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows07168_07200 : List CellEndpoint := [
  ⟨3915692,4173303⟩,
  ⟨3915625,4173240⟩,
  ⟨3915557,4173176⟩,
  ⟨3915490,4173113⟩,
  ⟨3915422,4173049⟩,
  ⟨3915355,4172986⟩,
  ⟨3915288,4172922⟩,
  ⟨3915220,4172859⟩,
  ⟨3915153,4172795⟩,
  ⟨3915085,4172732⟩,
  ⟨3915018,4172668⟩,
  ⟨3914951,4172605⟩,
  ⟨3914883,4172541⟩,
  ⟨3914816,4172478⟩,
  ⟨3914749,4172414⟩,
  ⟨3914681,4172351⟩,
  ⟨3914614,4172288⟩,
  ⟨3914547,4172224⟩,
  ⟨3914479,4172161⟩,
  ⟨3914412,4172097⟩,
  ⟨3914345,4172034⟩,
  ⟨3914277,4171971⟩,
  ⟨3914210,4171907⟩,
  ⟨3914143,4171844⟩,
  ⟨3914076,4171781⟩,
  ⟨3914008,4171717⟩,
  ⟨3913941,4171654⟩,
  ⟨3913874,4171591⟩,
  ⟨3913807,4171527⟩,
  ⟨3913739,4171464⟩,
  ⟨3913672,4171401⟩,
  ⟨3913605,4171337⟩
]

theorem screenB564600Block07168_07200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary07200 screenB564600Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7168 screenB564600Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07200_07232 : List CellEndpoint := [
  ⟨3913538,4171274⟩,
  ⟨3913471,4171211⟩,
  ⟨3913403,4171147⟩,
  ⟨3913336,4171084⟩,
  ⟨3913269,4171021⟩,
  ⟨3913202,4170958⟩,
  ⟨3913135,4170894⟩,
  ⟨3913068,4170831⟩,
  ⟨3913000,4170768⟩,
  ⟨3912933,4170705⟩,
  ⟨3912866,4170642⟩,
  ⟨3912799,4170578⟩,
  ⟨3912732,4170515⟩,
  ⟨3912665,4170452⟩,
  ⟨3912598,4170389⟩,
  ⟨3912531,4170326⟩,
  ⟨3912464,4170262⟩,
  ⟨3912397,4170199⟩,
  ⟨3912329,4170136⟩,
  ⟨3912262,4170073⟩,
  ⟨3912195,4170010⟩,
  ⟨3912128,4169947⟩,
  ⟨3912061,4169884⟩,
  ⟨3911994,4169821⟩,
  ⟨3911927,4169757⟩,
  ⟨3911860,4169694⟩,
  ⟨3911793,4169631⟩,
  ⟨3911726,4169568⟩,
  ⟨3911659,4169505⟩,
  ⟨3911592,4169442⟩,
  ⟨3911525,4169379⟩,
  ⟨3911458,4169316⟩
]

theorem screenB564600Block07200_07232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07200 screenB564600Boundary07232 screenB564600Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7200 screenB564600Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07232_07264 : List CellEndpoint := [
  ⟨3911392,4169253⟩,
  ⟨3911325,4169190⟩,
  ⟨3911258,4169127⟩,
  ⟨3911191,4169064⟩,
  ⟨3911124,4169001⟩,
  ⟨3911057,4168938⟩,
  ⟨3910990,4168875⟩,
  ⟨3910923,4168812⟩,
  ⟨3910856,4168749⟩,
  ⟨3910789,4168686⟩,
  ⟨3910723,4168623⟩,
  ⟨3910656,4168560⟩,
  ⟨3910589,4168497⟩,
  ⟨3910522,4168434⟩,
  ⟨3910455,4168371⟩,
  ⟨3910388,4168308⟩,
  ⟨3910322,4168245⟩,
  ⟨3910255,4168182⟩,
  ⟨3910188,4168120⟩,
  ⟨3910121,4168057⟩,
  ⟨3910054,4167994⟩,
  ⟨3909988,4167931⟩,
  ⟨3909921,4167868⟩,
  ⟨3909854,4167805⟩,
  ⟨3909787,4167742⟩,
  ⟨3909721,4167679⟩,
  ⟨3909654,4167617⟩,
  ⟨3909587,4167554⟩,
  ⟨3909520,4167491⟩,
  ⟨3909454,4167428⟩,
  ⟨3909387,4167365⟩,
  ⟨3909320,4167303⟩
]

theorem screenB564600Block07232_07264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07232 screenB564600Boundary07264 screenB564600Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7232 screenB564600Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07264_07296 : List CellEndpoint := [
  ⟨3909254,4167240⟩,
  ⟨3909187,4167177⟩,
  ⟨3909120,4167114⟩,
  ⟨3909054,4167051⟩,
  ⟨3908987,4166989⟩,
  ⟨3908920,4166926⟩,
  ⟨3908854,4166863⟩,
  ⟨3908787,4166800⟩,
  ⟨3908720,4166738⟩,
  ⟨3908654,4166675⟩,
  ⟨3908587,4166612⟩,
  ⟨3908520,4166550⟩,
  ⟨3908454,4166487⟩,
  ⟨3908387,4166424⟩,
  ⟨3908321,4166362⟩,
  ⟨3908254,4166299⟩,
  ⟨3908188,4166236⟩,
  ⟨3908121,4166174⟩,
  ⟨3908054,4166111⟩,
  ⟨3907988,4166048⟩,
  ⟨3907921,4165986⟩,
  ⟨3907855,4165923⟩,
  ⟨3907788,4165860⟩,
  ⟨3907722,4165798⟩,
  ⟨3907655,4165735⟩,
  ⟨3907589,4165673⟩,
  ⟨3907522,4165610⟩,
  ⟨3907456,4165547⟩,
  ⟨3907389,4165485⟩,
  ⟨3907323,4165422⟩,
  ⟨3907257,4165360⟩,
  ⟨3907190,4165297⟩
]

theorem screenB564600Block07264_07296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07264 screenB564600Boundary07296 screenB564600Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7264 screenB564600Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07296_07328 : List CellEndpoint := [
  ⟨3907124,4165235⟩,
  ⟨3907057,4165172⟩,
  ⟨3906991,4165110⟩,
  ⟨3906924,4165047⟩,
  ⟨3906858,4164985⟩,
  ⟨3906792,4164922⟩,
  ⟨3906725,4164860⟩,
  ⟨3906659,4164797⟩,
  ⟨3906593,4164735⟩,
  ⟨3906526,4164672⟩,
  ⟨3906460,4164610⟩,
  ⟨3906393,4164547⟩,
  ⟨3906327,4164485⟩,
  ⟨3906261,4164422⟩,
  ⟨3906194,4164360⟩,
  ⟨3906128,4164297⟩,
  ⟨3906062,4164235⟩,
  ⟨3905996,4164173⟩,
  ⟨3905929,4164110⟩,
  ⟨3905863,4164048⟩,
  ⟨3905797,4163985⟩,
  ⟨3905730,4163923⟩,
  ⟨3905664,4163861⟩,
  ⟨3905598,4163798⟩,
  ⟨3905532,4163736⟩,
  ⟨3905465,4163674⟩,
  ⟨3905399,4163611⟩,
  ⟨3905333,4163549⟩,
  ⟨3905267,4163487⟩,
  ⟨3905201,4163424⟩,
  ⟨3905134,4163362⟩,
  ⟨3905068,4163300⟩
]

theorem screenB564600Block07296_07328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07296 screenB564600Boundary07328 screenB564600Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7296 screenB564600Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07328_07360 : List CellEndpoint := [
  ⟨3905002,4163237⟩,
  ⟨3904936,4163175⟩,
  ⟨3904870,4163113⟩,
  ⟨3904804,4163051⟩,
  ⟨3904737,4162988⟩,
  ⟨3904671,4162926⟩,
  ⟨3904605,4162864⟩,
  ⟨3904539,4162802⟩,
  ⟨3904473,4162739⟩,
  ⟨3904407,4162677⟩,
  ⟨3904341,4162615⟩,
  ⟨3904275,4162553⟩,
  ⟨3904208,4162490⟩,
  ⟨3904142,4162428⟩,
  ⟨3904076,4162366⟩,
  ⟨3904010,4162304⟩,
  ⟨3903944,4162242⟩,
  ⟨3903878,4162180⟩,
  ⟨3903812,4162117⟩,
  ⟨3903746,4162055⟩,
  ⟨3903680,4161993⟩,
  ⟨3903614,4161931⟩,
  ⟨3903548,4161869⟩,
  ⟨3903482,4161807⟩,
  ⟨3903416,4161745⟩,
  ⟨3903350,4161682⟩,
  ⟨3903284,4161620⟩,
  ⟨3903218,4161558⟩,
  ⟨3903152,4161496⟩,
  ⟨3903086,4161434⟩,
  ⟨3903020,4161372⟩,
  ⟨3902954,4161310⟩
]

theorem screenB564600Block07328_07360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07328 screenB564600Boundary07360 screenB564600Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7328 screenB564600Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07360_07392 : List CellEndpoint := [
  ⟨3902888,4161248⟩,
  ⟨3902822,4161186⟩,
  ⟨3902757,4161124⟩,
  ⟨3902691,4161062⟩,
  ⟨3902625,4161000⟩,
  ⟨3902559,4160938⟩,
  ⟨3902493,4160876⟩,
  ⟨3902427,4160814⟩,
  ⟨3902361,4160752⟩,
  ⟨3902295,4160690⟩,
  ⟨3902230,4160628⟩,
  ⟨3902164,4160566⟩,
  ⟨3902098,4160504⟩,
  ⟨3902032,4160442⟩,
  ⟨3901966,4160380⟩,
  ⟨3901900,4160318⟩,
  ⟨3901835,4160256⟩,
  ⟨3901769,4160194⟩,
  ⟨3901703,4160132⟩,
  ⟨3901637,4160070⟩,
  ⟨3901571,4160009⟩,
  ⟨3901506,4159947⟩,
  ⟨3901440,4159885⟩,
  ⟨3901374,4159823⟩,
  ⟨3901308,4159761⟩,
  ⟨3901243,4159699⟩,
  ⟨3901177,4159637⟩,
  ⟨3901111,4159575⟩,
  ⟨3901045,4159514⟩,
  ⟨3900980,4159452⟩,
  ⟨3900914,4159390⟩,
  ⟨3900848,4159328⟩
]

theorem screenB564600Block07360_07392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07360 screenB564600Boundary07392 screenB564600Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7360 screenB564600Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07392_07424 : List CellEndpoint := [
  ⟨3900783,4159266⟩,
  ⟨3900717,4159205⟩,
  ⟨3900651,4159143⟩,
  ⟨3900586,4159081⟩,
  ⟨3900520,4159019⟩,
  ⟨3900454,4158957⟩,
  ⟨3900389,4158896⟩,
  ⟨3900323,4158834⟩,
  ⟨3900258,4158772⟩,
  ⟨3900192,4158710⟩,
  ⟨3900126,4158649⟩,
  ⟨3900061,4158587⟩,
  ⟨3899995,4158525⟩,
  ⟨3899930,4158463⟩,
  ⟨3899864,4158402⟩,
  ⟨3899798,4158340⟩,
  ⟨3899733,4158278⟩,
  ⟨3899667,4158217⟩,
  ⟨3899602,4158155⟩,
  ⟨3899536,4158093⟩,
  ⟨3899471,4158032⟩,
  ⟨3899405,4157970⟩,
  ⟨3899340,4157908⟩,
  ⟨3899274,4157847⟩,
  ⟨3899209,4157785⟩,
  ⟨3899143,4157724⟩,
  ⟨3899078,4157662⟩,
  ⟨3899012,4157600⟩,
  ⟨3898947,4157539⟩,
  ⟨3898881,4157477⟩,
  ⟨3898816,4157416⟩,
  ⟨3898750,4157354⟩
]

theorem screenB564600Block07392_07424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07392 screenB564600Boundary07424 screenB564600Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7392 screenB564600Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07424_07456 : List CellEndpoint := [
  ⟨3898685,4157292⟩,
  ⟨3898619,4157231⟩,
  ⟨3898554,4157169⟩,
  ⟨3898489,4157108⟩,
  ⟨3898423,4157046⟩,
  ⟨3898358,4156985⟩,
  ⟨3898292,4156923⟩,
  ⟨3898227,4156862⟩,
  ⟨3898162,4156800⟩,
  ⟨3898096,4156739⟩,
  ⟨3898031,4156677⟩,
  ⟨3897966,4156616⟩,
  ⟨3897900,4156554⟩,
  ⟨3897835,4156493⟩,
  ⟨3897770,4156431⟩,
  ⟨3897704,4156370⟩,
  ⟨3897639,4156308⟩,
  ⟨3897574,4156247⟩,
  ⟨3897508,4156185⟩,
  ⟨3897443,4156124⟩,
  ⟨3897378,4156063⟩,
  ⟨3897312,4156001⟩,
  ⟨3897247,4155940⟩,
  ⟨3897182,4155878⟩,
  ⟨3897117,4155817⟩,
  ⟨3897051,4155756⟩,
  ⟨3896986,4155694⟩,
  ⟨3896921,4155633⟩,
  ⟨3896856,4155571⟩,
  ⟨3896791,4155510⟩,
  ⟨3896725,4155449⟩,
  ⟨3896660,4155387⟩
]

theorem screenB564600Block07424_07456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07424 screenB564600Boundary07456 screenB564600Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7424 screenB564600Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07456_07488 : List CellEndpoint := [
  ⟨3896595,4155326⟩,
  ⟨3896530,4155265⟩,
  ⟨3896465,4155203⟩,
  ⟨3896399,4155142⟩,
  ⟨3896334,4155081⟩,
  ⟨3896269,4155020⟩,
  ⟨3896204,4154958⟩,
  ⟨3896139,4154897⟩,
  ⟨3896074,4154836⟩,
  ⟨3896009,4154774⟩,
  ⟨3895943,4154713⟩,
  ⟨3895878,4154652⟩,
  ⟨3895813,4154591⟩,
  ⟨3895748,4154529⟩,
  ⟨3895683,4154468⟩,
  ⟨3895618,4154407⟩,
  ⟨3895553,4154346⟩,
  ⟨3895488,4154285⟩,
  ⟨3895423,4154223⟩,
  ⟨3895358,4154162⟩,
  ⟨3895293,4154101⟩,
  ⟨3895228,4154040⟩,
  ⟨3895163,4153979⟩,
  ⟨3895098,4153918⟩,
  ⟨3895033,4153856⟩,
  ⟨3894968,4153795⟩,
  ⟨3894903,4153734⟩,
  ⟨3894838,4153673⟩,
  ⟨3894773,4153612⟩,
  ⟨3894708,4153551⟩,
  ⟨3894643,4153490⟩,
  ⟨3894578,4153428⟩
]

theorem screenB564600Block07456_07488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07456 screenB564600Boundary07488 screenB564600Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7456 screenB564600Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07488_07520 : List CellEndpoint := [
  ⟨3894513,4153367⟩,
  ⟨3894448,4153306⟩,
  ⟨3894383,4153245⟩,
  ⟨3894318,4153184⟩,
  ⟨3894253,4153123⟩,
  ⟨3894188,4153062⟩,
  ⟨3894123,4153001⟩,
  ⟨3894058,4152940⟩,
  ⟨3893993,4152879⟩,
  ⟨3893929,4152818⟩,
  ⟨3893864,4152757⟩,
  ⟨3893799,4152696⟩,
  ⟨3893734,4152635⟩,
  ⟨3893669,4152574⟩,
  ⟨3893604,4152513⟩,
  ⟨3893539,4152452⟩,
  ⟨3893475,4152391⟩,
  ⟨3893410,4152330⟩,
  ⟨3893345,4152269⟩,
  ⟨3893280,4152208⟩,
  ⟨3893215,4152147⟩,
  ⟨3893151,4152086⟩,
  ⟨3893086,4152025⟩,
  ⟨3893021,4151964⟩,
  ⟨3892956,4151903⟩,
  ⟨3892891,4151842⟩,
  ⟨3892827,4151781⟩,
  ⟨3892762,4151721⟩,
  ⟨3892697,4151660⟩,
  ⟨3892633,4151599⟩,
  ⟨3892568,4151538⟩,
  ⟨3892503,4151477⟩
]

theorem screenB564600Block07488_07520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07488 screenB564600Boundary07520 screenB564600Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7488 screenB564600Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07520_07552 : List CellEndpoint := [
  ⟨3892438,4151416⟩,
  ⟨3892374,4151355⟩,
  ⟨3892309,4151295⟩,
  ⟨3892244,4151234⟩,
  ⟨3892180,4151173⟩,
  ⟨3892115,4151112⟩,
  ⟨3892050,4151051⟩,
  ⟨3891986,4150990⟩,
  ⟨3891921,4150930⟩,
  ⟨3891856,4150869⟩,
  ⟨3891792,4150808⟩,
  ⟨3891727,4150747⟩,
  ⟨3891662,4150686⟩,
  ⟨3891598,4150626⟩,
  ⟨3891533,4150565⟩,
  ⟨3891469,4150504⟩,
  ⟨3891404,4150443⟩,
  ⟨3891339,4150383⟩,
  ⟨3891275,4150322⟩,
  ⟨3891210,4150261⟩,
  ⟨3891146,4150201⟩,
  ⟨3891081,4150140⟩,
  ⟨3891017,4150079⟩,
  ⟨3890952,4150018⟩,
  ⟨3890887,4149958⟩,
  ⟨3890823,4149897⟩,
  ⟨3890758,4149836⟩,
  ⟨3890694,4149776⟩,
  ⟨3890629,4149715⟩,
  ⟨3890565,4149654⟩,
  ⟨3890500,4149594⟩,
  ⟨3890436,4149533⟩
]

theorem screenB564600Block07520_07552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07520 screenB564600Boundary07552 screenB564600Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7520 screenB564600Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07552_07584 : List CellEndpoint := [
  ⟨3890371,4149472⟩,
  ⟨3890307,4149412⟩,
  ⟨3890242,4149351⟩,
  ⟨3890178,4149291⟩,
  ⟨3890114,4149230⟩,
  ⟨3890049,4149169⟩,
  ⟨3889985,4149109⟩,
  ⟨3889920,4149048⟩,
  ⟨3889856,4148988⟩,
  ⟨3889791,4148927⟩,
  ⟨3889727,4148867⟩,
  ⟨3889663,4148806⟩,
  ⟨3889598,4148745⟩,
  ⟨3889534,4148685⟩,
  ⟨3889470,4148624⟩,
  ⟨3889405,4148564⟩,
  ⟨3889341,4148503⟩,
  ⟨3889276,4148443⟩,
  ⟨3889212,4148382⟩,
  ⟨3889148,4148322⟩,
  ⟨3889083,4148261⟩,
  ⟨3889019,4148201⟩,
  ⟨3888955,4148140⟩,
  ⟨3888891,4148080⟩,
  ⟨3888826,4148020⟩,
  ⟨3888762,4147959⟩,
  ⟨3888698,4147899⟩,
  ⟨3888633,4147838⟩,
  ⟨3888569,4147778⟩,
  ⟨3888505,4147717⟩,
  ⟨3888441,4147657⟩,
  ⟨3888376,4147597⟩
]

theorem screenB564600Block07552_07584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07552 screenB564600Boundary07584 screenB564600Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7552 screenB564600Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07584_07616 : List CellEndpoint := [
  ⟨3888312,4147536⟩,
  ⟨3888248,4147476⟩,
  ⟨3888184,4147415⟩,
  ⟨3888119,4147355⟩,
  ⟨3888055,4147295⟩,
  ⟨3887991,4147234⟩,
  ⟨3887927,4147174⟩,
  ⟨3887863,4147114⟩,
  ⟨3887799,4147053⟩,
  ⟨3887734,4146993⟩,
  ⟨3887670,4146933⟩,
  ⟨3887606,4146872⟩,
  ⟨3887542,4146812⟩,
  ⟨3887478,4146752⟩,
  ⟨3887414,4146691⟩,
  ⟨3887349,4146631⟩,
  ⟨3887285,4146571⟩,
  ⟨3887221,4146510⟩,
  ⟨3887157,4146450⟩,
  ⟨3887093,4146390⟩,
  ⟨3887029,4146330⟩,
  ⟨3886965,4146269⟩,
  ⟨3886901,4146209⟩,
  ⟨3886837,4146149⟩,
  ⟨3886773,4146089⟩,
  ⟨3886709,4146029⟩,
  ⟨3886645,4145968⟩,
  ⟨3886580,4145908⟩,
  ⟨3886516,4145848⟩,
  ⟨3886452,4145788⟩,
  ⟨3886388,4145728⟩,
  ⟨3886324,4145667⟩
]

theorem screenB564600Block07584_07616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07584 screenB564600Boundary07616 screenB564600Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7584 screenB564600Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07616_07648 : List CellEndpoint := [
  ⟨3886260,4145607⟩,
  ⟨3886196,4145547⟩,
  ⟨3886132,4145487⟩,
  ⟨3886068,4145427⟩,
  ⟨3886004,4145367⟩,
  ⟨3885940,4145306⟩,
  ⟨3885877,4145246⟩,
  ⟨3885813,4145186⟩,
  ⟨3885749,4145126⟩,
  ⟨3885685,4145066⟩,
  ⟨3885621,4145006⟩,
  ⟨3885557,4144946⟩,
  ⟨3885493,4144886⟩,
  ⟨3885429,4144826⟩,
  ⟨3885365,4144766⟩,
  ⟨3885301,4144705⟩,
  ⟨3885237,4144645⟩,
  ⟨3885173,4144585⟩,
  ⟨3885110,4144525⟩,
  ⟨3885046,4144465⟩,
  ⟨3884982,4144405⟩,
  ⟨3884918,4144345⟩,
  ⟨3884854,4144285⟩,
  ⟨3884790,4144225⟩,
  ⟨3884726,4144165⟩,
  ⟨3884663,4144105⟩,
  ⟨3884599,4144045⟩,
  ⟨3884535,4143985⟩,
  ⟨3884471,4143925⟩,
  ⟨3884407,4143865⟩,
  ⟨3884344,4143805⟩,
  ⟨3884280,4143745⟩
]

theorem screenB564600Block07616_07648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07616 screenB564600Boundary07648 screenB564600Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7616 screenB564600Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07648_07680 : List CellEndpoint := [
  ⟨3884216,4143685⟩,
  ⟨3884152,4143626⟩,
  ⟨3884089,4143566⟩,
  ⟨3884025,4143506⟩,
  ⟨3883961,4143446⟩,
  ⟨3883897,4143386⟩,
  ⟨3883834,4143326⟩,
  ⟨3883770,4143266⟩,
  ⟨3883706,4143206⟩,
  ⟨3883642,4143146⟩,
  ⟨3883579,4143086⟩,
  ⟨3883515,4143027⟩,
  ⟨3883451,4142967⟩,
  ⟨3883388,4142907⟩,
  ⟨3883324,4142847⟩,
  ⟨3883260,4142787⟩,
  ⟨3883197,4142727⟩,
  ⟨3883133,4142667⟩,
  ⟨3883069,4142608⟩,
  ⟨3883006,4142548⟩,
  ⟨3882942,4142488⟩,
  ⟨3882878,4142428⟩,
  ⟨3882815,4142368⟩,
  ⟨3882751,4142309⟩,
  ⟨3882688,4142249⟩,
  ⟨3882624,4142189⟩,
  ⟨3882560,4142129⟩,
  ⟨3882497,4142070⟩,
  ⟨3882433,4142010⟩,
  ⟨3882370,4141950⟩,
  ⟨3882306,4141890⟩,
  ⟨3882243,4141831⟩
]

theorem screenB564600Block07648_07680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07648 screenB564600Boundary07680 screenB564600Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7648 screenB564600Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07680_07712 : List CellEndpoint := [
  ⟨3882179,4141771⟩,
  ⟨3882115,4141711⟩,
  ⟨3882052,4141652⟩,
  ⟨3881988,4141592⟩,
  ⟨3881925,4141532⟩,
  ⟨3881861,4141472⟩,
  ⟨3881798,4141413⟩,
  ⟨3881734,4141353⟩,
  ⟨3881671,4141293⟩,
  ⟨3881607,4141234⟩,
  ⟨3881544,4141174⟩,
  ⟨3881481,4141114⟩,
  ⟨3881417,4141055⟩,
  ⟨3881354,4140995⟩,
  ⟨3881290,4140936⟩,
  ⟨3881227,4140876⟩,
  ⟨3881163,4140816⟩,
  ⟨3881100,4140757⟩,
  ⟨3881036,4140697⟩,
  ⟨3880973,4140638⟩,
  ⟨3880910,4140578⟩,
  ⟨3880846,4140518⟩,
  ⟨3880783,4140459⟩,
  ⟨3880719,4140399⟩,
  ⟨3880656,4140340⟩,
  ⟨3880593,4140280⟩,
  ⟨3880529,4140221⟩,
  ⟨3880466,4140161⟩,
  ⟨3880403,4140102⟩,
  ⟨3880339,4140042⟩,
  ⟨3880276,4139983⟩,
  ⟨3880213,4139923⟩
]

theorem screenB564600Block07680_07712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07680 screenB564600Boundary07712 screenB564600Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7680 screenB564600Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07712_07744 : List CellEndpoint := [
  ⟨3880149,4139864⟩,
  ⟨3880086,4139804⟩,
  ⟨3880023,4139745⟩,
  ⟨3879959,4139685⟩,
  ⟨3879896,4139626⟩,
  ⟨3879833,4139566⟩,
  ⟨3879770,4139507⟩,
  ⟨3879706,4139447⟩,
  ⟨3879643,4139388⟩,
  ⟨3879580,4139328⟩,
  ⟨3879517,4139269⟩,
  ⟨3879453,4139210⟩,
  ⟨3879390,4139150⟩,
  ⟨3879327,4139091⟩,
  ⟨3879264,4139031⟩,
  ⟨3879200,4138972⟩,
  ⟨3879137,4138913⟩,
  ⟨3879074,4138853⟩,
  ⟨3879011,4138794⟩,
  ⟨3878948,4138735⟩,
  ⟨3878885,4138675⟩,
  ⟨3878821,4138616⟩,
  ⟨3878758,4138556⟩,
  ⟨3878695,4138497⟩,
  ⟨3878632,4138438⟩,
  ⟨3878569,4138378⟩,
  ⟨3878506,4138319⟩,
  ⟨3878443,4138260⟩,
  ⟨3878379,4138201⟩,
  ⟨3878316,4138141⟩,
  ⟨3878253,4138082⟩,
  ⟨3878190,4138023⟩
]

theorem screenB564600Block07712_07744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07712 screenB564600Boundary07744 screenB564600Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7712 screenB564600Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07744_07776 : List CellEndpoint := [
  ⟨3878127,4137963⟩,
  ⟨3878064,4137904⟩,
  ⟨3878001,4137845⟩,
  ⟨3877938,4137786⟩,
  ⟨3877875,4137726⟩,
  ⟨3877812,4137667⟩,
  ⟨3877749,4137608⟩,
  ⟨3877686,4137549⟩,
  ⟨3877623,4137489⟩,
  ⟨3877559,4137430⟩,
  ⟨3877496,4137371⟩,
  ⟨3877433,4137312⟩,
  ⟨3877370,4137253⟩,
  ⟨3877307,4137193⟩,
  ⟨3877244,4137134⟩,
  ⟨3877181,4137075⟩,
  ⟨3877118,4137016⟩,
  ⟨3877056,4136957⟩,
  ⟨3876993,4136898⟩,
  ⟨3876930,4136838⟩,
  ⟨3876867,4136779⟩,
  ⟨3876804,4136720⟩,
  ⟨3876741,4136661⟩,
  ⟨3876678,4136602⟩,
  ⟨3876615,4136543⟩,
  ⟨3876552,4136484⟩,
  ⟨3876489,4136425⟩,
  ⟨3876426,4136366⟩,
  ⟨3876363,4136306⟩,
  ⟨3876300,4136247⟩,
  ⟨3876238,4136188⟩,
  ⟨3876175,4136129⟩
]

theorem screenB564600Block07744_07776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07744 screenB564600Boundary07776 screenB564600Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7744 screenB564600Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07776_07808 : List CellEndpoint := [
  ⟨3876112,4136070⟩,
  ⟨3876049,4136011⟩,
  ⟨3875986,4135952⟩,
  ⟨3875923,4135893⟩,
  ⟨3875860,4135834⟩,
  ⟨3875798,4135775⟩,
  ⟨3875735,4135716⟩,
  ⟨3875672,4135657⟩,
  ⟨3875609,4135598⟩,
  ⟨3875546,4135539⟩,
  ⟨3875483,4135480⟩,
  ⟨3875421,4135421⟩,
  ⟨3875358,4135362⟩,
  ⟨3875295,4135303⟩,
  ⟨3875232,4135244⟩,
  ⟨3875170,4135185⟩,
  ⟨3875107,4135126⟩,
  ⟨3875044,4135067⟩,
  ⟨3874981,4135008⟩,
  ⟨3874919,4134949⟩,
  ⟨3874856,4134891⟩,
  ⟨3874793,4134832⟩,
  ⟨3874730,4134773⟩,
  ⟨3874668,4134714⟩,
  ⟨3874605,4134655⟩,
  ⟨3874542,4134596⟩,
  ⟨3874480,4134537⟩,
  ⟨3874417,4134478⟩,
  ⟨3874354,4134419⟩,
  ⟨3874292,4134361⟩,
  ⟨3874229,4134302⟩,
  ⟨3874166,4134243⟩
]

theorem screenB564600Block07776_07808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07776 screenB564600Boundary07808 screenB564600Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7776 screenB564600Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07808_07840 : List CellEndpoint := [
  ⟨3874104,4134184⟩,
  ⟨3874041,4134125⟩,
  ⟨3873978,4134066⟩,
  ⟨3873916,4134008⟩,
  ⟨3873853,4133949⟩,
  ⟨3873791,4133890⟩,
  ⟨3873728,4133831⟩,
  ⟨3873665,4133772⟩,
  ⟨3873603,4133714⟩,
  ⟨3873540,4133655⟩,
  ⟨3873478,4133596⟩,
  ⟨3873415,4133537⟩,
  ⟨3873353,4133478⟩,
  ⟨3873290,4133420⟩,
  ⟨3873227,4133361⟩,
  ⟨3873165,4133302⟩,
  ⟨3873102,4133244⟩,
  ⟨3873040,4133185⟩,
  ⟨3872977,4133126⟩,
  ⟨3872915,4133067⟩,
  ⟨3872852,4133009⟩,
  ⟨3872790,4132950⟩,
  ⟨3872727,4132891⟩,
  ⟨3872665,4132833⟩,
  ⟨3872602,4132774⟩,
  ⟨3872540,4132715⟩,
  ⟨3872477,4132657⟩,
  ⟨3872415,4132598⟩,
  ⟨3872352,4132539⟩,
  ⟨3872290,4132481⟩,
  ⟨3872228,4132422⟩,
  ⟨3872165,4132363⟩
]

theorem screenB564600Block07808_07840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07808 screenB564600Boundary07840 screenB564600Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7808 screenB564600Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07840_07872 : List CellEndpoint := [
  ⟨3872103,4132305⟩,
  ⟨3872040,4132246⟩,
  ⟨3871978,4132188⟩,
  ⟨3871915,4132129⟩,
  ⟨3871853,4132070⟩,
  ⟨3871791,4132012⟩,
  ⟨3871728,4131953⟩,
  ⟨3871666,4131895⟩,
  ⟨3871604,4131836⟩,
  ⟨3871541,4131777⟩,
  ⟨3871479,4131719⟩,
  ⟨3871416,4131660⟩,
  ⟨3871354,4131602⟩,
  ⟨3871292,4131543⟩,
  ⟨3871229,4131485⟩,
  ⟨3871167,4131426⟩,
  ⟨3871105,4131368⟩,
  ⟨3871042,4131309⟩,
  ⟨3870980,4131251⟩,
  ⟨3870918,4131192⟩,
  ⟨3870856,4131134⟩,
  ⟨3870793,4131075⟩,
  ⟨3870731,4131017⟩,
  ⟨3870669,4130958⟩,
  ⟨3870606,4130900⟩,
  ⟨3870544,4130841⟩,
  ⟨3870482,4130783⟩,
  ⟨3870420,4130725⟩,
  ⟨3870357,4130666⟩,
  ⟨3870295,4130608⟩,
  ⟨3870233,4130549⟩,
  ⟨3870171,4130491⟩
]

theorem screenB564600Block07840_07872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07840 screenB564600Boundary07872 screenB564600Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7840 screenB564600Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07872_07904 : List CellEndpoint := [
  ⟨3870109,4130432⟩,
  ⟨3870046,4130374⟩,
  ⟨3869984,4130316⟩,
  ⟨3869922,4130257⟩,
  ⟨3869860,4130199⟩,
  ⟨3869798,4130140⟩,
  ⟨3869736,4130082⟩,
  ⟨3869673,4130024⟩,
  ⟨3869611,4129965⟩,
  ⟨3869549,4129907⟩,
  ⟨3869487,4129849⟩,
  ⟨3869425,4129790⟩,
  ⟨3869363,4129732⟩,
  ⟨3869301,4129674⟩,
  ⟨3869238,4129615⟩,
  ⟨3869176,4129557⟩,
  ⟨3869114,4129499⟩,
  ⟨3869052,4129440⟩,
  ⟨3868990,4129382⟩,
  ⟨3868928,4129324⟩,
  ⟨3868866,4129266⟩,
  ⟨3868804,4129207⟩,
  ⟨3868742,4129149⟩,
  ⟨3868680,4129091⟩,
  ⟨3868618,4129033⟩,
  ⟨3868556,4128974⟩,
  ⟨3868494,4128916⟩,
  ⟨3868432,4128858⟩,
  ⟨3868370,4128800⟩,
  ⟨3868308,4128741⟩,
  ⟨3868246,4128683⟩,
  ⟨3868184,4128625⟩
]

theorem screenB564600Block07872_07904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07872 screenB564600Boundary07904 screenB564600Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7872 screenB564600Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07904_07936 : List CellEndpoint := [
  ⟨3868122,4128567⟩,
  ⟨3868060,4128509⟩,
  ⟨3867998,4128450⟩,
  ⟨3867936,4128392⟩,
  ⟨3867874,4128334⟩,
  ⟨3867812,4128276⟩,
  ⟨3867750,4128218⟩,
  ⟨3867688,4128160⟩,
  ⟨3867626,4128102⟩,
  ⟨3867564,4128043⟩,
  ⟨3867502,4127985⟩,
  ⟨3867440,4127927⟩,
  ⟨3867378,4127869⟩,
  ⟨3867316,4127811⟩,
  ⟨3867254,4127753⟩,
  ⟨3867193,4127695⟩,
  ⟨3867131,4127637⟩,
  ⟨3867069,4127579⟩,
  ⟨3867007,4127520⟩,
  ⟨3866945,4127462⟩,
  ⟨3866883,4127404⟩,
  ⟨3866821,4127346⟩,
  ⟨3866760,4127288⟩,
  ⟨3866698,4127230⟩,
  ⟨3866636,4127172⟩,
  ⟨3866574,4127114⟩,
  ⟨3866512,4127056⟩,
  ⟨3866450,4126998⟩,
  ⟨3866389,4126940⟩,
  ⟨3866327,4126882⟩,
  ⟨3866265,4126824⟩,
  ⟨3866203,4126766⟩
]

theorem screenB564600Block07904_07936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07904 screenB564600Boundary07936 screenB564600Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7904 screenB564600Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07936_07968 : List CellEndpoint := [
  ⟨3866141,4126708⟩,
  ⟨3866080,4126650⟩,
  ⟨3866018,4126592⟩,
  ⟨3865956,4126534⟩,
  ⟨3865894,4126476⟩,
  ⟨3865833,4126418⟩,
  ⟨3865771,4126360⟩,
  ⟨3865709,4126302⟩,
  ⟨3865648,4126244⟩,
  ⟨3865586,4126187⟩,
  ⟨3865524,4126129⟩,
  ⟨3865462,4126071⟩,
  ⟨3865401,4126013⟩,
  ⟨3865339,4125955⟩,
  ⟨3865277,4125897⟩,
  ⟨3865216,4125839⟩,
  ⟨3865154,4125781⟩,
  ⟨3865092,4125723⟩,
  ⟨3865031,4125666⟩,
  ⟨3864969,4125608⟩,
  ⟨3864907,4125550⟩,
  ⟨3864846,4125492⟩,
  ⟨3864784,4125434⟩,
  ⟨3864722,4125376⟩,
  ⟨3864661,4125318⟩,
  ⟨3864599,4125261⟩,
  ⟨3864538,4125203⟩,
  ⟨3864476,4125145⟩,
  ⟨3864414,4125087⟩,
  ⟨3864353,4125029⟩,
  ⟨3864291,4124972⟩,
  ⟨3864230,4124914⟩
]

theorem screenB564600Block07936_07968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07936 screenB564600Boundary07968 screenB564600Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7936 screenB564600Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07968_08000 : List CellEndpoint := [
  ⟨3864168,4124856⟩,
  ⟨3864107,4124798⟩,
  ⟨3864045,4124741⟩,
  ⟨3863983,4124683⟩,
  ⟨3863922,4124625⟩,
  ⟨3863860,4124567⟩,
  ⟨3863799,4124510⟩,
  ⟨3863737,4124452⟩,
  ⟨3863676,4124394⟩,
  ⟨3863614,4124336⟩,
  ⟨3863553,4124279⟩,
  ⟨3863491,4124221⟩,
  ⟨3863430,4124163⟩,
  ⟨3863368,4124106⟩,
  ⟨3863307,4124048⟩,
  ⟨3863245,4123990⟩,
  ⟨3863184,4123933⟩,
  ⟨3863123,4123875⟩,
  ⟨3863061,4123817⟩,
  ⟨3863000,4123760⟩,
  ⟨3862938,4123702⟩,
  ⟨3862877,4123644⟩,
  ⟨3862815,4123587⟩,
  ⟨3862754,4123529⟩,
  ⟨3862693,4123471⟩,
  ⟨3862631,4123414⟩,
  ⟨3862570,4123356⟩,
  ⟨3862508,4123299⟩,
  ⟨3862447,4123241⟩,
  ⟨3862386,4123183⟩,
  ⟨3862324,4123126⟩,
  ⟨3862263,4123068⟩
]

theorem screenB564600Block07968_08000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07968 screenB564600Boundary08000 screenB564600Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7968 screenB564600Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08000_08032 : List CellEndpoint := [
  ⟨3862202,4123011⟩,
  ⟨3862140,4122953⟩,
  ⟨3862079,4122896⟩,
  ⟨3862018,4122838⟩,
  ⟨3861956,4122781⟩,
  ⟨3861895,4122723⟩,
  ⟨3861834,4122665⟩,
  ⟨3861772,4122608⟩,
  ⟨3861711,4122550⟩,
  ⟨3861650,4122493⟩,
  ⟨3861588,4122435⟩,
  ⟨3861527,4122378⟩,
  ⟨3861466,4122320⟩,
  ⟨3861405,4122263⟩,
  ⟨3861343,4122205⟩,
  ⟨3861282,4122148⟩,
  ⟨3861221,4122091⟩,
  ⟨3861160,4122033⟩,
  ⟨3861098,4121976⟩,
  ⟨3861037,4121918⟩,
  ⟨3860976,4121861⟩,
  ⟨3860915,4121803⟩,
  ⟨3860854,4121746⟩,
  ⟨3860792,4121688⟩,
  ⟨3860731,4121631⟩,
  ⟨3860670,4121574⟩,
  ⟨3860609,4121516⟩,
  ⟨3860548,4121459⟩,
  ⟨3860486,4121401⟩,
  ⟨3860425,4121344⟩,
  ⟨3860364,4121287⟩,
  ⟨3860303,4121229⟩
]

theorem screenB564600Block08000_08032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08000 screenB564600Boundary08032 screenB564600Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8000 screenB564600Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08032_08064 : List CellEndpoint := [
  ⟨3860242,4121172⟩,
  ⟨3860181,4121115⟩,
  ⟨3860120,4121057⟩,
  ⟨3860058,4121000⟩,
  ⟨3859997,4120943⟩,
  ⟨3859936,4120885⟩,
  ⟨3859875,4120828⟩,
  ⟨3859814,4120771⟩,
  ⟨3859753,4120713⟩,
  ⟨3859692,4120656⟩,
  ⟨3859631,4120599⟩,
  ⟨3859570,4120541⟩,
  ⟨3859509,4120484⟩,
  ⟨3859448,4120427⟩,
  ⟨3859387,4120370⟩,
  ⟨3859325,4120312⟩,
  ⟨3859264,4120255⟩,
  ⟨3859203,4120198⟩,
  ⟨3859142,4120141⟩,
  ⟨3859081,4120083⟩,
  ⟨3859020,4120026⟩,
  ⟨3858959,4119969⟩,
  ⟨3858898,4119912⟩,
  ⟨3858837,4119854⟩,
  ⟨3858776,4119797⟩,
  ⟨3858715,4119740⟩,
  ⟨3858654,4119683⟩,
  ⟨3858593,4119626⟩,
  ⟨3858533,4119568⟩,
  ⟨3858472,4119511⟩,
  ⟨3858411,4119454⟩,
  ⟨3858350,4119397⟩
]

theorem screenB564600Block08032_08064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08032 screenB564600Boundary08064 screenB564600Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8032 screenB564600Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08064_08096 : List CellEndpoint := [
  ⟨3858289,4119340⟩,
  ⟨3858228,4119283⟩,
  ⟨3858167,4119226⟩,
  ⟨3858106,4119168⟩,
  ⟨3858045,4119111⟩,
  ⟨3857984,4119054⟩,
  ⟨3857923,4118997⟩,
  ⟨3857862,4118940⟩,
  ⟨3857801,4118883⟩,
  ⟨3857741,4118826⟩,
  ⟨3857680,4118769⟩,
  ⟨3857619,4118712⟩,
  ⟨3857558,4118654⟩,
  ⟨3857497,4118597⟩,
  ⟨3857436,4118540⟩,
  ⟨3857375,4118483⟩,
  ⟨3857315,4118426⟩,
  ⟨3857254,4118369⟩,
  ⟨3857193,4118312⟩,
  ⟨3857132,4118255⟩,
  ⟨3857071,4118198⟩,
  ⟨3857011,4118141⟩,
  ⟨3856950,4118084⟩,
  ⟨3856889,4118027⟩,
  ⟨3856828,4117970⟩,
  ⟨3856767,4117913⟩,
  ⟨3856707,4117856⟩,
  ⟨3856646,4117799⟩,
  ⟨3856585,4117742⟩,
  ⟨3856524,4117685⟩,
  ⟨3856464,4117628⟩,
  ⟨3856403,4117571⟩
]

theorem screenB564600Block08064_08096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08064 screenB564600Boundary08096 screenB564600Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8064 screenB564600Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08096_08128 : List CellEndpoint := [
  ⟨3856342,4117514⟩,
  ⟨3856281,4117457⟩,
  ⟨3856221,4117400⟩,
  ⟨3856160,4117343⟩,
  ⟨3856099,4117286⟩,
  ⟨3856039,4117229⟩,
  ⟨3855978,4117173⟩,
  ⟨3855917,4117116⟩,
  ⟨3855857,4117059⟩,
  ⟨3855796,4117002⟩,
  ⟨3855735,4116945⟩,
  ⟨3855675,4116888⟩,
  ⟨3855614,4116831⟩,
  ⟨3855553,4116774⟩,
  ⟨3855493,4116717⟩,
  ⟨3855432,4116661⟩,
  ⟨3855371,4116604⟩,
  ⟨3855311,4116547⟩,
  ⟨3855250,4116490⟩,
  ⟨3855189,4116433⟩,
  ⟨3855129,4116376⟩,
  ⟨3855068,4116320⟩,
  ⟨3855008,4116263⟩,
  ⟨3854947,4116206⟩,
  ⟨3854887,4116149⟩,
  ⟨3854826,4116092⟩,
  ⟨3854765,4116036⟩,
  ⟨3854705,4115979⟩,
  ⟨3854644,4115922⟩,
  ⟨3854584,4115865⟩,
  ⟨3854523,4115808⟩,
  ⟨3854463,4115752⟩
]

theorem screenB564600Block08096_08128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08096 screenB564600Boundary08128 screenB564600Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8096 screenB564600Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08128_08160 : List CellEndpoint := [
  ⟨3854402,4115695⟩,
  ⟨3854342,4115638⟩,
  ⟨3854281,4115582⟩,
  ⟨3854221,4115525⟩,
  ⟨3854160,4115468⟩,
  ⟨3854100,4115411⟩,
  ⟨3854039,4115355⟩,
  ⟨3853979,4115298⟩,
  ⟨3853918,4115241⟩,
  ⟨3853858,4115185⟩,
  ⟨3853797,4115128⟩,
  ⟨3853737,4115071⟩,
  ⟨3853676,4115014⟩,
  ⟨3853616,4114958⟩,
  ⟨3853556,4114901⟩,
  ⟨3853495,4114844⟩,
  ⟨3853435,4114788⟩,
  ⟨3853374,4114731⟩,
  ⟨3853314,4114675⟩,
  ⟨3853253,4114618⟩,
  ⟨3853193,4114561⟩,
  ⟨3853133,4114505⟩,
  ⟨3853072,4114448⟩,
  ⟨3853012,4114391⟩,
  ⟨3852952,4114335⟩,
  ⟨3852891,4114278⟩,
  ⟨3852831,4114222⟩,
  ⟨3852771,4114165⟩,
  ⟨3852710,4114108⟩,
  ⟨3852650,4114052⟩,
  ⟨3852590,4113995⟩,
  ⟨3852529,4113939⟩
]

theorem screenB564600Block08128_08160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08128 screenB564600Boundary08160 screenB564600Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8128 screenB564600Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows08160_08192 : List CellEndpoint := [
  ⟨3852469,4113882⟩,
  ⟨3852409,4113826⟩,
  ⟨3852348,4113769⟩,
  ⟨3852288,4113713⟩,
  ⟨3852228,4113656⟩,
  ⟨3852167,4113600⟩,
  ⟨3852107,4113543⟩,
  ⟨3852047,4113487⟩,
  ⟨3851987,4113430⟩,
  ⟨3851926,4113374⟩,
  ⟨3851866,4113317⟩,
  ⟨3851806,4113261⟩,
  ⟨3851746,4113204⟩,
  ⟨3851685,4113148⟩,
  ⟨3851625,4113091⟩,
  ⟨3851565,4113035⟩,
  ⟨3851505,4112978⟩,
  ⟨3851444,4112922⟩,
  ⟨3851384,4112865⟩,
  ⟨3851324,4112809⟩,
  ⟨3851264,4112753⟩,
  ⟨3851204,4112696⟩,
  ⟨3851143,4112640⟩,
  ⟨3851083,4112583⟩,
  ⟨3851023,4112527⟩,
  ⟨3850963,4112470⟩,
  ⟨3850903,4112414⟩,
  ⟨3850843,4112358⟩,
  ⟨3850782,4112301⟩,
  ⟨3850722,4112245⟩,
  ⟨3850662,4112189⟩,
  ⟨3850602,4112132⟩
]

theorem screenB564600Block08160_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08160 screenB564600Boundary08192 screenB564600Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 8160 screenB564600Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07168_07232 : List CellEndpoint := screenB564600Rows07168_07200++screenB564600Rows07200_07232
theorem screenB564600Block07168_07232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary07232 screenB564600Rows07168_07232 :=
  screenB564600Block07168_07200.append screenB564600Block07200_07232

def screenB564600Rows07232_07296 : List CellEndpoint := screenB564600Rows07232_07264++screenB564600Rows07264_07296
theorem screenB564600Block07232_07296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07232 screenB564600Boundary07296 screenB564600Rows07232_07296 :=
  screenB564600Block07232_07264.append screenB564600Block07264_07296

def screenB564600Rows07168_07296 : List CellEndpoint := screenB564600Rows07168_07232++screenB564600Rows07232_07296
theorem screenB564600Block07168_07296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary07296 screenB564600Rows07168_07296 :=
  screenB564600Block07168_07232.append screenB564600Block07232_07296

def screenB564600Rows07296_07360 : List CellEndpoint := screenB564600Rows07296_07328++screenB564600Rows07328_07360
theorem screenB564600Block07296_07360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07296 screenB564600Boundary07360 screenB564600Rows07296_07360 :=
  screenB564600Block07296_07328.append screenB564600Block07328_07360

def screenB564600Rows07360_07424 : List CellEndpoint := screenB564600Rows07360_07392++screenB564600Rows07392_07424
theorem screenB564600Block07360_07424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07360 screenB564600Boundary07424 screenB564600Rows07360_07424 :=
  screenB564600Block07360_07392.append screenB564600Block07392_07424

def screenB564600Rows07296_07424 : List CellEndpoint := screenB564600Rows07296_07360++screenB564600Rows07360_07424
theorem screenB564600Block07296_07424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07296 screenB564600Boundary07424 screenB564600Rows07296_07424 :=
  screenB564600Block07296_07360.append screenB564600Block07360_07424

def screenB564600Rows07168_07424 : List CellEndpoint := screenB564600Rows07168_07296++screenB564600Rows07296_07424
theorem screenB564600Block07168_07424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary07424 screenB564600Rows07168_07424 :=
  screenB564600Block07168_07296.append screenB564600Block07296_07424

def screenB564600Rows07424_07488 : List CellEndpoint := screenB564600Rows07424_07456++screenB564600Rows07456_07488
theorem screenB564600Block07424_07488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07424 screenB564600Boundary07488 screenB564600Rows07424_07488 :=
  screenB564600Block07424_07456.append screenB564600Block07456_07488

def screenB564600Rows07488_07552 : List CellEndpoint := screenB564600Rows07488_07520++screenB564600Rows07520_07552
theorem screenB564600Block07488_07552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07488 screenB564600Boundary07552 screenB564600Rows07488_07552 :=
  screenB564600Block07488_07520.append screenB564600Block07520_07552

def screenB564600Rows07424_07552 : List CellEndpoint := screenB564600Rows07424_07488++screenB564600Rows07488_07552
theorem screenB564600Block07424_07552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07424 screenB564600Boundary07552 screenB564600Rows07424_07552 :=
  screenB564600Block07424_07488.append screenB564600Block07488_07552

def screenB564600Rows07552_07616 : List CellEndpoint := screenB564600Rows07552_07584++screenB564600Rows07584_07616
theorem screenB564600Block07552_07616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07552 screenB564600Boundary07616 screenB564600Rows07552_07616 :=
  screenB564600Block07552_07584.append screenB564600Block07584_07616

def screenB564600Rows07616_07680 : List CellEndpoint := screenB564600Rows07616_07648++screenB564600Rows07648_07680
theorem screenB564600Block07616_07680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07616 screenB564600Boundary07680 screenB564600Rows07616_07680 :=
  screenB564600Block07616_07648.append screenB564600Block07648_07680

def screenB564600Rows07552_07680 : List CellEndpoint := screenB564600Rows07552_07616++screenB564600Rows07616_07680
theorem screenB564600Block07552_07680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07552 screenB564600Boundary07680 screenB564600Rows07552_07680 :=
  screenB564600Block07552_07616.append screenB564600Block07616_07680

def screenB564600Rows07424_07680 : List CellEndpoint := screenB564600Rows07424_07552++screenB564600Rows07552_07680
theorem screenB564600Block07424_07680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07424 screenB564600Boundary07680 screenB564600Rows07424_07680 :=
  screenB564600Block07424_07552.append screenB564600Block07552_07680

def screenB564600Rows07168_07680 : List CellEndpoint := screenB564600Rows07168_07424++screenB564600Rows07424_07680
theorem screenB564600Block07168_07680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary07680 screenB564600Rows07168_07680 :=
  screenB564600Block07168_07424.append screenB564600Block07424_07680

def screenB564600Rows07680_07744 : List CellEndpoint := screenB564600Rows07680_07712++screenB564600Rows07712_07744
theorem screenB564600Block07680_07744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07680 screenB564600Boundary07744 screenB564600Rows07680_07744 :=
  screenB564600Block07680_07712.append screenB564600Block07712_07744

def screenB564600Rows07744_07808 : List CellEndpoint := screenB564600Rows07744_07776++screenB564600Rows07776_07808
theorem screenB564600Block07744_07808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07744 screenB564600Boundary07808 screenB564600Rows07744_07808 :=
  screenB564600Block07744_07776.append screenB564600Block07776_07808

def screenB564600Rows07680_07808 : List CellEndpoint := screenB564600Rows07680_07744++screenB564600Rows07744_07808
theorem screenB564600Block07680_07808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07680 screenB564600Boundary07808 screenB564600Rows07680_07808 :=
  screenB564600Block07680_07744.append screenB564600Block07744_07808

def screenB564600Rows07808_07872 : List CellEndpoint := screenB564600Rows07808_07840++screenB564600Rows07840_07872
theorem screenB564600Block07808_07872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07808 screenB564600Boundary07872 screenB564600Rows07808_07872 :=
  screenB564600Block07808_07840.append screenB564600Block07840_07872

def screenB564600Rows07872_07936 : List CellEndpoint := screenB564600Rows07872_07904++screenB564600Rows07904_07936
theorem screenB564600Block07872_07936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07872 screenB564600Boundary07936 screenB564600Rows07872_07936 :=
  screenB564600Block07872_07904.append screenB564600Block07904_07936

def screenB564600Rows07808_07936 : List CellEndpoint := screenB564600Rows07808_07872++screenB564600Rows07872_07936
theorem screenB564600Block07808_07936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07808 screenB564600Boundary07936 screenB564600Rows07808_07936 :=
  screenB564600Block07808_07872.append screenB564600Block07872_07936

def screenB564600Rows07680_07936 : List CellEndpoint := screenB564600Rows07680_07808++screenB564600Rows07808_07936
theorem screenB564600Block07680_07936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07680 screenB564600Boundary07936 screenB564600Rows07680_07936 :=
  screenB564600Block07680_07808.append screenB564600Block07808_07936

def screenB564600Rows07936_08000 : List CellEndpoint := screenB564600Rows07936_07968++screenB564600Rows07968_08000
theorem screenB564600Block07936_08000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07936 screenB564600Boundary08000 screenB564600Rows07936_08000 :=
  screenB564600Block07936_07968.append screenB564600Block07968_08000

def screenB564600Rows08000_08064 : List CellEndpoint := screenB564600Rows08000_08032++screenB564600Rows08032_08064
theorem screenB564600Block08000_08064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08000 screenB564600Boundary08064 screenB564600Rows08000_08064 :=
  screenB564600Block08000_08032.append screenB564600Block08032_08064

def screenB564600Rows07936_08064 : List CellEndpoint := screenB564600Rows07936_08000++screenB564600Rows08000_08064
theorem screenB564600Block07936_08064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07936 screenB564600Boundary08064 screenB564600Rows07936_08064 :=
  screenB564600Block07936_08000.append screenB564600Block08000_08064

def screenB564600Rows08064_08128 : List CellEndpoint := screenB564600Rows08064_08096++screenB564600Rows08096_08128
theorem screenB564600Block08064_08128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08064 screenB564600Boundary08128 screenB564600Rows08064_08128 :=
  screenB564600Block08064_08096.append screenB564600Block08096_08128

def screenB564600Rows08128_08192 : List CellEndpoint := screenB564600Rows08128_08160++screenB564600Rows08160_08192
theorem screenB564600Block08128_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08128 screenB564600Boundary08192 screenB564600Rows08128_08192 :=
  screenB564600Block08128_08160.append screenB564600Block08160_08192

def screenB564600Rows08064_08192 : List CellEndpoint := screenB564600Rows08064_08128++screenB564600Rows08128_08192
theorem screenB564600Block08064_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08064 screenB564600Boundary08192 screenB564600Rows08064_08192 :=
  screenB564600Block08064_08128.append screenB564600Block08128_08192

def screenB564600Rows07936_08192 : List CellEndpoint := screenB564600Rows07936_08064++screenB564600Rows08064_08192
theorem screenB564600Block07936_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07936 screenB564600Boundary08192 screenB564600Rows07936_08192 :=
  screenB564600Block07936_08064.append screenB564600Block08064_08192

def screenB564600Rows07680_08192 : List CellEndpoint := screenB564600Rows07680_07936++screenB564600Rows07936_08192
theorem screenB564600Block07680_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07680 screenB564600Boundary08192 screenB564600Rows07680_08192 :=
  screenB564600Block07680_07936.append screenB564600Block07936_08192

def screenB564600Rows07168_08192 : List CellEndpoint := screenB564600Rows07168_07680++screenB564600Rows07680_08192
theorem screenB564600Block07168_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07168 screenB564600Boundary08192 screenB564600Rows07168_08192 :=
  screenB564600Block07168_07680.append screenB564600Block07680_08192

end V8.RealModel.ScreenGrid
