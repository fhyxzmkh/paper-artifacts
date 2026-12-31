import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows06144_06176 : List CellEndpoint := [
  ⟨3685367,3956531⟩,
  ⟨3685284,3956454⟩,
  ⟨3685201,3956376⟩,
  ⟨3685117,3956298⟩,
  ⟨3685034,3956220⟩,
  ⟨3684951,3956142⟩,
  ⟨3684868,3956065⟩,
  ⟨3684785,3955987⟩,
  ⟨3684702,3955909⟩,
  ⟨3684619,3955832⟩,
  ⟨3684537,3955754⟩,
  ⟨3684454,3955676⟩,
  ⟨3684371,3955599⟩,
  ⟨3684288,3955521⟩,
  ⟨3684205,3955443⟩,
  ⟨3684122,3955366⟩,
  ⟨3684039,3955288⟩,
  ⟨3683956,3955210⟩,
  ⟨3683873,3955133⟩,
  ⟨3683790,3955055⟩,
  ⟨3683708,3954978⟩,
  ⟨3683625,3954900⟩,
  ⟨3683542,3954822⟩,
  ⟨3683459,3954745⟩,
  ⟨3683376,3954667⟩,
  ⟨3683294,3954590⟩,
  ⟨3683211,3954512⟩,
  ⟨3683128,3954435⟩,
  ⟨3683045,3954357⟩,
  ⟨3682963,3954280⟩,
  ⟨3682880,3954202⟩,
  ⟨3682797,3954125⟩
]

theorem screenA175400Block06144_06176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary06176 screenA175400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6144 screenA175400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06176_06208 : List CellEndpoint := [
  ⟨3682714,3954048⟩,
  ⟨3682632,3953970⟩,
  ⟨3682549,3953893⟩,
  ⟨3682466,3953815⟩,
  ⟨3682384,3953738⟩,
  ⟨3682301,3953660⟩,
  ⟨3682219,3953583⟩,
  ⟨3682136,3953506⟩,
  ⟨3682053,3953428⟩,
  ⟨3681971,3953351⟩,
  ⟨3681888,3953274⟩,
  ⟨3681806,3953196⟩,
  ⟨3681723,3953119⟩,
  ⟨3681640,3953042⟩,
  ⟨3681558,3952964⟩,
  ⟨3681475,3952887⟩,
  ⟨3681393,3952810⟩,
  ⟨3681310,3952733⟩,
  ⟨3681228,3952655⟩,
  ⟨3681145,3952578⟩,
  ⟨3681063,3952501⟩,
  ⟨3680980,3952424⟩,
  ⟨3680898,3952347⟩,
  ⟨3680816,3952269⟩,
  ⟨3680733,3952192⟩,
  ⟨3680651,3952115⟩,
  ⟨3680568,3952038⟩,
  ⟨3680486,3951961⟩,
  ⟨3680404,3951884⟩,
  ⟨3680321,3951807⟩,
  ⟨3680239,3951729⟩,
  ⟨3680156,3951652⟩
]

theorem screenA175400Block06176_06208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06176 screenA175400Boundary06208 screenA175400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6176 screenA175400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06208_06240 : List CellEndpoint := [
  ⟨3680074,3951575⟩,
  ⟨3679992,3951498⟩,
  ⟨3679909,3951421⟩,
  ⟨3679827,3951344⟩,
  ⟨3679745,3951267⟩,
  ⟨3679663,3951190⟩,
  ⟨3679580,3951113⟩,
  ⟨3679498,3951036⟩,
  ⟨3679416,3950959⟩,
  ⟨3679334,3950882⟩,
  ⟨3679251,3950805⟩,
  ⟨3679169,3950728⟩,
  ⟨3679087,3950651⟩,
  ⟨3679005,3950574⟩,
  ⟨3678923,3950497⟩,
  ⟨3678840,3950420⟩,
  ⟨3678758,3950343⟩,
  ⟨3678676,3950266⟩,
  ⟨3678594,3950190⟩,
  ⟨3678512,3950113⟩,
  ⟨3678430,3950036⟩,
  ⟨3678348,3949959⟩,
  ⟨3678266,3949882⟩,
  ⟨3678184,3949805⟩,
  ⟨3678102,3949728⟩,
  ⟨3678019,3949652⟩,
  ⟨3677937,3949575⟩,
  ⟨3677855,3949498⟩,
  ⟨3677773,3949421⟩,
  ⟨3677691,3949344⟩,
  ⟨3677609,3949268⟩,
  ⟨3677527,3949191⟩
]

theorem screenA175400Block06208_06240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06208 screenA175400Boundary06240 screenA175400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6208 screenA175400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06240_06272 : List CellEndpoint := [
  ⟨3677445,3949114⟩,
  ⟨3677364,3949037⟩,
  ⟨3677282,3948961⟩,
  ⟨3677200,3948884⟩,
  ⟨3677118,3948807⟩,
  ⟨3677036,3948731⟩,
  ⟨3676954,3948654⟩,
  ⟨3676872,3948577⟩,
  ⟨3676790,3948501⟩,
  ⟨3676708,3948424⟩,
  ⟨3676626,3948347⟩,
  ⟨3676545,3948271⟩,
  ⟨3676463,3948194⟩,
  ⟨3676381,3948118⟩,
  ⟨3676299,3948041⟩,
  ⟨3676217,3947964⟩,
  ⟨3676136,3947888⟩,
  ⟨3676054,3947811⟩,
  ⟨3675972,3947735⟩,
  ⟨3675890,3947658⟩,
  ⟨3675809,3947582⟩,
  ⟨3675727,3947505⟩,
  ⟨3675645,3947429⟩,
  ⟨3675563,3947352⟩,
  ⟨3675482,3947276⟩,
  ⟨3675400,3947199⟩,
  ⟨3675318,3947123⟩,
  ⟨3675237,3947046⟩,
  ⟨3675155,3946970⟩,
  ⟨3675073,3946894⟩,
  ⟨3674992,3946817⟩,
  ⟨3674910,3946741⟩
]

theorem screenA175400Block06240_06272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06240 screenA175400Boundary06272 screenA175400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6240 screenA175400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06272_06304 : List CellEndpoint := [
  ⟨3674829,3946664⟩,
  ⟨3674747,3946588⟩,
  ⟨3674665,3946512⟩,
  ⟨3674584,3946435⟩,
  ⟨3674502,3946359⟩,
  ⟨3674421,3946283⟩,
  ⟨3674339,3946206⟩,
  ⟨3674258,3946130⟩,
  ⟨3674176,3946054⟩,
  ⟨3674095,3945977⟩,
  ⟨3674013,3945901⟩,
  ⟨3673932,3945825⟩,
  ⟨3673850,3945749⟩,
  ⟨3673769,3945672⟩,
  ⟨3673687,3945596⟩,
  ⟨3673606,3945520⟩,
  ⟨3673524,3945444⟩,
  ⟨3673443,3945367⟩,
  ⟨3673362,3945291⟩,
  ⟨3673280,3945215⟩,
  ⟨3673199,3945139⟩,
  ⟨3673117,3945063⟩,
  ⟨3673036,3944987⟩,
  ⟨3672955,3944910⟩,
  ⟨3672873,3944834⟩,
  ⟨3672792,3944758⟩,
  ⟨3672711,3944682⟩,
  ⟨3672629,3944606⟩,
  ⟨3672548,3944530⟩,
  ⟨3672467,3944454⟩,
  ⟨3672386,3944378⟩,
  ⟨3672304,3944302⟩
]

theorem screenA175400Block06272_06304 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06272 screenA175400Boundary06304 screenA175400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6272 screenA175400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06304_06336 : List CellEndpoint := [
  ⟨3672223,3944226⟩,
  ⟨3672142,3944150⟩,
  ⟨3672061,3944074⟩,
  ⟨3671979,3943998⟩,
  ⟨3671898,3943922⟩,
  ⟨3671817,3943846⟩,
  ⟨3671736,3943770⟩,
  ⟨3671655,3943694⟩,
  ⟨3671573,3943618⟩,
  ⟨3671492,3943542⟩,
  ⟨3671411,3943466⟩,
  ⟨3671330,3943390⟩,
  ⟨3671249,3943314⟩,
  ⟨3671168,3943238⟩,
  ⟨3671087,3943162⟩,
  ⟨3671006,3943086⟩,
  ⟨3670925,3943011⟩,
  ⟨3670844,3942935⟩,
  ⟨3670762,3942859⟩,
  ⟨3670681,3942783⟩,
  ⟨3670600,3942707⟩,
  ⟨3670519,3942631⟩,
  ⟨3670438,3942556⟩,
  ⟨3670357,3942480⟩,
  ⟨3670276,3942404⟩,
  ⟨3670195,3942328⟩,
  ⟨3670114,3942252⟩,
  ⟨3670033,3942177⟩,
  ⟨3669953,3942101⟩,
  ⟨3669872,3942025⟩,
  ⟨3669791,3941949⟩,
  ⟨3669710,3941874⟩
]

theorem screenA175400Block06304_06336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06304 screenA175400Boundary06336 screenA175400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6304 screenA175400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06336_06368 : List CellEndpoint := [
  ⟨3669629,3941798⟩,
  ⟨3669548,3941722⟩,
  ⟨3669467,3941647⟩,
  ⟨3669386,3941571⟩,
  ⟨3669305,3941495⟩,
  ⟨3669225,3941420⟩,
  ⟨3669144,3941344⟩,
  ⟨3669063,3941268⟩,
  ⟨3668982,3941193⟩,
  ⟨3668901,3941117⟩,
  ⟨3668821,3941042⟩,
  ⟨3668740,3940966⟩,
  ⟨3668659,3940890⟩,
  ⟨3668578,3940815⟩,
  ⟨3668498,3940739⟩,
  ⟨3668417,3940664⟩,
  ⟨3668336,3940588⟩,
  ⟨3668255,3940513⟩,
  ⟨3668175,3940437⟩,
  ⟨3668094,3940362⟩,
  ⟨3668013,3940286⟩,
  ⟨3667933,3940211⟩,
  ⟨3667852,3940135⟩,
  ⟨3667771,3940060⟩,
  ⟨3667691,3939984⟩,
  ⟨3667610,3939909⟩,
  ⟨3667530,3939834⟩,
  ⟨3667449,3939758⟩,
  ⟨3667368,3939683⟩,
  ⟨3667288,3939607⟩,
  ⟨3667207,3939532⟩,
  ⟨3667127,3939457⟩
]

theorem screenA175400Block06336_06368 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06336 screenA175400Boundary06368 screenA175400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6336 screenA175400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06368_06400 : List CellEndpoint := [
  ⟨3667046,3939381⟩,
  ⟨3666966,3939306⟩,
  ⟨3666885,3939231⟩,
  ⟨3666805,3939155⟩,
  ⟨3666724,3939080⟩,
  ⟨3666644,3939005⟩,
  ⟨3666563,3938929⟩,
  ⟨3666483,3938854⟩,
  ⟨3666402,3938779⟩,
  ⟨3666322,3938703⟩,
  ⟨3666241,3938628⟩,
  ⟨3666161,3938553⟩,
  ⟨3666080,3938478⟩,
  ⟨3666000,3938403⟩,
  ⟨3665920,3938327⟩,
  ⟨3665839,3938252⟩,
  ⟨3665759,3938177⟩,
  ⟨3665679,3938102⟩,
  ⟨3665598,3938027⟩,
  ⟨3665518,3937951⟩,
  ⟨3665437,3937876⟩,
  ⟨3665357,3937801⟩,
  ⟨3665277,3937726⟩,
  ⟨3665197,3937651⟩,
  ⟨3665116,3937576⟩,
  ⟨3665036,3937501⟩,
  ⟨3664956,3937426⟩,
  ⟨3664875,3937350⟩,
  ⟨3664795,3937275⟩,
  ⟨3664715,3937200⟩,
  ⟨3664635,3937125⟩,
  ⟨3664555,3937050⟩
]

theorem screenA175400Block06368_06400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06368 screenA175400Boundary06400 screenA175400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6368 screenA175400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06400_06432 : List CellEndpoint := [
  ⟨3664474,3936975⟩,
  ⟨3664394,3936900⟩,
  ⟨3664314,3936825⟩,
  ⟨3664234,3936750⟩,
  ⟨3664154,3936675⟩,
  ⟨3664074,3936600⟩,
  ⟨3663993,3936525⟩,
  ⟨3663913,3936450⟩,
  ⟨3663833,3936375⟩,
  ⟨3663753,3936301⟩,
  ⟨3663673,3936226⟩,
  ⟨3663593,3936151⟩,
  ⟨3663513,3936076⟩,
  ⟨3663433,3936001⟩,
  ⟨3663353,3935926⟩,
  ⟨3663273,3935851⟩,
  ⟨3663193,3935776⟩,
  ⟨3663113,3935701⟩,
  ⟨3663033,3935627⟩,
  ⟨3662953,3935552⟩,
  ⟨3662873,3935477⟩,
  ⟨3662793,3935402⟩,
  ⟨3662713,3935327⟩,
  ⟨3662633,3935253⟩,
  ⟨3662553,3935178⟩,
  ⟨3662473,3935103⟩,
  ⟨3662393,3935028⟩,
  ⟨3662313,3934954⟩,
  ⟨3662233,3934879⟩,
  ⟨3662153,3934804⟩,
  ⟨3662073,3934729⟩,
  ⟨3661994,3934655⟩
]

theorem screenA175400Block06400_06432 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06400 screenA175400Boundary06432 screenA175400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6400 screenA175400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06432_06464 : List CellEndpoint := [
  ⟨3661914,3934580⟩,
  ⟨3661834,3934505⟩,
  ⟨3661754,3934431⟩,
  ⟨3661674,3934356⟩,
  ⟨3661594,3934281⟩,
  ⟨3661515,3934207⟩,
  ⟨3661435,3934132⟩,
  ⟨3661355,3934057⟩,
  ⟨3661275,3933983⟩,
  ⟨3661196,3933908⟩,
  ⟨3661116,3933834⟩,
  ⟨3661036,3933759⟩,
  ⟨3660956,3933684⟩,
  ⟨3660877,3933610⟩,
  ⟨3660797,3933535⟩,
  ⟨3660717,3933461⟩,
  ⟨3660638,3933386⟩,
  ⟨3660558,3933312⟩,
  ⟨3660478,3933237⟩,
  ⟨3660399,3933163⟩,
  ⟨3660319,3933088⟩,
  ⟨3660239,3933014⟩,
  ⟨3660160,3932939⟩,
  ⟨3660080,3932865⟩,
  ⟨3660000,3932790⟩,
  ⟨3659921,3932716⟩,
  ⟨3659841,3932642⟩,
  ⟨3659762,3932567⟩,
  ⟨3659682,3932493⟩,
  ⟨3659603,3932418⟩,
  ⟨3659523,3932344⟩,
  ⟨3659444,3932270⟩
]

theorem screenA175400Block06432_06464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06432 screenA175400Boundary06464 screenA175400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6432 screenA175400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06464_06496 : List CellEndpoint := [
  ⟨3659364,3932195⟩,
  ⟨3659285,3932121⟩,
  ⟨3659205,3932047⟩,
  ⟨3659126,3931972⟩,
  ⟨3659046,3931898⟩,
  ⟨3658967,3931824⟩,
  ⟨3658887,3931749⟩,
  ⟨3658808,3931675⟩,
  ⟨3658728,3931601⟩,
  ⟨3658649,3931526⟩,
  ⟨3658570,3931452⟩,
  ⟨3658490,3931378⟩,
  ⟨3658411,3931304⟩,
  ⟨3658331,3931229⟩,
  ⟨3658252,3931155⟩,
  ⟨3658173,3931081⟩,
  ⟨3658093,3931007⟩,
  ⟨3658014,3930933⟩,
  ⟨3657935,3930858⟩,
  ⟨3657855,3930784⟩,
  ⟨3657776,3930710⟩,
  ⟨3657697,3930636⟩,
  ⟨3657617,3930562⟩,
  ⟨3657538,3930488⟩,
  ⟨3657459,3930414⟩,
  ⟨3657380,3930339⟩,
  ⟨3657300,3930265⟩,
  ⟨3657221,3930191⟩,
  ⟨3657142,3930117⟩,
  ⟨3657063,3930043⟩,
  ⟨3656984,3929969⟩,
  ⟨3656904,3929895⟩
]

theorem screenA175400Block06464_06496 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06464 screenA175400Boundary06496 screenA175400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6464 screenA175400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06496_06528 : List CellEndpoint := [
  ⟨3656825,3929821⟩,
  ⟨3656746,3929747⟩,
  ⟨3656667,3929673⟩,
  ⟨3656588,3929599⟩,
  ⟨3656509,3929525⟩,
  ⟨3656429,3929451⟩,
  ⟨3656350,3929377⟩,
  ⟨3656271,3929303⟩,
  ⟨3656192,3929229⟩,
  ⟨3656113,3929155⟩,
  ⟨3656034,3929081⟩,
  ⟨3655955,3929007⟩,
  ⟨3655876,3928933⟩,
  ⟨3655797,3928859⟩,
  ⟨3655718,3928786⟩,
  ⟨3655639,3928712⟩,
  ⟨3655560,3928638⟩,
  ⟨3655481,3928564⟩,
  ⟨3655402,3928490⟩,
  ⟨3655323,3928416⟩,
  ⟨3655244,3928342⟩,
  ⟨3655165,3928269⟩,
  ⟨3655086,3928195⟩,
  ⟨3655007,3928121⟩,
  ⟨3654928,3928047⟩,
  ⟨3654849,3927973⟩,
  ⟨3654770,3927900⟩,
  ⟨3654691,3927826⟩,
  ⟨3654612,3927752⟩,
  ⟨3654534,3927678⟩,
  ⟨3654455,3927605⟩,
  ⟨3654376,3927531⟩
]

theorem screenA175400Block06496_06528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06496 screenA175400Boundary06528 screenA175400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6496 screenA175400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06528_06560 : List CellEndpoint := [
  ⟨3654297,3927457⟩,
  ⟨3654218,3927383⟩,
  ⟨3654139,3927310⟩,
  ⟨3654061,3927236⟩,
  ⟨3653982,3927162⟩,
  ⟨3653903,3927089⟩,
  ⟨3653824,3927015⟩,
  ⟨3653745,3926941⟩,
  ⟨3653667,3926868⟩,
  ⟨3653588,3926794⟩,
  ⟨3653509,3926721⟩,
  ⟨3653430,3926647⟩,
  ⟨3653352,3926573⟩,
  ⟨3653273,3926500⟩,
  ⟨3653194,3926426⟩,
  ⟨3653116,3926353⟩,
  ⟨3653037,3926279⟩,
  ⟨3652958,3926206⟩,
  ⟨3652880,3926132⟩,
  ⟨3652801,3926058⟩,
  ⟨3652722,3925985⟩,
  ⟨3652644,3925911⟩,
  ⟨3652565,3925838⟩,
  ⟨3652487,3925764⟩,
  ⟨3652408,3925691⟩,
  ⟨3652329,3925618⟩,
  ⟨3652251,3925544⟩,
  ⟨3652172,3925471⟩,
  ⟨3652094,3925397⟩,
  ⟨3652015,3925324⟩,
  ⟨3651937,3925250⟩,
  ⟨3651858,3925177⟩
]

theorem screenA175400Block06528_06560 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06528 screenA175400Boundary06560 screenA175400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6528 screenA175400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06560_06592 : List CellEndpoint := [
  ⟨3651780,3925104⟩,
  ⟨3651701,3925030⟩,
  ⟨3651623,3924957⟩,
  ⟨3651544,3924883⟩,
  ⟨3651466,3924810⟩,
  ⟨3651387,3924737⟩,
  ⟨3651309,3924663⟩,
  ⟨3651230,3924590⟩,
  ⟨3651152,3924517⟩,
  ⟨3651073,3924443⟩,
  ⟨3650995,3924370⟩,
  ⟨3650917,3924297⟩,
  ⟨3650838,3924224⟩,
  ⟨3650760,3924150⟩,
  ⟨3650682,3924077⟩,
  ⟨3650603,3924004⟩,
  ⟨3650525,3923931⟩,
  ⟨3650446,3923857⟩,
  ⟨3650368,3923784⟩,
  ⟨3650290,3923711⟩,
  ⟨3650211,3923638⟩,
  ⟨3650133,3923565⟩,
  ⟨3650055,3923491⟩,
  ⟨3649977,3923418⟩,
  ⟨3649898,3923345⟩,
  ⟨3649820,3923272⟩,
  ⟨3649742,3923199⟩,
  ⟨3649664,3923126⟩,
  ⟨3649585,3923053⟩,
  ⟨3649507,3922979⟩,
  ⟨3649429,3922906⟩,
  ⟨3649351,3922833⟩
]

theorem screenA175400Block06560_06592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06560 screenA175400Boundary06592 screenA175400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6560 screenA175400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06592_06624 : List CellEndpoint := [
  ⟨3649272,3922760⟩,
  ⟨3649194,3922687⟩,
  ⟨3649116,3922614⟩,
  ⟨3649038,3922541⟩,
  ⟨3648960,3922468⟩,
  ⟨3648882,3922395⟩,
  ⟨3648804,3922322⟩,
  ⟨3648725,3922249⟩,
  ⟨3648647,3922176⟩,
  ⟨3648569,3922103⟩,
  ⟨3648491,3922030⟩,
  ⟨3648413,3921957⟩,
  ⟨3648335,3921884⟩,
  ⟨3648257,3921811⟩,
  ⟨3648179,3921738⟩,
  ⟨3648101,3921665⟩,
  ⟨3648023,3921592⟩,
  ⟨3647945,3921519⟩,
  ⟨3647867,3921446⟩,
  ⟨3647789,3921374⟩,
  ⟨3647711,3921301⟩,
  ⟨3647633,3921228⟩,
  ⟨3647555,3921155⟩,
  ⟨3647477,3921082⟩,
  ⟨3647399,3921009⟩,
  ⟨3647321,3920936⟩,
  ⟨3647243,3920864⟩,
  ⟨3647165,3920791⟩,
  ⟨3647087,3920718⟩,
  ⟨3647009,3920645⟩,
  ⟨3646932,3920572⟩,
  ⟨3646854,3920500⟩
]

theorem screenA175400Block06592_06624 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06592 screenA175400Boundary06624 screenA175400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6592 screenA175400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06624_06656 : List CellEndpoint := [
  ⟨3646776,3920427⟩,
  ⟨3646698,3920354⟩,
  ⟨3646620,3920281⟩,
  ⟨3646542,3920209⟩,
  ⟨3646465,3920136⟩,
  ⟨3646387,3920063⟩,
  ⟨3646309,3919991⟩,
  ⟨3646231,3919918⟩,
  ⟨3646153,3919845⟩,
  ⟨3646076,3919772⟩,
  ⟨3645998,3919700⟩,
  ⟨3645920,3919627⟩,
  ⟨3645842,3919554⟩,
  ⟨3645765,3919482⟩,
  ⟨3645687,3919409⟩,
  ⟨3645609,3919337⟩,
  ⟨3645531,3919264⟩,
  ⟨3645454,3919191⟩,
  ⟨3645376,3919119⟩,
  ⟨3645298,3919046⟩,
  ⟨3645221,3918974⟩,
  ⟨3645143,3918901⟩,
  ⟨3645065,3918829⟩,
  ⟨3644988,3918756⟩,
  ⟨3644910,3918684⟩,
  ⟨3644833,3918611⟩,
  ⟨3644755,3918538⟩,
  ⟨3644677,3918466⟩,
  ⟨3644600,3918393⟩,
  ⟨3644522,3918321⟩,
  ⟨3644445,3918249⟩,
  ⟨3644367,3918176⟩
]

theorem screenA175400Block06624_06656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06624 screenA175400Boundary06656 screenA175400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6624 screenA175400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06144_06208 : List CellEndpoint := screenA175400Rows06144_06176++screenA175400Rows06176_06208
theorem screenA175400Block06144_06208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary06208 screenA175400Rows06144_06208 :=
  screenA175400Block06144_06176.append screenA175400Block06176_06208

def screenA175400Rows06208_06272 : List CellEndpoint := screenA175400Rows06208_06240++screenA175400Rows06240_06272
theorem screenA175400Block06208_06272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06208 screenA175400Boundary06272 screenA175400Rows06208_06272 :=
  screenA175400Block06208_06240.append screenA175400Block06240_06272

def screenA175400Rows06144_06272 : List CellEndpoint := screenA175400Rows06144_06208++screenA175400Rows06208_06272
theorem screenA175400Block06144_06272 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary06272 screenA175400Rows06144_06272 :=
  screenA175400Block06144_06208.append screenA175400Block06208_06272

def screenA175400Rows06272_06336 : List CellEndpoint := screenA175400Rows06272_06304++screenA175400Rows06304_06336
theorem screenA175400Block06272_06336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06272 screenA175400Boundary06336 screenA175400Rows06272_06336 :=
  screenA175400Block06272_06304.append screenA175400Block06304_06336

def screenA175400Rows06336_06400 : List CellEndpoint := screenA175400Rows06336_06368++screenA175400Rows06368_06400
theorem screenA175400Block06336_06400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06336 screenA175400Boundary06400 screenA175400Rows06336_06400 :=
  screenA175400Block06336_06368.append screenA175400Block06368_06400

def screenA175400Rows06272_06400 : List CellEndpoint := screenA175400Rows06272_06336++screenA175400Rows06336_06400
theorem screenA175400Block06272_06400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06272 screenA175400Boundary06400 screenA175400Rows06272_06400 :=
  screenA175400Block06272_06336.append screenA175400Block06336_06400

def screenA175400Rows06144_06400 : List CellEndpoint := screenA175400Rows06144_06272++screenA175400Rows06272_06400
theorem screenA175400Block06144_06400 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary06400 screenA175400Rows06144_06400 :=
  screenA175400Block06144_06272.append screenA175400Block06272_06400

def screenA175400Rows06400_06464 : List CellEndpoint := screenA175400Rows06400_06432++screenA175400Rows06432_06464
theorem screenA175400Block06400_06464 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06400 screenA175400Boundary06464 screenA175400Rows06400_06464 :=
  screenA175400Block06400_06432.append screenA175400Block06432_06464

def screenA175400Rows06464_06528 : List CellEndpoint := screenA175400Rows06464_06496++screenA175400Rows06496_06528
theorem screenA175400Block06464_06528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06464 screenA175400Boundary06528 screenA175400Rows06464_06528 :=
  screenA175400Block06464_06496.append screenA175400Block06496_06528

def screenA175400Rows06400_06528 : List CellEndpoint := screenA175400Rows06400_06464++screenA175400Rows06464_06528
theorem screenA175400Block06400_06528 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06400 screenA175400Boundary06528 screenA175400Rows06400_06528 :=
  screenA175400Block06400_06464.append screenA175400Block06464_06528

def screenA175400Rows06528_06592 : List CellEndpoint := screenA175400Rows06528_06560++screenA175400Rows06560_06592
theorem screenA175400Block06528_06592 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06528 screenA175400Boundary06592 screenA175400Rows06528_06592 :=
  screenA175400Block06528_06560.append screenA175400Block06560_06592

def screenA175400Rows06592_06656 : List CellEndpoint := screenA175400Rows06592_06624++screenA175400Rows06624_06656
theorem screenA175400Block06592_06656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06592 screenA175400Boundary06656 screenA175400Rows06592_06656 :=
  screenA175400Block06592_06624.append screenA175400Block06624_06656

def screenA175400Rows06528_06656 : List CellEndpoint := screenA175400Rows06528_06592++screenA175400Rows06592_06656
theorem screenA175400Block06528_06656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06528 screenA175400Boundary06656 screenA175400Rows06528_06656 :=
  screenA175400Block06528_06592.append screenA175400Block06592_06656

def screenA175400Rows06400_06656 : List CellEndpoint := screenA175400Rows06400_06528++screenA175400Rows06528_06656
theorem screenA175400Block06400_06656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06400 screenA175400Boundary06656 screenA175400Rows06400_06656 :=
  screenA175400Block06400_06528.append screenA175400Block06528_06656

def screenA175400Rows06144_06656 : List CellEndpoint := screenA175400Rows06144_06400++screenA175400Rows06400_06656
theorem screenA175400Block06144_06656 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary06656 screenA175400Rows06144_06656 :=
  screenA175400Block06144_06400.append screenA175400Block06400_06656

end V8.RealModel.ScreenGrid
