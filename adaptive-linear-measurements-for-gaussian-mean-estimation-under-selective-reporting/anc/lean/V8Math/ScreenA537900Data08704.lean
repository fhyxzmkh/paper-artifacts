import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows08704_08736 : List CellEndpoint := [
  ⟨3808399,4072658⟩,
  ⟨3808342,4072604⟩,
  ⟨3808285,4072551⟩,
  ⟨3808227,4072497⟩,
  ⟨3808170,4072444⟩,
  ⟨3808113,4072390⟩,
  ⟨3808055,4072337⟩,
  ⟨3807998,4072283⟩,
  ⟨3807941,4072230⟩,
  ⟨3807884,4072176⟩,
  ⟨3807826,4072123⟩,
  ⟨3807769,4072070⟩,
  ⟨3807712,4072016⟩,
  ⟨3807655,4071963⟩,
  ⟨3807597,4071909⟩,
  ⟨3807540,4071856⟩,
  ⟨3807483,4071802⟩,
  ⟨3807426,4071749⟩,
  ⟨3807368,4071696⟩,
  ⟨3807311,4071642⟩,
  ⟨3807254,4071589⟩,
  ⟨3807197,4071535⟩,
  ⟨3807139,4071482⟩,
  ⟨3807082,4071429⟩,
  ⟨3807025,4071375⟩,
  ⟨3806968,4071322⟩,
  ⟨3806911,4071269⟩,
  ⟨3806853,4071215⟩,
  ⟨3806796,4071162⟩,
  ⟨3806739,4071109⟩,
  ⟨3806682,4071055⟩,
  ⟨3806625,4071002⟩
]

theorem screenA537900Block08704_08736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08704 screenA537900Boundary08736 screenA537900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8704 screenA537900Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08736_08768 : List CellEndpoint := [
  ⟨3806568,4070949⟩,
  ⟨3806511,4070895⟩,
  ⟨3806453,4070842⟩,
  ⟨3806396,4070789⟩,
  ⟨3806339,4070735⟩,
  ⟨3806282,4070682⟩,
  ⟨3806225,4070629⟩,
  ⟨3806168,4070575⟩,
  ⟨3806111,4070522⟩,
  ⟨3806054,4070469⟩,
  ⟨3805996,4070416⟩,
  ⟨3805939,4070362⟩,
  ⟨3805882,4070309⟩,
  ⟨3805825,4070256⟩,
  ⟨3805768,4070203⟩,
  ⟨3805711,4070149⟩,
  ⟨3805654,4070096⟩,
  ⟨3805597,4070043⟩,
  ⟨3805540,4069990⟩,
  ⟨3805483,4069936⟩,
  ⟨3805426,4069883⟩,
  ⟨3805369,4069830⟩,
  ⟨3805312,4069777⟩,
  ⟨3805255,4069724⟩,
  ⟨3805198,4069670⟩,
  ⟨3805141,4069617⟩,
  ⟨3805084,4069564⟩,
  ⟨3805027,4069511⟩,
  ⟨3804970,4069458⟩,
  ⟨3804913,4069404⟩,
  ⟨3804856,4069351⟩,
  ⟨3804799,4069298⟩
]

theorem screenA537900Block08736_08768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08736 screenA537900Boundary08768 screenA537900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8736 screenA537900Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08768_08800 : List CellEndpoint := [
  ⟨3804742,4069245⟩,
  ⟨3804685,4069192⟩,
  ⟨3804628,4069139⟩,
  ⟨3804571,4069086⟩,
  ⟨3804514,4069032⟩,
  ⟨3804457,4068979⟩,
  ⟨3804400,4068926⟩,
  ⟨3804343,4068873⟩,
  ⟨3804286,4068820⟩,
  ⟨3804229,4068767⟩,
  ⟨3804172,4068714⟩,
  ⟨3804115,4068661⟩,
  ⟨3804058,4068608⟩,
  ⟨3804001,4068554⟩,
  ⟨3803944,4068501⟩,
  ⟨3803888,4068448⟩,
  ⟨3803831,4068395⟩,
  ⟨3803774,4068342⟩,
  ⟨3803717,4068289⟩,
  ⟨3803660,4068236⟩,
  ⟨3803603,4068183⟩,
  ⟨3803546,4068130⟩,
  ⟨3803489,4068077⟩,
  ⟨3803433,4068024⟩,
  ⟨3803376,4067971⟩,
  ⟨3803319,4067918⟩,
  ⟨3803262,4067865⟩,
  ⟨3803205,4067812⟩,
  ⟨3803148,4067759⟩,
  ⟨3803092,4067706⟩,
  ⟨3803035,4067653⟩,
  ⟨3802978,4067600⟩
]

theorem screenA537900Block08768_08800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08768 screenA537900Boundary08800 screenA537900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8768 screenA537900Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08800_08832 : List CellEndpoint := [
  ⟨3802921,4067547⟩,
  ⟨3802864,4067494⟩,
  ⟨3802808,4067441⟩,
  ⟨3802751,4067388⟩,
  ⟨3802694,4067335⟩,
  ⟨3802637,4067282⟩,
  ⟨3802581,4067229⟩,
  ⟨3802524,4067176⟩,
  ⟨3802467,4067123⟩,
  ⟨3802410,4067070⟩,
  ⟨3802354,4067017⟩,
  ⟨3802297,4066965⟩,
  ⟨3802240,4066912⟩,
  ⟨3802183,4066859⟩,
  ⟨3802127,4066806⟩,
  ⟨3802070,4066753⟩,
  ⟨3802013,4066700⟩,
  ⟨3801956,4066647⟩,
  ⟨3801900,4066594⟩,
  ⟨3801843,4066541⟩,
  ⟨3801786,4066488⟩,
  ⟨3801730,4066436⟩,
  ⟨3801673,4066383⟩,
  ⟨3801616,4066330⟩,
  ⟨3801560,4066277⟩,
  ⟨3801503,4066224⟩,
  ⟨3801446,4066171⟩,
  ⟨3801390,4066119⟩,
  ⟨3801333,4066066⟩,
  ⟨3801276,4066013⟩,
  ⟨3801220,4065960⟩,
  ⟨3801163,4065907⟩
]

theorem screenA537900Block08800_08832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08800 screenA537900Boundary08832 screenA537900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8800 screenA537900Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08832_08864 : List CellEndpoint := [
  ⟨3801106,4065854⟩,
  ⟨3801050,4065802⟩,
  ⟨3800993,4065749⟩,
  ⟨3800937,4065696⟩,
  ⟨3800880,4065643⟩,
  ⟨3800823,4065590⟩,
  ⟨3800767,4065538⟩,
  ⟨3800710,4065485⟩,
  ⟨3800654,4065432⟩,
  ⟨3800597,4065379⟩,
  ⟨3800540,4065327⟩,
  ⟨3800484,4065274⟩,
  ⟨3800427,4065221⟩,
  ⟨3800371,4065168⟩,
  ⟨3800314,4065116⟩,
  ⟨3800258,4065063⟩,
  ⟨3800201,4065010⟩,
  ⟨3800144,4064958⟩,
  ⟨3800088,4064905⟩,
  ⟨3800031,4064852⟩,
  ⟨3799975,4064799⟩,
  ⟨3799918,4064747⟩,
  ⟨3799862,4064694⟩,
  ⟨3799805,4064641⟩,
  ⟨3799749,4064589⟩,
  ⟨3799692,4064536⟩,
  ⟨3799636,4064483⟩,
  ⟨3799579,4064431⟩,
  ⟨3799523,4064378⟩,
  ⟨3799466,4064325⟩,
  ⟨3799410,4064273⟩,
  ⟨3799353,4064220⟩
]

theorem screenA537900Block08832_08864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08832 screenA537900Boundary08864 screenA537900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8832 screenA537900Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08864_08896 : List CellEndpoint := [
  ⟨3799297,4064167⟩,
  ⟨3799241,4064115⟩,
  ⟨3799184,4064062⟩,
  ⟨3799128,4064010⟩,
  ⟨3799071,4063957⟩,
  ⟨3799015,4063904⟩,
  ⟨3798958,4063852⟩,
  ⟨3798902,4063799⟩,
  ⟨3798845,4063747⟩,
  ⟨3798789,4063694⟩,
  ⟨3798733,4063641⟩,
  ⟨3798676,4063589⟩,
  ⟨3798620,4063536⟩,
  ⟨3798563,4063484⟩,
  ⟨3798507,4063431⟩,
  ⟨3798451,4063378⟩,
  ⟨3798394,4063326⟩,
  ⟨3798338,4063273⟩,
  ⟨3798282,4063221⟩,
  ⟨3798225,4063168⟩,
  ⟨3798169,4063116⟩,
  ⟨3798113,4063063⟩,
  ⟨3798056,4063011⟩,
  ⟨3798000,4062958⟩,
  ⟨3797943,4062906⟩,
  ⟨3797887,4062853⟩,
  ⟨3797831,4062801⟩,
  ⟨3797775,4062748⟩,
  ⟨3797718,4062696⟩,
  ⟨3797662,4062643⟩,
  ⟨3797606,4062591⟩,
  ⟨3797549,4062538⟩
]

theorem screenA537900Block08864_08896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08864 screenA537900Boundary08896 screenA537900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8864 screenA537900Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08896_08928 : List CellEndpoint := [
  ⟨3797493,4062486⟩,
  ⟨3797437,4062433⟩,
  ⟨3797380,4062381⟩,
  ⟨3797324,4062328⟩,
  ⟨3797268,4062276⟩,
  ⟨3797212,4062224⟩,
  ⟨3797155,4062171⟩,
  ⟨3797099,4062119⟩,
  ⟨3797043,4062066⟩,
  ⟨3796987,4062014⟩,
  ⟨3796930,4061961⟩,
  ⟨3796874,4061909⟩,
  ⟨3796818,4061857⟩,
  ⟨3796762,4061804⟩,
  ⟨3796705,4061752⟩,
  ⟨3796649,4061699⟩,
  ⟨3796593,4061647⟩,
  ⟨3796537,4061595⟩,
  ⟨3796481,4061542⟩,
  ⟨3796424,4061490⟩,
  ⟨3796368,4061438⟩,
  ⟨3796312,4061385⟩,
  ⟨3796256,4061333⟩,
  ⟨3796200,4061281⟩,
  ⟨3796144,4061228⟩,
  ⟨3796087,4061176⟩,
  ⟨3796031,4061124⟩,
  ⟨3795975,4061071⟩,
  ⟨3795919,4061019⟩,
  ⟨3795863,4060967⟩,
  ⟨3795807,4060914⟩,
  ⟨3795751,4060862⟩
]

theorem screenA537900Block08896_08928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08896 screenA537900Boundary08928 screenA537900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8896 screenA537900Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08928_08960 : List CellEndpoint := [
  ⟨3795694,4060810⟩,
  ⟨3795638,4060757⟩,
  ⟨3795582,4060705⟩,
  ⟨3795526,4060653⟩,
  ⟨3795470,4060601⟩,
  ⟨3795414,4060548⟩,
  ⟨3795358,4060496⟩,
  ⟨3795302,4060444⟩,
  ⟨3795246,4060391⟩,
  ⟨3795190,4060339⟩,
  ⟨3795134,4060287⟩,
  ⟨3795078,4060235⟩,
  ⟨3795021,4060183⟩,
  ⟨3794965,4060130⟩,
  ⟨3794909,4060078⟩,
  ⟨3794853,4060026⟩,
  ⟨3794797,4059974⟩,
  ⟨3794741,4059921⟩,
  ⟨3794685,4059869⟩,
  ⟨3794629,4059817⟩,
  ⟨3794573,4059765⟩,
  ⟨3794517,4059713⟩,
  ⟨3794461,4059660⟩,
  ⟨3794405,4059608⟩,
  ⟨3794349,4059556⟩,
  ⟨3794293,4059504⟩,
  ⟨3794237,4059452⟩,
  ⟨3794181,4059400⟩,
  ⟨3794125,4059347⟩,
  ⟨3794069,4059295⟩,
  ⟨3794013,4059243⟩,
  ⟨3793957,4059191⟩
]

theorem screenA537900Block08928_08960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08928 screenA537900Boundary08960 screenA537900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8928 screenA537900Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08960_08992 : List CellEndpoint := [
  ⟨3793901,4059139⟩,
  ⟨3793845,4059087⟩,
  ⟨3793789,4059035⟩,
  ⟨3793733,4058983⟩,
  ⟨3793678,4058930⟩,
  ⟨3793622,4058878⟩,
  ⟨3793566,4058826⟩,
  ⟨3793510,4058774⟩,
  ⟨3793454,4058722⟩,
  ⟨3793398,4058670⟩,
  ⟨3793342,4058618⟩,
  ⟨3793286,4058566⟩,
  ⟨3793230,4058514⟩,
  ⟨3793174,4058462⟩,
  ⟨3793118,4058410⟩,
  ⟨3793063,4058358⟩,
  ⟨3793007,4058306⟩,
  ⟨3792951,4058253⟩,
  ⟨3792895,4058201⟩,
  ⟨3792839,4058149⟩,
  ⟨3792783,4058097⟩,
  ⟨3792727,4058045⟩,
  ⟨3792672,4057993⟩,
  ⟨3792616,4057941⟩,
  ⟨3792560,4057889⟩,
  ⟨3792504,4057837⟩,
  ⟨3792448,4057785⟩,
  ⟨3792392,4057733⟩,
  ⟨3792337,4057681⟩,
  ⟨3792281,4057629⟩,
  ⟨3792225,4057577⟩,
  ⟨3792169,4057525⟩
]

theorem screenA537900Block08960_08992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08960 screenA537900Boundary08992 screenA537900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8960 screenA537900Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08992_09024 : List CellEndpoint := [
  ⟨3792114,4057473⟩,
  ⟨3792058,4057422⟩,
  ⟨3792002,4057370⟩,
  ⟨3791946,4057318⟩,
  ⟨3791890,4057266⟩,
  ⟨3791835,4057214⟩,
  ⟨3791779,4057162⟩,
  ⟨3791723,4057110⟩,
  ⟨3791667,4057058⟩,
  ⟨3791612,4057006⟩,
  ⟨3791556,4056954⟩,
  ⟨3791500,4056902⟩,
  ⟨3791444,4056850⟩,
  ⟨3791389,4056798⟩,
  ⟨3791333,4056746⟩,
  ⟨3791277,4056695⟩,
  ⟨3791222,4056643⟩,
  ⟨3791166,4056591⟩,
  ⟨3791110,4056539⟩,
  ⟨3791054,4056487⟩,
  ⟨3790999,4056435⟩,
  ⟨3790943,4056383⟩,
  ⟨3790887,4056332⟩,
  ⟨3790832,4056280⟩,
  ⟨3790776,4056228⟩,
  ⟨3790720,4056176⟩,
  ⟨3790665,4056124⟩,
  ⟨3790609,4056072⟩,
  ⟨3790553,4056021⟩,
  ⟨3790498,4055969⟩,
  ⟨3790442,4055917⟩,
  ⟨3790387,4055865⟩
]

theorem screenA537900Block08992_09024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08992 screenA537900Boundary09024 screenA537900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8992 screenA537900Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09024_09056 : List CellEndpoint := [
  ⟨3790331,4055813⟩,
  ⟨3790275,4055762⟩,
  ⟨3790220,4055710⟩,
  ⟨3790164,4055658⟩,
  ⟨3790109,4055606⟩,
  ⟨3790053,4055554⟩,
  ⟨3789997,4055503⟩,
  ⟨3789942,4055451⟩,
  ⟨3789886,4055399⟩,
  ⟨3789831,4055347⟩,
  ⟨3789775,4055296⟩,
  ⟨3789719,4055244⟩,
  ⟨3789664,4055192⟩,
  ⟨3789608,4055140⟩,
  ⟨3789553,4055089⟩,
  ⟨3789497,4055037⟩,
  ⟨3789442,4054985⟩,
  ⟨3789386,4054934⟩,
  ⟨3789331,4054882⟩,
  ⟨3789275,4054830⟩,
  ⟨3789220,4054778⟩,
  ⟨3789164,4054727⟩,
  ⟨3789109,4054675⟩,
  ⟨3789053,4054623⟩,
  ⟨3788998,4054572⟩,
  ⟨3788942,4054520⟩,
  ⟨3788887,4054468⟩,
  ⟨3788831,4054417⟩,
  ⟨3788776,4054365⟩,
  ⟨3788720,4054313⟩,
  ⟨3788665,4054262⟩,
  ⟨3788609,4054210⟩
]

theorem screenA537900Block09024_09056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09024 screenA537900Boundary09056 screenA537900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9024 screenA537900Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09056_09088 : List CellEndpoint := [
  ⟨3788554,4054158⟩,
  ⟨3788498,4054107⟩,
  ⟨3788443,4054055⟩,
  ⟨3788387,4054004⟩,
  ⟨3788332,4053952⟩,
  ⟨3788276,4053900⟩,
  ⟨3788221,4053849⟩,
  ⟨3788166,4053797⟩,
  ⟨3788110,4053746⟩,
  ⟨3788055,4053694⟩,
  ⟨3787999,4053642⟩,
  ⟨3787944,4053591⟩,
  ⟨3787889,4053539⟩,
  ⟨3787833,4053488⟩,
  ⟨3787778,4053436⟩,
  ⟨3787722,4053385⟩,
  ⟨3787667,4053333⟩,
  ⟨3787612,4053281⟩,
  ⟨3787556,4053230⟩,
  ⟨3787501,4053178⟩,
  ⟨3787445,4053127⟩,
  ⟨3787390,4053075⟩,
  ⟨3787335,4053024⟩,
  ⟨3787279,4052972⟩,
  ⟨3787224,4052921⟩,
  ⟨3787169,4052869⟩,
  ⟨3787113,4052818⟩,
  ⟨3787058,4052766⟩,
  ⟨3787003,4052715⟩,
  ⟨3786947,4052663⟩,
  ⟨3786892,4052612⟩,
  ⟨3786837,4052560⟩
]

theorem screenA537900Block09056_09088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09056 screenA537900Boundary09088 screenA537900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9056 screenA537900Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09088_09120 : List CellEndpoint := [
  ⟨3786782,4052509⟩,
  ⟨3786726,4052457⟩,
  ⟨3786671,4052406⟩,
  ⟨3786616,4052354⟩,
  ⟨3786560,4052303⟩,
  ⟨3786505,4052252⟩,
  ⟨3786450,4052200⟩,
  ⟨3786395,4052149⟩,
  ⟨3786339,4052097⟩,
  ⟨3786284,4052046⟩,
  ⟨3786229,4051994⟩,
  ⟨3786174,4051943⟩,
  ⟨3786118,4051892⟩,
  ⟨3786063,4051840⟩,
  ⟨3786008,4051789⟩,
  ⟨3785953,4051737⟩,
  ⟨3785897,4051686⟩,
  ⟨3785842,4051635⟩,
  ⟨3785787,4051583⟩,
  ⟨3785732,4051532⟩,
  ⟨3785677,4051480⟩,
  ⟨3785621,4051429⟩,
  ⟨3785566,4051378⟩,
  ⟨3785511,4051326⟩,
  ⟨3785456,4051275⟩,
  ⟨3785401,4051224⟩,
  ⟨3785346,4051172⟩,
  ⟨3785290,4051121⟩,
  ⟨3785235,4051070⟩,
  ⟨3785180,4051018⟩,
  ⟨3785125,4050967⟩,
  ⟨3785070,4050916⟩
]

theorem screenA537900Block09088_09120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09088 screenA537900Boundary09120 screenA537900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9088 screenA537900Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09120_09152 : List CellEndpoint := [
  ⟨3785015,4050864⟩,
  ⟨3784960,4050813⟩,
  ⟨3784904,4050762⟩,
  ⟨3784849,4050710⟩,
  ⟨3784794,4050659⟩,
  ⟨3784739,4050608⟩,
  ⟨3784684,4050557⟩,
  ⟨3784629,4050505⟩,
  ⟨3784574,4050454⟩,
  ⟨3784519,4050403⟩,
  ⟨3784464,4050352⟩,
  ⟨3784408,4050300⟩,
  ⟨3784353,4050249⟩,
  ⟨3784298,4050198⟩,
  ⟨3784243,4050147⟩,
  ⟨3784188,4050095⟩,
  ⟨3784133,4050044⟩,
  ⟨3784078,4049993⟩,
  ⟨3784023,4049942⟩,
  ⟨3783968,4049890⟩,
  ⟨3783913,4049839⟩,
  ⟨3783858,4049788⟩,
  ⟨3783803,4049737⟩,
  ⟨3783748,4049686⟩,
  ⟨3783693,4049634⟩,
  ⟨3783638,4049583⟩,
  ⟨3783583,4049532⟩,
  ⟨3783528,4049481⟩,
  ⟨3783473,4049430⟩,
  ⟨3783418,4049379⟩,
  ⟨3783363,4049327⟩,
  ⟨3783308,4049276⟩
]

theorem screenA537900Block09120_09152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09120 screenA537900Boundary09152 screenA537900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9120 screenA537900Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09152_09184 : List CellEndpoint := [
  ⟨3783253,4049225⟩,
  ⟨3783198,4049174⟩,
  ⟨3783143,4049123⟩,
  ⟨3783088,4049072⟩,
  ⟨3783033,4049020⟩,
  ⟨3782978,4048969⟩,
  ⟨3782923,4048918⟩,
  ⟨3782868,4048867⟩,
  ⟨3782813,4048816⟩,
  ⟨3782758,4048765⟩,
  ⟨3782704,4048714⟩,
  ⟨3782649,4048663⟩,
  ⟨3782594,4048612⟩,
  ⟨3782539,4048561⟩,
  ⟨3782484,4048509⟩,
  ⟨3782429,4048458⟩,
  ⟨3782374,4048407⟩,
  ⟨3782319,4048356⟩,
  ⟨3782264,4048305⟩,
  ⟨3782209,4048254⟩,
  ⟨3782154,4048203⟩,
  ⟨3782100,4048152⟩,
  ⟨3782045,4048101⟩,
  ⟨3781990,4048050⟩,
  ⟨3781935,4047999⟩,
  ⟨3781880,4047948⟩,
  ⟨3781825,4047897⟩,
  ⟨3781770,4047846⟩,
  ⟨3781716,4047795⟩,
  ⟨3781661,4047744⟩,
  ⟨3781606,4047693⟩,
  ⟨3781551,4047642⟩
]

theorem screenA537900Block09152_09184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09152 screenA537900Boundary09184 screenA537900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9152 screenA537900Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09184_09216 : List CellEndpoint := [
  ⟨3781496,4047591⟩,
  ⟨3781442,4047540⟩,
  ⟨3781387,4047489⟩,
  ⟨3781332,4047438⟩,
  ⟨3781277,4047387⟩,
  ⟨3781222,4047336⟩,
  ⟨3781168,4047285⟩,
  ⟨3781113,4047234⟩,
  ⟨3781058,4047183⟩,
  ⟨3781003,4047132⟩,
  ⟨3780948,4047081⟩,
  ⟨3780894,4047030⟩,
  ⟨3780839,4046979⟩,
  ⟨3780784,4046928⟩,
  ⟨3780729,4046878⟩,
  ⟨3780675,4046827⟩,
  ⟨3780620,4046776⟩,
  ⟨3780565,4046725⟩,
  ⟨3780510,4046674⟩,
  ⟨3780456,4046623⟩,
  ⟨3780401,4046572⟩,
  ⟨3780346,4046521⟩,
  ⟨3780292,4046470⟩,
  ⟨3780237,4046419⟩,
  ⟨3780182,4046369⟩,
  ⟨3780127,4046318⟩,
  ⟨3780073,4046267⟩,
  ⟨3780018,4046216⟩,
  ⟨3779963,4046165⟩,
  ⟨3779909,4046114⟩,
  ⟨3779854,4046063⟩,
  ⟨3779799,4046013⟩
]

theorem screenA537900Block09184_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09184 screenA537900Boundary09216 screenA537900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9184 screenA537900Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08704_08768 : List CellEndpoint := screenA537900Rows08704_08736++screenA537900Rows08736_08768
theorem screenA537900Block08704_08768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08704 screenA537900Boundary08768 screenA537900Rows08704_08768 :=
  screenA537900Block08704_08736.append screenA537900Block08736_08768

def screenA537900Rows08768_08832 : List CellEndpoint := screenA537900Rows08768_08800++screenA537900Rows08800_08832
theorem screenA537900Block08768_08832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08768 screenA537900Boundary08832 screenA537900Rows08768_08832 :=
  screenA537900Block08768_08800.append screenA537900Block08800_08832

def screenA537900Rows08704_08832 : List CellEndpoint := screenA537900Rows08704_08768++screenA537900Rows08768_08832
theorem screenA537900Block08704_08832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08704 screenA537900Boundary08832 screenA537900Rows08704_08832 :=
  screenA537900Block08704_08768.append screenA537900Block08768_08832

def screenA537900Rows08832_08896 : List CellEndpoint := screenA537900Rows08832_08864++screenA537900Rows08864_08896
theorem screenA537900Block08832_08896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08832 screenA537900Boundary08896 screenA537900Rows08832_08896 :=
  screenA537900Block08832_08864.append screenA537900Block08864_08896

def screenA537900Rows08896_08960 : List CellEndpoint := screenA537900Rows08896_08928++screenA537900Rows08928_08960
theorem screenA537900Block08896_08960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08896 screenA537900Boundary08960 screenA537900Rows08896_08960 :=
  screenA537900Block08896_08928.append screenA537900Block08928_08960

def screenA537900Rows08832_08960 : List CellEndpoint := screenA537900Rows08832_08896++screenA537900Rows08896_08960
theorem screenA537900Block08832_08960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08832 screenA537900Boundary08960 screenA537900Rows08832_08960 :=
  screenA537900Block08832_08896.append screenA537900Block08896_08960

def screenA537900Rows08704_08960 : List CellEndpoint := screenA537900Rows08704_08832++screenA537900Rows08832_08960
theorem screenA537900Block08704_08960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08704 screenA537900Boundary08960 screenA537900Rows08704_08960 :=
  screenA537900Block08704_08832.append screenA537900Block08832_08960

def screenA537900Rows08960_09024 : List CellEndpoint := screenA537900Rows08960_08992++screenA537900Rows08992_09024
theorem screenA537900Block08960_09024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08960 screenA537900Boundary09024 screenA537900Rows08960_09024 :=
  screenA537900Block08960_08992.append screenA537900Block08992_09024

def screenA537900Rows09024_09088 : List CellEndpoint := screenA537900Rows09024_09056++screenA537900Rows09056_09088
theorem screenA537900Block09024_09088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09024 screenA537900Boundary09088 screenA537900Rows09024_09088 :=
  screenA537900Block09024_09056.append screenA537900Block09056_09088

def screenA537900Rows08960_09088 : List CellEndpoint := screenA537900Rows08960_09024++screenA537900Rows09024_09088
theorem screenA537900Block08960_09088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08960 screenA537900Boundary09088 screenA537900Rows08960_09088 :=
  screenA537900Block08960_09024.append screenA537900Block09024_09088

def screenA537900Rows09088_09152 : List CellEndpoint := screenA537900Rows09088_09120++screenA537900Rows09120_09152
theorem screenA537900Block09088_09152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09088 screenA537900Boundary09152 screenA537900Rows09088_09152 :=
  screenA537900Block09088_09120.append screenA537900Block09120_09152

def screenA537900Rows09152_09216 : List CellEndpoint := screenA537900Rows09152_09184++screenA537900Rows09184_09216
theorem screenA537900Block09152_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09152 screenA537900Boundary09216 screenA537900Rows09152_09216 :=
  screenA537900Block09152_09184.append screenA537900Block09184_09216

def screenA537900Rows09088_09216 : List CellEndpoint := screenA537900Rows09088_09152++screenA537900Rows09152_09216
theorem screenA537900Block09088_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09088 screenA537900Boundary09216 screenA537900Rows09088_09216 :=
  screenA537900Block09088_09152.append screenA537900Block09152_09216

def screenA537900Rows08960_09216 : List CellEndpoint := screenA537900Rows08960_09088++screenA537900Rows09088_09216
theorem screenA537900Block08960_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08960 screenA537900Boundary09216 screenA537900Rows08960_09216 :=
  screenA537900Block08960_09088.append screenA537900Block09088_09216

def screenA537900Rows08704_09216 : List CellEndpoint := screenA537900Rows08704_08960++screenA537900Rows08960_09216
theorem screenA537900Block08704_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08704 screenA537900Boundary09216 screenA537900Rows08704_09216 :=
  screenA537900Block08704_08960.append screenA537900Block08960_09216

end V8.RealModel.ScreenGrid
