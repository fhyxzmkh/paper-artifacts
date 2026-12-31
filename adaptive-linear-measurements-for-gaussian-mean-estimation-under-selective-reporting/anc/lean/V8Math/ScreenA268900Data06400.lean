import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows06400_06432 : List CellEndpoint := [
  ⟨3778042,4043530⟩,
  ⟨3777964,4043456⟩,
  ⟨3777886,4043383⟩,
  ⟨3777809,4043310⟩,
  ⟨3777731,4043237⟩,
  ⟨3777653,4043164⟩,
  ⟨3777575,4043090⟩,
  ⟨3777497,4043017⟩,
  ⟨3777419,4042944⟩,
  ⟨3777341,4042871⟩,
  ⟨3777263,4042798⟩,
  ⟨3777186,4042725⟩,
  ⟨3777108,4042652⟩,
  ⟨3777030,4042578⟩,
  ⟨3776952,4042505⟩,
  ⟨3776874,4042432⟩,
  ⟨3776797,4042359⟩,
  ⟨3776719,4042286⟩,
  ⟨3776641,4042213⟩,
  ⟨3776563,4042140⟩,
  ⟨3776486,4042067⟩,
  ⟨3776408,4041994⟩,
  ⟨3776330,4041921⟩,
  ⟨3776252,4041848⟩,
  ⟨3776175,4041775⟩,
  ⟨3776097,4041702⟩,
  ⟨3776019,4041629⟩,
  ⟨3775942,4041556⟩,
  ⟨3775864,4041483⟩,
  ⟨3775787,4041410⟩,
  ⟨3775709,4041337⟩,
  ⟨3775631,4041264⟩
]

theorem screenA268900Block06400_06432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06400 screenA268900Boundary06432 screenA268900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6400 screenA268900Rows06400_06432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06432_06464 : List CellEndpoint := [
  ⟨3775554,4041191⟩,
  ⟨3775476,4041118⟩,
  ⟨3775398,4041046⟩,
  ⟨3775321,4040973⟩,
  ⟨3775243,4040900⟩,
  ⟨3775166,4040827⟩,
  ⟨3775088,4040754⟩,
  ⟨3775011,4040681⟩,
  ⟨3774933,4040608⟩,
  ⟨3774856,4040536⟩,
  ⟨3774778,4040463⟩,
  ⟨3774701,4040390⟩,
  ⟨3774623,4040317⟩,
  ⟨3774546,4040244⟩,
  ⟨3774468,4040172⟩,
  ⟨3774391,4040099⟩,
  ⟨3774313,4040026⟩,
  ⟨3774236,4039953⟩,
  ⟨3774159,4039881⟩,
  ⟨3774081,4039808⟩,
  ⟨3774004,4039735⟩,
  ⟨3773926,4039663⟩,
  ⟨3773849,4039590⟩,
  ⟨3773772,4039517⟩,
  ⟨3773694,4039445⟩,
  ⟨3773617,4039372⟩,
  ⟨3773540,4039299⟩,
  ⟨3773462,4039227⟩,
  ⟨3773385,4039154⟩,
  ⟨3773308,4039081⟩,
  ⟨3773230,4039009⟩,
  ⟨3773153,4038936⟩
]

theorem screenA268900Block06432_06464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06432 screenA268900Boundary06464 screenA268900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6432 screenA268900Rows06432_06464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06464_06496 : List CellEndpoint := [
  ⟨3773076,4038864⟩,
  ⟨3772998,4038791⟩,
  ⟨3772921,4038718⟩,
  ⟨3772844,4038646⟩,
  ⟨3772767,4038573⟩,
  ⟨3772690,4038501⟩,
  ⟨3772612,4038428⟩,
  ⟨3772535,4038356⟩,
  ⟨3772458,4038283⟩,
  ⟨3772381,4038211⟩,
  ⟨3772304,4038138⟩,
  ⟨3772226,4038066⟩,
  ⟨3772149,4037993⟩,
  ⟨3772072,4037921⟩,
  ⟨3771995,4037848⟩,
  ⟨3771918,4037776⟩,
  ⟨3771841,4037703⟩,
  ⟨3771764,4037631⟩,
  ⟨3771687,4037559⟩,
  ⟨3771610,4037486⟩,
  ⟨3771532,4037414⟩,
  ⟨3771455,4037341⟩,
  ⟨3771378,4037269⟩,
  ⟨3771301,4037197⟩,
  ⟨3771224,4037124⟩,
  ⟨3771147,4037052⟩,
  ⟨3771070,4036980⟩,
  ⟨3770993,4036907⟩,
  ⟨3770916,4036835⟩,
  ⟨3770839,4036763⟩,
  ⟨3770762,4036690⟩,
  ⟨3770685,4036618⟩
]

theorem screenA268900Block06464_06496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06464 screenA268900Boundary06496 screenA268900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6464 screenA268900Rows06464_06496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06496_06528 : List CellEndpoint := [
  ⟨3770608,4036546⟩,
  ⟨3770532,4036474⟩,
  ⟨3770455,4036401⟩,
  ⟨3770378,4036329⟩,
  ⟨3770301,4036257⟩,
  ⟨3770224,4036185⟩,
  ⟨3770147,4036113⟩,
  ⟨3770070,4036040⟩,
  ⟨3769993,4035968⟩,
  ⟨3769916,4035896⟩,
  ⟨3769840,4035824⟩,
  ⟨3769763,4035752⟩,
  ⟨3769686,4035679⟩,
  ⟨3769609,4035607⟩,
  ⟨3769532,4035535⟩,
  ⟨3769456,4035463⟩,
  ⟨3769379,4035391⟩,
  ⟨3769302,4035319⟩,
  ⟨3769225,4035247⟩,
  ⟨3769149,4035175⟩,
  ⟨3769072,4035103⟩,
  ⟨3768995,4035031⟩,
  ⟨3768918,4034958⟩,
  ⟨3768842,4034886⟩,
  ⟨3768765,4034814⟩,
  ⟨3768688,4034742⟩,
  ⟨3768612,4034670⟩,
  ⟨3768535,4034598⟩,
  ⟨3768458,4034526⟩,
  ⟨3768382,4034454⟩,
  ⟨3768305,4034382⟩,
  ⟨3768228,4034310⟩
]

theorem screenA268900Block06496_06528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06496 screenA268900Boundary06528 screenA268900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6496 screenA268900Rows06496_06528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06528_06560 : List CellEndpoint := [
  ⟨3768152,4034239⟩,
  ⟨3768075,4034167⟩,
  ⟨3767999,4034095⟩,
  ⟨3767922,4034023⟩,
  ⟨3767846,4033951⟩,
  ⟨3767769,4033879⟩,
  ⟨3767692,4033807⟩,
  ⟨3767616,4033735⟩,
  ⟨3767539,4033663⟩,
  ⟨3767463,4033591⟩,
  ⟨3767386,4033520⟩,
  ⟨3767310,4033448⟩,
  ⟨3767233,4033376⟩,
  ⟨3767157,4033304⟩,
  ⟨3767080,4033232⟩,
  ⟨3767004,4033160⟩,
  ⟨3766927,4033089⟩,
  ⟨3766851,4033017⟩,
  ⟨3766775,4032945⟩,
  ⟨3766698,4032873⟩,
  ⟨3766622,4032802⟩,
  ⟨3766545,4032730⟩,
  ⟨3766469,4032658⟩,
  ⟨3766393,4032586⟩,
  ⟨3766316,4032515⟩,
  ⟨3766240,4032443⟩,
  ⟨3766164,4032371⟩,
  ⟨3766087,4032300⟩,
  ⟨3766011,4032228⟩,
  ⟨3765935,4032156⟩,
  ⟨3765858,4032085⟩,
  ⟨3765782,4032013⟩
]

theorem screenA268900Block06528_06560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06528 screenA268900Boundary06560 screenA268900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6528 screenA268900Rows06528_06560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06560_06592 : List CellEndpoint := [
  ⟨3765706,4031941⟩,
  ⟨3765629,4031870⟩,
  ⟨3765553,4031798⟩,
  ⟨3765477,4031726⟩,
  ⟨3765401,4031655⟩,
  ⟨3765324,4031583⟩,
  ⟨3765248,4031512⟩,
  ⟨3765172,4031440⟩,
  ⟨3765096,4031368⟩,
  ⟨3765019,4031297⟩,
  ⟨3764943,4031225⟩,
  ⟨3764867,4031154⟩,
  ⟨3764791,4031082⟩,
  ⟨3764715,4031011⟩,
  ⟨3764639,4030939⟩,
  ⟨3764563,4030868⟩,
  ⟨3764486,4030796⟩,
  ⟨3764410,4030725⟩,
  ⟨3764334,4030653⟩,
  ⟨3764258,4030582⟩,
  ⟨3764182,4030511⟩,
  ⟨3764106,4030439⟩,
  ⟨3764030,4030368⟩,
  ⟨3763954,4030296⟩,
  ⟨3763878,4030225⟩,
  ⟨3763802,4030153⟩,
  ⟨3763726,4030082⟩,
  ⟨3763650,4030011⟩,
  ⟨3763574,4029939⟩,
  ⟨3763498,4029868⟩,
  ⟨3763422,4029797⟩,
  ⟨3763346,4029725⟩
]

theorem screenA268900Block06560_06592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06560 screenA268900Boundary06592 screenA268900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6560 screenA268900Rows06560_06592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06592_06624 : List CellEndpoint := [
  ⟨3763270,4029654⟩,
  ⟨3763194,4029583⟩,
  ⟨3763118,4029511⟩,
  ⟨3763042,4029440⟩,
  ⟨3762966,4029369⟩,
  ⟨3762890,4029297⟩,
  ⟨3762814,4029226⟩,
  ⟨3762738,4029155⟩,
  ⟨3762662,4029084⟩,
  ⟨3762587,4029012⟩,
  ⟨3762511,4028941⟩,
  ⟨3762435,4028870⟩,
  ⟨3762359,4028799⟩,
  ⟨3762283,4028728⟩,
  ⟨3762207,4028656⟩,
  ⟨3762131,4028585⟩,
  ⟨3762056,4028514⟩,
  ⟨3761980,4028443⟩,
  ⟨3761904,4028372⟩,
  ⟨3761828,4028301⟩,
  ⟨3761753,4028229⟩,
  ⟨3761677,4028158⟩,
  ⟨3761601,4028087⟩,
  ⟨3761525,4028016⟩,
  ⟨3761450,4027945⟩,
  ⟨3761374,4027874⟩,
  ⟨3761298,4027803⟩,
  ⟨3761222,4027732⟩,
  ⟨3761147,4027661⟩,
  ⟨3761071,4027590⟩,
  ⟨3760995,4027519⟩,
  ⟨3760920,4027448⟩
]

theorem screenA268900Block06592_06624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06592 screenA268900Boundary06624 screenA268900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6592 screenA268900Rows06592_06624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06624_06656 : List CellEndpoint := [
  ⟨3760844,4027377⟩,
  ⟨3760769,4027306⟩,
  ⟨3760693,4027235⟩,
  ⟨3760617,4027164⟩,
  ⟨3760542,4027093⟩,
  ⟨3760466,4027022⟩,
  ⟨3760391,4026951⟩,
  ⟨3760315,4026880⟩,
  ⟨3760239,4026809⟩,
  ⟨3760164,4026738⟩,
  ⟨3760088,4026667⟩,
  ⟨3760013,4026596⟩,
  ⟨3759937,4026525⟩,
  ⟨3759862,4026454⟩,
  ⟨3759786,4026383⟩,
  ⟨3759711,4026312⟩,
  ⟨3759635,4026242⟩,
  ⟨3759560,4026171⟩,
  ⟨3759484,4026100⟩,
  ⟨3759409,4026029⟩,
  ⟨3759333,4025958⟩,
  ⟨3759258,4025887⟩,
  ⟨3759183,4025817⟩,
  ⟨3759107,4025746⟩,
  ⟨3759032,4025675⟩,
  ⟨3758956,4025604⟩,
  ⟨3758881,4025533⟩,
  ⟨3758806,4025463⟩,
  ⟨3758730,4025392⟩,
  ⟨3758655,4025321⟩,
  ⟨3758579,4025250⟩,
  ⟨3758504,4025180⟩
]

theorem screenA268900Block06624_06656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06624 screenA268900Boundary06656 screenA268900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6624 screenA268900Rows06624_06656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06400_06464 : List CellEndpoint := screenA268900Rows06400_06432++screenA268900Rows06432_06464
theorem screenA268900Block06400_06464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06400 screenA268900Boundary06464 screenA268900Rows06400_06464 :=
  screenA268900Block06400_06432.append screenA268900Block06432_06464

def screenA268900Rows06464_06528 : List CellEndpoint := screenA268900Rows06464_06496++screenA268900Rows06496_06528
theorem screenA268900Block06464_06528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06464 screenA268900Boundary06528 screenA268900Rows06464_06528 :=
  screenA268900Block06464_06496.append screenA268900Block06496_06528

def screenA268900Rows06400_06528 : List CellEndpoint := screenA268900Rows06400_06464++screenA268900Rows06464_06528
theorem screenA268900Block06400_06528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06400 screenA268900Boundary06528 screenA268900Rows06400_06528 :=
  screenA268900Block06400_06464.append screenA268900Block06464_06528

def screenA268900Rows06528_06592 : List CellEndpoint := screenA268900Rows06528_06560++screenA268900Rows06560_06592
theorem screenA268900Block06528_06592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06528 screenA268900Boundary06592 screenA268900Rows06528_06592 :=
  screenA268900Block06528_06560.append screenA268900Block06560_06592

def screenA268900Rows06592_06656 : List CellEndpoint := screenA268900Rows06592_06624++screenA268900Rows06624_06656
theorem screenA268900Block06592_06656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06592 screenA268900Boundary06656 screenA268900Rows06592_06656 :=
  screenA268900Block06592_06624.append screenA268900Block06624_06656

def screenA268900Rows06528_06656 : List CellEndpoint := screenA268900Rows06528_06592++screenA268900Rows06592_06656
theorem screenA268900Block06528_06656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06528 screenA268900Boundary06656 screenA268900Rows06528_06656 :=
  screenA268900Block06528_06592.append screenA268900Block06592_06656

def screenA268900Rows06400_06656 : List CellEndpoint := screenA268900Rows06400_06528++screenA268900Rows06528_06656
theorem screenA268900Block06400_06656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06400 screenA268900Boundary06656 screenA268900Rows06400_06656 :=
  screenA268900Block06400_06528.append screenA268900Block06528_06656

end V8.RealModel.ScreenGrid
