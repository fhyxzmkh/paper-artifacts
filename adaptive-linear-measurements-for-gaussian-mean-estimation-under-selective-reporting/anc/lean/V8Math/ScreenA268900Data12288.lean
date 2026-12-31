import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows12288_12320 : List CellEndpoint := [
  ⟨3435402,3726576⟩,
  ⟨3435357,3726535⟩,
  ⟨3435311,3726494⟩,
  ⟨3435266,3726453⟩,
  ⟨3435220,3726412⟩,
  ⟨3435175,3726371⟩,
  ⟨3435129,3726330⟩,
  ⟨3435084,3726289⟩,
  ⟨3435038,3726248⟩,
  ⟨3434993,3726207⟩,
  ⟨3434948,3726166⟩,
  ⟨3434902,3726125⟩,
  ⟨3434857,3726084⟩,
  ⟨3434811,3726043⟩,
  ⟨3434766,3726002⟩,
  ⟨3434720,3725961⟩,
  ⟨3434675,3725920⟩,
  ⟨3434629,3725879⟩,
  ⟨3434584,3725838⟩,
  ⟨3434539,3725797⟩,
  ⟨3434493,3725756⟩,
  ⟨3434448,3725715⟩,
  ⟨3434402,3725674⟩,
  ⟨3434357,3725633⟩,
  ⟨3434312,3725592⟩,
  ⟨3434266,3725551⟩,
  ⟨3434221,3725510⟩,
  ⟨3434175,3725469⟩,
  ⟨3434130,3725428⟩,
  ⟨3434085,3725387⟩,
  ⟨3434039,3725346⟩,
  ⟨3433994,3725306⟩
]

theorem screenA268900Block12288_12320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12288 screenA268900Boundary12320 screenA268900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12288 screenA268900Rows12288_12320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12320_12352 : List CellEndpoint := [
  ⟨3433948,3725265⟩,
  ⟨3433903,3725224⟩,
  ⟨3433858,3725183⟩,
  ⟨3433812,3725142⟩,
  ⟨3433767,3725101⟩,
  ⟨3433721,3725060⟩,
  ⟨3433676,3725019⟩,
  ⟨3433631,3724978⟩,
  ⟨3433585,3724937⟩,
  ⟨3433540,3724896⟩,
  ⟨3433495,3724855⟩,
  ⟨3433449,3724814⟩,
  ⟨3433404,3724773⟩,
  ⟨3433359,3724732⟩,
  ⟨3433313,3724692⟩,
  ⟨3433268,3724651⟩,
  ⟨3433223,3724610⟩,
  ⟨3433177,3724569⟩,
  ⟨3433132,3724528⟩,
  ⟨3433087,3724487⟩,
  ⟨3433041,3724446⟩,
  ⟨3432996,3724405⟩,
  ⟨3432951,3724364⟩,
  ⟨3432905,3724324⟩,
  ⟨3432860,3724283⟩,
  ⟨3432815,3724242⟩,
  ⟨3432769,3724201⟩,
  ⟨3432724,3724160⟩,
  ⟨3432679,3724119⟩,
  ⟨3432633,3724078⟩,
  ⟨3432588,3724037⟩,
  ⟨3432543,3723997⟩
]

theorem screenA268900Block12320_12352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12320 screenA268900Boundary12352 screenA268900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12320 screenA268900Rows12320_12352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12352_12384 : List CellEndpoint := [
  ⟨3432498,3723956⟩,
  ⟨3432452,3723915⟩,
  ⟨3432407,3723874⟩,
  ⟨3432362,3723833⟩,
  ⟨3432316,3723792⟩,
  ⟨3432271,3723751⟩,
  ⟨3432226,3723711⟩,
  ⟨3432181,3723670⟩,
  ⟨3432135,3723629⟩,
  ⟨3432090,3723588⟩,
  ⟨3432045,3723547⟩,
  ⟨3432000,3723506⟩,
  ⟨3431954,3723466⟩,
  ⟨3431909,3723425⟩,
  ⟨3431864,3723384⟩,
  ⟨3431819,3723343⟩,
  ⟨3431773,3723302⟩,
  ⟨3431728,3723262⟩,
  ⟨3431683,3723221⟩,
  ⟨3431638,3723180⟩,
  ⟨3431592,3723139⟩,
  ⟨3431547,3723098⟩,
  ⟨3431502,3723058⟩,
  ⟨3431457,3723017⟩,
  ⟨3431411,3722976⟩,
  ⟨3431366,3722935⟩,
  ⟨3431321,3722894⟩,
  ⟨3431276,3722854⟩,
  ⟨3431231,3722813⟩,
  ⟨3431185,3722772⟩,
  ⟨3431140,3722731⟩,
  ⟨3431095,3722691⟩
]

theorem screenA268900Block12352_12384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12352 screenA268900Boundary12384 screenA268900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12352 screenA268900Rows12352_12384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12384_12416 : List CellEndpoint := [
  ⟨3431050,3722650⟩,
  ⟨3431004,3722609⟩,
  ⟨3430959,3722568⟩,
  ⟨3430914,3722528⟩,
  ⟨3430869,3722487⟩,
  ⟨3430824,3722446⟩,
  ⟨3430779,3722405⟩,
  ⟨3430733,3722365⟩,
  ⟨3430688,3722324⟩,
  ⟨3430643,3722283⟩,
  ⟨3430598,3722242⟩,
  ⟨3430553,3722202⟩,
  ⟨3430507,3722161⟩,
  ⟨3430462,3722120⟩,
  ⟨3430417,3722079⟩,
  ⟨3430372,3722039⟩,
  ⟨3430327,3721998⟩,
  ⟨3430282,3721957⟩,
  ⟨3430236,3721917⟩,
  ⟨3430191,3721876⟩,
  ⟨3430146,3721835⟩,
  ⟨3430101,3721794⟩,
  ⟨3430056,3721754⟩,
  ⟨3430011,3721713⟩,
  ⟨3429966,3721672⟩,
  ⟨3429920,3721632⟩,
  ⟨3429875,3721591⟩,
  ⟨3429830,3721550⟩,
  ⟨3429785,3721510⟩,
  ⟨3429740,3721469⟩,
  ⟨3429695,3721428⟩,
  ⟨3429650,3721388⟩
]

theorem screenA268900Block12384_12416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12384 screenA268900Boundary12416 screenA268900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12384 screenA268900Rows12384_12416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12416_12448 : List CellEndpoint := [
  ⟨3429605,3721347⟩,
  ⟨3429559,3721306⟩,
  ⟨3429514,3721266⟩,
  ⟨3429469,3721225⟩,
  ⟨3429424,3721184⟩,
  ⟨3429379,3721144⟩,
  ⟨3429334,3721103⟩,
  ⟨3429289,3721062⟩,
  ⟨3429244,3721022⟩,
  ⟨3429199,3720981⟩,
  ⟨3429154,3720940⟩,
  ⟨3429109,3720900⟩,
  ⟨3429063,3720859⟩,
  ⟨3429018,3720818⟩,
  ⟨3428973,3720778⟩,
  ⟨3428928,3720737⟩,
  ⟨3428883,3720697⟩,
  ⟨3428838,3720656⟩,
  ⟨3428793,3720615⟩,
  ⟨3428748,3720575⟩,
  ⟨3428703,3720534⟩,
  ⟨3428658,3720493⟩,
  ⟨3428613,3720453⟩,
  ⟨3428568,3720412⟩,
  ⟨3428523,3720372⟩,
  ⟨3428478,3720331⟩,
  ⟨3428433,3720290⟩,
  ⟨3428388,3720250⟩,
  ⟨3428342,3720209⟩,
  ⟨3428297,3720169⟩,
  ⟨3428252,3720128⟩,
  ⟨3428207,3720087⟩
]

theorem screenA268900Block12416_12448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12416 screenA268900Boundary12448 screenA268900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12416 screenA268900Rows12416_12448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12448_12480 : List CellEndpoint := [
  ⟨3428162,3720047⟩,
  ⟨3428117,3720006⟩,
  ⟨3428072,3719966⟩,
  ⟨3428027,3719925⟩,
  ⟨3427982,3719885⟩,
  ⟨3427937,3719844⟩,
  ⟨3427892,3719803⟩,
  ⟨3427847,3719763⟩,
  ⟨3427802,3719722⟩,
  ⟨3427757,3719682⟩,
  ⟨3427712,3719641⟩,
  ⟨3427667,3719601⟩,
  ⟨3427622,3719560⟩,
  ⟨3427577,3719520⟩,
  ⟨3427532,3719479⟩,
  ⟨3427487,3719439⟩,
  ⟨3427442,3719398⟩,
  ⟨3427397,3719357⟩,
  ⟨3427352,3719317⟩,
  ⟨3427307,3719276⟩,
  ⟨3427262,3719236⟩,
  ⟨3427218,3719195⟩,
  ⟨3427173,3719155⟩,
  ⟨3427128,3719114⟩,
  ⟨3427083,3719074⟩,
  ⟨3427038,3719033⟩,
  ⟨3426993,3718993⟩,
  ⟨3426948,3718952⟩,
  ⟨3426903,3718912⟩,
  ⟨3426858,3718871⟩,
  ⟨3426813,3718831⟩,
  ⟨3426768,3718790⟩
]

theorem screenA268900Block12448_12480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12448 screenA268900Boundary12480 screenA268900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12448 screenA268900Rows12448_12480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12480_12512 : List CellEndpoint := [
  ⟨3426723,3718750⟩,
  ⟨3426678,3718709⟩,
  ⟨3426633,3718669⟩,
  ⟨3426588,3718628⟩,
  ⟨3426543,3718588⟩,
  ⟨3426498,3718547⟩,
  ⟨3426454,3718507⟩,
  ⟨3426409,3718467⟩,
  ⟨3426364,3718426⟩,
  ⟨3426319,3718386⟩,
  ⟨3426274,3718345⟩,
  ⟨3426229,3718305⟩,
  ⟨3426184,3718264⟩,
  ⟨3426139,3718224⟩,
  ⟨3426094,3718183⟩,
  ⟨3426049,3718143⟩,
  ⟨3426005,3718102⟩,
  ⟨3425960,3718062⟩,
  ⟨3425915,3718022⟩,
  ⟨3425870,3717981⟩,
  ⟨3425825,3717941⟩,
  ⟨3425780,3717900⟩,
  ⟨3425735,3717860⟩,
  ⟨3425690,3717819⟩,
  ⟨3425646,3717779⟩,
  ⟨3425601,3717739⟩,
  ⟨3425556,3717698⟩,
  ⟨3425511,3717658⟩,
  ⟨3425466,3717617⟩,
  ⟨3425421,3717577⟩,
  ⟨3425376,3717537⟩,
  ⟨3425332,3717496⟩
]

theorem screenA268900Block12480_12512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12480 screenA268900Boundary12512 screenA268900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12480 screenA268900Rows12480_12512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12512_12544 : List CellEndpoint := [
  ⟨3425287,3717456⟩,
  ⟨3425242,3717415⟩,
  ⟨3425197,3717375⟩,
  ⟨3425152,3717335⟩,
  ⟨3425107,3717294⟩,
  ⟨3425063,3717254⟩,
  ⟨3425018,3717213⟩,
  ⟨3424973,3717173⟩,
  ⟨3424928,3717133⟩,
  ⟨3424883,3717092⟩,
  ⟨3424838,3717052⟩,
  ⟨3424794,3717012⟩,
  ⟨3424749,3716971⟩,
  ⟨3424704,3716931⟩,
  ⟨3424659,3716890⟩,
  ⟨3424614,3716850⟩,
  ⟨3424570,3716810⟩,
  ⟨3424525,3716769⟩,
  ⟨3424480,3716729⟩,
  ⟨3424435,3716689⟩,
  ⟨3424390,3716648⟩,
  ⟨3424346,3716608⟩,
  ⟨3424301,3716568⟩,
  ⟨3424256,3716527⟩,
  ⟨3424211,3716487⟩,
  ⟨3424166,3716447⟩,
  ⟨3424122,3716406⟩,
  ⟨3424077,3716366⟩,
  ⟨3424032,3716326⟩,
  ⟨3423987,3716285⟩,
  ⟨3423943,3716245⟩,
  ⟨3423898,3716205⟩
]

theorem screenA268900Block12512_12544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12512 screenA268900Boundary12544 screenA268900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12512 screenA268900Rows12512_12544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12288_12352 : List CellEndpoint := screenA268900Rows12288_12320++screenA268900Rows12320_12352
theorem screenA268900Block12288_12352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12288 screenA268900Boundary12352 screenA268900Rows12288_12352 :=
  screenA268900Block12288_12320.append screenA268900Block12320_12352

def screenA268900Rows12352_12416 : List CellEndpoint := screenA268900Rows12352_12384++screenA268900Rows12384_12416
theorem screenA268900Block12352_12416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12352 screenA268900Boundary12416 screenA268900Rows12352_12416 :=
  screenA268900Block12352_12384.append screenA268900Block12384_12416

def screenA268900Rows12288_12416 : List CellEndpoint := screenA268900Rows12288_12352++screenA268900Rows12352_12416
theorem screenA268900Block12288_12416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12288 screenA268900Boundary12416 screenA268900Rows12288_12416 :=
  screenA268900Block12288_12352.append screenA268900Block12352_12416

def screenA268900Rows12416_12480 : List CellEndpoint := screenA268900Rows12416_12448++screenA268900Rows12448_12480
theorem screenA268900Block12416_12480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12416 screenA268900Boundary12480 screenA268900Rows12416_12480 :=
  screenA268900Block12416_12448.append screenA268900Block12448_12480

def screenA268900Rows12480_12544 : List CellEndpoint := screenA268900Rows12480_12512++screenA268900Rows12512_12544
theorem screenA268900Block12480_12544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12480 screenA268900Boundary12544 screenA268900Rows12480_12544 :=
  screenA268900Block12480_12512.append screenA268900Block12512_12544

def screenA268900Rows12416_12544 : List CellEndpoint := screenA268900Rows12416_12480++screenA268900Rows12480_12544
theorem screenA268900Block12416_12544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12416 screenA268900Boundary12544 screenA268900Rows12416_12544 :=
  screenA268900Block12416_12480.append screenA268900Block12480_12544

def screenA268900Rows12288_12544 : List CellEndpoint := screenA268900Rows12288_12416++screenA268900Rows12416_12544
theorem screenA268900Block12288_12544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12288 screenA268900Boundary12544 screenA268900Rows12288_12544 :=
  screenA268900Block12288_12416.append screenA268900Block12416_12544

end V8.RealModel.ScreenGrid
