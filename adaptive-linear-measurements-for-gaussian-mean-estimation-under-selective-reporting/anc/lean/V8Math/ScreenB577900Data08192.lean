import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows08192_08224 : List CellEndpoint := [
  ⟨3856332,4117504⟩,
  ⟨3856272,4117447⟩,
  ⟨3856212,4117391⟩,
  ⟨3856152,4117335⟩,
  ⟨3856092,4117279⟩,
  ⟨3856032,4117222⟩,
  ⟨3855972,4117166⟩,
  ⟨3855912,4117110⟩,
  ⟨3855852,4117054⟩,
  ⟨3855792,4116997⟩,
  ⟨3855732,4116941⟩,
  ⟨3855672,4116885⟩,
  ⟨3855612,4116829⟩,
  ⟨3855552,4116773⟩,
  ⟨3855492,4116716⟩,
  ⟨3855432,4116660⟩,
  ⟨3855372,4116604⟩,
  ⟨3855312,4116548⟩,
  ⟨3855252,4116492⟩,
  ⟨3855193,4116435⟩,
  ⟨3855133,4116379⟩,
  ⟨3855073,4116323⟩,
  ⟨3855013,4116267⟩,
  ⟨3854953,4116211⟩,
  ⟨3854893,4116155⟩,
  ⟨3854833,4116099⟩,
  ⟨3854773,4116042⟩,
  ⟨3854714,4115986⟩,
  ⟨3854654,4115930⟩,
  ⟨3854594,4115874⟩,
  ⟨3854534,4115818⟩,
  ⟨3854474,4115762⟩
]

theorem screenB577900Block08192_08224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary08224 screenB577900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8192 screenB577900Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08224_08256 : List CellEndpoint := [
  ⟨3854414,4115706⟩,
  ⟨3854355,4115650⟩,
  ⟨3854295,4115594⟩,
  ⟨3854235,4115538⟩,
  ⟨3854175,4115481⟩,
  ⟨3854115,4115425⟩,
  ⟨3854056,4115369⟩,
  ⟨3853996,4115313⟩,
  ⟨3853936,4115257⟩,
  ⟨3853876,4115201⟩,
  ⟨3853817,4115145⟩,
  ⟨3853757,4115089⟩,
  ⟨3853697,4115033⟩,
  ⟨3853637,4114977⟩,
  ⟨3853578,4114921⟩,
  ⟨3853518,4114865⟩,
  ⟨3853458,4114809⟩,
  ⟨3853399,4114753⟩,
  ⟨3853339,4114697⟩,
  ⟨3853279,4114641⟩,
  ⟨3853219,4114585⟩,
  ⟨3853160,4114529⟩,
  ⟨3853100,4114473⟩,
  ⟨3853040,4114417⟩,
  ⟨3852981,4114361⟩,
  ⟨3852921,4114306⟩,
  ⟨3852861,4114250⟩,
  ⟨3852802,4114194⟩,
  ⟨3852742,4114138⟩,
  ⟨3852683,4114082⟩,
  ⟨3852623,4114026⟩,
  ⟨3852563,4113970⟩
]

theorem screenB577900Block08224_08256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08224 screenB577900Boundary08256 screenB577900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8224 screenB577900Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08256_08288 : List CellEndpoint := [
  ⟨3852504,4113914⟩,
  ⟨3852444,4113858⟩,
  ⟨3852384,4113802⟩,
  ⟨3852325,4113747⟩,
  ⟨3852265,4113691⟩,
  ⟨3852206,4113635⟩,
  ⟨3852146,4113579⟩,
  ⟨3852087,4113523⟩,
  ⟨3852027,4113467⟩,
  ⟨3851967,4113411⟩,
  ⟨3851908,4113356⟩,
  ⟨3851848,4113300⟩,
  ⟨3851789,4113244⟩,
  ⟨3851729,4113188⟩,
  ⟨3851670,4113132⟩,
  ⟨3851610,4113076⟩,
  ⟨3851551,4113021⟩,
  ⟨3851491,4112965⟩,
  ⟨3851432,4112909⟩,
  ⟨3851372,4112853⟩,
  ⟨3851313,4112798⟩,
  ⟨3851253,4112742⟩,
  ⟨3851194,4112686⟩,
  ⟨3851134,4112630⟩,
  ⟨3851075,4112575⟩,
  ⟨3851015,4112519⟩,
  ⟨3850956,4112463⟩,
  ⟨3850896,4112407⟩,
  ⟨3850837,4112352⟩,
  ⟨3850777,4112296⟩,
  ⟨3850718,4112240⟩,
  ⟨3850658,4112184⟩
]

theorem screenB577900Block08256_08288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08256 screenB577900Boundary08288 screenB577900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8256 screenB577900Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08288_08320 : List CellEndpoint := [
  ⟨3850599,4112129⟩,
  ⟨3850540,4112073⟩,
  ⟨3850480,4112017⟩,
  ⟨3850421,4111962⟩,
  ⟨3850361,4111906⟩,
  ⟨3850302,4111850⟩,
  ⟨3850243,4111795⟩,
  ⟨3850183,4111739⟩,
  ⟨3850124,4111683⟩,
  ⟨3850064,4111628⟩,
  ⟨3850005,4111572⟩,
  ⟨3849946,4111516⟩,
  ⟨3849886,4111461⟩,
  ⟨3849827,4111405⟩,
  ⟨3849768,4111350⟩,
  ⟨3849708,4111294⟩,
  ⟨3849649,4111238⟩,
  ⟨3849590,4111183⟩,
  ⟨3849530,4111127⟩,
  ⟨3849471,4111072⟩,
  ⟨3849412,4111016⟩,
  ⟨3849352,4110960⟩,
  ⟨3849293,4110905⟩,
  ⟨3849234,4110849⟩,
  ⟨3849175,4110794⟩,
  ⟨3849115,4110738⟩,
  ⟨3849056,4110683⟩,
  ⟨3848997,4110627⟩,
  ⟨3848938,4110572⟩,
  ⟨3848878,4110516⟩,
  ⟨3848819,4110461⟩,
  ⟨3848760,4110405⟩
]

theorem screenB577900Block08288_08320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08288 screenB577900Boundary08320 screenB577900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8288 screenB577900Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08320_08352 : List CellEndpoint := [
  ⟨3848701,4110350⟩,
  ⟨3848641,4110294⟩,
  ⟨3848582,4110239⟩,
  ⟨3848523,4110183⟩,
  ⟨3848464,4110128⟩,
  ⟨3848405,4110072⟩,
  ⟨3848345,4110017⟩,
  ⟨3848286,4109961⟩,
  ⟨3848227,4109906⟩,
  ⟨3848168,4109850⟩,
  ⟨3848109,4109795⟩,
  ⟨3848050,4109739⟩,
  ⟨3847990,4109684⟩,
  ⟨3847931,4109629⟩,
  ⟨3847872,4109573⟩,
  ⟨3847813,4109518⟩,
  ⟨3847754,4109462⟩,
  ⟨3847695,4109407⟩,
  ⟨3847636,4109351⟩,
  ⟨3847576,4109296⟩,
  ⟨3847517,4109241⟩,
  ⟨3847458,4109185⟩,
  ⟨3847399,4109130⟩,
  ⟨3847340,4109075⟩,
  ⟨3847281,4109019⟩,
  ⟨3847222,4108964⟩,
  ⟨3847163,4108908⟩,
  ⟨3847104,4108853⟩,
  ⟨3847045,4108798⟩,
  ⟨3846986,4108742⟩,
  ⟨3846927,4108687⟩,
  ⟨3846868,4108632⟩
]

theorem screenB577900Block08320_08352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08320 screenB577900Boundary08352 screenB577900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8320 screenB577900Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08352_08384 : List CellEndpoint := [
  ⟨3846809,4108576⟩,
  ⟨3846750,4108521⟩,
  ⟨3846691,4108466⟩,
  ⟨3846632,4108411⟩,
  ⟨3846573,4108355⟩,
  ⟨3846514,4108300⟩,
  ⟨3846455,4108245⟩,
  ⟨3846396,4108189⟩,
  ⟨3846337,4108134⟩,
  ⟨3846278,4108079⟩,
  ⟨3846219,4108024⟩,
  ⟨3846160,4107968⟩,
  ⟨3846101,4107913⟩,
  ⟨3846042,4107858⟩,
  ⟨3845983,4107803⟩,
  ⟨3845924,4107747⟩,
  ⟨3845865,4107692⟩,
  ⟨3845806,4107637⟩,
  ⟨3845747,4107582⟩,
  ⟨3845688,4107527⟩,
  ⟨3845629,4107471⟩,
  ⟨3845570,4107416⟩,
  ⟨3845511,4107361⟩,
  ⟨3845453,4107306⟩,
  ⟨3845394,4107251⟩,
  ⟨3845335,4107195⟩,
  ⟨3845276,4107140⟩,
  ⟨3845217,4107085⟩,
  ⟨3845158,4107030⟩,
  ⟨3845099,4106975⟩,
  ⟨3845041,4106920⟩,
  ⟨3844982,4106865⟩
]

theorem screenB577900Block08352_08384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08352 screenB577900Boundary08384 screenB577900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8352 screenB577900Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08384_08416 : List CellEndpoint := [
  ⟨3844923,4106809⟩,
  ⟨3844864,4106754⟩,
  ⟨3844805,4106699⟩,
  ⟨3844746,4106644⟩,
  ⟨3844687,4106589⟩,
  ⟨3844629,4106534⟩,
  ⟨3844570,4106479⟩,
  ⟨3844511,4106424⟩,
  ⟨3844452,4106369⟩,
  ⟨3844393,4106314⟩,
  ⟨3844335,4106259⟩,
  ⟨3844276,4106203⟩,
  ⟨3844217,4106148⟩,
  ⟨3844158,4106093⟩,
  ⟨3844100,4106038⟩,
  ⟨3844041,4105983⟩,
  ⟨3843982,4105928⟩,
  ⟨3843923,4105873⟩,
  ⟨3843865,4105818⟩,
  ⟨3843806,4105763⟩,
  ⟨3843747,4105708⟩,
  ⟨3843688,4105653⟩,
  ⟨3843630,4105598⟩,
  ⟨3843571,4105543⟩,
  ⟨3843512,4105488⟩,
  ⟨3843454,4105433⟩,
  ⟨3843395,4105378⟩,
  ⟨3843336,4105323⟩,
  ⟨3843277,4105268⟩,
  ⟨3843219,4105213⟩,
  ⟨3843160,4105158⟩,
  ⟨3843101,4105103⟩
]

theorem screenB577900Block08384_08416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08384 screenB577900Boundary08416 screenB577900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8384 screenB577900Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08416_08448 : List CellEndpoint := [
  ⟨3843043,4105049⟩,
  ⟨3842984,4104994⟩,
  ⟨3842926,4104939⟩,
  ⟨3842867,4104884⟩,
  ⟨3842808,4104829⟩,
  ⟨3842750,4104774⟩,
  ⟨3842691,4104719⟩,
  ⟨3842632,4104664⟩,
  ⟨3842574,4104609⟩,
  ⟨3842515,4104554⟩,
  ⟨3842457,4104499⟩,
  ⟨3842398,4104445⟩,
  ⟨3842339,4104390⟩,
  ⟨3842281,4104335⟩,
  ⟨3842222,4104280⟩,
  ⟨3842164,4104225⟩,
  ⟨3842105,4104170⟩,
  ⟨3842047,4104115⟩,
  ⟨3841988,4104061⟩,
  ⟨3841930,4104006⟩,
  ⟨3841871,4103951⟩,
  ⟨3841812,4103896⟩,
  ⟨3841754,4103841⟩,
  ⟨3841695,4103787⟩,
  ⟨3841637,4103732⟩,
  ⟨3841578,4103677⟩,
  ⟨3841520,4103622⟩,
  ⟨3841461,4103567⟩,
  ⟨3841403,4103513⟩,
  ⟨3841344,4103458⟩,
  ⟨3841286,4103403⟩,
  ⟨3841227,4103348⟩
]

theorem screenB577900Block08416_08448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08416 screenB577900Boundary08448 screenB577900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8416 screenB577900Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08448_08480 : List CellEndpoint := [
  ⟨3841169,4103294⟩,
  ⟨3841111,4103239⟩,
  ⟨3841052,4103184⟩,
  ⟨3840994,4103129⟩,
  ⟨3840935,4103075⟩,
  ⟨3840877,4103020⟩,
  ⟨3840818,4102965⟩,
  ⟨3840760,4102911⟩,
  ⟨3840702,4102856⟩,
  ⟨3840643,4102801⟩,
  ⟨3840585,4102746⟩,
  ⟨3840526,4102692⟩,
  ⟨3840468,4102637⟩,
  ⟨3840410,4102582⟩,
  ⟨3840351,4102528⟩,
  ⟨3840293,4102473⟩,
  ⟨3840234,4102418⟩,
  ⟨3840176,4102364⟩,
  ⟨3840118,4102309⟩,
  ⟨3840059,4102254⟩,
  ⟨3840001,4102200⟩,
  ⟨3839943,4102145⟩,
  ⟨3839884,4102091⟩,
  ⟨3839826,4102036⟩,
  ⟨3839768,4101981⟩,
  ⟨3839709,4101927⟩,
  ⟨3839651,4101872⟩,
  ⟨3839593,4101818⟩,
  ⟨3839535,4101763⟩,
  ⟨3839476,4101708⟩,
  ⟨3839418,4101654⟩,
  ⟨3839360,4101599⟩
]

theorem screenB577900Block08448_08480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08448 screenB577900Boundary08480 screenB577900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8448 screenB577900Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08480_08512 : List CellEndpoint := [
  ⟨3839301,4101545⟩,
  ⟨3839243,4101490⟩,
  ⟨3839185,4101436⟩,
  ⟨3839127,4101381⟩,
  ⟨3839068,4101326⟩,
  ⟨3839010,4101272⟩,
  ⟨3838952,4101217⟩,
  ⟨3838894,4101163⟩,
  ⟨3838836,4101108⟩,
  ⟨3838777,4101054⟩,
  ⟨3838719,4100999⟩,
  ⟨3838661,4100945⟩,
  ⟨3838603,4100890⟩,
  ⟨3838545,4100836⟩,
  ⟨3838486,4100781⟩,
  ⟨3838428,4100727⟩,
  ⟨3838370,4100672⟩,
  ⟨3838312,4100618⟩,
  ⟨3838254,4100563⟩,
  ⟨3838195,4100509⟩,
  ⟨3838137,4100455⟩,
  ⟨3838079,4100400⟩,
  ⟨3838021,4100346⟩,
  ⟨3837963,4100291⟩,
  ⟨3837905,4100237⟩,
  ⟨3837847,4100182⟩,
  ⟨3837788,4100128⟩,
  ⟨3837730,4100074⟩,
  ⟨3837672,4100019⟩,
  ⟨3837614,4099965⟩,
  ⟨3837556,4099910⟩,
  ⟨3837498,4099856⟩
]

theorem screenB577900Block08480_08512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08480 screenB577900Boundary08512 screenB577900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8480 screenB577900Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08512_08544 : List CellEndpoint := [
  ⟨3837440,4099802⟩,
  ⟨3837382,4099747⟩,
  ⟨3837324,4099693⟩,
  ⟨3837266,4099638⟩,
  ⟨3837207,4099584⟩,
  ⟨3837149,4099530⟩,
  ⟨3837091,4099475⟩,
  ⟨3837033,4099421⟩,
  ⟨3836975,4099367⟩,
  ⟨3836917,4099312⟩,
  ⟨3836859,4099258⟩,
  ⟨3836801,4099204⟩,
  ⟨3836743,4099149⟩,
  ⟨3836685,4099095⟩,
  ⟨3836627,4099041⟩,
  ⟨3836569,4098987⟩,
  ⟨3836511,4098932⟩,
  ⟨3836453,4098878⟩,
  ⟨3836395,4098824⟩,
  ⟨3836337,4098769⟩,
  ⟨3836279,4098715⟩,
  ⟨3836221,4098661⟩,
  ⟨3836163,4098607⟩,
  ⟨3836105,4098552⟩,
  ⟨3836047,4098498⟩,
  ⟨3835989,4098444⟩,
  ⟨3835931,4098390⟩,
  ⟨3835873,4098335⟩,
  ⟨3835815,4098281⟩,
  ⟨3835758,4098227⟩,
  ⟨3835700,4098173⟩,
  ⟨3835642,4098119⟩
]

theorem screenB577900Block08512_08544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08512 screenB577900Boundary08544 screenB577900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8512 screenB577900Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08544_08576 : List CellEndpoint := [
  ⟨3835584,4098064⟩,
  ⟨3835526,4098010⟩,
  ⟨3835468,4097956⟩,
  ⟨3835410,4097902⟩,
  ⟨3835352,4097848⟩,
  ⟨3835294,4097793⟩,
  ⟨3835236,4097739⟩,
  ⟨3835179,4097685⟩,
  ⟨3835121,4097631⟩,
  ⟨3835063,4097577⟩,
  ⟨3835005,4097523⟩,
  ⟨3834947,4097469⟩,
  ⟨3834889,4097414⟩,
  ⟨3834832,4097360⟩,
  ⟨3834774,4097306⟩,
  ⟨3834716,4097252⟩,
  ⟨3834658,4097198⟩,
  ⟨3834600,4097144⟩,
  ⟨3834542,4097090⟩,
  ⟨3834485,4097036⟩,
  ⟨3834427,4096982⟩,
  ⟨3834369,4096927⟩,
  ⟨3834311,4096873⟩,
  ⟨3834254,4096819⟩,
  ⟨3834196,4096765⟩,
  ⟨3834138,4096711⟩,
  ⟨3834080,4096657⟩,
  ⟨3834023,4096603⟩,
  ⟨3833965,4096549⟩,
  ⟨3833907,4096495⟩,
  ⟨3833849,4096441⟩,
  ⟨3833792,4096387⟩
]

theorem screenB577900Block08544_08576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08544 screenB577900Boundary08576 screenB577900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8544 screenB577900Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08576_08608 : List CellEndpoint := [
  ⟨3833734,4096333⟩,
  ⟨3833676,4096279⟩,
  ⟨3833618,4096225⟩,
  ⟨3833561,4096171⟩,
  ⟨3833503,4096117⟩,
  ⟨3833445,4096063⟩,
  ⟨3833388,4096009⟩,
  ⟨3833330,4095955⟩,
  ⟨3833272,4095901⟩,
  ⟨3833215,4095847⟩,
  ⟨3833157,4095793⟩,
  ⟨3833099,4095739⟩,
  ⟨3833042,4095685⟩,
  ⟨3832984,4095631⟩,
  ⟨3832926,4095577⟩,
  ⟨3832869,4095523⟩,
  ⟨3832811,4095469⟩,
  ⟨3832754,4095416⟩,
  ⟨3832696,4095362⟩,
  ⟨3832638,4095308⟩,
  ⟨3832581,4095254⟩,
  ⟨3832523,4095200⟩,
  ⟨3832466,4095146⟩,
  ⟨3832408,4095092⟩,
  ⟨3832350,4095038⟩,
  ⟨3832293,4094984⟩,
  ⟨3832235,4094931⟩,
  ⟨3832178,4094877⟩,
  ⟨3832120,4094823⟩,
  ⟨3832063,4094769⟩,
  ⟨3832005,4094715⟩,
  ⟨3831948,4094661⟩
]

theorem screenB577900Block08576_08608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08576 screenB577900Boundary08608 screenB577900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8576 screenB577900Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08608_08640 : List CellEndpoint := [
  ⟨3831890,4094607⟩,
  ⟨3831832,4094554⟩,
  ⟨3831775,4094500⟩,
  ⟨3831717,4094446⟩,
  ⟨3831660,4094392⟩,
  ⟨3831602,4094338⟩,
  ⟨3831545,4094285⟩,
  ⟨3831487,4094231⟩,
  ⟨3831430,4094177⟩,
  ⟨3831372,4094123⟩,
  ⟨3831315,4094069⟩,
  ⟨3831257,4094016⟩,
  ⟨3831200,4093962⟩,
  ⟨3831143,4093908⟩,
  ⟨3831085,4093854⟩,
  ⟨3831028,4093801⟩,
  ⟨3830970,4093747⟩,
  ⟨3830913,4093693⟩,
  ⟨3830855,4093639⟩,
  ⟨3830798,4093586⟩,
  ⟨3830740,4093532⟩,
  ⟨3830683,4093478⟩,
  ⟨3830626,4093424⟩,
  ⟨3830568,4093371⟩,
  ⟨3830511,4093317⟩,
  ⟨3830453,4093263⟩,
  ⟨3830396,4093210⟩,
  ⟨3830339,4093156⟩,
  ⟨3830281,4093102⟩,
  ⟨3830224,4093049⟩,
  ⟨3830166,4092995⟩,
  ⟨3830109,4092941⟩
]

theorem screenB577900Block08608_08640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08608 screenB577900Boundary08640 screenB577900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8608 screenB577900Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08640_08672 : List CellEndpoint := [
  ⟨3830052,4092888⟩,
  ⟨3829994,4092834⟩,
  ⟨3829937,4092780⟩,
  ⟨3829880,4092727⟩,
  ⟨3829822,4092673⟩,
  ⟨3829765,4092619⟩,
  ⟨3829708,4092566⟩,
  ⟨3829650,4092512⟩,
  ⟨3829593,4092459⟩,
  ⟨3829536,4092405⟩,
  ⟨3829478,4092351⟩,
  ⟨3829421,4092298⟩,
  ⟨3829364,4092244⟩,
  ⟨3829306,4092191⟩,
  ⟨3829249,4092137⟩,
  ⟨3829192,4092083⟩,
  ⟨3829135,4092030⟩,
  ⟨3829077,4091976⟩,
  ⟨3829020,4091923⟩,
  ⟨3828963,4091869⟩,
  ⟨3828906,4091816⟩,
  ⟨3828848,4091762⟩,
  ⟨3828791,4091709⟩,
  ⟨3828734,4091655⟩,
  ⟨3828677,4091601⟩,
  ⟨3828619,4091548⟩,
  ⟨3828562,4091494⟩,
  ⟨3828505,4091441⟩,
  ⟨3828448,4091387⟩,
  ⟨3828391,4091334⟩,
  ⟨3828333,4091280⟩,
  ⟨3828276,4091227⟩
]

theorem screenB577900Block08640_08672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08640 screenB577900Boundary08672 screenB577900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8640 screenB577900Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08672_08704 : List CellEndpoint := [
  ⟨3828219,4091173⟩,
  ⟨3828162,4091120⟩,
  ⟨3828105,4091067⟩,
  ⟨3828047,4091013⟩,
  ⟨3827990,4090960⟩,
  ⟨3827933,4090906⟩,
  ⟨3827876,4090853⟩,
  ⟨3827819,4090799⟩,
  ⟨3827762,4090746⟩,
  ⟨3827705,4090692⟩,
  ⟨3827647,4090639⟩,
  ⟨3827590,4090586⟩,
  ⟨3827533,4090532⟩,
  ⟨3827476,4090479⟩,
  ⟨3827419,4090425⟩,
  ⟨3827362,4090372⟩,
  ⟨3827305,4090319⟩,
  ⟨3827248,4090265⟩,
  ⟨3827191,4090212⟩,
  ⟨3827134,4090158⟩,
  ⟨3827077,4090105⟩,
  ⟨3827019,4090052⟩,
  ⟨3826962,4089998⟩,
  ⟨3826905,4089945⟩,
  ⟨3826848,4089892⟩,
  ⟨3826791,4089838⟩,
  ⟨3826734,4089785⟩,
  ⟨3826677,4089732⟩,
  ⟨3826620,4089678⟩,
  ⟨3826563,4089625⟩,
  ⟨3826506,4089572⟩,
  ⟨3826449,4089518⟩
]

theorem screenB577900Block08672_08704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08672 screenB577900Boundary08704 screenB577900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8672 screenB577900Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08704_08736 : List CellEndpoint := [
  ⟨3826392,4089465⟩,
  ⟨3826335,4089412⟩,
  ⟨3826278,4089358⟩,
  ⟨3826221,4089305⟩,
  ⟨3826164,4089252⟩,
  ⟨3826107,4089199⟩,
  ⟨3826050,4089145⟩,
  ⟨3825993,4089092⟩,
  ⟨3825936,4089039⟩,
  ⟨3825879,4088986⟩,
  ⟨3825823,4088932⟩,
  ⟨3825766,4088879⟩,
  ⟨3825709,4088826⟩,
  ⟨3825652,4088773⟩,
  ⟨3825595,4088719⟩,
  ⟨3825538,4088666⟩,
  ⟨3825481,4088613⟩,
  ⟨3825424,4088560⟩,
  ⟨3825367,4088506⟩,
  ⟨3825310,4088453⟩,
  ⟨3825253,4088400⟩,
  ⟨3825197,4088347⟩,
  ⟨3825140,4088294⟩,
  ⟨3825083,4088241⟩,
  ⟨3825026,4088187⟩,
  ⟨3824969,4088134⟩,
  ⟨3824912,4088081⟩,
  ⟨3824855,4088028⟩,
  ⟨3824798,4087975⟩,
  ⟨3824742,4087922⟩,
  ⟨3824685,4087868⟩,
  ⟨3824628,4087815⟩
]

theorem screenB577900Block08704_08736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08704 screenB577900Boundary08736 screenB577900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8704 screenB577900Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08736_08768 : List CellEndpoint := [
  ⟨3824571,4087762⟩,
  ⟨3824514,4087709⟩,
  ⟨3824458,4087656⟩,
  ⟨3824401,4087603⟩,
  ⟨3824344,4087550⟩,
  ⟨3824287,4087497⟩,
  ⟨3824230,4087444⟩,
  ⟨3824174,4087390⟩,
  ⟨3824117,4087337⟩,
  ⟨3824060,4087284⟩,
  ⟨3824003,4087231⟩,
  ⟨3823946,4087178⟩,
  ⟨3823890,4087125⟩,
  ⟨3823833,4087072⟩,
  ⟨3823776,4087019⟩,
  ⟨3823719,4086966⟩,
  ⟨3823663,4086913⟩,
  ⟨3823606,4086860⟩,
  ⟨3823549,4086807⟩,
  ⟨3823493,4086754⟩,
  ⟨3823436,4086701⟩,
  ⟨3823379,4086648⟩,
  ⟨3823322,4086595⟩,
  ⟨3823266,4086542⟩,
  ⟨3823209,4086489⟩,
  ⟨3823152,4086436⟩,
  ⟨3823096,4086383⟩,
  ⟨3823039,4086330⟩,
  ⟨3822982,4086277⟩,
  ⟨3822926,4086224⟩,
  ⟨3822869,4086171⟩,
  ⟨3822812,4086118⟩
]

theorem screenB577900Block08736_08768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08736 screenB577900Boundary08768 screenB577900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8736 screenB577900Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08768_08800 : List CellEndpoint := [
  ⟨3822756,4086065⟩,
  ⟨3822699,4086012⟩,
  ⟨3822642,4085959⟩,
  ⟨3822586,4085906⟩,
  ⟨3822529,4085853⟩,
  ⟨3822472,4085800⟩,
  ⟨3822416,4085747⟩,
  ⟨3822359,4085694⟩,
  ⟨3822303,4085641⟩,
  ⟨3822246,4085589⟩,
  ⟨3822189,4085536⟩,
  ⟨3822133,4085483⟩,
  ⟨3822076,4085430⟩,
  ⟨3822020,4085377⟩,
  ⟨3821963,4085324⟩,
  ⟨3821906,4085271⟩,
  ⟨3821850,4085218⟩,
  ⟨3821793,4085166⟩,
  ⟨3821737,4085113⟩,
  ⟨3821680,4085060⟩,
  ⟨3821624,4085007⟩,
  ⟨3821567,4084954⟩,
  ⟨3821511,4084901⟩,
  ⟨3821454,4084848⟩,
  ⟨3821398,4084796⟩,
  ⟨3821341,4084743⟩,
  ⟨3821285,4084690⟩,
  ⟨3821228,4084637⟩,
  ⟨3821172,4084584⟩,
  ⟨3821115,4084532⟩,
  ⟨3821059,4084479⟩,
  ⟨3821002,4084426⟩
]

theorem screenB577900Block08768_08800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08768 screenB577900Boundary08800 screenB577900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8768 screenB577900Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08800_08832 : List CellEndpoint := [
  ⟨3820946,4084373⟩,
  ⟨3820889,4084320⟩,
  ⟨3820833,4084268⟩,
  ⟨3820776,4084215⟩,
  ⟨3820720,4084162⟩,
  ⟨3820663,4084109⟩,
  ⟨3820607,4084057⟩,
  ⟨3820550,4084004⟩,
  ⟨3820494,4083951⟩,
  ⟨3820438,4083898⟩,
  ⟨3820381,4083846⟩,
  ⟨3820325,4083793⟩,
  ⟨3820268,4083740⟩,
  ⟨3820212,4083688⟩,
  ⟨3820155,4083635⟩,
  ⟨3820099,4083582⟩,
  ⟨3820043,4083529⟩,
  ⟨3819986,4083477⟩,
  ⟨3819930,4083424⟩,
  ⟨3819874,4083371⟩,
  ⟨3819817,4083319⟩,
  ⟨3819761,4083266⟩,
  ⟨3819705,4083213⟩,
  ⟨3819648,4083161⟩,
  ⟨3819592,4083108⟩,
  ⟨3819535,4083055⟩,
  ⟨3819479,4083003⟩,
  ⟨3819423,4082950⟩,
  ⟨3819366,4082898⟩,
  ⟨3819310,4082845⟩,
  ⟨3819254,4082792⟩,
  ⟨3819198,4082740⟩
]

theorem screenB577900Block08800_08832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08800 screenB577900Boundary08832 screenB577900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8800 screenB577900Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08832_08864 : List CellEndpoint := [
  ⟨3819141,4082687⟩,
  ⟨3819085,4082634⟩,
  ⟨3819029,4082582⟩,
  ⟨3818972,4082529⟩,
  ⟨3818916,4082477⟩,
  ⟨3818860,4082424⟩,
  ⟨3818804,4082371⟩,
  ⟨3818747,4082319⟩,
  ⟨3818691,4082266⟩,
  ⟨3818635,4082214⟩,
  ⟨3818578,4082161⟩,
  ⟨3818522,4082109⟩,
  ⟨3818466,4082056⟩,
  ⟨3818410,4082004⟩,
  ⟨3818354,4081951⟩,
  ⟨3818297,4081899⟩,
  ⟨3818241,4081846⟩,
  ⟨3818185,4081793⟩,
  ⟨3818129,4081741⟩,
  ⟨3818072,4081688⟩,
  ⟨3818016,4081636⟩,
  ⟨3817960,4081583⟩,
  ⟨3817904,4081531⟩,
  ⟨3817848,4081478⟩,
  ⟨3817792,4081426⟩,
  ⟨3817735,4081374⟩,
  ⟨3817679,4081321⟩,
  ⟨3817623,4081269⟩,
  ⟨3817567,4081216⟩,
  ⟨3817511,4081164⟩,
  ⟨3817455,4081111⟩,
  ⟨3817398,4081059⟩
]

theorem screenB577900Block08832_08864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08832 screenB577900Boundary08864 screenB577900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8832 screenB577900Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08864_08896 : List CellEndpoint := [
  ⟨3817342,4081006⟩,
  ⟨3817286,4080954⟩,
  ⟨3817230,4080901⟩,
  ⟨3817174,4080849⟩,
  ⟨3817118,4080797⟩,
  ⟨3817062,4080744⟩,
  ⟨3817006,4080692⟩,
  ⟨3816950,4080639⟩,
  ⟨3816893,4080587⟩,
  ⟨3816837,4080535⟩,
  ⟨3816781,4080482⟩,
  ⟨3816725,4080430⟩,
  ⟨3816669,4080377⟩,
  ⟨3816613,4080325⟩,
  ⟨3816557,4080273⟩,
  ⟨3816501,4080220⟩,
  ⟨3816445,4080168⟩,
  ⟨3816389,4080116⟩,
  ⟨3816333,4080063⟩,
  ⟨3816277,4080011⟩,
  ⟨3816221,4079959⟩,
  ⟨3816165,4079906⟩,
  ⟨3816109,4079854⟩,
  ⟨3816053,4079802⟩,
  ⟨3815997,4079749⟩,
  ⟨3815941,4079697⟩,
  ⟨3815885,4079645⟩,
  ⟨3815829,4079592⟩,
  ⟨3815773,4079540⟩,
  ⟨3815717,4079488⟩,
  ⟨3815661,4079436⟩,
  ⟨3815605,4079383⟩
]

theorem screenB577900Block08864_08896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08864 screenB577900Boundary08896 screenB577900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8864 screenB577900Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08896_08928 : List CellEndpoint := [
  ⟨3815549,4079331⟩,
  ⟨3815493,4079279⟩,
  ⟨3815437,4079227⟩,
  ⟨3815381,4079174⟩,
  ⟨3815325,4079122⟩,
  ⟨3815269,4079070⟩,
  ⟨3815213,4079018⟩,
  ⟨3815157,4078965⟩,
  ⟨3815101,4078913⟩,
  ⟨3815045,4078861⟩,
  ⟨3814990,4078809⟩,
  ⟨3814934,4078756⟩,
  ⟨3814878,4078704⟩,
  ⟨3814822,4078652⟩,
  ⟨3814766,4078600⟩,
  ⟨3814710,4078548⟩,
  ⟨3814654,4078495⟩,
  ⟨3814598,4078443⟩,
  ⟨3814542,4078391⟩,
  ⟨3814487,4078339⟩,
  ⟨3814431,4078287⟩,
  ⟨3814375,4078235⟩,
  ⟨3814319,4078182⟩,
  ⟨3814263,4078130⟩,
  ⟨3814207,4078078⟩,
  ⟨3814152,4078026⟩,
  ⟨3814096,4077974⟩,
  ⟨3814040,4077922⟩,
  ⟨3813984,4077870⟩,
  ⟨3813928,4077817⟩,
  ⟨3813872,4077765⟩,
  ⟨3813817,4077713⟩
]

theorem screenB577900Block08896_08928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08896 screenB577900Boundary08928 screenB577900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8896 screenB577900Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08928_08960 : List CellEndpoint := [
  ⟨3813761,4077661⟩,
  ⟨3813705,4077609⟩,
  ⟨3813649,4077557⟩,
  ⟨3813594,4077505⟩,
  ⟨3813538,4077453⟩,
  ⟨3813482,4077401⟩,
  ⟨3813426,4077349⟩,
  ⟨3813370,4077297⟩,
  ⟨3813315,4077245⟩,
  ⟨3813259,4077192⟩,
  ⟨3813203,4077140⟩,
  ⟨3813147,4077088⟩,
  ⟨3813092,4077036⟩,
  ⟨3813036,4076984⟩,
  ⟨3812980,4076932⟩,
  ⟨3812925,4076880⟩,
  ⟨3812869,4076828⟩,
  ⟨3812813,4076776⟩,
  ⟨3812757,4076724⟩,
  ⟨3812702,4076672⟩,
  ⟨3812646,4076620⟩,
  ⟨3812590,4076568⟩,
  ⟨3812535,4076516⟩,
  ⟨3812479,4076464⟩,
  ⟨3812423,4076412⟩,
  ⟨3812368,4076360⟩,
  ⟨3812312,4076308⟩,
  ⟨3812256,4076256⟩,
  ⟨3812201,4076204⟩,
  ⟨3812145,4076152⟩,
  ⟨3812089,4076101⟩,
  ⟨3812034,4076049⟩
]

theorem screenB577900Block08928_08960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08928 screenB577900Boundary08960 screenB577900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8928 screenB577900Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08960_08992 : List CellEndpoint := [
  ⟨3811978,4075997⟩,
  ⟨3811923,4075945⟩,
  ⟨3811867,4075893⟩,
  ⟨3811811,4075841⟩,
  ⟨3811756,4075789⟩,
  ⟨3811700,4075737⟩,
  ⟨3811645,4075685⟩,
  ⟨3811589,4075633⟩,
  ⟨3811533,4075581⟩,
  ⟨3811478,4075529⟩,
  ⟨3811422,4075478⟩,
  ⟨3811367,4075426⟩,
  ⟨3811311,4075374⟩,
  ⟨3811256,4075322⟩,
  ⟨3811200,4075270⟩,
  ⟨3811144,4075218⟩,
  ⟨3811089,4075166⟩,
  ⟨3811033,4075115⟩,
  ⟨3810978,4075063⟩,
  ⟨3810922,4075011⟩,
  ⟨3810867,4074959⟩,
  ⟨3810811,4074907⟩,
  ⟨3810756,4074855⟩,
  ⟨3810700,4074804⟩,
  ⟨3810645,4074752⟩,
  ⟨3810589,4074700⟩,
  ⟨3810534,4074648⟩,
  ⟨3810478,4074596⟩,
  ⟨3810423,4074545⟩,
  ⟨3810367,4074493⟩,
  ⟨3810312,4074441⟩,
  ⟨3810256,4074389⟩
]

theorem screenB577900Block08960_08992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08960 screenB577900Boundary08992 screenB577900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8960 screenB577900Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08992_09024 : List CellEndpoint := [
  ⟨3810201,4074337⟩,
  ⟨3810145,4074286⟩,
  ⟨3810090,4074234⟩,
  ⟨3810035,4074182⟩,
  ⟨3809979,4074130⟩,
  ⟨3809924,4074079⟩,
  ⟨3809868,4074027⟩,
  ⟨3809813,4073975⟩,
  ⟨3809757,4073923⟩,
  ⟨3809702,4073872⟩,
  ⟨3809647,4073820⟩,
  ⟨3809591,4073768⟩,
  ⟨3809536,4073717⟩,
  ⟨3809480,4073665⟩,
  ⟨3809425,4073613⟩,
  ⟨3809370,4073561⟩,
  ⟨3809314,4073510⟩,
  ⟨3809259,4073458⟩,
  ⟨3809203,4073406⟩,
  ⟨3809148,4073355⟩,
  ⟨3809093,4073303⟩,
  ⟨3809037,4073251⟩,
  ⟨3808982,4073200⟩,
  ⟨3808927,4073148⟩,
  ⟨3808871,4073096⟩,
  ⟨3808816,4073045⟩,
  ⟨3808761,4072993⟩,
  ⟨3808705,4072942⟩,
  ⟨3808650,4072890⟩,
  ⟨3808595,4072838⟩,
  ⟨3808539,4072787⟩,
  ⟨3808484,4072735⟩
]

theorem screenB577900Block08992_09024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08992 screenB577900Boundary09024 screenB577900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8992 screenB577900Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09024_09056 : List CellEndpoint := [
  ⟨3808429,4072684⟩,
  ⟨3808374,4072632⟩,
  ⟨3808318,4072580⟩,
  ⟨3808263,4072529⟩,
  ⟨3808208,4072477⟩,
  ⟨3808153,4072426⟩,
  ⟨3808097,4072374⟩,
  ⟨3808042,4072322⟩,
  ⟨3807987,4072271⟩,
  ⟨3807931,4072219⟩,
  ⟨3807876,4072168⟩,
  ⟨3807821,4072116⟩,
  ⟨3807766,4072065⟩,
  ⟨3807711,4072013⟩,
  ⟨3807655,4071962⟩,
  ⟨3807600,4071910⟩,
  ⟨3807545,4071859⟩,
  ⟨3807490,4071807⟩,
  ⟨3807434,4071755⟩,
  ⟨3807379,4071704⟩,
  ⟨3807324,4071652⟩,
  ⟨3807269,4071601⟩,
  ⟨3807214,4071549⟩,
  ⟨3807159,4071498⟩,
  ⟨3807103,4071447⟩,
  ⟨3807048,4071395⟩,
  ⟨3806993,4071344⟩,
  ⟨3806938,4071292⟩,
  ⟨3806883,4071241⟩,
  ⟨3806828,4071189⟩,
  ⟨3806772,4071138⟩,
  ⟨3806717,4071086⟩
]

theorem screenB577900Block09024_09056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09024 screenB577900Boundary09056 screenB577900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9024 screenB577900Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09056_09088 : List CellEndpoint := [
  ⟨3806662,4071035⟩,
  ⟨3806607,4070983⟩,
  ⟨3806552,4070932⟩,
  ⟨3806497,4070881⟩,
  ⟨3806442,4070829⟩,
  ⟨3806387,4070778⟩,
  ⟨3806331,4070726⟩,
  ⟨3806276,4070675⟩,
  ⟨3806221,4070623⟩,
  ⟨3806166,4070572⟩,
  ⟨3806111,4070521⟩,
  ⟨3806056,4070469⟩,
  ⟨3806001,4070418⟩,
  ⟨3805946,4070367⟩,
  ⟨3805891,4070315⟩,
  ⟨3805836,4070264⟩,
  ⟨3805781,4070212⟩,
  ⟨3805726,4070161⟩,
  ⟨3805671,4070110⟩,
  ⟨3805616,4070058⟩,
  ⟨3805561,4070007⟩,
  ⟨3805506,4069956⟩,
  ⟨3805451,4069904⟩,
  ⟨3805396,4069853⟩,
  ⟨3805341,4069802⟩,
  ⟨3805286,4069750⟩,
  ⟨3805231,4069699⟩,
  ⟨3805176,4069648⟩,
  ⟨3805121,4069597⟩,
  ⟨3805066,4069545⟩,
  ⟨3805011,4069494⟩,
  ⟨3804956,4069443⟩
]

theorem screenB577900Block09056_09088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09056 screenB577900Boundary09088 screenB577900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9056 screenB577900Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09088_09120 : List CellEndpoint := [
  ⟨3804901,4069391⟩,
  ⟨3804846,4069340⟩,
  ⟨3804791,4069289⟩,
  ⟨3804736,4069238⟩,
  ⟨3804681,4069186⟩,
  ⟨3804626,4069135⟩,
  ⟨3804571,4069084⟩,
  ⟨3804516,4069033⟩,
  ⟨3804461,4068981⟩,
  ⟨3804406,4068930⟩,
  ⟨3804351,4068879⟩,
  ⟨3804296,4068828⟩,
  ⟨3804241,4068776⟩,
  ⟨3804186,4068725⟩,
  ⟨3804132,4068674⟩,
  ⟨3804077,4068623⟩,
  ⟨3804022,4068572⟩,
  ⟨3803967,4068520⟩,
  ⟨3803912,4068469⟩,
  ⟨3803857,4068418⟩,
  ⟨3803802,4068367⟩,
  ⟨3803747,4068316⟩,
  ⟨3803693,4068265⟩,
  ⟨3803638,4068213⟩,
  ⟨3803583,4068162⟩,
  ⟨3803528,4068111⟩,
  ⟨3803473,4068060⟩,
  ⟨3803418,4068009⟩,
  ⟨3803364,4067958⟩,
  ⟨3803309,4067906⟩,
  ⟨3803254,4067855⟩,
  ⟨3803199,4067804⟩
]

theorem screenB577900Block09088_09120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09088 screenB577900Boundary09120 screenB577900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9088 screenB577900Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09120_09152 : List CellEndpoint := [
  ⟨3803144,4067753⟩,
  ⟨3803089,4067702⟩,
  ⟨3803035,4067651⟩,
  ⟨3802980,4067600⟩,
  ⟨3802925,4067549⟩,
  ⟨3802870,4067498⟩,
  ⟨3802816,4067446⟩,
  ⟨3802761,4067395⟩,
  ⟨3802706,4067344⟩,
  ⟨3802651,4067293⟩,
  ⟨3802597,4067242⟩,
  ⟨3802542,4067191⟩,
  ⟨3802487,4067140⟩,
  ⟨3802432,4067089⟩,
  ⟨3802378,4067038⟩,
  ⟨3802323,4066987⟩,
  ⟨3802268,4066936⟩,
  ⟨3802213,4066885⟩,
  ⟨3802159,4066834⟩,
  ⟨3802104,4066783⟩,
  ⟨3802049,4066732⟩,
  ⟨3801995,4066681⟩,
  ⟨3801940,4066630⟩,
  ⟨3801885,4066579⟩,
  ⟨3801831,4066528⟩,
  ⟨3801776,4066477⟩,
  ⟨3801721,4066426⟩,
  ⟨3801666,4066375⟩,
  ⟨3801612,4066324⟩,
  ⟨3801557,4066273⟩,
  ⟨3801502,4066222⟩,
  ⟨3801448,4066171⟩
]

theorem screenB577900Block09120_09152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09120 screenB577900Boundary09152 screenB577900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9120 screenB577900Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09152_09184 : List CellEndpoint := [
  ⟨3801393,4066120⟩,
  ⟨3801339,4066069⟩,
  ⟨3801284,4066018⟩,
  ⟨3801229,4065967⟩,
  ⟨3801175,4065916⟩,
  ⟨3801120,4065865⟩,
  ⟨3801065,4065814⟩,
  ⟨3801011,4065763⟩,
  ⟨3800956,4065712⟩,
  ⟨3800902,4065662⟩,
  ⟨3800847,4065611⟩,
  ⟨3800792,4065560⟩,
  ⟨3800738,4065509⟩,
  ⟨3800683,4065458⟩,
  ⟨3800629,4065407⟩,
  ⟨3800574,4065356⟩,
  ⟨3800519,4065305⟩,
  ⟨3800465,4065254⟩,
  ⟨3800410,4065204⟩,
  ⟨3800356,4065153⟩,
  ⟨3800301,4065102⟩,
  ⟨3800247,4065051⟩,
  ⟨3800192,4065000⟩,
  ⟨3800138,4064949⟩,
  ⟨3800083,4064898⟩,
  ⟨3800029,4064848⟩,
  ⟨3799974,4064797⟩,
  ⟨3799920,4064746⟩,
  ⟨3799865,4064695⟩,
  ⟨3799811,4064644⟩,
  ⟨3799756,4064594⟩,
  ⟨3799702,4064543⟩
]

theorem screenB577900Block09152_09184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09152 screenB577900Boundary09184 screenB577900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9152 screenB577900Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows09184_09216 : List CellEndpoint := [
  ⟨3799647,4064492⟩,
  ⟨3799593,4064441⟩,
  ⟨3799538,4064390⟩,
  ⟨3799484,4064340⟩,
  ⟨3799429,4064289⟩,
  ⟨3799375,4064238⟩,
  ⟨3799320,4064187⟩,
  ⟨3799266,4064136⟩,
  ⟨3799211,4064086⟩,
  ⟨3799157,4064035⟩,
  ⟨3799102,4063984⟩,
  ⟨3799048,4063933⟩,
  ⟨3798994,4063883⟩,
  ⟨3798939,4063832⟩,
  ⟨3798885,4063781⟩,
  ⟨3798830,4063731⟩,
  ⟨3798776,4063680⟩,
  ⟨3798722,4063629⟩,
  ⟨3798667,4063578⟩,
  ⟨3798613,4063528⟩,
  ⟨3798558,4063477⟩,
  ⟨3798504,4063426⟩,
  ⟨3798450,4063376⟩,
  ⟨3798395,4063325⟩,
  ⟨3798341,4063274⟩,
  ⟨3798287,4063224⟩,
  ⟨3798232,4063173⟩,
  ⟨3798178,4063122⟩,
  ⟨3798123,4063072⟩,
  ⟨3798069,4063021⟩,
  ⟨3798015,4062970⟩,
  ⟨3797960,4062920⟩
]

theorem screenB577900Block09184_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09184 screenB577900Boundary09216 screenB577900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 9184 screenB577900Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08192_08256 : List CellEndpoint := screenB577900Rows08192_08224++screenB577900Rows08224_08256
theorem screenB577900Block08192_08256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary08256 screenB577900Rows08192_08256 :=
  screenB577900Block08192_08224.append screenB577900Block08224_08256

def screenB577900Rows08256_08320 : List CellEndpoint := screenB577900Rows08256_08288++screenB577900Rows08288_08320
theorem screenB577900Block08256_08320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08256 screenB577900Boundary08320 screenB577900Rows08256_08320 :=
  screenB577900Block08256_08288.append screenB577900Block08288_08320

def screenB577900Rows08192_08320 : List CellEndpoint := screenB577900Rows08192_08256++screenB577900Rows08256_08320
theorem screenB577900Block08192_08320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary08320 screenB577900Rows08192_08320 :=
  screenB577900Block08192_08256.append screenB577900Block08256_08320

def screenB577900Rows08320_08384 : List CellEndpoint := screenB577900Rows08320_08352++screenB577900Rows08352_08384
theorem screenB577900Block08320_08384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08320 screenB577900Boundary08384 screenB577900Rows08320_08384 :=
  screenB577900Block08320_08352.append screenB577900Block08352_08384

def screenB577900Rows08384_08448 : List CellEndpoint := screenB577900Rows08384_08416++screenB577900Rows08416_08448
theorem screenB577900Block08384_08448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08384 screenB577900Boundary08448 screenB577900Rows08384_08448 :=
  screenB577900Block08384_08416.append screenB577900Block08416_08448

def screenB577900Rows08320_08448 : List CellEndpoint := screenB577900Rows08320_08384++screenB577900Rows08384_08448
theorem screenB577900Block08320_08448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08320 screenB577900Boundary08448 screenB577900Rows08320_08448 :=
  screenB577900Block08320_08384.append screenB577900Block08384_08448

def screenB577900Rows08192_08448 : List CellEndpoint := screenB577900Rows08192_08320++screenB577900Rows08320_08448
theorem screenB577900Block08192_08448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary08448 screenB577900Rows08192_08448 :=
  screenB577900Block08192_08320.append screenB577900Block08320_08448

def screenB577900Rows08448_08512 : List CellEndpoint := screenB577900Rows08448_08480++screenB577900Rows08480_08512
theorem screenB577900Block08448_08512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08448 screenB577900Boundary08512 screenB577900Rows08448_08512 :=
  screenB577900Block08448_08480.append screenB577900Block08480_08512

def screenB577900Rows08512_08576 : List CellEndpoint := screenB577900Rows08512_08544++screenB577900Rows08544_08576
theorem screenB577900Block08512_08576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08512 screenB577900Boundary08576 screenB577900Rows08512_08576 :=
  screenB577900Block08512_08544.append screenB577900Block08544_08576

def screenB577900Rows08448_08576 : List CellEndpoint := screenB577900Rows08448_08512++screenB577900Rows08512_08576
theorem screenB577900Block08448_08576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08448 screenB577900Boundary08576 screenB577900Rows08448_08576 :=
  screenB577900Block08448_08512.append screenB577900Block08512_08576

def screenB577900Rows08576_08640 : List CellEndpoint := screenB577900Rows08576_08608++screenB577900Rows08608_08640
theorem screenB577900Block08576_08640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08576 screenB577900Boundary08640 screenB577900Rows08576_08640 :=
  screenB577900Block08576_08608.append screenB577900Block08608_08640

def screenB577900Rows08640_08704 : List CellEndpoint := screenB577900Rows08640_08672++screenB577900Rows08672_08704
theorem screenB577900Block08640_08704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08640 screenB577900Boundary08704 screenB577900Rows08640_08704 :=
  screenB577900Block08640_08672.append screenB577900Block08672_08704

def screenB577900Rows08576_08704 : List CellEndpoint := screenB577900Rows08576_08640++screenB577900Rows08640_08704
theorem screenB577900Block08576_08704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08576 screenB577900Boundary08704 screenB577900Rows08576_08704 :=
  screenB577900Block08576_08640.append screenB577900Block08640_08704

def screenB577900Rows08448_08704 : List CellEndpoint := screenB577900Rows08448_08576++screenB577900Rows08576_08704
theorem screenB577900Block08448_08704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08448 screenB577900Boundary08704 screenB577900Rows08448_08704 :=
  screenB577900Block08448_08576.append screenB577900Block08576_08704

def screenB577900Rows08192_08704 : List CellEndpoint := screenB577900Rows08192_08448++screenB577900Rows08448_08704
theorem screenB577900Block08192_08704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary08704 screenB577900Rows08192_08704 :=
  screenB577900Block08192_08448.append screenB577900Block08448_08704

def screenB577900Rows08704_08768 : List CellEndpoint := screenB577900Rows08704_08736++screenB577900Rows08736_08768
theorem screenB577900Block08704_08768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08704 screenB577900Boundary08768 screenB577900Rows08704_08768 :=
  screenB577900Block08704_08736.append screenB577900Block08736_08768

def screenB577900Rows08768_08832 : List CellEndpoint := screenB577900Rows08768_08800++screenB577900Rows08800_08832
theorem screenB577900Block08768_08832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08768 screenB577900Boundary08832 screenB577900Rows08768_08832 :=
  screenB577900Block08768_08800.append screenB577900Block08800_08832

def screenB577900Rows08704_08832 : List CellEndpoint := screenB577900Rows08704_08768++screenB577900Rows08768_08832
theorem screenB577900Block08704_08832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08704 screenB577900Boundary08832 screenB577900Rows08704_08832 :=
  screenB577900Block08704_08768.append screenB577900Block08768_08832

def screenB577900Rows08832_08896 : List CellEndpoint := screenB577900Rows08832_08864++screenB577900Rows08864_08896
theorem screenB577900Block08832_08896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08832 screenB577900Boundary08896 screenB577900Rows08832_08896 :=
  screenB577900Block08832_08864.append screenB577900Block08864_08896

def screenB577900Rows08896_08960 : List CellEndpoint := screenB577900Rows08896_08928++screenB577900Rows08928_08960
theorem screenB577900Block08896_08960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08896 screenB577900Boundary08960 screenB577900Rows08896_08960 :=
  screenB577900Block08896_08928.append screenB577900Block08928_08960

def screenB577900Rows08832_08960 : List CellEndpoint := screenB577900Rows08832_08896++screenB577900Rows08896_08960
theorem screenB577900Block08832_08960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08832 screenB577900Boundary08960 screenB577900Rows08832_08960 :=
  screenB577900Block08832_08896.append screenB577900Block08896_08960

def screenB577900Rows08704_08960 : List CellEndpoint := screenB577900Rows08704_08832++screenB577900Rows08832_08960
theorem screenB577900Block08704_08960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08704 screenB577900Boundary08960 screenB577900Rows08704_08960 :=
  screenB577900Block08704_08832.append screenB577900Block08832_08960

def screenB577900Rows08960_09024 : List CellEndpoint := screenB577900Rows08960_08992++screenB577900Rows08992_09024
theorem screenB577900Block08960_09024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08960 screenB577900Boundary09024 screenB577900Rows08960_09024 :=
  screenB577900Block08960_08992.append screenB577900Block08992_09024

def screenB577900Rows09024_09088 : List CellEndpoint := screenB577900Rows09024_09056++screenB577900Rows09056_09088
theorem screenB577900Block09024_09088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09024 screenB577900Boundary09088 screenB577900Rows09024_09088 :=
  screenB577900Block09024_09056.append screenB577900Block09056_09088

def screenB577900Rows08960_09088 : List CellEndpoint := screenB577900Rows08960_09024++screenB577900Rows09024_09088
theorem screenB577900Block08960_09088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08960 screenB577900Boundary09088 screenB577900Rows08960_09088 :=
  screenB577900Block08960_09024.append screenB577900Block09024_09088

def screenB577900Rows09088_09152 : List CellEndpoint := screenB577900Rows09088_09120++screenB577900Rows09120_09152
theorem screenB577900Block09088_09152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09088 screenB577900Boundary09152 screenB577900Rows09088_09152 :=
  screenB577900Block09088_09120.append screenB577900Block09120_09152

def screenB577900Rows09152_09216 : List CellEndpoint := screenB577900Rows09152_09184++screenB577900Rows09184_09216
theorem screenB577900Block09152_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09152 screenB577900Boundary09216 screenB577900Rows09152_09216 :=
  screenB577900Block09152_09184.append screenB577900Block09184_09216

def screenB577900Rows09088_09216 : List CellEndpoint := screenB577900Rows09088_09152++screenB577900Rows09152_09216
theorem screenB577900Block09088_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary09088 screenB577900Boundary09216 screenB577900Rows09088_09216 :=
  screenB577900Block09088_09152.append screenB577900Block09152_09216

def screenB577900Rows08960_09216 : List CellEndpoint := screenB577900Rows08960_09088++screenB577900Rows09088_09216
theorem screenB577900Block08960_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08960 screenB577900Boundary09216 screenB577900Rows08960_09216 :=
  screenB577900Block08960_09088.append screenB577900Block09088_09216

def screenB577900Rows08704_09216 : List CellEndpoint := screenB577900Rows08704_08960++screenB577900Rows08960_09216
theorem screenB577900Block08704_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08704 screenB577900Boundary09216 screenB577900Rows08704_09216 :=
  screenB577900Block08704_08960.append screenB577900Block08960_09216

def screenB577900Rows08192_09216 : List CellEndpoint := screenB577900Rows08192_08704++screenB577900Rows08704_09216
theorem screenB577900Block08192_09216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary09216 screenB577900Rows08192_09216 :=
  screenB577900Block08192_08704.append screenB577900Block08704_09216

end V8.RealModel.ScreenGrid
