import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows04352_04384 : List CellEndpoint := [
  ⟨3966045,4220774⟩,
  ⟨3965935,4220670⟩,
  ⟨3965826,4220567⟩,
  ⟨3965716,4220463⟩,
  ⟨3965607,4220360⟩,
  ⟨3965497,4220256⟩,
  ⟨3965388,4220153⟩,
  ⟨3965278,4220049⟩,
  ⟨3965169,4219946⟩,
  ⟨3965059,4219842⟩,
  ⟨3964950,4219739⟩,
  ⟨3964841,4219636⟩,
  ⟨3964731,4219532⟩,
  ⟨3964622,4219429⟩,
  ⟨3964513,4219326⟩,
  ⟨3964404,4219223⟩,
  ⟨3964294,4219119⟩,
  ⟨3964185,4219016⟩,
  ⟨3964076,4218913⟩,
  ⟨3963967,4218810⟩,
  ⟨3963858,4218706⟩,
  ⟨3963749,4218603⟩,
  ⟨3963639,4218500⟩,
  ⟨3963530,4218397⟩,
  ⟨3963421,4218294⟩,
  ⟨3963312,4218191⟩,
  ⟨3963203,4218088⟩,
  ⟨3963094,4217985⟩,
  ⟨3962985,4217882⟩,
  ⟨3962876,4217779⟩,
  ⟨3962767,4217676⟩,
  ⟨3962659,4217573⟩
]

theorem screenA268900Block04352_04384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04352 screenA268900Boundary04384 screenA268900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4352 screenA268900Rows04352_04384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04384_04416 : List CellEndpoint := [
  ⟨3962550,4217470⟩,
  ⟨3962441,4217367⟩,
  ⟨3962332,4217264⟩,
  ⟨3962223,4217161⟩,
  ⟨3962114,4217059⟩,
  ⟨3962006,4216956⟩,
  ⟨3961897,4216853⟩,
  ⟨3961788,4216750⟩,
  ⟨3961680,4216648⟩,
  ⟨3961571,4216545⟩,
  ⟨3961462,4216442⟩,
  ⟨3961354,4216339⟩,
  ⟨3961245,4216237⟩,
  ⟨3961136,4216134⟩,
  ⟨3961028,4216032⟩,
  ⟨3960919,4215929⟩,
  ⟨3960811,4215826⟩,
  ⟨3960702,4215724⟩,
  ⟨3960594,4215621⟩,
  ⟨3960485,4215519⟩,
  ⟨3960377,4215416⟩,
  ⟨3960268,4215314⟩,
  ⟨3960160,4215211⟩,
  ⟨3960052,4215109⟩,
  ⟨3959943,4215006⟩,
  ⟨3959835,4214904⟩,
  ⟨3959727,4214802⟩,
  ⟨3959618,4214699⟩,
  ⟨3959510,4214597⟩,
  ⟨3959402,4214495⟩,
  ⟨3959294,4214392⟩,
  ⟨3959186,4214290⟩
]

theorem screenA268900Block04384_04416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04384 screenA268900Boundary04416 screenA268900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4384 screenA268900Rows04384_04416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04416_04448 : List CellEndpoint := [
  ⟨3959077,4214188⟩,
  ⟨3958969,4214086⟩,
  ⟨3958861,4213984⟩,
  ⟨3958753,4213881⟩,
  ⟨3958645,4213779⟩,
  ⟨3958537,4213677⟩,
  ⟨3958429,4213575⟩,
  ⟨3958321,4213473⟩,
  ⟨3958213,4213371⟩,
  ⟨3958105,4213269⟩,
  ⟨3957997,4213167⟩,
  ⟨3957889,4213065⟩,
  ⟨3957781,4212963⟩,
  ⟨3957673,4212861⟩,
  ⟨3957565,4212759⟩,
  ⟨3957457,4212657⟩,
  ⟨3957350,4212555⟩,
  ⟨3957242,4212453⟩,
  ⟨3957134,4212351⟩,
  ⟨3957026,4212249⟩,
  ⟨3956918,4212148⟩,
  ⟨3956811,4212046⟩,
  ⟨3956703,4211944⟩,
  ⟨3956595,4211842⟩,
  ⟨3956488,4211740⟩,
  ⟨3956380,4211639⟩,
  ⟨3956273,4211537⟩,
  ⟨3956165,4211435⟩,
  ⟨3956057,4211334⟩,
  ⟨3955950,4211232⟩,
  ⟨3955842,4211130⟩,
  ⟨3955735,4211029⟩
]

theorem screenA268900Block04416_04448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04416 screenA268900Boundary04448 screenA268900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4416 screenA268900Rows04416_04448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04448_04480 : List CellEndpoint := [
  ⟨3955627,4210927⟩,
  ⟨3955520,4210826⟩,
  ⟨3955412,4210724⟩,
  ⟨3955305,4210623⟩,
  ⟨3955198,4210521⟩,
  ⟨3955090,4210420⟩,
  ⟨3954983,4210318⟩,
  ⟨3954876,4210217⟩,
  ⟨3954768,4210115⟩,
  ⟨3954661,4210014⟩,
  ⟨3954554,4209913⟩,
  ⟨3954447,4209811⟩,
  ⟨3954339,4209710⟩,
  ⟨3954232,4209609⟩,
  ⟨3954125,4209507⟩,
  ⟨3954018,4209406⟩,
  ⟨3953911,4209305⟩,
  ⟨3953804,4209204⟩,
  ⟨3953696,4209102⟩,
  ⟨3953589,4209001⟩,
  ⟨3953482,4208900⟩,
  ⟨3953375,4208799⟩,
  ⟨3953268,4208698⟩,
  ⟨3953161,4208597⟩,
  ⟨3953054,4208496⟩,
  ⟨3952947,4208395⟩,
  ⟨3952840,4208293⟩,
  ⟨3952734,4208192⟩,
  ⟨3952627,4208091⟩,
  ⟨3952520,4207990⟩,
  ⟨3952413,4207890⟩,
  ⟨3952306,4207789⟩
]

theorem screenA268900Block04448_04480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04448 screenA268900Boundary04480 screenA268900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4448 screenA268900Rows04448_04480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04480_04512 : List CellEndpoint := [
  ⟨3952199,4207688⟩,
  ⟨3952093,4207587⟩,
  ⟨3951986,4207486⟩,
  ⟨3951879,4207385⟩,
  ⟨3951772,4207284⟩,
  ⟨3951666,4207183⟩,
  ⟨3951559,4207083⟩,
  ⟨3951452,4206982⟩,
  ⟨3951346,4206881⟩,
  ⟨3951239,4206780⟩,
  ⟨3951133,4206680⟩,
  ⟨3951026,4206579⟩,
  ⟨3950919,4206478⟩,
  ⟨3950813,4206378⟩,
  ⟨3950706,4206277⟩,
  ⟨3950600,4206176⟩,
  ⟨3950494,4206076⟩,
  ⟨3950387,4205975⟩,
  ⟨3950281,4205875⟩,
  ⟨3950174,4205774⟩,
  ⟨3950068,4205673⟩,
  ⟨3949962,4205573⟩,
  ⟨3949855,4205473⟩,
  ⟨3949749,4205372⟩,
  ⟨3949643,4205272⟩,
  ⟨3949536,4205171⟩,
  ⟨3949430,4205071⟩,
  ⟨3949324,4204970⟩,
  ⟨3949218,4204870⟩,
  ⟨3949112,4204770⟩,
  ⟨3949005,4204669⟩,
  ⟨3948899,4204569⟩
]

theorem screenA268900Block04480_04512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04480 screenA268900Boundary04512 screenA268900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4480 screenA268900Rows04480_04512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04512_04544 : List CellEndpoint := [
  ⟨3948793,4204469⟩,
  ⟨3948687,4204369⟩,
  ⟨3948581,4204268⟩,
  ⟨3948475,4204168⟩,
  ⟨3948369,4204068⟩,
  ⟨3948263,4203968⟩,
  ⟨3948157,4203868⟩,
  ⟨3948051,4203767⟩,
  ⟨3947945,4203667⟩,
  ⟨3947839,4203567⟩,
  ⟨3947733,4203467⟩,
  ⟨3947627,4203367⟩,
  ⟨3947521,4203267⟩,
  ⟨3947415,4203167⟩,
  ⟨3947310,4203067⟩,
  ⟨3947204,4202967⟩,
  ⟨3947098,4202867⟩,
  ⟨3946992,4202767⟩,
  ⟨3946886,4202667⟩,
  ⟨3946781,4202567⟩,
  ⟨3946675,4202468⟩,
  ⟨3946569,4202368⟩,
  ⟨3946464,4202268⟩,
  ⟨3946358,4202168⟩,
  ⟨3946252,4202068⟩,
  ⟨3946147,4201968⟩,
  ⟨3946041,4201869⟩,
  ⟨3945936,4201769⟩,
  ⟨3945830,4201669⟩,
  ⟨3945725,4201570⟩,
  ⟨3945619,4201470⟩,
  ⟨3945514,4201370⟩
]

theorem screenA268900Block04512_04544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04512 screenA268900Boundary04544 screenA268900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4512 screenA268900Rows04512_04544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04544_04576 : List CellEndpoint := [
  ⟨3945408,4201271⟩,
  ⟨3945303,4201171⟩,
  ⟨3945197,4201071⟩,
  ⟨3945092,4200972⟩,
  ⟨3944987,4200872⟩,
  ⟨3944881,4200773⟩,
  ⟨3944776,4200673⟩,
  ⟨3944671,4200574⟩,
  ⟨3944565,4200474⟩,
  ⟨3944460,4200375⟩,
  ⟨3944355,4200275⟩,
  ⟨3944250,4200176⟩,
  ⟨3944144,4200076⟩,
  ⟨3944039,4199977⟩,
  ⟨3943934,4199878⟩,
  ⟨3943829,4199778⟩,
  ⟨3943724,4199679⟩,
  ⟨3943619,4199580⟩,
  ⟨3943514,4199480⟩,
  ⟨3943409,4199381⟩,
  ⟨3943303,4199282⟩,
  ⟨3943198,4199183⟩,
  ⟨3943093,4199084⟩,
  ⟨3942988,4198984⟩,
  ⟨3942884,4198885⟩,
  ⟨3942779,4198786⟩,
  ⟨3942674,4198687⟩,
  ⟨3942569,4198588⟩,
  ⟨3942464,4198489⟩,
  ⟨3942359,4198390⟩,
  ⟨3942254,4198291⟩,
  ⟨3942149,4198192⟩
]

theorem screenA268900Block04544_04576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04544 screenA268900Boundary04576 screenA268900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4544 screenA268900Rows04544_04576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04576_04608 : List CellEndpoint := [
  ⟨3942045,4198093⟩,
  ⟨3941940,4197994⟩,
  ⟨3941835,4197895⟩,
  ⟨3941730,4197796⟩,
  ⟨3941626,4197697⟩,
  ⟨3941521,4197598⟩,
  ⟨3941416,4197499⟩,
  ⟨3941312,4197400⟩,
  ⟨3941207,4197301⟩,
  ⟨3941102,4197202⟩,
  ⟨3940998,4197104⟩,
  ⟨3940893,4197005⟩,
  ⟨3940789,4196906⟩,
  ⟨3940684,4196807⟩,
  ⟨3940580,4196708⟩,
  ⟨3940475,4196610⟩,
  ⟨3940371,4196511⟩,
  ⟨3940266,4196412⟩,
  ⟨3940162,4196314⟩,
  ⟨3940057,4196215⟩,
  ⟨3939953,4196116⟩,
  ⟨3939848,4196018⟩,
  ⟨3939744,4195919⟩,
  ⟨3939640,4195821⟩,
  ⟨3939535,4195722⟩,
  ⟨3939431,4195624⟩,
  ⟨3939327,4195525⟩,
  ⟨3939223,4195427⟩,
  ⟨3939118,4195328⟩,
  ⟨3939014,4195230⟩,
  ⟨3938910,4195131⟩,
  ⟨3938806,4195033⟩
]

theorem screenA268900Block04576_04608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04576 screenA268900Boundary04608 screenA268900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4576 screenA268900Rows04576_04608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04352_04416 : List CellEndpoint := screenA268900Rows04352_04384++screenA268900Rows04384_04416
theorem screenA268900Block04352_04416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04352 screenA268900Boundary04416 screenA268900Rows04352_04416 :=
  screenA268900Block04352_04384.append screenA268900Block04384_04416

def screenA268900Rows04416_04480 : List CellEndpoint := screenA268900Rows04416_04448++screenA268900Rows04448_04480
theorem screenA268900Block04416_04480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04416 screenA268900Boundary04480 screenA268900Rows04416_04480 :=
  screenA268900Block04416_04448.append screenA268900Block04448_04480

def screenA268900Rows04352_04480 : List CellEndpoint := screenA268900Rows04352_04416++screenA268900Rows04416_04480
theorem screenA268900Block04352_04480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04352 screenA268900Boundary04480 screenA268900Rows04352_04480 :=
  screenA268900Block04352_04416.append screenA268900Block04416_04480

def screenA268900Rows04480_04544 : List CellEndpoint := screenA268900Rows04480_04512++screenA268900Rows04512_04544
theorem screenA268900Block04480_04544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04480 screenA268900Boundary04544 screenA268900Rows04480_04544 :=
  screenA268900Block04480_04512.append screenA268900Block04512_04544

def screenA268900Rows04544_04608 : List CellEndpoint := screenA268900Rows04544_04576++screenA268900Rows04576_04608
theorem screenA268900Block04544_04608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04544 screenA268900Boundary04608 screenA268900Rows04544_04608 :=
  screenA268900Block04544_04576.append screenA268900Block04576_04608

def screenA268900Rows04480_04608 : List CellEndpoint := screenA268900Rows04480_04544++screenA268900Rows04544_04608
theorem screenA268900Block04480_04608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04480 screenA268900Boundary04608 screenA268900Rows04480_04608 :=
  screenA268900Block04480_04544.append screenA268900Block04544_04608

def screenA268900Rows04352_04608 : List CellEndpoint := screenA268900Rows04352_04480++screenA268900Rows04480_04608
theorem screenA268900Block04352_04608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04352 screenA268900Boundary04608 screenA268900Rows04352_04608 :=
  screenA268900Block04352_04480.append screenA268900Block04480_04608

end V8.RealModel.ScreenGrid
