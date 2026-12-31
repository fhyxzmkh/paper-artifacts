import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows02560_02592 : List CellEndpoint := [
  ⟨3973509,4227900⟩,
  ⟨3973323,4227724⟩,
  ⟨3973137,4227548⟩,
  ⟨3972951,4227372⟩,
  ⟨3972766,4227197⟩,
  ⟨3972580,4227021⟩,
  ⟨3972394,4226846⟩,
  ⟨3972209,4226670⟩,
  ⟨3972023,4226495⟩,
  ⟨3971838,4226320⟩,
  ⟨3971653,4226144⟩,
  ⟨3971468,4225969⟩,
  ⟨3971282,4225794⟩,
  ⟨3971097,4225619⟩,
  ⟨3970912,4225444⟩,
  ⟨3970727,4225269⟩,
  ⟨3970542,4225094⟩,
  ⟨3970357,4224919⟩,
  ⟨3970173,4224745⟩,
  ⟨3969988,4224570⟩,
  ⟨3969803,4224395⟩,
  ⟨3969619,4224221⟩,
  ⟨3969434,4224046⟩,
  ⟨3969250,4223872⟩,
  ⟨3969065,4223697⟩,
  ⟨3968881,4223523⟩,
  ⟨3968696,4223349⟩,
  ⟨3968512,4223175⟩,
  ⟨3968328,4223001⟩,
  ⟨3968144,4222826⟩,
  ⟨3967960,4222652⟩,
  ⟨3967776,4222478⟩
]

theorem screenA101300Block02560_02592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02560 screenA101300Boundary02592 screenA101300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2560 screenA101300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02592_02624 : List CellEndpoint := [
  ⟨3967592,4222305⟩,
  ⟨3967408,4222131⟩,
  ⟨3967224,4221957⟩,
  ⟨3967041,4221783⟩,
  ⟨3966857,4221610⟩,
  ⟨3966673,4221436⟩,
  ⟨3966490,4221262⟩,
  ⟨3966306,4221089⟩,
  ⟨3966123,4220916⟩,
  ⟨3965940,4220742⟩,
  ⟨3965756,4220569⟩,
  ⟨3965573,4220396⟩,
  ⟨3965390,4220223⟩,
  ⟨3965207,4220049⟩,
  ⟨3965024,4219876⟩,
  ⟨3964841,4219703⟩,
  ⟨3964658,4219530⟩,
  ⟨3964475,4219358⟩,
  ⟨3964292,4219185⟩,
  ⟨3964110,4219012⟩,
  ⟨3963927,4218839⟩,
  ⟨3963745,4218667⟩,
  ⟨3963562,4218494⟩,
  ⟨3963380,4218322⟩,
  ⟨3963197,4218149⟩,
  ⟨3963015,4217977⟩,
  ⟨3962833,4217804⟩,
  ⟨3962650,4217632⟩,
  ⟨3962468,4217460⟩,
  ⟨3962286,4217288⟩,
  ⟨3962104,4217116⟩,
  ⟨3961922,4216944⟩
]

theorem screenA101300Block02592_02624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02592 screenA101300Boundary02624 screenA101300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2592 screenA101300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02624_02656 : List CellEndpoint := [
  ⟨3961740,4216772⟩,
  ⟨3961558,4216600⟩,
  ⟨3961377,4216428⟩,
  ⟨3961195,4216256⟩,
  ⟨3961013,4216084⟩,
  ⟨3960832,4215913⟩,
  ⟨3960650,4215741⟩,
  ⟨3960469,4215569⟩,
  ⟨3960287,4215398⟩,
  ⟨3960106,4215227⟩,
  ⟨3959924,4215055⟩,
  ⟨3959743,4214884⟩,
  ⟨3959562,4214713⟩,
  ⟨3959381,4214541⟩,
  ⟨3959200,4214370⟩,
  ⟨3959019,4214199⟩,
  ⟨3958838,4214028⟩,
  ⟨3958657,4213857⟩,
  ⟨3958476,4213686⟩,
  ⟨3958296,4213515⟩,
  ⟨3958115,4213344⟩,
  ⟨3957934,4213174⟩,
  ⟨3957754,4213003⟩,
  ⟨3957573,4212832⟩,
  ⟨3957393,4212662⟩,
  ⟨3957212,4212491⟩,
  ⟨3957032,4212321⟩,
  ⟨3956852,4212150⟩,
  ⟨3956672,4211980⟩,
  ⟨3956491,4211810⟩,
  ⟨3956311,4211640⟩,
  ⟨3956131,4211469⟩
]

theorem screenA101300Block02624_02656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02624 screenA101300Boundary02656 screenA101300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2624 screenA101300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02656_02688 : List CellEndpoint := [
  ⟨3955951,4211299⟩,
  ⟨3955772,4211129⟩,
  ⟨3955592,4210959⟩,
  ⟨3955412,4210789⟩,
  ⟨3955232,4210619⟩,
  ⟨3955053,4210450⟩,
  ⟨3954873,4210280⟩,
  ⟨3954693,4210110⟩,
  ⟨3954514,4209941⟩,
  ⟨3954335,4209771⟩,
  ⟨3954155,4209601⟩,
  ⟨3953976,4209432⟩,
  ⟨3953797,4209263⟩,
  ⟨3953618,4209093⟩,
  ⟨3953438,4208924⟩,
  ⟨3953259,4208755⟩,
  ⟨3953080,4208585⟩,
  ⟨3952901,4208416⟩,
  ⟨3952723,4208247⟩,
  ⟨3952544,4208078⟩,
  ⟨3952365,4207909⟩,
  ⟨3952186,4207740⟩,
  ⟨3952008,4207572⟩,
  ⟨3951829,4207403⟩,
  ⟨3951651,4207234⟩,
  ⟨3951472,4207065⟩,
  ⟨3951294,4206897⟩,
  ⟨3951115,4206728⟩,
  ⟨3950937,4206560⟩,
  ⟨3950759,4206391⟩,
  ⟨3950581,4206223⟩,
  ⟨3950403,4206054⟩
]

theorem screenA101300Block02656_02688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02656 screenA101300Boundary02688 screenA101300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2656 screenA101300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02688_02720 : List CellEndpoint := [
  ⟨3950225,4205886⟩,
  ⟨3950047,4205718⟩,
  ⟨3949869,4205550⟩,
  ⟨3949691,4205382⟩,
  ⟨3949513,4205214⟩,
  ⟨3949335,4205046⟩,
  ⟨3949157,4204878⟩,
  ⟨3948980,4204710⟩,
  ⟨3948802,4204542⟩,
  ⟨3948625,4204374⟩,
  ⟨3948447,4204206⟩,
  ⟨3948270,4204039⟩,
  ⟨3948093,4203871⟩,
  ⟨3947915,4203704⟩,
  ⟨3947738,4203536⟩,
  ⟨3947561,4203369⟩,
  ⟨3947384,4203201⟩,
  ⟨3947207,4203034⟩,
  ⟨3947030,4202867⟩,
  ⟨3946853,4202700⟩,
  ⟨3946676,4202532⟩,
  ⟨3946499,4202365⟩,
  ⟨3946322,4202198⟩,
  ⟨3946146,4202031⟩,
  ⟨3945969,4201864⟩,
  ⟨3945792,4201697⟩,
  ⟨3945616,4201531⟩,
  ⟨3945439,4201364⟩,
  ⟨3945263,4201197⟩,
  ⟨3945087,4201030⟩,
  ⟨3944910,4200864⟩,
  ⟨3944734,4200697⟩
]

theorem screenA101300Block02688_02720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02688 screenA101300Boundary02720 screenA101300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2688 screenA101300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02720_02752 : List CellEndpoint := [
  ⟨3944558,4200531⟩,
  ⟨3944382,4200364⟩,
  ⟨3944206,4200198⟩,
  ⟨3944030,4200032⟩,
  ⟨3943854,4199865⟩,
  ⟨3943678,4199699⟩,
  ⟨3943502,4199533⟩,
  ⟨3943326,4199367⟩,
  ⟨3943151,4199201⟩,
  ⟨3942975,4199035⟩,
  ⟨3942799,4198869⟩,
  ⟨3942624,4198703⟩,
  ⟨3942448,4198537⟩,
  ⟨3942273,4198371⟩,
  ⟨3942098,4198206⟩,
  ⟨3941922,4198040⟩,
  ⟨3941747,4197874⟩,
  ⟨3941572,4197709⟩,
  ⟨3941397,4197543⟩,
  ⟨3941222,4197378⟩,
  ⟨3941047,4197213⟩,
  ⟨3940872,4197047⟩,
  ⟨3940697,4196882⟩,
  ⟨3940522,4196717⟩,
  ⟨3940347,4196551⟩,
  ⟨3940172,4196386⟩,
  ⟨3939997,4196221⟩,
  ⟨3939823,4196056⟩,
  ⟨3939648,4195891⟩,
  ⟨3939474,4195726⟩,
  ⟨3939299,4195562⟩,
  ⟨3939125,4195397⟩
]

theorem screenA101300Block02720_02752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02720 screenA101300Boundary02752 screenA101300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2720 screenA101300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02752_02784 : List CellEndpoint := [
  ⟨3938951,4195232⟩,
  ⟨3938776,4195067⟩,
  ⟨3938602,4194903⟩,
  ⟨3938428,4194738⟩,
  ⟨3938254,4194574⟩,
  ⟨3938080,4194409⟩,
  ⟨3937906,4194245⟩,
  ⟨3937732,4194080⟩,
  ⟨3937558,4193916⟩,
  ⟨3937384,4193752⟩,
  ⟨3937210,4193588⟩,
  ⟨3937036,4193423⟩,
  ⟨3936863,4193259⟩,
  ⟨3936689,4193095⟩,
  ⟨3936515,4192931⟩,
  ⟨3936342,4192767⟩,
  ⟨3936169,4192603⟩,
  ⟨3935995,4192440⟩,
  ⟨3935822,4192276⟩,
  ⟨3935648,4192112⟩,
  ⟨3935475,4191948⟩,
  ⟨3935302,4191785⟩,
  ⟨3935129,4191621⟩,
  ⟨3934956,4191458⟩,
  ⟨3934783,4191294⟩,
  ⟨3934610,4191131⟩,
  ⟨3934437,4190967⟩,
  ⟨3934264,4190804⟩,
  ⟨3934091,4190641⟩,
  ⟨3933919,4190478⟩,
  ⟨3933746,4190315⟩,
  ⟨3933573,4190152⟩
]

theorem screenA101300Block02752_02784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02752 screenA101300Boundary02784 screenA101300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2752 screenA101300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02784_02816 : List CellEndpoint := [
  ⟨3933401,4189988⟩,
  ⟨3933228,4189825⟩,
  ⟨3933056,4189663⟩,
  ⟨3932883,4189500⟩,
  ⟨3932711,4189337⟩,
  ⟨3932539,4189174⟩,
  ⟨3932367,4189011⟩,
  ⟨3932194,4188849⟩,
  ⟨3932022,4188686⟩,
  ⟨3931850,4188524⟩,
  ⟨3931678,4188361⟩,
  ⟨3931506,4188199⟩,
  ⟨3931334,4188036⟩,
  ⟨3931162,4187874⟩,
  ⟨3930991,4187711⟩,
  ⟨3930819,4187549⟩,
  ⟨3930647,4187387⟩,
  ⟨3930476,4187225⟩,
  ⟨3930304,4187063⟩,
  ⟨3930132,4186901⟩,
  ⟨3929961,4186739⟩,
  ⟨3929790,4186577⟩,
  ⟨3929618,4186415⟩,
  ⟨3929447,4186253⟩,
  ⟨3929276,4186091⟩,
  ⟨3929104,4185930⟩,
  ⟨3928933,4185768⟩,
  ⟨3928762,4185606⟩,
  ⟨3928591,4185445⟩,
  ⟨3928420,4185283⟩,
  ⟨3928249,4185122⟩,
  ⟨3928078,4184960⟩
]

theorem screenA101300Block02784_02816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02784 screenA101300Boundary02816 screenA101300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2784 screenA101300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02816_02848 : List CellEndpoint := [
  ⟨3927907,4184799⟩,
  ⟨3927737,4184638⟩,
  ⟨3927566,4184476⟩,
  ⟨3927395,4184315⟩,
  ⟨3927225,4184154⟩,
  ⟨3927054,4183993⟩,
  ⟨3926884,4183832⟩,
  ⟨3926713,4183671⟩,
  ⟨3926543,4183510⟩,
  ⟨3926373,4183349⟩,
  ⟨3926202,4183188⟩,
  ⟨3926032,4183027⟩,
  ⟨3925862,4182867⟩,
  ⟨3925692,4182706⟩,
  ⟨3925522,4182545⟩,
  ⟨3925352,4182385⟩,
  ⟨3925182,4182224⟩,
  ⟨3925012,4182064⟩,
  ⟨3924842,4181903⟩,
  ⟨3924672,4181743⟩,
  ⟨3924502,4181582⟩,
  ⟨3924333,4181422⟩,
  ⟨3924163,4181262⟩,
  ⟨3923993,4181102⟩,
  ⟨3923824,4180942⟩,
  ⟨3923654,4180782⟩,
  ⟨3923485,4180622⟩,
  ⟨3923316,4180462⟩,
  ⟨3923146,4180302⟩,
  ⟨3922977,4180142⟩,
  ⟨3922808,4179982⟩,
  ⟨3922639,4179822⟩
]

theorem screenA101300Block02816_02848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02816 screenA101300Boundary02848 screenA101300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2816 screenA101300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02848_02880 : List CellEndpoint := [
  ⟨3922469,4179662⟩,
  ⟨3922300,4179503⟩,
  ⟨3922131,4179343⟩,
  ⟨3921962,4179183⟩,
  ⟨3921794,4179024⟩,
  ⟨3921625,4178864⟩,
  ⟨3921456,4178705⟩,
  ⟨3921287,4178546⟩,
  ⟨3921118,4178386⟩,
  ⟨3920950,4178227⟩,
  ⟨3920781,4178068⟩,
  ⟨3920613,4177909⟩,
  ⟨3920444,4177750⟩,
  ⟨3920276,4177590⟩,
  ⟨3920107,4177431⟩,
  ⟨3919939,4177272⟩,
  ⟨3919771,4177114⟩,
  ⟨3919603,4176955⟩,
  ⟨3919434,4176796⟩,
  ⟨3919266,4176637⟩,
  ⟨3919098,4176478⟩,
  ⟨3918930,4176320⟩,
  ⟨3918762,4176161⟩,
  ⟨3918594,4176002⟩,
  ⟨3918426,4175844⟩,
  ⟨3918259,4175685⟩,
  ⟨3918091,4175527⟩,
  ⟨3917923,4175369⟩,
  ⟨3917756,4175210⟩,
  ⟨3917588,4175052⟩,
  ⟨3917420,4174894⟩,
  ⟨3917253,4174736⟩
]

theorem screenA101300Block02848_02880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02848 screenA101300Boundary02880 screenA101300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2848 screenA101300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02880_02912 : List CellEndpoint := [
  ⟨3917085,4174578⟩,
  ⟨3916918,4174419⟩,
  ⟨3916751,4174261⟩,
  ⟨3916583,4174103⟩,
  ⟨3916416,4173945⟩,
  ⟨3916249,4173788⟩,
  ⟨3916082,4173630⟩,
  ⟨3915915,4173472⟩,
  ⟨3915748,4173314⟩,
  ⟨3915581,4173157⟩,
  ⟨3915414,4172999⟩,
  ⟨3915247,4172841⟩,
  ⟨3915080,4172684⟩,
  ⟨3914913,4172526⟩,
  ⟨3914747,4172369⟩,
  ⟨3914580,4172211⟩,
  ⟨3914413,4172054⟩,
  ⟨3914247,4171897⟩,
  ⟨3914080,4171740⟩,
  ⟨3913914,4171582⟩,
  ⟨3913747,4171425⟩,
  ⟨3913581,4171268⟩,
  ⟨3913415,4171111⟩,
  ⟨3913248,4170954⟩,
  ⟨3913082,4170797⟩,
  ⟨3912916,4170640⟩,
  ⟨3912750,4170483⟩,
  ⟨3912584,4170327⟩,
  ⟨3912418,4170170⟩,
  ⟨3912252,4170013⟩,
  ⟨3912086,4169856⟩,
  ⟨3911920,4169700⟩
]

theorem screenA101300Block02880_02912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02880 screenA101300Boundary02912 screenA101300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2880 screenA101300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02912_02944 : List CellEndpoint := [
  ⟨3911754,4169543⟩,
  ⟨3911589,4169387⟩,
  ⟨3911423,4169230⟩,
  ⟨3911257,4169074⟩,
  ⟨3911092,4168918⟩,
  ⟨3910926,4168761⟩,
  ⟨3910761,4168605⟩,
  ⟨3910595,4168449⟩,
  ⟨3910430,4168293⟩,
  ⟨3910264,4168136⟩,
  ⟨3910099,4167980⟩,
  ⟨3909934,4167824⟩,
  ⟨3909769,4167668⟩,
  ⟨3909603,4167512⟩,
  ⟨3909438,4167356⟩,
  ⟨3909273,4167201⟩,
  ⟨3909108,4167045⟩,
  ⟨3908943,4166889⟩,
  ⟨3908778,4166733⟩,
  ⟨3908614,4166578⟩,
  ⟨3908449,4166422⟩,
  ⟨3908284,4166267⟩,
  ⟨3908119,4166111⟩,
  ⟨3907955,4165956⟩,
  ⟨3907790,4165800⟩,
  ⟨3907626,4165645⟩,
  ⟨3907461,4165490⟩,
  ⟨3907297,4165334⟩,
  ⟨3907132,4165179⟩,
  ⟨3906968,4165024⟩,
  ⟨3906804,4164869⟩,
  ⟨3906639,4164714⟩
]

theorem screenA101300Block02912_02944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02912 screenA101300Boundary02944 screenA101300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2912 screenA101300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02944_02976 : List CellEndpoint := [
  ⟨3906475,4164559⟩,
  ⟨3906311,4164404⟩,
  ⟨3906147,4164249⟩,
  ⟨3905983,4164094⟩,
  ⟨3905819,4163939⟩,
  ⟨3905655,4163784⟩,
  ⟨3905491,4163629⟩,
  ⟨3905327,4163475⟩,
  ⟨3905163,4163320⟩,
  ⟨3904999,4163166⟩,
  ⟨3904836,4163011⟩,
  ⟨3904672,4162856⟩,
  ⟨3904508,4162702⟩,
  ⟨3904345,4162548⟩,
  ⟨3904181,4162393⟩,
  ⟨3904018,4162239⟩,
  ⟨3903855,4162085⟩,
  ⟨3903691,4161930⟩,
  ⟨3903528,4161776⟩,
  ⟨3903365,4161622⟩,
  ⟨3903201,4161468⟩,
  ⟨3903038,4161314⟩,
  ⟨3902875,4161160⟩,
  ⟨3902712,4161006⟩,
  ⟨3902549,4160852⟩,
  ⟨3902386,4160698⟩,
  ⟨3902223,4160544⟩,
  ⟨3902060,4160391⟩,
  ⟨3901897,4160237⟩,
  ⟨3901735,4160083⟩,
  ⟨3901572,4159930⟩,
  ⟨3901409,4159776⟩
]

theorem screenA101300Block02944_02976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02944 screenA101300Boundary02976 screenA101300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2944 screenA101300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02976_03008 : List CellEndpoint := [
  ⟨3901247,4159623⟩,
  ⟨3901084,4159469⟩,
  ⟨3900921,4159316⟩,
  ⟨3900759,4159162⟩,
  ⟨3900596,4159009⟩,
  ⟨3900434,4158856⟩,
  ⟨3900272,4158702⟩,
  ⟨3900109,4158549⟩,
  ⟨3899947,4158396⟩,
  ⟨3899785,4158243⟩,
  ⟨3899623,4158090⟩,
  ⟨3899461,4157937⟩,
  ⟨3899299,4157784⟩,
  ⟨3899137,4157631⟩,
  ⟨3898975,4157478⟩,
  ⟨3898813,4157325⟩,
  ⟨3898651,4157172⟩,
  ⟨3898489,4157020⟩,
  ⟨3898327,4156867⟩,
  ⟨3898166,4156714⟩,
  ⟨3898004,4156562⟩,
  ⟨3897842,4156409⟩,
  ⟨3897681,4156257⟩,
  ⟨3897519,4156104⟩,
  ⟨3897358,4155952⟩,
  ⟨3897196,4155799⟩,
  ⟨3897035,4155647⟩,
  ⟨3896874,4155495⟩,
  ⟨3896712,4155343⟩,
  ⟨3896551,4155190⟩,
  ⟨3896390,4155038⟩,
  ⟨3896229,4154886⟩
]

theorem screenA101300Block02976_03008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02976 screenA101300Boundary03008 screenA101300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2976 screenA101300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03008_03040 : List CellEndpoint := [
  ⟨3896068,4154734⟩,
  ⟨3895907,4154582⟩,
  ⟨3895746,4154430⟩,
  ⟨3895585,4154278⟩,
  ⟨3895424,4154126⟩,
  ⟨3895263,4153974⟩,
  ⟨3895102,4153823⟩,
  ⟨3894941,4153671⟩,
  ⟨3894781,4153519⟩,
  ⟨3894620,4153368⟩,
  ⟨3894459,4153216⟩,
  ⟨3894299,4153064⟩,
  ⟨3894138,4152913⟩,
  ⟨3893978,4152761⟩,
  ⟨3893817,4152610⟩,
  ⟨3893657,4152459⟩,
  ⟨3893497,4152307⟩,
  ⟨3893336,4152156⟩,
  ⟨3893176,4152005⟩,
  ⟨3893016,4151854⟩,
  ⟨3892856,4151702⟩,
  ⟨3892696,4151551⟩,
  ⟨3892535,4151400⟩,
  ⟨3892375,4151249⟩,
  ⟨3892216,4151098⟩,
  ⟨3892056,4150947⟩,
  ⟨3891896,4150796⟩,
  ⟨3891736,4150646⟩,
  ⟨3891576,4150495⟩,
  ⟨3891416,4150344⟩,
  ⟨3891257,4150193⟩,
  ⟨3891097,4150043⟩
]

theorem screenA101300Block03008_03040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03008 screenA101300Boundary03040 screenA101300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3008 screenA101300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03040_03072 : List CellEndpoint := [
  ⟨3890937,4149892⟩,
  ⟨3890778,4149742⟩,
  ⟨3890618,4149591⟩,
  ⟨3890459,4149441⟩,
  ⟨3890300,4149290⟩,
  ⟨3890140,4149140⟩,
  ⟨3889981,4148989⟩,
  ⟨3889822,4148839⟩,
  ⟨3889662,4148689⟩,
  ⟨3889503,4148539⟩,
  ⟨3889344,4148388⟩,
  ⟨3889185,4148238⟩,
  ⟨3889026,4148088⟩,
  ⟨3888867,4147938⟩,
  ⟨3888708,4147788⟩,
  ⟨3888549,4147638⟩,
  ⟨3888390,4147488⟩,
  ⟨3888232,4147338⟩,
  ⟨3888073,4147189⟩,
  ⟨3887914,4147039⟩,
  ⟨3887755,4146889⟩,
  ⟨3887597,4146739⟩,
  ⟨3887438,4146590⟩,
  ⟨3887280,4146440⟩,
  ⟨3887121,4146291⟩,
  ⟨3886963,4146141⟩,
  ⟨3886804,4145992⟩,
  ⟨3886646,4145842⟩,
  ⟨3886488,4145693⟩,
  ⟨3886329,4145544⟩,
  ⟨3886171,4145394⟩,
  ⟨3886013,4145245⟩
]

theorem screenA101300Block03040_03072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03040 screenA101300Boundary03072 screenA101300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3040 screenA101300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02560_02624 : List CellEndpoint := screenA101300Rows02560_02592++screenA101300Rows02592_02624
theorem screenA101300Block02560_02624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02560 screenA101300Boundary02624 screenA101300Rows02560_02624 :=
  screenA101300Block02560_02592.append screenA101300Block02592_02624

def screenA101300Rows02624_02688 : List CellEndpoint := screenA101300Rows02624_02656++screenA101300Rows02656_02688
theorem screenA101300Block02624_02688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02624 screenA101300Boundary02688 screenA101300Rows02624_02688 :=
  screenA101300Block02624_02656.append screenA101300Block02656_02688

def screenA101300Rows02560_02688 : List CellEndpoint := screenA101300Rows02560_02624++screenA101300Rows02624_02688
theorem screenA101300Block02560_02688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02560 screenA101300Boundary02688 screenA101300Rows02560_02688 :=
  screenA101300Block02560_02624.append screenA101300Block02624_02688

def screenA101300Rows02688_02752 : List CellEndpoint := screenA101300Rows02688_02720++screenA101300Rows02720_02752
theorem screenA101300Block02688_02752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02688 screenA101300Boundary02752 screenA101300Rows02688_02752 :=
  screenA101300Block02688_02720.append screenA101300Block02720_02752

def screenA101300Rows02752_02816 : List CellEndpoint := screenA101300Rows02752_02784++screenA101300Rows02784_02816
theorem screenA101300Block02752_02816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02752 screenA101300Boundary02816 screenA101300Rows02752_02816 :=
  screenA101300Block02752_02784.append screenA101300Block02784_02816

def screenA101300Rows02688_02816 : List CellEndpoint := screenA101300Rows02688_02752++screenA101300Rows02752_02816
theorem screenA101300Block02688_02816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02688 screenA101300Boundary02816 screenA101300Rows02688_02816 :=
  screenA101300Block02688_02752.append screenA101300Block02752_02816

def screenA101300Rows02560_02816 : List CellEndpoint := screenA101300Rows02560_02688++screenA101300Rows02688_02816
theorem screenA101300Block02560_02816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02560 screenA101300Boundary02816 screenA101300Rows02560_02816 :=
  screenA101300Block02560_02688.append screenA101300Block02688_02816

def screenA101300Rows02816_02880 : List CellEndpoint := screenA101300Rows02816_02848++screenA101300Rows02848_02880
theorem screenA101300Block02816_02880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02816 screenA101300Boundary02880 screenA101300Rows02816_02880 :=
  screenA101300Block02816_02848.append screenA101300Block02848_02880

def screenA101300Rows02880_02944 : List CellEndpoint := screenA101300Rows02880_02912++screenA101300Rows02912_02944
theorem screenA101300Block02880_02944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02880 screenA101300Boundary02944 screenA101300Rows02880_02944 :=
  screenA101300Block02880_02912.append screenA101300Block02912_02944

def screenA101300Rows02816_02944 : List CellEndpoint := screenA101300Rows02816_02880++screenA101300Rows02880_02944
theorem screenA101300Block02816_02944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02816 screenA101300Boundary02944 screenA101300Rows02816_02944 :=
  screenA101300Block02816_02880.append screenA101300Block02880_02944

def screenA101300Rows02944_03008 : List CellEndpoint := screenA101300Rows02944_02976++screenA101300Rows02976_03008
theorem screenA101300Block02944_03008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02944 screenA101300Boundary03008 screenA101300Rows02944_03008 :=
  screenA101300Block02944_02976.append screenA101300Block02976_03008

def screenA101300Rows03008_03072 : List CellEndpoint := screenA101300Rows03008_03040++screenA101300Rows03040_03072
theorem screenA101300Block03008_03072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03008 screenA101300Boundary03072 screenA101300Rows03008_03072 :=
  screenA101300Block03008_03040.append screenA101300Block03040_03072

def screenA101300Rows02944_03072 : List CellEndpoint := screenA101300Rows02944_03008++screenA101300Rows03008_03072
theorem screenA101300Block02944_03072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02944 screenA101300Boundary03072 screenA101300Rows02944_03072 :=
  screenA101300Block02944_03008.append screenA101300Block03008_03072

def screenA101300Rows02816_03072 : List CellEndpoint := screenA101300Rows02816_02944++screenA101300Rows02944_03072
theorem screenA101300Block02816_03072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02816 screenA101300Boundary03072 screenA101300Rows02816_03072 :=
  screenA101300Block02816_02944.append screenA101300Block02944_03072

def screenA101300Rows02560_03072 : List CellEndpoint := screenA101300Rows02560_02816++screenA101300Rows02816_03072
theorem screenA101300Block02560_03072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02560 screenA101300Boundary03072 screenA101300Rows02560_03072 :=
  screenA101300Block02560_02816.append screenA101300Block02816_03072

end V8.RealModel.ScreenGrid
