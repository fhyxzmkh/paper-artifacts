import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows03072_03104 : List CellEndpoint := [
  ⟨3984299,4238074⟩,
  ⟨3984145,4237928⟩,
  ⟨3983990,4237781⟩,
  ⟨3983836,4237635⟩,
  ⟨3983682,4237489⟩,
  ⟨3983527,4237343⟩,
  ⟨3983373,4237197⟩,
  ⟨3983219,4237051⟩,
  ⟨3983064,4236905⟩,
  ⟨3982910,4236760⟩,
  ⟨3982756,4236614⟩,
  ⟨3982602,4236468⟩,
  ⟨3982448,4236322⟩,
  ⟨3982294,4236177⟩,
  ⟨3982140,4236031⟩,
  ⟨3981986,4235885⟩,
  ⟨3981832,4235740⟩,
  ⟨3981678,4235594⟩,
  ⟨3981524,4235449⟩,
  ⟨3981371,4235304⟩,
  ⟨3981217,4235158⟩,
  ⟨3981063,4235013⟩,
  ⟨3980910,4234868⟩,
  ⟨3980756,4234722⟩,
  ⟨3980603,4234577⟩,
  ⟨3980449,4234432⟩,
  ⟨3980296,4234287⟩,
  ⟨3980142,4234142⟩,
  ⟨3979989,4233997⟩,
  ⟨3979836,4233852⟩,
  ⟨3979682,4233707⟩,
  ⟨3979529,4233562⟩
]

theorem screenA148300Block03072_03104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary03104 screenA148300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3072 screenA148300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03104_03136 : List CellEndpoint := [
  ⟨3979376,4233417⟩,
  ⟨3979223,4233272⟩,
  ⟨3979070,4233128⟩,
  ⟨3978917,4232983⟩,
  ⟨3978764,4232838⟩,
  ⟨3978611,4232693⟩,
  ⟨3978458,4232549⟩,
  ⟨3978305,4232404⟩,
  ⟨3978152,4232260⟩,
  ⟨3977999,4232115⟩,
  ⟨3977847,4231971⟩,
  ⟨3977694,4231826⟩,
  ⟨3977541,4231682⟩,
  ⟨3977389,4231538⟩,
  ⟨3977236,4231393⟩,
  ⟨3977084,4231249⟩,
  ⟨3976931,4231105⟩,
  ⟨3976779,4230961⟩,
  ⟨3976626,4230817⟩,
  ⟨3976474,4230673⟩,
  ⟨3976322,4230529⟩,
  ⟨3976169,4230385⟩,
  ⟨3976017,4230241⟩,
  ⟨3975865,4230097⟩,
  ⟨3975713,4229953⟩,
  ⟨3975561,4229809⟩,
  ⟨3975409,4229665⟩,
  ⟨3975257,4229522⟩,
  ⟨3975105,4229378⟩,
  ⟨3974953,4229234⟩,
  ⟨3974801,4229091⟩,
  ⟨3974649,4228947⟩
]

theorem screenA148300Block03104_03136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03104 screenA148300Boundary03136 screenA148300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3104 screenA148300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03136_03168 : List CellEndpoint := [
  ⟨3974498,4228804⟩,
  ⟨3974346,4228660⟩,
  ⟨3974194,4228517⟩,
  ⟨3974042,4228373⟩,
  ⟨3973891,4228230⟩,
  ⟨3973739,4228087⟩,
  ⟨3973588,4227943⟩,
  ⟨3973436,4227800⟩,
  ⟨3973285,4227657⟩,
  ⟨3973133,4227514⟩,
  ⟨3972982,4227371⟩,
  ⟨3972831,4227228⟩,
  ⟨3972680,4227085⟩,
  ⟨3972528,4226942⟩,
  ⟨3972377,4226799⟩,
  ⟨3972226,4226656⟩,
  ⟨3972075,4226513⟩,
  ⟨3971924,4226370⟩,
  ⟨3971773,4226227⟩,
  ⟨3971622,4226085⟩,
  ⟨3971471,4225942⟩,
  ⟨3971320,4225799⟩,
  ⟨3971169,4225657⟩,
  ⟨3971018,4225514⟩,
  ⟨3970868,4225371⟩,
  ⟨3970717,4225229⟩,
  ⟨3970566,4225087⟩,
  ⟨3970416,4224944⟩,
  ⟨3970265,4224802⟩,
  ⟨3970115,4224659⟩,
  ⟨3969964,4224517⟩,
  ⟨3969814,4224375⟩
]

theorem screenA148300Block03136_03168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03136 screenA148300Boundary03168 screenA148300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3136 screenA148300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03168_03200 : List CellEndpoint := [
  ⟨3969663,4224233⟩,
  ⟨3969513,4224090⟩,
  ⟨3969363,4223948⟩,
  ⟨3969212,4223806⟩,
  ⟨3969062,4223664⟩,
  ⟨3968912,4223522⟩,
  ⟨3968762,4223380⟩,
  ⟨3968612,4223238⟩,
  ⟨3968461,4223096⟩,
  ⟨3968311,4222955⟩,
  ⟨3968161,4222813⟩,
  ⟨3968012,4222671⟩,
  ⟨3967862,4222529⟩,
  ⟨3967712,4222388⟩,
  ⟨3967562,4222246⟩,
  ⟨3967412,4222104⟩,
  ⟨3967262,4221963⟩,
  ⟨3967113,4221821⟩,
  ⟨3966963,4221680⟩,
  ⟨3966813,4221538⟩,
  ⟨3966664,4221397⟩,
  ⟨3966514,4221255⟩,
  ⟨3966365,4221114⟩,
  ⟨3966215,4220973⟩,
  ⟨3966066,4220832⟩,
  ⟨3965917,4220690⟩,
  ⟨3965767,4220549⟩,
  ⟨3965618,4220408⟩,
  ⟨3965469,4220267⟩,
  ⟨3965320,4220126⟩,
  ⟨3965170,4219985⟩,
  ⟨3965021,4219844⟩
]

theorem screenA148300Block03168_03200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03168 screenA148300Boundary03200 screenA148300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3168 screenA148300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03200_03232 : List CellEndpoint := [
  ⟨3964872,4219703⟩,
  ⟨3964723,4219562⟩,
  ⟨3964574,4219421⟩,
  ⟨3964425,4219280⟩,
  ⟨3964276,4219140⟩,
  ⟨3964128,4218999⟩,
  ⟨3963979,4218858⟩,
  ⟨3963830,4218718⟩,
  ⟨3963681,4218577⟩,
  ⟨3963533,4218436⟩,
  ⟨3963384,4218296⟩,
  ⟨3963235,4218155⟩,
  ⟨3963087,4218015⟩,
  ⟨3962938,4217875⟩,
  ⟨3962790,4217734⟩,
  ⟨3962641,4217594⟩,
  ⟨3962493,4217454⟩,
  ⟨3962344,4217313⟩,
  ⟨3962196,4217173⟩,
  ⟨3962048,4217033⟩,
  ⟨3961900,4216893⟩,
  ⟨3961751,4216753⟩,
  ⟨3961603,4216613⟩,
  ⟨3961455,4216473⟩,
  ⟨3961307,4216333⟩,
  ⟨3961159,4216193⟩,
  ⟨3961011,4216053⟩,
  ⟨3960863,4215913⟩,
  ⟨3960715,4215773⟩,
  ⟨3960567,4215633⟩,
  ⟨3960419,4215494⟩,
  ⟨3960272,4215354⟩
]

theorem screenA148300Block03200_03232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03200 screenA148300Boundary03232 screenA148300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3200 screenA148300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03232_03264 : List CellEndpoint := [
  ⟨3960124,4215214⟩,
  ⟨3959976,4215075⟩,
  ⟨3959828,4214935⟩,
  ⟨3959681,4214795⟩,
  ⟨3959533,4214656⟩,
  ⟨3959386,4214516⟩,
  ⟨3959238,4214377⟩,
  ⟨3959091,4214238⟩,
  ⟨3958943,4214098⟩,
  ⟨3958796,4213959⟩,
  ⟨3958649,4213820⟩,
  ⟨3958501,4213680⟩,
  ⟨3958354,4213541⟩,
  ⟨3958207,4213402⟩,
  ⟨3958060,4213263⟩,
  ⟨3957912,4213124⟩,
  ⟨3957765,4212985⟩,
  ⟨3957618,4212846⟩,
  ⟨3957471,4212707⟩,
  ⟨3957324,4212568⟩,
  ⟨3957177,4212429⟩,
  ⟨3957030,4212290⟩,
  ⟨3956883,4212151⟩,
  ⟨3956737,4212012⟩,
  ⟨3956590,4211874⟩,
  ⟨3956443,4211735⟩,
  ⟨3956296,4211596⟩,
  ⟨3956150,4211458⟩,
  ⟨3956003,4211319⟩,
  ⟨3955857,4211181⟩,
  ⟨3955710,4211042⟩,
  ⟨3955564,4210904⟩
]

theorem screenA148300Block03232_03264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03232 screenA148300Boundary03264 screenA148300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3232 screenA148300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03264_03296 : List CellEndpoint := [
  ⟨3955417,4210765⟩,
  ⟨3955271,4210627⟩,
  ⟨3955124,4210488⟩,
  ⟨3954978,4210350⟩,
  ⟨3954832,4210212⟩,
  ⟨3954685,4210074⟩,
  ⟨3954539,4209935⟩,
  ⟨3954393,4209797⟩,
  ⟨3954247,4209659⟩,
  ⟨3954101,4209521⟩,
  ⟨3953955,4209383⟩,
  ⟨3953809,4209245⟩,
  ⟨3953663,4209107⟩,
  ⟨3953517,4208969⟩,
  ⟨3953371,4208831⟩,
  ⟨3953225,4208693⟩,
  ⟨3953079,4208555⟩,
  ⟨3952933,4208418⟩,
  ⟨3952788,4208280⟩,
  ⟨3952642,4208142⟩,
  ⟨3952496,4208005⟩,
  ⟨3952351,4207867⟩,
  ⟨3952205,4207729⟩,
  ⟨3952059,4207592⟩,
  ⟨3951914,4207454⟩,
  ⟨3951768,4207317⟩,
  ⟨3951623,4207179⟩,
  ⟨3951478,4207042⟩,
  ⟨3951332,4206905⟩,
  ⟨3951187,4206767⟩,
  ⟨3951042,4206630⟩,
  ⟨3950896,4206493⟩
]

theorem screenA148300Block03264_03296 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03264 screenA148300Boundary03296 screenA148300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3264 screenA148300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03296_03328 : List CellEndpoint := [
  ⟨3950751,4206355⟩,
  ⟨3950606,4206218⟩,
  ⟨3950461,4206081⟩,
  ⟨3950316,4205944⟩,
  ⟨3950171,4205807⟩,
  ⟨3950026,4205670⟩,
  ⟨3949881,4205533⟩,
  ⟨3949736,4205396⟩,
  ⟨3949591,4205259⟩,
  ⟨3949446,4205122⟩,
  ⟨3949301,4204985⟩,
  ⟨3949157,4204848⟩,
  ⟨3949012,4204712⟩,
  ⟨3948867,4204575⟩,
  ⟨3948723,4204438⟩,
  ⟨3948578,4204302⟩,
  ⟨3948433,4204165⟩,
  ⟨3948289,4204028⟩,
  ⟨3948144,4203892⟩,
  ⟨3948000,4203755⟩,
  ⟨3947855,4203619⟩,
  ⟨3947711,4203482⟩,
  ⟨3947567,4203346⟩,
  ⟨3947422,4203210⟩,
  ⟨3947278,4203073⟩,
  ⟨3947134,4202937⟩,
  ⟨3946990,4202801⟩,
  ⟨3946846,4202665⟩,
  ⟨3946702,4202528⟩,
  ⟨3946557,4202392⟩,
  ⟨3946413,4202256⟩,
  ⟨3946269,4202120⟩
]

theorem screenA148300Block03296_03328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03296 screenA148300Boundary03328 screenA148300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3296 screenA148300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03328_03360 : List CellEndpoint := [
  ⟨3946125,4201984⟩,
  ⟨3945982,4201848⟩,
  ⟨3945838,4201712⟩,
  ⟨3945694,4201576⟩,
  ⟨3945550,4201440⟩,
  ⟨3945406,4201305⟩,
  ⟨3945263,4201169⟩,
  ⟨3945119,4201033⟩,
  ⟨3944975,4200897⟩,
  ⟨3944832,4200762⟩,
  ⟨3944688,4200626⟩,
  ⟨3944545,4200490⟩,
  ⟨3944401,4200355⟩,
  ⟨3944258,4200219⟩,
  ⟨3944114,4200084⟩,
  ⟨3943971,4199948⟩,
  ⟨3943827,4199813⟩,
  ⟨3943684,4199677⟩,
  ⟨3943541,4199542⟩,
  ⟨3943398,4199407⟩,
  ⟨3943254,4199271⟩,
  ⟨3943111,4199136⟩,
  ⟨3942968,4199001⟩,
  ⟨3942825,4198866⟩,
  ⟨3942682,4198730⟩,
  ⟨3942539,4198595⟩,
  ⟨3942396,4198460⟩,
  ⟨3942253,4198325⟩,
  ⟨3942110,4198190⟩,
  ⟨3941968,4198055⟩,
  ⟨3941825,4197920⟩,
  ⟨3941682,4197785⟩
]

theorem screenA148300Block03328_03360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03328 screenA148300Boundary03360 screenA148300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3328 screenA148300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03360_03392 : List CellEndpoint := [
  ⟨3941539,4197651⟩,
  ⟨3941397,4197516⟩,
  ⟨3941254,4197381⟩,
  ⟨3941111,4197246⟩,
  ⟨3940969,4197111⟩,
  ⟨3940826,4196977⟩,
  ⟨3940684,4196842⟩,
  ⟨3940541,4196708⟩,
  ⟨3940399,4196573⟩,
  ⟨3940256,4196438⟩,
  ⟨3940114,4196304⟩,
  ⟨3939972,4196170⟩,
  ⟨3939829,4196035⟩,
  ⟨3939687,4195901⟩,
  ⟨3939545,4195766⟩,
  ⟨3939403,4195632⟩,
  ⟨3939261,4195498⟩,
  ⟨3939119,4195363⟩,
  ⟨3938976,4195229⟩,
  ⟨3938834,4195095⟩,
  ⟨3938692,4194961⟩,
  ⟨3938551,4194827⟩,
  ⟨3938409,4194693⟩,
  ⟨3938267,4194559⟩,
  ⟨3938125,4194425⟩,
  ⟨3937983,4194291⟩,
  ⟨3937841,4194157⟩,
  ⟨3937700,4194023⟩,
  ⟨3937558,4193889⟩,
  ⟨3937416,4193755⟩,
  ⟨3937275,4193622⟩,
  ⟨3937133,4193488⟩
]

theorem screenA148300Block03360_03392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03360 screenA148300Boundary03392 screenA148300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3360 screenA148300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03392_03424 : List CellEndpoint := [
  ⟨3936992,4193354⟩,
  ⟨3936850,4193220⟩,
  ⟨3936709,4193087⟩,
  ⟨3936567,4192953⟩,
  ⟨3936426,4192820⟩,
  ⟨3936284,4192686⟩,
  ⟨3936143,4192553⟩,
  ⟨3936002,4192419⟩,
  ⟨3935861,4192286⟩,
  ⟨3935719,4192152⟩,
  ⟨3935578,4192019⟩,
  ⟨3935437,4191886⟩,
  ⟨3935296,4191752⟩,
  ⟨3935155,4191619⟩,
  ⟨3935014,4191486⟩,
  ⟨3934873,4191353⟩,
  ⟨3934732,4191220⟩,
  ⟨3934591,4191086⟩,
  ⟨3934450,4190953⟩,
  ⟨3934309,4190820⟩,
  ⟨3934169,4190687⟩,
  ⟨3934028,4190554⟩,
  ⟨3933887,4190421⟩,
  ⟨3933747,4190288⟩,
  ⟨3933606,4190156⟩,
  ⟨3933465,4190023⟩,
  ⟨3933325,4189890⟩,
  ⟨3933184,4189757⟩,
  ⟨3933044,4189625⟩,
  ⟨3932903,4189492⟩,
  ⟨3932763,4189359⟩,
  ⟨3932622,4189227⟩
]

theorem screenA148300Block03392_03424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03392 screenA148300Boundary03424 screenA148300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3392 screenA148300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03424_03456 : List CellEndpoint := [
  ⟨3932482,4189094⟩,
  ⟨3932342,4188961⟩,
  ⟨3932201,4188829⟩,
  ⟨3932061,4188696⟩,
  ⟨3931921,4188564⟩,
  ⟨3931781,4188432⟩,
  ⟨3931641,4188299⟩,
  ⟨3931501,4188167⟩,
  ⟨3931360,4188035⟩,
  ⟨3931220,4187902⟩,
  ⟨3931080,4187770⟩,
  ⟨3930940,4187638⟩,
  ⟨3930801,4187506⟩,
  ⟨3930661,4187374⟩,
  ⟨3930521,4187241⟩,
  ⟨3930381,4187109⟩,
  ⟨3930241,4186977⟩,
  ⟨3930102,4186845⟩,
  ⟨3929962,4186713⟩,
  ⟨3929822,4186581⟩,
  ⟨3929683,4186450⟩,
  ⟨3929543,4186318⟩,
  ⟨3929403,4186186⟩,
  ⟨3929264,4186054⟩,
  ⟨3929124,4185922⟩,
  ⟨3928985,4185791⟩,
  ⟨3928845,4185659⟩,
  ⟨3928706,4185527⟩,
  ⟨3928567,4185396⟩,
  ⟨3928427,4185264⟩,
  ⟨3928288,4185133⟩,
  ⟨3928149,4185001⟩
]

theorem screenA148300Block03424_03456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03424 screenA148300Boundary03456 screenA148300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3424 screenA148300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03456_03488 : List CellEndpoint := [
  ⟨3928010,4184870⟩,
  ⟨3927871,4184738⟩,
  ⟨3927731,4184607⟩,
  ⟨3927592,4184475⟩,
  ⟨3927453,4184344⟩,
  ⟨3927314,4184213⟩,
  ⟨3927175,4184081⟩,
  ⟨3927036,4183950⟩,
  ⟨3926897,4183819⟩,
  ⟨3926759,4183688⟩,
  ⟨3926620,4183557⟩,
  ⟨3926481,4183426⟩,
  ⟨3926342,4183295⟩,
  ⟨3926203,4183164⟩,
  ⟨3926065,4183033⟩,
  ⟨3925926,4182902⟩,
  ⟨3925787,4182771⟩,
  ⟨3925649,4182640⟩,
  ⟨3925510,4182509⟩,
  ⟨3925372,4182378⟩,
  ⟨3925233,4182247⟩,
  ⟨3925095,4182116⟩,
  ⟨3924956,4181986⟩,
  ⟨3924818,4181855⟩,
  ⟨3924680,4181724⟩,
  ⟨3924541,4181594⟩,
  ⟨3924403,4181463⟩,
  ⟨3924265,4181333⟩,
  ⟨3924127,4181202⟩,
  ⟨3923988,4181072⟩,
  ⟨3923850,4180941⟩,
  ⟨3923712,4180811⟩
]

theorem screenA148300Block03456_03488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03456 screenA148300Boundary03488 screenA148300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3456 screenA148300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03488_03520 : List CellEndpoint := [
  ⟨3923574,4180680⟩,
  ⟨3923436,4180550⟩,
  ⟨3923298,4180420⟩,
  ⟨3923160,4180289⟩,
  ⟨3923022,4180159⟩,
  ⟨3922884,4180029⟩,
  ⟨3922746,4179899⟩,
  ⟨3922609,4179769⟩,
  ⟨3922471,4179638⟩,
  ⟨3922333,4179508⟩,
  ⟨3922195,4179378⟩,
  ⟨3922058,4179248⟩,
  ⟨3921920,4179118⟩,
  ⟨3921782,4178988⟩,
  ⟨3921645,4178858⟩,
  ⟨3921507,4178729⟩,
  ⟨3921370,4178599⟩,
  ⟨3921232,4178469⟩,
  ⟨3921095,4178339⟩,
  ⟨3920958,4178209⟩,
  ⟨3920820,4178080⟩,
  ⟨3920683,4177950⟩,
  ⟨3920546,4177820⟩,
  ⟨3920408,4177691⟩,
  ⟨3920271,4177561⟩,
  ⟨3920134,4177432⟩,
  ⟨3919997,4177302⟩,
  ⟨3919860,4177173⟩,
  ⟨3919723,4177043⟩,
  ⟨3919585,4176914⟩,
  ⟨3919448,4176784⟩,
  ⟨3919311,4176655⟩
]

theorem screenA148300Block03488_03520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03488 screenA148300Boundary03520 screenA148300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3488 screenA148300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03520_03552 : List CellEndpoint := [
  ⟨3919175,4176526⟩,
  ⟨3919038,4176396⟩,
  ⟨3918901,4176267⟩,
  ⟨3918764,4176138⟩,
  ⟨3918627,4176009⟩,
  ⟨3918490,4175879⟩,
  ⟨3918354,4175750⟩,
  ⟨3918217,4175621⟩,
  ⟨3918080,4175492⟩,
  ⟨3917944,4175363⟩,
  ⟨3917807,4175234⟩,
  ⟨3917670,4175105⟩,
  ⟨3917534,4174976⟩,
  ⟨3917397,4174847⟩,
  ⟨3917261,4174719⟩,
  ⟨3917124,4174590⟩,
  ⟨3916988,4174461⟩,
  ⟨3916852,4174332⟩,
  ⟨3916715,4174203⟩,
  ⟨3916579,4174075⟩,
  ⟨3916443,4173946⟩,
  ⟨3916307,4173817⟩,
  ⟨3916170,4173689⟩,
  ⟨3916034,4173560⟩,
  ⟨3915898,4173432⟩,
  ⟨3915762,4173303⟩,
  ⟨3915626,4173175⟩,
  ⟨3915490,4173046⟩,
  ⟨3915354,4172918⟩,
  ⟨3915218,4172790⟩,
  ⟨3915082,4172661⟩,
  ⟨3914946,4172533⟩
]

theorem screenA148300Block03520_03552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03520 screenA148300Boundary03552 screenA148300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3520 screenA148300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03552_03584 : List CellEndpoint := [
  ⟨3914810,4172405⟩,
  ⟨3914675,4172276⟩,
  ⟨3914539,4172148⟩,
  ⟨3914403,4172020⟩,
  ⟨3914267,4171892⟩,
  ⟨3914132,4171764⟩,
  ⟨3913996,4171636⟩,
  ⟨3913860,4171508⟩,
  ⟨3913725,4171380⟩,
  ⟨3913589,4171252⟩,
  ⟨3913454,4171124⟩,
  ⟨3913318,4170996⟩,
  ⟨3913183,4170868⟩,
  ⟨3913047,4170740⟩,
  ⟨3912912,4170612⟩,
  ⟨3912777,4170485⟩,
  ⟨3912641,4170357⟩,
  ⟨3912506,4170229⟩,
  ⟨3912371,4170101⟩,
  ⟨3912236,4169974⟩,
  ⟨3912100,4169846⟩,
  ⟨3911965,4169719⟩,
  ⟨3911830,4169591⟩,
  ⟨3911695,4169463⟩,
  ⟨3911560,4169336⟩,
  ⟨3911425,4169208⟩,
  ⟨3911290,4169081⟩,
  ⟨3911155,4168954⟩,
  ⟨3911020,4168826⟩,
  ⟨3910885,4168699⟩,
  ⟨3910750,4168572⟩,
  ⟨3910616,4168444⟩
]

theorem screenA148300Block03552_03584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03552 screenA148300Boundary03584 screenA148300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 3552 screenA148300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows03072_03136 : List CellEndpoint := screenA148300Rows03072_03104++screenA148300Rows03104_03136
theorem screenA148300Block03072_03136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary03136 screenA148300Rows03072_03136 :=
  screenA148300Block03072_03104.append screenA148300Block03104_03136

def screenA148300Rows03136_03200 : List CellEndpoint := screenA148300Rows03136_03168++screenA148300Rows03168_03200
theorem screenA148300Block03136_03200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03136 screenA148300Boundary03200 screenA148300Rows03136_03200 :=
  screenA148300Block03136_03168.append screenA148300Block03168_03200

def screenA148300Rows03072_03200 : List CellEndpoint := screenA148300Rows03072_03136++screenA148300Rows03136_03200
theorem screenA148300Block03072_03200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary03200 screenA148300Rows03072_03200 :=
  screenA148300Block03072_03136.append screenA148300Block03136_03200

def screenA148300Rows03200_03264 : List CellEndpoint := screenA148300Rows03200_03232++screenA148300Rows03232_03264
theorem screenA148300Block03200_03264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03200 screenA148300Boundary03264 screenA148300Rows03200_03264 :=
  screenA148300Block03200_03232.append screenA148300Block03232_03264

def screenA148300Rows03264_03328 : List CellEndpoint := screenA148300Rows03264_03296++screenA148300Rows03296_03328
theorem screenA148300Block03264_03328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03264 screenA148300Boundary03328 screenA148300Rows03264_03328 :=
  screenA148300Block03264_03296.append screenA148300Block03296_03328

def screenA148300Rows03200_03328 : List CellEndpoint := screenA148300Rows03200_03264++screenA148300Rows03264_03328
theorem screenA148300Block03200_03328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03200 screenA148300Boundary03328 screenA148300Rows03200_03328 :=
  screenA148300Block03200_03264.append screenA148300Block03264_03328

def screenA148300Rows03072_03328 : List CellEndpoint := screenA148300Rows03072_03200++screenA148300Rows03200_03328
theorem screenA148300Block03072_03328 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary03328 screenA148300Rows03072_03328 :=
  screenA148300Block03072_03200.append screenA148300Block03200_03328

def screenA148300Rows03328_03392 : List CellEndpoint := screenA148300Rows03328_03360++screenA148300Rows03360_03392
theorem screenA148300Block03328_03392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03328 screenA148300Boundary03392 screenA148300Rows03328_03392 :=
  screenA148300Block03328_03360.append screenA148300Block03360_03392

def screenA148300Rows03392_03456 : List CellEndpoint := screenA148300Rows03392_03424++screenA148300Rows03424_03456
theorem screenA148300Block03392_03456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03392 screenA148300Boundary03456 screenA148300Rows03392_03456 :=
  screenA148300Block03392_03424.append screenA148300Block03424_03456

def screenA148300Rows03328_03456 : List CellEndpoint := screenA148300Rows03328_03392++screenA148300Rows03392_03456
theorem screenA148300Block03328_03456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03328 screenA148300Boundary03456 screenA148300Rows03328_03456 :=
  screenA148300Block03328_03392.append screenA148300Block03392_03456

def screenA148300Rows03456_03520 : List CellEndpoint := screenA148300Rows03456_03488++screenA148300Rows03488_03520
theorem screenA148300Block03456_03520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03456 screenA148300Boundary03520 screenA148300Rows03456_03520 :=
  screenA148300Block03456_03488.append screenA148300Block03488_03520

def screenA148300Rows03520_03584 : List CellEndpoint := screenA148300Rows03520_03552++screenA148300Rows03552_03584
theorem screenA148300Block03520_03584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03520 screenA148300Boundary03584 screenA148300Rows03520_03584 :=
  screenA148300Block03520_03552.append screenA148300Block03552_03584

def screenA148300Rows03456_03584 : List CellEndpoint := screenA148300Rows03456_03520++screenA148300Rows03520_03584
theorem screenA148300Block03456_03584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03456 screenA148300Boundary03584 screenA148300Rows03456_03584 :=
  screenA148300Block03456_03520.append screenA148300Block03520_03584

def screenA148300Rows03328_03584 : List CellEndpoint := screenA148300Rows03328_03456++screenA148300Rows03456_03584
theorem screenA148300Block03328_03584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03328 screenA148300Boundary03584 screenA148300Rows03328_03584 :=
  screenA148300Block03328_03456.append screenA148300Block03456_03584

def screenA148300Rows03072_03584 : List CellEndpoint := screenA148300Rows03072_03328++screenA148300Rows03328_03584
theorem screenA148300Block03072_03584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary03584 screenA148300Rows03072_03584 :=
  screenA148300Block03072_03328.append screenA148300Block03328_03584

end V8.RealModel.ScreenGrid
