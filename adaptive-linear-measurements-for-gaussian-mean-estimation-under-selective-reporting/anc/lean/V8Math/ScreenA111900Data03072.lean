import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows03072_03104 : List CellEndpoint := [
  ⟨3910405,4168261⟩,
  ⟨3910247,4168113⟩,
  ⟨3910090,4167964⟩,
  ⟨3909933,4167816⟩,
  ⟨3909776,4167668⟩,
  ⟨3909619,4167519⟩,
  ⟨3909462,4167371⟩,
  ⟨3909305,4167223⟩,
  ⟨3909148,4167075⟩,
  ⟨3908992,4166927⟩,
  ⟨3908835,4166779⟩,
  ⟨3908678,4166631⟩,
  ⟨3908521,4166483⟩,
  ⟨3908365,4166335⟩,
  ⟨3908208,4166187⟩,
  ⟨3908052,4166040⟩,
  ⟨3907895,4165892⟩,
  ⟨3907739,4165744⟩,
  ⟨3907582,4165596⟩,
  ⟨3907426,4165449⟩,
  ⟨3907270,4165301⟩,
  ⟨3907113,4165154⟩,
  ⟨3906957,4165006⟩,
  ⟨3906801,4164859⟩,
  ⟨3906645,4164711⟩,
  ⟨3906489,4164564⟩,
  ⟨3906333,4164417⟩,
  ⟨3906177,4164269⟩,
  ⟨3906021,4164122⟩,
  ⟨3905865,4163975⟩,
  ⟨3905709,4163828⟩,
  ⟨3905553,4163681⟩
]

theorem screenA111900Block03072_03104 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03072 screenA111900Boundary03104 screenA111900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3072 screenA111900Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03104_03136 : List CellEndpoint := [
  ⟨3905397,4163534⟩,
  ⟨3905242,4163387⟩,
  ⟨3905086,4163240⟩,
  ⟨3904930,4163093⟩,
  ⟨3904775,4162946⟩,
  ⟨3904619,4162799⟩,
  ⟨3904464,4162652⟩,
  ⟨3904308,4162505⟩,
  ⟨3904153,4162359⟩,
  ⟨3903997,4162212⟩,
  ⟨3903842,4162065⟩,
  ⟨3903687,4161919⟩,
  ⟨3903531,4161772⟩,
  ⟨3903376,4161626⟩,
  ⟨3903221,4161479⟩,
  ⟨3903066,4161333⟩,
  ⟨3902911,4161186⟩,
  ⟨3902756,4161040⟩,
  ⟨3902601,4160894⟩,
  ⟨3902446,4160747⟩,
  ⟨3902291,4160601⟩,
  ⟨3902136,4160455⟩,
  ⟨3901981,4160309⟩,
  ⟨3901827,4160163⟩,
  ⟨3901672,4160017⟩,
  ⟨3901517,4159871⟩,
  ⟨3901363,4159725⟩,
  ⟨3901208,4159579⟩,
  ⟨3901054,4159433⟩,
  ⟨3900899,4159287⟩,
  ⟨3900745,4159141⟩,
  ⟨3900590,4158995⟩
]

theorem screenA111900Block03104_03136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03104 screenA111900Boundary03136 screenA111900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3104 screenA111900Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03136_03168 : List CellEndpoint := [
  ⟨3900436,4158850⟩,
  ⟨3900281,4158704⟩,
  ⟨3900127,4158558⟩,
  ⟨3899973,4158413⟩,
  ⟨3899819,4158267⟩,
  ⟨3899665,4158122⟩,
  ⟨3899511,4157976⟩,
  ⟨3899356,4157831⟩,
  ⟨3899202,4157685⟩,
  ⟨3899048,4157540⟩,
  ⟨3898895,4157395⟩,
  ⟨3898741,4157250⟩,
  ⟨3898587,4157104⟩,
  ⟨3898433,4156959⟩,
  ⟨3898279,4156814⟩,
  ⟨3898126,4156669⟩,
  ⟨3897972,4156524⟩,
  ⟨3897818,4156379⟩,
  ⟨3897665,4156234⟩,
  ⟨3897511,4156089⟩,
  ⟨3897358,4155944⟩,
  ⟨3897204,4155799⟩,
  ⟨3897051,4155654⟩,
  ⟨3896897,4155510⟩,
  ⟨3896744,4155365⟩,
  ⟨3896591,4155220⟩,
  ⟨3896438,4155076⟩,
  ⟨3896284,4154931⟩,
  ⟨3896131,4154786⟩,
  ⟨3895978,4154642⟩,
  ⟨3895825,4154497⟩,
  ⟨3895672,4154353⟩
]

theorem screenA111900Block03136_03168 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03136 screenA111900Boundary03168 screenA111900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3136 screenA111900Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03168_03200 : List CellEndpoint := [
  ⟨3895519,4154209⟩,
  ⟨3895366,4154064⟩,
  ⟨3895213,4153920⟩,
  ⟨3895060,4153776⟩,
  ⟨3894907,4153631⟩,
  ⟨3894755,4153487⟩,
  ⟨3894602,4153343⟩,
  ⟨3894449,4153199⟩,
  ⟨3894297,4153055⟩,
  ⟨3894144,4152911⟩,
  ⟨3893992,4152767⟩,
  ⟨3893839,4152623⟩,
  ⟨3893687,4152479⟩,
  ⟨3893534,4152335⟩,
  ⟨3893382,4152191⟩,
  ⟨3893229,4152048⟩,
  ⟨3893077,4151904⟩,
  ⟨3892925,4151760⟩,
  ⟨3892773,4151617⟩,
  ⟨3892620,4151473⟩,
  ⟨3892468,4151329⟩,
  ⟨3892316,4151186⟩,
  ⟨3892164,4151042⟩,
  ⟨3892012,4150899⟩,
  ⟨3891860,4150755⟩,
  ⟨3891708,4150612⟩,
  ⟨3891556,4150469⟩,
  ⟨3891405,4150325⟩,
  ⟨3891253,4150182⟩,
  ⟨3891101,4150039⟩,
  ⟨3890949,4149896⟩,
  ⟨3890798,4149753⟩
]

theorem screenA111900Block03168_03200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03168 screenA111900Boundary03200 screenA111900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3168 screenA111900Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03200_03232 : List CellEndpoint := [
  ⟨3890646,4149610⟩,
  ⟨3890494,4149467⟩,
  ⟨3890343,4149324⟩,
  ⟨3890191,4149181⟩,
  ⟨3890040,4149038⟩,
  ⟨3889889,4148895⟩,
  ⟨3889737,4148752⟩,
  ⟨3889586,4148609⟩,
  ⟨3889435,4148466⟩,
  ⟨3889283,4148324⟩,
  ⟨3889132,4148181⟩,
  ⟨3888981,4148038⟩,
  ⟨3888830,4147896⟩,
  ⟨3888679,4147753⟩,
  ⟨3888528,4147611⟩,
  ⟨3888377,4147468⟩,
  ⟨3888226,4147326⟩,
  ⟨3888075,4147183⟩,
  ⟨3887924,4147041⟩,
  ⟨3887773,4146898⟩,
  ⟨3887622,4146756⟩,
  ⟨3887472,4146614⟩,
  ⟨3887321,4146472⟩,
  ⟨3887170,4146330⟩,
  ⟨3887020,4146187⟩,
  ⟨3886869,4146045⟩,
  ⟨3886719,4145903⟩,
  ⟨3886568,4145761⟩,
  ⟨3886418,4145619⟩,
  ⟨3886267,4145477⟩,
  ⟨3886117,4145335⟩,
  ⟨3885966,4145194⟩
]

theorem screenA111900Block03200_03232 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03200 screenA111900Boundary03232 screenA111900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3200 screenA111900Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03232_03264 : List CellEndpoint := [
  ⟨3885816,4145052⟩,
  ⟨3885666,4144910⟩,
  ⟨3885516,4144768⟩,
  ⟨3885366,4144627⟩,
  ⟨3885215,4144485⟩,
  ⟨3885065,4144343⟩,
  ⟨3884915,4144202⟩,
  ⟨3884765,4144060⟩,
  ⟨3884615,4143919⟩,
  ⟨3884465,4143777⟩,
  ⟨3884316,4143636⟩,
  ⟨3884166,4143494⟩,
  ⟨3884016,4143353⟩,
  ⟨3883866,4143212⟩,
  ⟨3883716,4143070⟩,
  ⟨3883567,4142929⟩,
  ⟨3883417,4142788⟩,
  ⟨3883268,4142647⟩,
  ⟨3883118,4142506⟩,
  ⟨3882968,4142365⟩,
  ⟨3882819,4142224⟩,
  ⟨3882670,4142083⟩,
  ⟨3882520,4141942⟩,
  ⟨3882371,4141801⟩,
  ⟨3882222,4141660⟩,
  ⟨3882072,4141519⟩,
  ⟨3881923,4141378⟩,
  ⟨3881774,4141238⟩,
  ⟨3881625,4141097⟩,
  ⟨3881476,4140956⟩,
  ⟨3881327,4140816⟩,
  ⟨3881178,4140675⟩
]

theorem screenA111900Block03232_03264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03232 screenA111900Boundary03264 screenA111900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3232 screenA111900Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03264_03296 : List CellEndpoint := [
  ⟨3881029,4140534⟩,
  ⟨3880880,4140394⟩,
  ⟨3880731,4140253⟩,
  ⟨3880582,4140113⟩,
  ⟨3880433,4139972⟩,
  ⟨3880284,4139832⟩,
  ⟨3880135,4139692⟩,
  ⟨3879987,4139551⟩,
  ⟨3879838,4139411⟩,
  ⟨3879689,4139271⟩,
  ⟨3879541,4139131⟩,
  ⟨3879392,4138991⟩,
  ⟨3879244,4138851⟩,
  ⟨3879095,4138711⟩,
  ⟨3878947,4138570⟩,
  ⟨3878799,4138430⟩,
  ⟨3878650,4138291⟩,
  ⟨3878502,4138151⟩,
  ⟨3878354,4138011⟩,
  ⟨3878206,4137871⟩,
  ⟨3878057,4137731⟩,
  ⟨3877909,4137591⟩,
  ⟨3877761,4137452⟩,
  ⟨3877613,4137312⟩,
  ⟨3877465,4137172⟩,
  ⟨3877317,4137033⟩,
  ⟨3877169,4136893⟩,
  ⟨3877021,4136754⟩,
  ⟨3876873,4136614⟩,
  ⟨3876726,4136475⟩,
  ⟨3876578,4136335⟩,
  ⟨3876430,4136196⟩
]

theorem screenA111900Block03264_03296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03264 screenA111900Boundary03296 screenA111900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3264 screenA111900Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03296_03328 : List CellEndpoint := [
  ⟨3876282,4136057⟩,
  ⟨3876135,4135917⟩,
  ⟨3875987,4135778⟩,
  ⟨3875839,4135639⟩,
  ⟨3875692,4135500⟩,
  ⟨3875544,4135360⟩,
  ⟨3875397,4135221⟩,
  ⟨3875250,4135082⟩,
  ⟨3875102,4134943⟩,
  ⟨3874955,4134804⟩,
  ⟨3874808,4134665⟩,
  ⟨3874660,4134526⟩,
  ⟨3874513,4134387⟩,
  ⟨3874366,4134249⟩,
  ⟨3874219,4134110⟩,
  ⟨3874072,4133971⟩,
  ⟨3873925,4133832⟩,
  ⟨3873778,4133694⟩,
  ⟨3873631,4133555⟩,
  ⟨3873484,4133416⟩,
  ⟨3873337,4133278⟩,
  ⟨3873190,4133139⟩,
  ⟨3873043,4133001⟩,
  ⟨3872896,4132862⟩,
  ⟨3872749,4132724⟩,
  ⟨3872603,4132585⟩,
  ⟨3872456,4132447⟩,
  ⟨3872309,4132309⟩,
  ⟨3872163,4132170⟩,
  ⟨3872016,4132032⟩,
  ⟨3871870,4131894⟩,
  ⟨3871723,4131756⟩
]

theorem screenA111900Block03296_03328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03296 screenA111900Boundary03328 screenA111900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3296 screenA111900Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03328_03360 : List CellEndpoint := [
  ⟨3871577,4131618⟩,
  ⟨3871430,4131480⟩,
  ⟨3871284,4131342⟩,
  ⟨3871138,4131204⟩,
  ⟨3870991,4131066⟩,
  ⟨3870845,4130928⟩,
  ⟨3870699,4130790⟩,
  ⟨3870553,4130652⟩,
  ⟨3870407,4130514⟩,
  ⟨3870261,4130376⟩,
  ⟨3870115,4130238⟩,
  ⟨3869969,4130101⟩,
  ⟨3869823,4129963⟩,
  ⟨3869677,4129825⟩,
  ⟨3869531,4129688⟩,
  ⟨3869385,4129550⟩,
  ⟨3869239,4129413⟩,
  ⟨3869093,4129275⟩,
  ⟨3868948,4129138⟩,
  ⟨3868802,4129000⟩,
  ⟨3868656,4128863⟩,
  ⟨3868511,4128726⟩,
  ⟨3868365,4128588⟩,
  ⟨3868219,4128451⟩,
  ⟨3868074,4128314⟩,
  ⟨3867928,4128177⟩,
  ⟨3867783,4128039⟩,
  ⟨3867638,4127902⟩,
  ⟨3867492,4127765⟩,
  ⟨3867347,4127628⟩,
  ⟨3867202,4127491⟩,
  ⟨3867056,4127354⟩
]

theorem screenA111900Block03328_03360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03328 screenA111900Boundary03360 screenA111900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3328 screenA111900Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03360_03392 : List CellEndpoint := [
  ⟨3866911,4127217⟩,
  ⟨3866766,4127080⟩,
  ⟨3866621,4126943⟩,
  ⟨3866476,4126806⟩,
  ⟨3866331,4126670⟩,
  ⟨3866186,4126533⟩,
  ⟨3866041,4126396⟩,
  ⟨3865896,4126259⟩,
  ⟨3865751,4126123⟩,
  ⟨3865606,4125986⟩,
  ⟨3865461,4125850⟩,
  ⟨3865317,4125713⟩,
  ⟨3865172,4125577⟩,
  ⟨3865027,4125440⟩,
  ⟨3864882,4125304⟩,
  ⟨3864738,4125167⟩,
  ⟨3864593,4125031⟩,
  ⟨3864449,4124895⟩,
  ⟨3864304,4124758⟩,
  ⟨3864160,4124622⟩,
  ⟨3864015,4124486⟩,
  ⟨3863871,4124350⟩,
  ⟨3863726,4124213⟩,
  ⟨3863582,4124077⟩,
  ⟨3863438,4123941⟩,
  ⟨3863294,4123805⟩,
  ⟨3863149,4123669⟩,
  ⟨3863005,4123533⟩,
  ⟨3862861,4123397⟩,
  ⟨3862717,4123261⟩,
  ⟨3862573,4123126⟩,
  ⟨3862429,4122990⟩
]

theorem screenA111900Block03360_03392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03360 screenA111900Boundary03392 screenA111900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3360 screenA111900Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03392_03424 : List CellEndpoint := [
  ⟨3862285,4122854⟩,
  ⟨3862141,4122718⟩,
  ⟨3861997,4122583⟩,
  ⟨3861853,4122447⟩,
  ⟨3861709,4122311⟩,
  ⟨3861566,4122176⟩,
  ⟨3861422,4122040⟩,
  ⟨3861278,4121904⟩,
  ⟨3861134,4121769⟩,
  ⟨3860991,4121634⟩,
  ⟨3860847,4121498⟩,
  ⟨3860704,4121363⟩,
  ⟨3860560,4121227⟩,
  ⟨3860416,4121092⟩,
  ⟨3860273,4120957⟩,
  ⟨3860130,4120822⟩,
  ⟨3859986,4120686⟩,
  ⟨3859843,4120551⟩,
  ⟨3859700,4120416⟩,
  ⟨3859556,4120281⟩,
  ⟨3859413,4120146⟩,
  ⟨3859270,4120011⟩,
  ⟨3859127,4119876⟩,
  ⟨3858984,4119741⟩,
  ⟨3858840,4119606⟩,
  ⟨3858697,4119471⟩,
  ⟨3858554,4119336⟩,
  ⟨3858411,4119201⟩,
  ⟨3858268,4119067⟩,
  ⟨3858126,4118932⟩,
  ⟨3857983,4118797⟩,
  ⟨3857840,4118662⟩
]

theorem screenA111900Block03392_03424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03392 screenA111900Boundary03424 screenA111900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3392 screenA111900Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03424_03456 : List CellEndpoint := [
  ⟨3857697,4118528⟩,
  ⟨3857554,4118393⟩,
  ⟨3857412,4118259⟩,
  ⟨3857269,4118124⟩,
  ⟨3857126,4117989⟩,
  ⟨3856984,4117855⟩,
  ⟨3856841,4117721⟩,
  ⟨3856699,4117586⟩,
  ⟨3856556,4117452⟩,
  ⟨3856414,4117317⟩,
  ⟨3856271,4117183⟩,
  ⟨3856129,4117049⟩,
  ⟨3855986,4116915⟩,
  ⟨3855844,4116781⟩,
  ⟨3855702,4116646⟩,
  ⟨3855560,4116512⟩,
  ⟨3855417,4116378⟩,
  ⟨3855275,4116244⟩,
  ⟨3855133,4116110⟩,
  ⟨3854991,4115976⟩,
  ⟨3854849,4115842⟩,
  ⟨3854707,4115708⟩,
  ⟨3854565,4115574⟩,
  ⟨3854423,4115441⟩,
  ⟨3854281,4115307⟩,
  ⟨3854139,4115173⟩,
  ⟨3853997,4115039⟩,
  ⟨3853856,4114906⟩,
  ⟨3853714,4114772⟩,
  ⟨3853572,4114638⟩,
  ⟨3853430,4114505⟩,
  ⟨3853289,4114371⟩
]

theorem screenA111900Block03424_03456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03424 screenA111900Boundary03456 screenA111900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3424 screenA111900Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03456_03488 : List CellEndpoint := [
  ⟨3853147,4114238⟩,
  ⟨3853005,4114104⟩,
  ⟨3852864,4113971⟩,
  ⟨3852722,4113837⟩,
  ⟨3852581,4113704⟩,
  ⟨3852439,4113571⟩,
  ⟨3852298,4113437⟩,
  ⟨3852157,4113304⟩,
  ⟨3852015,4113171⟩,
  ⟨3851874,4113037⟩,
  ⟨3851733,4112904⟩,
  ⟨3851592,4112771⟩,
  ⟨3851450,4112638⟩,
  ⟨3851309,4112505⟩,
  ⟨3851168,4112372⟩,
  ⟨3851027,4112239⟩,
  ⟨3850886,4112106⟩,
  ⟨3850745,4111973⟩,
  ⟨3850604,4111840⟩,
  ⟨3850463,4111707⟩,
  ⟨3850322,4111574⟩,
  ⟨3850181,4111442⟩,
  ⟨3850040,4111309⟩,
  ⟨3849900,4111176⟩,
  ⟨3849759,4111043⟩,
  ⟨3849618,4110911⟩,
  ⟨3849478,4110778⟩,
  ⟨3849337,4110645⟩,
  ⟨3849196,4110513⟩,
  ⟨3849056,4110380⟩,
  ⟨3848915,4110248⟩,
  ⟨3848775,4110115⟩
]

theorem screenA111900Block03456_03488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03456 screenA111900Boundary03488 screenA111900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3456 screenA111900Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03488_03520 : List CellEndpoint := [
  ⟨3848634,4109983⟩,
  ⟨3848494,4109851⟩,
  ⟨3848353,4109718⟩,
  ⟨3848213,4109586⟩,
  ⟨3848073,4109454⟩,
  ⟨3847932,4109321⟩,
  ⟨3847792,4109189⟩,
  ⟨3847652,4109057⟩,
  ⟨3847512,4108925⟩,
  ⟨3847372,4108793⟩,
  ⟨3847231,4108661⟩,
  ⟨3847091,4108529⟩,
  ⟨3846951,4108397⟩,
  ⟨3846811,4108265⟩,
  ⟨3846671,4108133⟩,
  ⟨3846531,4108001⟩,
  ⟨3846391,4107869⟩,
  ⟨3846252,4107737⟩,
  ⟨3846112,4107605⟩,
  ⟨3845972,4107473⟩,
  ⟨3845832,4107342⟩,
  ⟨3845692,4107210⟩,
  ⟨3845553,4107078⟩,
  ⟨3845413,4106947⟩,
  ⟨3845273,4106815⟩,
  ⟨3845134,4106683⟩,
  ⟨3844994,4106552⟩,
  ⟨3844855,4106420⟩,
  ⟨3844715,4106289⟩,
  ⟨3844576,4106158⟩,
  ⟨3844436,4106026⟩,
  ⟨3844297,4105895⟩
]

theorem screenA111900Block03488_03520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03488 screenA111900Boundary03520 screenA111900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3488 screenA111900Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03520_03552 : List CellEndpoint := [
  ⟨3844158,4105763⟩,
  ⟨3844018,4105632⟩,
  ⟨3843879,4105501⟩,
  ⟨3843740,4105370⟩,
  ⟨3843601,4105238⟩,
  ⟨3843462,4105107⟩,
  ⟨3843322,4104976⟩,
  ⟨3843183,4104845⟩,
  ⟨3843044,4104714⟩,
  ⟨3842905,4104583⟩,
  ⟨3842766,4104452⟩,
  ⟨3842627,4104321⟩,
  ⟨3842488,4104190⟩,
  ⟨3842350,4104059⟩,
  ⟨3842211,4103928⟩,
  ⟨3842072,4103797⟩,
  ⟨3841933,4103666⟩,
  ⟨3841794,4103536⟩,
  ⟨3841656,4103405⟩,
  ⟨3841517,4103274⟩,
  ⟨3841378,4103144⟩,
  ⟨3841240,4103013⟩,
  ⟨3841101,4102882⟩,
  ⟨3840963,4102752⟩,
  ⟨3840824,4102621⟩,
  ⟨3840686,4102491⟩,
  ⟨3840547,4102360⟩,
  ⟨3840409,4102230⟩,
  ⟨3840270,4102099⟩,
  ⟨3840132,4101969⟩,
  ⟨3839994,4101839⟩,
  ⟨3839856,4101708⟩
]

theorem screenA111900Block03520_03552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03520 screenA111900Boundary03552 screenA111900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3520 screenA111900Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03552_03584 : List CellEndpoint := [
  ⟨3839717,4101578⟩,
  ⟨3839579,4101448⟩,
  ⟨3839441,4101318⟩,
  ⟨3839303,4101187⟩,
  ⟨3839165,4101057⟩,
  ⟨3839027,4100927⟩,
  ⟨3838889,4100797⟩,
  ⟨3838751,4100667⟩,
  ⟨3838613,4100537⟩,
  ⟨3838475,4100407⟩,
  ⟨3838337,4100277⟩,
  ⟨3838199,4100147⟩,
  ⟨3838061,4100017⟩,
  ⟨3837923,4099887⟩,
  ⟨3837786,4099758⟩,
  ⟨3837648,4099628⟩,
  ⟨3837510,4099498⟩,
  ⟨3837373,4099368⟩,
  ⟨3837235,4099239⟩,
  ⟨3837097,4099109⟩,
  ⟨3836960,4098979⟩,
  ⟨3836822,4098850⟩,
  ⟨3836685,4098720⟩,
  ⟨3836547,4098591⟩,
  ⟨3836410,4098461⟩,
  ⟨3836273,4098332⟩,
  ⟨3836135,4098202⟩,
  ⟨3835998,4098073⟩,
  ⟨3835861,4097944⟩,
  ⟨3835724,4097814⟩,
  ⟨3835586,4097685⟩,
  ⟨3835449,4097556⟩
]

theorem screenA111900Block03552_03584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03552 screenA111900Boundary03584 screenA111900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3552 screenA111900Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03072_03136 : List CellEndpoint := screenA111900Rows03072_03104++screenA111900Rows03104_03136
theorem screenA111900Block03072_03136 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03072 screenA111900Boundary03136 screenA111900Rows03072_03136 :=
  screenA111900Block03072_03104.append screenA111900Block03104_03136

def screenA111900Rows03136_03200 : List CellEndpoint := screenA111900Rows03136_03168++screenA111900Rows03168_03200
theorem screenA111900Block03136_03200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03136 screenA111900Boundary03200 screenA111900Rows03136_03200 :=
  screenA111900Block03136_03168.append screenA111900Block03168_03200

def screenA111900Rows03072_03200 : List CellEndpoint := screenA111900Rows03072_03136++screenA111900Rows03136_03200
theorem screenA111900Block03072_03200 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03072 screenA111900Boundary03200 screenA111900Rows03072_03200 :=
  screenA111900Block03072_03136.append screenA111900Block03136_03200

def screenA111900Rows03200_03264 : List CellEndpoint := screenA111900Rows03200_03232++screenA111900Rows03232_03264
theorem screenA111900Block03200_03264 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03200 screenA111900Boundary03264 screenA111900Rows03200_03264 :=
  screenA111900Block03200_03232.append screenA111900Block03232_03264

def screenA111900Rows03264_03328 : List CellEndpoint := screenA111900Rows03264_03296++screenA111900Rows03296_03328
theorem screenA111900Block03264_03328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03264 screenA111900Boundary03328 screenA111900Rows03264_03328 :=
  screenA111900Block03264_03296.append screenA111900Block03296_03328

def screenA111900Rows03200_03328 : List CellEndpoint := screenA111900Rows03200_03264++screenA111900Rows03264_03328
theorem screenA111900Block03200_03328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03200 screenA111900Boundary03328 screenA111900Rows03200_03328 :=
  screenA111900Block03200_03264.append screenA111900Block03264_03328

def screenA111900Rows03072_03328 : List CellEndpoint := screenA111900Rows03072_03200++screenA111900Rows03200_03328
theorem screenA111900Block03072_03328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03072 screenA111900Boundary03328 screenA111900Rows03072_03328 :=
  screenA111900Block03072_03200.append screenA111900Block03200_03328

def screenA111900Rows03328_03392 : List CellEndpoint := screenA111900Rows03328_03360++screenA111900Rows03360_03392
theorem screenA111900Block03328_03392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03328 screenA111900Boundary03392 screenA111900Rows03328_03392 :=
  screenA111900Block03328_03360.append screenA111900Block03360_03392

def screenA111900Rows03392_03456 : List CellEndpoint := screenA111900Rows03392_03424++screenA111900Rows03424_03456
theorem screenA111900Block03392_03456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03392 screenA111900Boundary03456 screenA111900Rows03392_03456 :=
  screenA111900Block03392_03424.append screenA111900Block03424_03456

def screenA111900Rows03328_03456 : List CellEndpoint := screenA111900Rows03328_03392++screenA111900Rows03392_03456
theorem screenA111900Block03328_03456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03328 screenA111900Boundary03456 screenA111900Rows03328_03456 :=
  screenA111900Block03328_03392.append screenA111900Block03392_03456

def screenA111900Rows03456_03520 : List CellEndpoint := screenA111900Rows03456_03488++screenA111900Rows03488_03520
theorem screenA111900Block03456_03520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03456 screenA111900Boundary03520 screenA111900Rows03456_03520 :=
  screenA111900Block03456_03488.append screenA111900Block03488_03520

def screenA111900Rows03520_03584 : List CellEndpoint := screenA111900Rows03520_03552++screenA111900Rows03552_03584
theorem screenA111900Block03520_03584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03520 screenA111900Boundary03584 screenA111900Rows03520_03584 :=
  screenA111900Block03520_03552.append screenA111900Block03552_03584

def screenA111900Rows03456_03584 : List CellEndpoint := screenA111900Rows03456_03520++screenA111900Rows03520_03584
theorem screenA111900Block03456_03584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03456 screenA111900Boundary03584 screenA111900Rows03456_03584 :=
  screenA111900Block03456_03520.append screenA111900Block03520_03584

def screenA111900Rows03328_03584 : List CellEndpoint := screenA111900Rows03328_03456++screenA111900Rows03456_03584
theorem screenA111900Block03328_03584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03328 screenA111900Boundary03584 screenA111900Rows03328_03584 :=
  screenA111900Block03328_03456.append screenA111900Block03456_03584

def screenA111900Rows03072_03584 : List CellEndpoint := screenA111900Rows03072_03328++screenA111900Rows03328_03584
theorem screenA111900Block03072_03584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03072 screenA111900Boundary03584 screenA111900Rows03072_03584 :=
  screenA111900Block03072_03328.append screenA111900Block03328_03584

end V8.RealModel.ScreenGrid
