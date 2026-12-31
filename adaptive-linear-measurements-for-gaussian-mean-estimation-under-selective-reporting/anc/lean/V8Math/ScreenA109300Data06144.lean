import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows06144_06176 : List CellEndpoint := [
  ⟨3555047,3834530⟩,
  ⟨3554962,3834450⟩,
  ⟨3554876,3834370⟩,
  ⟨3554790,3834290⟩,
  ⟨3554704,3834210⟩,
  ⟨3554618,3834131⟩,
  ⟨3554533,3834051⟩,
  ⟨3554447,3833971⟩,
  ⟨3554361,3833891⟩,
  ⟨3554276,3833811⟩,
  ⟨3554190,3833731⟩,
  ⟨3554104,3833651⟩,
  ⟨3554018,3833571⟩,
  ⟨3553933,3833491⟩,
  ⟨3553847,3833411⟩,
  ⟨3553761,3833331⟩,
  ⟨3553676,3833252⟩,
  ⟨3553590,3833172⟩,
  ⟨3553505,3833092⟩,
  ⟨3553419,3833012⟩,
  ⟨3553333,3832932⟩,
  ⟨3553248,3832853⟩,
  ⟨3553162,3832773⟩,
  ⟨3553077,3832693⟩,
  ⟨3552991,3832613⟩,
  ⟨3552905,3832534⟩,
  ⟨3552820,3832454⟩,
  ⟨3552734,3832374⟩,
  ⟨3552649,3832294⟩,
  ⟨3552563,3832215⟩,
  ⟨3552478,3832135⟩,
  ⟨3552393,3832055⟩
]

theorem screenA109300Block06144_06176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary06176 screenA109300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6144 screenA109300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06176_06208 : List CellEndpoint := [
  ⟨3552307,3831976⟩,
  ⟨3552222,3831896⟩,
  ⟨3552136,3831816⟩,
  ⟨3552051,3831737⟩,
  ⟨3551965,3831657⟩,
  ⟨3551880,3831578⟩,
  ⟨3551795,3831498⟩,
  ⟨3551709,3831418⟩,
  ⟨3551624,3831339⟩,
  ⟨3551538,3831259⟩,
  ⟨3551453,3831180⟩,
  ⟨3551368,3831100⟩,
  ⟨3551283,3831021⟩,
  ⟨3551197,3830941⟩,
  ⟨3551112,3830862⟩,
  ⟨3551027,3830782⟩,
  ⟨3550941,3830703⟩,
  ⟨3550856,3830623⟩,
  ⟨3550771,3830544⟩,
  ⟨3550686,3830464⟩,
  ⟨3550600,3830385⟩,
  ⟨3550515,3830306⟩,
  ⟨3550430,3830226⟩,
  ⟨3550345,3830147⟩,
  ⟨3550260,3830067⟩,
  ⟨3550174,3829988⟩,
  ⟨3550089,3829909⟩,
  ⟨3550004,3829829⟩,
  ⟨3549919,3829750⟩,
  ⟨3549834,3829671⟩,
  ⟨3549749,3829591⟩,
  ⟨3549664,3829512⟩
]

theorem screenA109300Block06176_06208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06176 screenA109300Boundary06208 screenA109300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6176 screenA109300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06208_06240 : List CellEndpoint := [
  ⟨3549579,3829433⟩,
  ⟨3549493,3829353⟩,
  ⟨3549408,3829274⟩,
  ⟨3549323,3829195⟩,
  ⟨3549238,3829116⟩,
  ⟨3549153,3829036⟩,
  ⟨3549068,3828957⟩,
  ⟨3548983,3828878⟩,
  ⟨3548898,3828799⟩,
  ⟨3548813,3828720⟩,
  ⟨3548728,3828640⟩,
  ⟨3548643,3828561⟩,
  ⟨3548558,3828482⟩,
  ⟨3548474,3828403⟩,
  ⟨3548389,3828324⟩,
  ⟨3548304,3828245⟩,
  ⟨3548219,3828166⟩,
  ⟨3548134,3828087⟩,
  ⟨3548049,3828007⟩,
  ⟨3547964,3827928⟩,
  ⟨3547879,3827849⟩,
  ⟨3547794,3827770⟩,
  ⟨3547710,3827691⟩,
  ⟨3547625,3827612⟩,
  ⟨3547540,3827533⟩,
  ⟨3547455,3827454⟩,
  ⟨3547370,3827375⟩,
  ⟨3547286,3827296⟩,
  ⟨3547201,3827217⟩,
  ⟨3547116,3827138⟩,
  ⟨3547031,3827059⟩,
  ⟨3546947,3826980⟩
]

theorem screenA109300Block06208_06240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06208 screenA109300Boundary06240 screenA109300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6208 screenA109300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06240_06272 : List CellEndpoint := [
  ⟨3546862,3826901⟩,
  ⟨3546777,3826822⟩,
  ⟨3546693,3826744⟩,
  ⟨3546608,3826665⟩,
  ⟨3546523,3826586⟩,
  ⟨3546439,3826507⟩,
  ⟨3546354,3826428⟩,
  ⟨3546269,3826349⟩,
  ⟨3546185,3826270⟩,
  ⟨3546100,3826191⟩,
  ⟨3546016,3826113⟩,
  ⟨3545931,3826034⟩,
  ⟨3545846,3825955⟩,
  ⟨3545762,3825876⟩,
  ⟨3545677,3825797⟩,
  ⟨3545593,3825719⟩,
  ⟨3545508,3825640⟩,
  ⟨3545424,3825561⟩,
  ⟨3545339,3825482⟩,
  ⟨3545255,3825404⟩,
  ⟨3545170,3825325⟩,
  ⟨3545086,3825246⟩,
  ⟨3545001,3825168⟩,
  ⟨3544917,3825089⟩,
  ⟨3544832,3825010⟩,
  ⟨3544748,3824932⟩,
  ⟨3544664,3824853⟩,
  ⟨3544579,3824774⟩,
  ⟨3544495,3824696⟩,
  ⟨3544410,3824617⟩,
  ⟨3544326,3824539⟩,
  ⟨3544242,3824460⟩
]

theorem screenA109300Block06240_06272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06240 screenA109300Boundary06272 screenA109300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6240 screenA109300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06272_06304 : List CellEndpoint := [
  ⟨3544157,3824381⟩,
  ⟨3544073,3824303⟩,
  ⟨3543989,3824224⟩,
  ⟨3543904,3824146⟩,
  ⟨3543820,3824067⟩,
  ⟨3543736,3823989⟩,
  ⟨3543652,3823910⟩,
  ⟨3543567,3823832⟩,
  ⟨3543483,3823753⟩,
  ⟨3543399,3823675⟩,
  ⟨3543315,3823596⟩,
  ⟨3543230,3823518⟩,
  ⟨3543146,3823439⟩,
  ⟨3543062,3823361⟩,
  ⟨3542978,3823282⟩,
  ⟨3542894,3823204⟩,
  ⟨3542810,3823126⟩,
  ⟨3542725,3823047⟩,
  ⟨3542641,3822969⟩,
  ⟨3542557,3822891⟩,
  ⟨3542473,3822812⟩,
  ⟨3542389,3822734⟩,
  ⟨3542305,3822656⟩,
  ⟨3542221,3822577⟩,
  ⟨3542137,3822499⟩,
  ⟨3542053,3822421⟩,
  ⟨3541969,3822342⟩,
  ⟨3541884,3822264⟩,
  ⟨3541800,3822186⟩,
  ⟨3541716,3822107⟩,
  ⟨3541632,3822029⟩,
  ⟨3541548,3821951⟩
]

theorem screenA109300Block06272_06304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06272 screenA109300Boundary06304 screenA109300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6272 screenA109300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06304_06336 : List CellEndpoint := [
  ⟨3541464,3821873⟩,
  ⟨3541380,3821795⟩,
  ⟨3541297,3821716⟩,
  ⟨3541213,3821638⟩,
  ⟨3541129,3821560⟩,
  ⟨3541045,3821482⟩,
  ⟨3540961,3821404⟩,
  ⟨3540877,3821326⟩,
  ⟨3540793,3821247⟩,
  ⟨3540709,3821169⟩,
  ⟨3540625,3821091⟩,
  ⟨3540541,3821013⟩,
  ⟨3540458,3820935⟩,
  ⟨3540374,3820857⟩,
  ⟨3540290,3820779⟩,
  ⟨3540206,3820701⟩,
  ⟨3540122,3820623⟩,
  ⟨3540038,3820545⟩,
  ⟨3539955,3820467⟩,
  ⟨3539871,3820389⟩,
  ⟨3539787,3820311⟩,
  ⟨3539703,3820233⟩,
  ⟨3539620,3820155⟩,
  ⟨3539536,3820077⟩,
  ⟨3539452,3819999⟩,
  ⟨3539369,3819921⟩,
  ⟨3539285,3819843⟩,
  ⟨3539201,3819765⟩,
  ⟨3539118,3819687⟩,
  ⟨3539034,3819609⟩,
  ⟨3538950,3819531⟩,
  ⟨3538867,3819453⟩
]

theorem screenA109300Block06304_06336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06304 screenA109300Boundary06336 screenA109300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6304 screenA109300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06336_06368 : List CellEndpoint := [
  ⟨3538783,3819375⟩,
  ⟨3538699,3819298⟩,
  ⟨3538616,3819220⟩,
  ⟨3538532,3819142⟩,
  ⟨3538449,3819064⟩,
  ⟨3538365,3818986⟩,
  ⟨3538281,3818908⟩,
  ⟨3538198,3818831⟩,
  ⟨3538114,3818753⟩,
  ⟨3538031,3818675⟩,
  ⟨3537947,3818597⟩,
  ⟨3537864,3818520⟩,
  ⟨3537780,3818442⟩,
  ⟨3537697,3818364⟩,
  ⟨3537613,3818286⟩,
  ⟨3537530,3818209⟩,
  ⟨3537447,3818131⟩,
  ⟨3537363,3818053⟩,
  ⟨3537280,3817976⟩,
  ⟨3537196,3817898⟩,
  ⟨3537113,3817820⟩,
  ⟨3537030,3817743⟩,
  ⟨3536946,3817665⟩,
  ⟨3536863,3817587⟩,
  ⟨3536780,3817510⟩,
  ⟨3536696,3817432⟩,
  ⟨3536613,3817354⟩,
  ⟨3536530,3817277⟩,
  ⟨3536446,3817199⟩,
  ⟨3536363,3817122⟩,
  ⟨3536280,3817044⟩,
  ⟨3536196,3816967⟩
]

theorem screenA109300Block06336_06368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06336 screenA109300Boundary06368 screenA109300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6336 screenA109300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06368_06400 : List CellEndpoint := [
  ⟨3536113,3816889⟩,
  ⟨3536030,3816812⟩,
  ⟨3535947,3816734⟩,
  ⟨3535863,3816657⟩,
  ⟨3535780,3816579⟩,
  ⟨3535697,3816502⟩,
  ⟨3535614,3816424⟩,
  ⟨3535531,3816347⟩,
  ⟨3535448,3816269⟩,
  ⟨3535364,3816192⟩,
  ⟨3535281,3816114⟩,
  ⟨3535198,3816037⟩,
  ⟨3535115,3815960⟩,
  ⟨3535032,3815882⟩,
  ⟨3534949,3815805⟩,
  ⟨3534866,3815728⟩,
  ⟨3534783,3815650⟩,
  ⟨3534699,3815573⟩,
  ⟨3534616,3815495⟩,
  ⟨3534533,3815418⟩,
  ⟨3534450,3815341⟩,
  ⟨3534367,3815264⟩,
  ⟨3534284,3815186⟩,
  ⟨3534201,3815109⟩,
  ⟨3534118,3815032⟩,
  ⟨3534035,3814954⟩,
  ⟨3533952,3814877⟩,
  ⟨3533869,3814800⟩,
  ⟨3533786,3814723⟩,
  ⟨3533703,3814646⟩,
  ⟨3533620,3814568⟩,
  ⟨3533538,3814491⟩
]

theorem screenA109300Block06368_06400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06368 screenA109300Boundary06400 screenA109300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6368 screenA109300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06400_06432 : List CellEndpoint := [
  ⟨3533455,3814414⟩,
  ⟨3533372,3814337⟩,
  ⟨3533289,3814260⟩,
  ⟨3533206,3814182⟩,
  ⟨3533123,3814105⟩,
  ⟨3533040,3814028⟩,
  ⟨3532957,3813951⟩,
  ⟨3532875,3813874⟩,
  ⟨3532792,3813797⟩,
  ⟨3532709,3813720⟩,
  ⟨3532626,3813643⟩,
  ⟨3532543,3813566⟩,
  ⟨3532461,3813489⟩,
  ⟨3532378,3813412⟩,
  ⟨3532295,3813334⟩,
  ⟨3532212,3813257⟩,
  ⟨3532129,3813180⟩,
  ⟨3532047,3813103⟩,
  ⟨3531964,3813026⟩,
  ⟨3531881,3812949⟩,
  ⟨3531799,3812872⟩,
  ⟨3531716,3812796⟩,
  ⟨3531633,3812719⟩,
  ⟨3531551,3812642⟩,
  ⟨3531468,3812565⟩,
  ⟨3531385,3812488⟩,
  ⟨3531303,3812411⟩,
  ⟨3531220,3812334⟩,
  ⟨3531138,3812257⟩,
  ⟨3531055,3812180⟩,
  ⟨3530972,3812103⟩,
  ⟨3530890,3812026⟩
]

theorem screenA109300Block06400_06432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06400 screenA109300Boundary06432 screenA109300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6400 screenA109300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06432_06464 : List CellEndpoint := [
  ⟨3530807,3811950⟩,
  ⟨3530725,3811873⟩,
  ⟨3530642,3811796⟩,
  ⟨3530560,3811719⟩,
  ⟨3530477,3811642⟩,
  ⟨3530395,3811566⟩,
  ⟨3530312,3811489⟩,
  ⟨3530230,3811412⟩,
  ⟨3530147,3811335⟩,
  ⟨3530065,3811258⟩,
  ⟨3529982,3811182⟩,
  ⟨3529900,3811105⟩,
  ⟨3529817,3811028⟩,
  ⟨3529735,3810952⟩,
  ⟨3529653,3810875⟩,
  ⟨3529570,3810798⟩,
  ⟨3529488,3810722⟩,
  ⟨3529405,3810645⟩,
  ⟨3529323,3810568⟩,
  ⟨3529241,3810492⟩,
  ⟨3529158,3810415⟩,
  ⟨3529076,3810338⟩,
  ⟨3528994,3810262⟩,
  ⟨3528911,3810185⟩,
  ⟨3528829,3810109⟩,
  ⟨3528747,3810032⟩,
  ⟨3528665,3809955⟩,
  ⟨3528582,3809879⟩,
  ⟨3528500,3809802⟩,
  ⟨3528418,3809726⟩,
  ⟨3528336,3809649⟩,
  ⟨3528253,3809573⟩
]

theorem screenA109300Block06432_06464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06432 screenA109300Boundary06464 screenA109300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6432 screenA109300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06464_06496 : List CellEndpoint := [
  ⟨3528171,3809496⟩,
  ⟨3528089,3809420⟩,
  ⟨3528007,3809343⟩,
  ⟨3527925,3809267⟩,
  ⟨3527842,3809190⟩,
  ⟨3527760,3809114⟩,
  ⟨3527678,3809037⟩,
  ⟨3527596,3808961⟩,
  ⟨3527514,3808884⟩,
  ⟨3527432,3808808⟩,
  ⟨3527350,3808732⟩,
  ⟨3527268,3808655⟩,
  ⟨3527185,3808579⟩,
  ⟨3527103,3808502⟩,
  ⟨3527021,3808426⟩,
  ⟨3526939,3808350⟩,
  ⟨3526857,3808273⟩,
  ⟨3526775,3808197⟩,
  ⟨3526693,3808121⟩,
  ⟨3526611,3808044⟩,
  ⟨3526529,3807968⟩,
  ⟨3526447,3807892⟩,
  ⟨3526365,3807816⟩,
  ⟨3526283,3807739⟩,
  ⟨3526201,3807663⟩,
  ⟨3526119,3807587⟩,
  ⟨3526037,3807511⟩,
  ⟨3525955,3807434⟩,
  ⟨3525874,3807358⟩,
  ⟨3525792,3807282⟩,
  ⟨3525710,3807206⟩,
  ⟨3525628,3807130⟩
]

theorem screenA109300Block06464_06496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06464 screenA109300Boundary06496 screenA109300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6464 screenA109300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06496_06528 : List CellEndpoint := [
  ⟨3525546,3807053⟩,
  ⟨3525464,3806977⟩,
  ⟨3525382,3806901⟩,
  ⟨3525300,3806825⟩,
  ⟨3525219,3806749⟩,
  ⟨3525137,3806673⟩,
  ⟨3525055,3806597⟩,
  ⟨3524973,3806520⟩,
  ⟨3524891,3806444⟩,
  ⟨3524810,3806368⟩,
  ⟨3524728,3806292⟩,
  ⟨3524646,3806216⟩,
  ⟨3524564,3806140⟩,
  ⟨3524483,3806064⟩,
  ⟨3524401,3805988⟩,
  ⟨3524319,3805912⟩,
  ⟨3524237,3805836⟩,
  ⟨3524156,3805760⟩,
  ⟨3524074,3805684⟩,
  ⟨3523992,3805608⟩,
  ⟨3523911,3805532⟩,
  ⟨3523829,3805456⟩,
  ⟨3523747,3805380⟩,
  ⟨3523666,3805304⟩,
  ⟨3523584,3805228⟩,
  ⟨3523503,3805152⟩,
  ⟨3523421,3805076⟩,
  ⟨3523339,3805001⟩,
  ⟨3523258,3804925⟩,
  ⟨3523176,3804849⟩,
  ⟨3523095,3804773⟩,
  ⟨3523013,3804697⟩
]

theorem screenA109300Block06496_06528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06496 screenA109300Boundary06528 screenA109300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6496 screenA109300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06528_06560 : List CellEndpoint := [
  ⟨3522932,3804621⟩,
  ⟨3522850,3804545⟩,
  ⟨3522769,3804470⟩,
  ⟨3522687,3804394⟩,
  ⟨3522606,3804318⟩,
  ⟨3522524,3804242⟩,
  ⟨3522443,3804166⟩,
  ⟨3522361,3804091⟩,
  ⟨3522280,3804015⟩,
  ⟨3522198,3803939⟩,
  ⟨3522117,3803863⟩,
  ⟨3522036,3803788⟩,
  ⟨3521954,3803712⟩,
  ⟨3521873,3803636⟩,
  ⟨3521791,3803560⟩,
  ⟨3521710,3803485⟩,
  ⟨3521629,3803409⟩,
  ⟨3521547,3803333⟩,
  ⟨3521466,3803258⟩,
  ⟨3521385,3803182⟩,
  ⟨3521303,3803106⟩,
  ⟨3521222,3803031⟩,
  ⟨3521141,3802955⟩,
  ⟨3521059,3802880⟩,
  ⟨3520978,3802804⟩,
  ⟨3520897,3802728⟩,
  ⟨3520816,3802653⟩,
  ⟨3520734,3802577⟩,
  ⟨3520653,3802502⟩,
  ⟨3520572,3802426⟩,
  ⟨3520491,3802351⟩,
  ⟨3520410,3802275⟩
]

theorem screenA109300Block06528_06560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06528 screenA109300Boundary06560 screenA109300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6528 screenA109300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06560_06592 : List CellEndpoint := [
  ⟨3520328,3802200⟩,
  ⟨3520247,3802124⟩,
  ⟨3520166,3802049⟩,
  ⟨3520085,3801973⟩,
  ⟨3520004,3801898⟩,
  ⟨3519923,3801822⟩,
  ⟨3519841,3801747⟩,
  ⟨3519760,3801671⟩,
  ⟨3519679,3801596⟩,
  ⟨3519598,3801520⟩,
  ⟨3519517,3801445⟩,
  ⟨3519436,3801370⟩,
  ⟨3519355,3801294⟩,
  ⟨3519274,3801219⟩,
  ⟨3519193,3801143⟩,
  ⟨3519112,3801068⟩,
  ⟨3519031,3800993⟩,
  ⟨3518950,3800917⟩,
  ⟨3518869,3800842⟩,
  ⟨3518788,3800767⟩,
  ⟨3518707,3800691⟩,
  ⟨3518626,3800616⟩,
  ⟨3518545,3800541⟩,
  ⟨3518464,3800465⟩,
  ⟨3518383,3800390⟩,
  ⟨3518302,3800315⟩,
  ⟨3518221,3800240⟩,
  ⟨3518140,3800164⟩,
  ⟨3518059,3800089⟩,
  ⟨3517978,3800014⟩,
  ⟨3517897,3799939⟩,
  ⟨3517817,3799863⟩
]

theorem screenA109300Block06560_06592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06560 screenA109300Boundary06592 screenA109300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6560 screenA109300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06592_06624 : List CellEndpoint := [
  ⟨3517736,3799788⟩,
  ⟨3517655,3799713⟩,
  ⟨3517574,3799638⟩,
  ⟨3517493,3799563⟩,
  ⟨3517412,3799488⟩,
  ⟨3517332,3799412⟩,
  ⟨3517251,3799337⟩,
  ⟨3517170,3799262⟩,
  ⟨3517089,3799187⟩,
  ⟨3517008,3799112⟩,
  ⟨3516928,3799037⟩,
  ⟨3516847,3798962⟩,
  ⟨3516766,3798887⟩,
  ⟨3516685,3798812⟩,
  ⟨3516605,3798737⟩,
  ⟨3516524,3798662⟩,
  ⟨3516443,3798587⟩,
  ⟨3516363,3798512⟩,
  ⟨3516282,3798437⟩,
  ⟨3516201,3798362⟩,
  ⟨3516121,3798287⟩,
  ⟨3516040,3798212⟩,
  ⟨3515959,3798137⟩,
  ⟨3515879,3798062⟩,
  ⟨3515798,3797987⟩,
  ⟨3515717,3797912⟩,
  ⟨3515637,3797837⟩,
  ⟨3515556,3797762⟩,
  ⟨3515476,3797687⟩,
  ⟨3515395,3797612⟩,
  ⟨3515315,3797537⟩,
  ⟨3515234,3797462⟩
]

theorem screenA109300Block06592_06624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06592 screenA109300Boundary06624 screenA109300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6592 screenA109300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06624_06656 : List CellEndpoint := [
  ⟨3515153,3797387⟩,
  ⟨3515073,3797313⟩,
  ⟨3514992,3797238⟩,
  ⟨3514912,3797163⟩,
  ⟨3514831,3797088⟩,
  ⟨3514751,3797013⟩,
  ⟨3514671,3796938⟩,
  ⟨3514590,3796864⟩,
  ⟨3514510,3796789⟩,
  ⟨3514429,3796714⟩,
  ⟨3514349,3796639⟩,
  ⟨3514268,3796564⟩,
  ⟨3514188,3796490⟩,
  ⟨3514108,3796415⟩,
  ⟨3514027,3796340⟩,
  ⟨3513947,3796265⟩,
  ⟨3513866,3796191⟩,
  ⟨3513786,3796116⟩,
  ⟨3513706,3796041⟩,
  ⟨3513625,3795967⟩,
  ⟨3513545,3795892⟩,
  ⟨3513465,3795817⟩,
  ⟨3513384,3795743⟩,
  ⟨3513304,3795668⟩,
  ⟨3513224,3795593⟩,
  ⟨3513144,3795519⟩,
  ⟨3513063,3795444⟩,
  ⟨3512983,3795370⟩,
  ⟨3512903,3795295⟩,
  ⟨3512823,3795220⟩,
  ⟨3512742,3795146⟩,
  ⟨3512662,3795071⟩
]

theorem screenA109300Block06624_06656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06624 screenA109300Boundary06656 screenA109300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6624 screenA109300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06144_06208 : List CellEndpoint := screenA109300Rows06144_06176++screenA109300Rows06176_06208
theorem screenA109300Block06144_06208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary06208 screenA109300Rows06144_06208 :=
  screenA109300Block06144_06176.append screenA109300Block06176_06208

def screenA109300Rows06208_06272 : List CellEndpoint := screenA109300Rows06208_06240++screenA109300Rows06240_06272
theorem screenA109300Block06208_06272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06208 screenA109300Boundary06272 screenA109300Rows06208_06272 :=
  screenA109300Block06208_06240.append screenA109300Block06240_06272

def screenA109300Rows06144_06272 : List CellEndpoint := screenA109300Rows06144_06208++screenA109300Rows06208_06272
theorem screenA109300Block06144_06272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary06272 screenA109300Rows06144_06272 :=
  screenA109300Block06144_06208.append screenA109300Block06208_06272

def screenA109300Rows06272_06336 : List CellEndpoint := screenA109300Rows06272_06304++screenA109300Rows06304_06336
theorem screenA109300Block06272_06336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06272 screenA109300Boundary06336 screenA109300Rows06272_06336 :=
  screenA109300Block06272_06304.append screenA109300Block06304_06336

def screenA109300Rows06336_06400 : List CellEndpoint := screenA109300Rows06336_06368++screenA109300Rows06368_06400
theorem screenA109300Block06336_06400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06336 screenA109300Boundary06400 screenA109300Rows06336_06400 :=
  screenA109300Block06336_06368.append screenA109300Block06368_06400

def screenA109300Rows06272_06400 : List CellEndpoint := screenA109300Rows06272_06336++screenA109300Rows06336_06400
theorem screenA109300Block06272_06400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06272 screenA109300Boundary06400 screenA109300Rows06272_06400 :=
  screenA109300Block06272_06336.append screenA109300Block06336_06400

def screenA109300Rows06144_06400 : List CellEndpoint := screenA109300Rows06144_06272++screenA109300Rows06272_06400
theorem screenA109300Block06144_06400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary06400 screenA109300Rows06144_06400 :=
  screenA109300Block06144_06272.append screenA109300Block06272_06400

def screenA109300Rows06400_06464 : List CellEndpoint := screenA109300Rows06400_06432++screenA109300Rows06432_06464
theorem screenA109300Block06400_06464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06400 screenA109300Boundary06464 screenA109300Rows06400_06464 :=
  screenA109300Block06400_06432.append screenA109300Block06432_06464

def screenA109300Rows06464_06528 : List CellEndpoint := screenA109300Rows06464_06496++screenA109300Rows06496_06528
theorem screenA109300Block06464_06528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06464 screenA109300Boundary06528 screenA109300Rows06464_06528 :=
  screenA109300Block06464_06496.append screenA109300Block06496_06528

def screenA109300Rows06400_06528 : List CellEndpoint := screenA109300Rows06400_06464++screenA109300Rows06464_06528
theorem screenA109300Block06400_06528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06400 screenA109300Boundary06528 screenA109300Rows06400_06528 :=
  screenA109300Block06400_06464.append screenA109300Block06464_06528

def screenA109300Rows06528_06592 : List CellEndpoint := screenA109300Rows06528_06560++screenA109300Rows06560_06592
theorem screenA109300Block06528_06592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06528 screenA109300Boundary06592 screenA109300Rows06528_06592 :=
  screenA109300Block06528_06560.append screenA109300Block06560_06592

def screenA109300Rows06592_06656 : List CellEndpoint := screenA109300Rows06592_06624++screenA109300Rows06624_06656
theorem screenA109300Block06592_06656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06592 screenA109300Boundary06656 screenA109300Rows06592_06656 :=
  screenA109300Block06592_06624.append screenA109300Block06624_06656

def screenA109300Rows06528_06656 : List CellEndpoint := screenA109300Rows06528_06592++screenA109300Rows06592_06656
theorem screenA109300Block06528_06656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06528 screenA109300Boundary06656 screenA109300Rows06528_06656 :=
  screenA109300Block06528_06592.append screenA109300Block06592_06656

def screenA109300Rows06400_06656 : List CellEndpoint := screenA109300Rows06400_06528++screenA109300Rows06528_06656
theorem screenA109300Block06400_06656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06400 screenA109300Boundary06656 screenA109300Rows06400_06656 :=
  screenA109300Block06400_06528.append screenA109300Block06528_06656

def screenA109300Rows06144_06656 : List CellEndpoint := screenA109300Rows06144_06400++screenA109300Rows06400_06656
theorem screenA109300Block06144_06656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary06656 screenA109300Rows06144_06656 :=
  screenA109300Block06144_06400.append screenA109300Block06400_06656

end V8.RealModel.ScreenGrid
