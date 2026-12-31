import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows03584_03616 : List CellEndpoint := [
  ⟨3897287,4155862⟩,
  ⟨3897151,4155734⟩,
  ⟨3897016,4155607⟩,
  ⟨3896881,4155479⟩,
  ⟨3896746,4155352⟩,
  ⟨3896611,4155224⟩,
  ⟨3896476,4155097⟩,
  ⟨3896341,4154970⟩,
  ⟨3896206,4154842⟩,
  ⟨3896071,4154715⟩,
  ⟨3895937,4154588⟩,
  ⟨3895802,4154460⟩,
  ⟨3895667,4154333⟩,
  ⟨3895532,4154206⟩,
  ⟨3895398,4154079⟩,
  ⟨3895263,4153952⟩,
  ⟨3895128,4153825⟩,
  ⟨3894994,4153698⟩,
  ⟨3894859,4153571⟩,
  ⟨3894725,4153444⟩,
  ⟨3894590,4153317⟩,
  ⟨3894456,4153190⟩,
  ⟨3894321,4153063⟩,
  ⟨3894187,4152936⟩,
  ⟨3894052,4152809⟩,
  ⟨3893918,4152683⟩,
  ⟨3893784,4152556⟩,
  ⟨3893649,4152429⟩,
  ⟨3893515,4152302⟩,
  ⟨3893381,4152176⟩,
  ⟨3893247,4152049⟩,
  ⟨3893113,4151922⟩
]

theorem screenA142000Block03584_03616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03584 screenA142000Boundary03616 screenA142000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3584 screenA142000Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03616_03648 : List CellEndpoint := [
  ⟨3892978,4151796⟩,
  ⟨3892844,4151669⟩,
  ⟨3892710,4151543⟩,
  ⟨3892576,4151416⟩,
  ⟨3892442,4151290⟩,
  ⟨3892308,4151164⟩,
  ⟨3892175,4151037⟩,
  ⟨3892041,4150911⟩,
  ⟨3891907,4150784⟩,
  ⟨3891773,4150658⟩,
  ⟨3891639,4150532⟩,
  ⟨3891505,4150406⟩,
  ⟨3891372,4150280⟩,
  ⟨3891238,4150153⟩,
  ⟨3891104,4150027⟩,
  ⟨3890971,4149901⟩,
  ⟨3890837,4149775⟩,
  ⟨3890704,4149649⟩,
  ⟨3890570,4149523⟩,
  ⟨3890437,4149397⟩,
  ⟨3890303,4149271⟩,
  ⟨3890170,4149145⟩,
  ⟨3890036,4149019⟩,
  ⟨3889903,4148893⟩,
  ⟨3889770,4148768⟩,
  ⟨3889636,4148642⟩,
  ⟨3889503,4148516⟩,
  ⟨3889370,4148390⟩,
  ⟨3889237,4148265⟩,
  ⟨3889103,4148139⟩,
  ⟨3888970,4148013⟩,
  ⟨3888837,4147888⟩
]

theorem screenA142000Block03616_03648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03616 screenA142000Boundary03648 screenA142000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3616 screenA142000Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03648_03680 : List CellEndpoint := [
  ⟨3888704,4147762⟩,
  ⟨3888571,4147637⟩,
  ⟨3888438,4147511⟩,
  ⟨3888305,4147386⟩,
  ⟨3888172,4147260⟩,
  ⟨3888039,4147135⟩,
  ⟨3887906,4147010⟩,
  ⟨3887774,4146884⟩,
  ⟨3887641,4146759⟩,
  ⟨3887508,4146634⟩,
  ⟨3887375,4146508⟩,
  ⟨3887242,4146383⟩,
  ⟨3887110,4146258⟩,
  ⟨3886977,4146133⟩,
  ⟨3886844,4146008⟩,
  ⟨3886712,4145882⟩,
  ⟨3886579,4145757⟩,
  ⟨3886447,4145632⟩,
  ⟨3886314,4145507⟩,
  ⟨3886182,4145382⟩,
  ⟨3886049,4145257⟩,
  ⟨3885917,4145132⟩,
  ⟨3885785,4145008⟩,
  ⟨3885652,4144883⟩,
  ⟨3885520,4144758⟩,
  ⟨3885388,4144633⟩,
  ⟨3885256,4144508⟩,
  ⟨3885123,4144384⟩,
  ⟨3884991,4144259⟩,
  ⟨3884859,4144134⟩,
  ⟨3884727,4144010⟩,
  ⟨3884595,4143885⟩
]

theorem screenA142000Block03648_03680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03648 screenA142000Boundary03680 screenA142000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3648 screenA142000Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03680_03712 : List CellEndpoint := [
  ⟨3884463,4143760⟩,
  ⟨3884331,4143636⟩,
  ⟨3884199,4143511⟩,
  ⟨3884067,4143387⟩,
  ⟨3883935,4143262⟩,
  ⟨3883803,4143138⟩,
  ⟨3883671,4143013⟩,
  ⟨3883539,4142889⟩,
  ⟨3883408,4142765⟩,
  ⟨3883276,4142640⟩,
  ⟨3883144,4142516⟩,
  ⟨3883012,4142392⟩,
  ⟨3882881,4142268⟩,
  ⟨3882749,4142144⟩,
  ⟨3882618,4142019⟩,
  ⟨3882486,4141895⟩,
  ⟨3882354,4141771⟩,
  ⟨3882223,4141647⟩,
  ⟨3882091,4141523⟩,
  ⟨3881960,4141399⟩,
  ⟨3881829,4141275⟩,
  ⟨3881697,4141151⟩,
  ⟨3881566,4141027⟩,
  ⟨3881435,4140903⟩,
  ⟨3881303,4140779⟩,
  ⟨3881172,4140656⟩,
  ⟨3881041,4140532⟩,
  ⟨3880910,4140408⟩,
  ⟨3880778,4140284⟩,
  ⟨3880647,4140161⟩,
  ⟨3880516,4140037⟩,
  ⟨3880385,4139913⟩
]

theorem screenA142000Block03680_03712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03680 screenA142000Boundary03712 screenA142000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3680 screenA142000Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03712_03744 : List CellEndpoint := [
  ⟨3880254,4139790⟩,
  ⟨3880123,4139666⟩,
  ⟨3879992,4139542⟩,
  ⟨3879861,4139419⟩,
  ⟨3879730,4139295⟩,
  ⟨3879599,4139172⟩,
  ⟨3879469,4139049⟩,
  ⟨3879338,4138925⟩,
  ⟨3879207,4138802⟩,
  ⟨3879076,4138678⟩,
  ⟨3878946,4138555⟩,
  ⟨3878815,4138432⟩,
  ⟨3878684,4138309⟩,
  ⟨3878554,4138185⟩,
  ⟨3878423,4138062⟩,
  ⟨3878292,4137939⟩,
  ⟨3878162,4137816⟩,
  ⟨3878031,4137693⟩,
  ⟨3877901,4137570⟩,
  ⟨3877770,4137447⟩,
  ⟨3877640,4137324⟩,
  ⟨3877510,4137201⟩,
  ⟨3877379,4137078⟩,
  ⟨3877249,4136955⟩,
  ⟨3877119,4136832⟩,
  ⟨3876988,4136709⟩,
  ⟨3876858,4136586⟩,
  ⟨3876728,4136463⟩,
  ⟨3876598,4136340⟩,
  ⟨3876468,4136218⟩,
  ⟨3876338,4136095⟩,
  ⟨3876208,4135972⟩
]

theorem screenA142000Block03712_03744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03712 screenA142000Boundary03744 screenA142000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3712 screenA142000Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03744_03776 : List CellEndpoint := [
  ⟨3876078,4135850⟩,
  ⟨3875947,4135727⟩,
  ⟨3875818,4135604⟩,
  ⟨3875688,4135482⟩,
  ⟨3875558,4135359⟩,
  ⟨3875428,4135237⟩,
  ⟨3875298,4135114⟩,
  ⟨3875168,4134992⟩,
  ⟨3875038,4134869⟩,
  ⟨3874909,4134747⟩,
  ⟨3874779,4134624⟩,
  ⟨3874649,4134502⟩,
  ⟨3874519,4134380⟩,
  ⟨3874390,4134258⟩,
  ⟨3874260,4134135⟩,
  ⟨3874131,4134013⟩,
  ⟨3874001,4133891⟩,
  ⟨3873872,4133769⟩,
  ⟨3873742,4133647⟩,
  ⟨3873613,4133524⟩,
  ⟨3873483,4133402⟩,
  ⟨3873354,4133280⟩,
  ⟨3873224,4133158⟩,
  ⟨3873095,4133036⟩,
  ⟨3872966,4132914⟩,
  ⟨3872836,4132792⟩,
  ⟨3872707,4132670⟩,
  ⟨3872578,4132549⟩,
  ⟨3872449,4132427⟩,
  ⟨3872320,4132305⟩,
  ⟨3872191,4132183⟩,
  ⟨3872061,4132061⟩
]

theorem screenA142000Block03744_03776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03744 screenA142000Boundary03776 screenA142000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3744 screenA142000Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03776_03808 : List CellEndpoint := [
  ⟨3871932,4131940⟩,
  ⟨3871803,4131818⟩,
  ⟨3871674,4131696⟩,
  ⟨3871545,4131575⟩,
  ⟨3871416,4131453⟩,
  ⟨3871288,4131331⟩,
  ⟨3871159,4131210⟩,
  ⟨3871030,4131088⟩,
  ⟨3870901,4130967⟩,
  ⟨3870772,4130845⟩,
  ⟨3870643,4130724⟩,
  ⟨3870515,4130603⟩,
  ⟨3870386,4130481⟩,
  ⟨3870257,4130360⟩,
  ⟨3870129,4130238⟩,
  ⟨3870000,4130117⟩,
  ⟨3869871,4129996⟩,
  ⟨3869743,4129875⟩,
  ⟨3869614,4129753⟩,
  ⟨3869486,4129632⟩,
  ⟨3869357,4129511⟩,
  ⟨3869229,4129390⟩,
  ⟨3869101,4129269⟩,
  ⟨3868972,4129148⟩,
  ⟨3868844,4129027⟩,
  ⟨3868716,4128906⟩,
  ⟨3868587,4128785⟩,
  ⟨3868459,4128664⟩,
  ⟨3868331,4128543⟩,
  ⟨3868203,4128422⟩,
  ⟨3868074,4128301⟩,
  ⟨3867946,4128180⟩
]

theorem screenA142000Block03776_03808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03776 screenA142000Boundary03808 screenA142000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3776 screenA142000Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03808_03840 : List CellEndpoint := [
  ⟨3867818,4128059⟩,
  ⟨3867690,4127939⟩,
  ⟨3867562,4127818⟩,
  ⟨3867434,4127697⟩,
  ⟨3867306,4127576⟩,
  ⟨3867178,4127456⟩,
  ⟨3867050,4127335⟩,
  ⟨3866922,4127215⟩,
  ⟨3866795,4127094⟩,
  ⟨3866667,4126973⟩,
  ⟨3866539,4126853⟩,
  ⟨3866411,4126732⟩,
  ⟨3866283,4126612⟩,
  ⟨3866156,4126491⟩,
  ⟨3866028,4126371⟩,
  ⟨3865900,4126251⟩,
  ⟨3865773,4126130⟩,
  ⟨3865645,4126010⟩,
  ⟨3865518,4125890⟩,
  ⟨3865390,4125769⟩,
  ⟨3865262,4125649⟩,
  ⟨3865135,4125529⟩,
  ⟨3865008,4125409⟩,
  ⟨3864880,4125289⟩,
  ⟨3864753,4125168⟩,
  ⟨3864625,4125048⟩,
  ⟨3864498,4124928⟩,
  ⟨3864371,4124808⟩,
  ⟨3864243,4124688⟩,
  ⟨3864116,4124568⟩,
  ⟨3863989,4124448⟩,
  ⟨3863862,4124328⟩
]

theorem screenA142000Block03808_03840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03808 screenA142000Boundary03840 screenA142000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3808 screenA142000Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03840_03872 : List CellEndpoint := [
  ⟨3863735,4124208⟩,
  ⟨3863608,4124089⟩,
  ⟨3863480,4123969⟩,
  ⟨3863353,4123849⟩,
  ⟨3863226,4123729⟩,
  ⟨3863099,4123609⟩,
  ⟨3862972,4123490⟩,
  ⟨3862845,4123370⟩,
  ⟨3862718,4123250⟩,
  ⟨3862592,4123131⟩,
  ⟨3862465,4123011⟩,
  ⟨3862338,4122891⟩,
  ⟨3862211,4122772⟩,
  ⟨3862084,4122652⟩,
  ⟨3861958,4122533⟩,
  ⟨3861831,4122413⟩,
  ⟨3861704,4122294⟩,
  ⟨3861578,4122174⟩,
  ⟨3861451,4122055⟩,
  ⟨3861324,4121935⟩,
  ⟨3861198,4121816⟩,
  ⟨3861071,4121697⟩,
  ⟨3860945,4121578⟩,
  ⟨3860818,4121458⟩,
  ⟨3860692,4121339⟩,
  ⟨3860565,4121220⟩,
  ⟨3860439,4121101⟩,
  ⟨3860313,4120981⟩,
  ⟨3860186,4120862⟩,
  ⟨3860060,4120743⟩,
  ⟨3859934,4120624⟩,
  ⟨3859807,4120505⟩
]

theorem screenA142000Block03840_03872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03840 screenA142000Boundary03872 screenA142000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3840 screenA142000Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03872_03904 : List CellEndpoint := [
  ⟨3859681,4120386⟩,
  ⟨3859555,4120267⟩,
  ⟨3859429,4120148⟩,
  ⟨3859303,4120029⟩,
  ⟨3859176,4119910⟩,
  ⟨3859050,4119791⟩,
  ⟨3858924,4119673⟩,
  ⟨3858798,4119554⟩,
  ⟨3858672,4119435⟩,
  ⟨3858546,4119316⟩,
  ⟨3858420,4119197⟩,
  ⟨3858295,4119079⟩,
  ⟨3858169,4118960⟩,
  ⟨3858043,4118841⟩,
  ⟨3857917,4118723⟩,
  ⟨3857791,4118604⟩,
  ⟨3857665,4118486⟩,
  ⟨3857540,4118367⟩,
  ⟨3857414,4118249⟩,
  ⟨3857288,4118130⟩,
  ⟨3857163,4118012⟩,
  ⟨3857037,4117893⟩,
  ⟨3856911,4117775⟩,
  ⟨3856786,4117656⟩,
  ⟨3856660,4117538⟩,
  ⟨3856535,4117420⟩,
  ⟨3856409,4117301⟩,
  ⟨3856284,4117183⟩,
  ⟨3856158,4117065⟩,
  ⟨3856033,4116947⟩,
  ⟨3855908,4116828⟩,
  ⟨3855782,4116710⟩
]

theorem screenA142000Block03872_03904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03872 screenA142000Boundary03904 screenA142000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3872 screenA142000Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03904_03936 : List CellEndpoint := [
  ⟨3855657,4116592⟩,
  ⟨3855532,4116474⟩,
  ⟨3855407,4116356⟩,
  ⟨3855281,4116238⟩,
  ⟨3855156,4116120⟩,
  ⟨3855031,4116002⟩,
  ⟨3854906,4115884⟩,
  ⟨3854781,4115766⟩,
  ⟨3854656,4115648⟩,
  ⟨3854531,4115530⟩,
  ⟨3854406,4115412⟩,
  ⟨3854281,4115294⟩,
  ⟨3854156,4115177⟩,
  ⟨3854031,4115059⟩,
  ⟨3853906,4114941⟩,
  ⟨3853781,4114823⟩,
  ⟨3853656,4114706⟩,
  ⟨3853531,4114588⟩,
  ⟨3853406,4114470⟩,
  ⟨3853282,4114353⟩,
  ⟨3853157,4114235⟩,
  ⟨3853032,4114117⟩,
  ⟨3852907,4114000⟩,
  ⟨3852783,4113882⟩,
  ⟨3852658,4113765⟩,
  ⟨3852534,4113647⟩,
  ⟨3852409,4113530⟩,
  ⟨3852284,4113413⟩,
  ⟨3852160,4113295⟩,
  ⟨3852035,4113178⟩,
  ⟨3851911,4113061⟩,
  ⟨3851787,4112943⟩
]

theorem screenA142000Block03904_03936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03904 screenA142000Boundary03936 screenA142000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3904 screenA142000Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03936_03968 : List CellEndpoint := [
  ⟨3851662,4112826⟩,
  ⟨3851538,4112709⟩,
  ⟨3851413,4112591⟩,
  ⟨3851289,4112474⟩,
  ⟨3851165,4112357⟩,
  ⟨3851041,4112240⟩,
  ⟨3850916,4112123⟩,
  ⟨3850792,4112006⟩,
  ⟨3850668,4111889⟩,
  ⟨3850544,4111772⟩,
  ⟨3850420,4111655⟩,
  ⟨3850296,4111538⟩,
  ⟨3850171,4111421⟩,
  ⟨3850047,4111304⟩,
  ⟨3849923,4111187⟩,
  ⟨3849799,4111070⟩,
  ⟨3849675,4110953⟩,
  ⟨3849552,4110836⟩,
  ⟨3849428,4110720⟩,
  ⟨3849304,4110603⟩,
  ⟨3849180,4110486⟩,
  ⟨3849056,4110369⟩,
  ⟨3848932,4110253⟩,
  ⟨3848809,4110136⟩,
  ⟨3848685,4110019⟩,
  ⟨3848561,4109903⟩,
  ⟨3848437,4109786⟩,
  ⟨3848314,4109670⟩,
  ⟨3848190,4109553⟩,
  ⟨3848067,4109437⟩,
  ⟨3847943,4109320⟩,
  ⟨3847819,4109204⟩
]

theorem screenA142000Block03936_03968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03936 screenA142000Boundary03968 screenA142000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3936 screenA142000Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03968_04000 : List CellEndpoint := [
  ⟨3847696,4109087⟩,
  ⟨3847572,4108971⟩,
  ⟨3847449,4108854⟩,
  ⟨3847325,4108738⟩,
  ⟨3847202,4108622⟩,
  ⟨3847079,4108505⟩,
  ⟨3846955,4108389⟩,
  ⟨3846832,4108273⟩,
  ⟨3846709,4108157⟩,
  ⟨3846585,4108041⟩,
  ⟨3846462,4107924⟩,
  ⟨3846339,4107808⟩,
  ⟨3846216,4107692⟩,
  ⟨3846093,4107576⟩,
  ⟨3845970,4107460⟩,
  ⟨3845846,4107344⟩,
  ⟨3845723,4107228⟩,
  ⟨3845600,4107112⟩,
  ⟨3845477,4106996⟩,
  ⟨3845354,4106880⟩,
  ⟨3845231,4106764⟩,
  ⟨3845108,4106648⟩,
  ⟨3844985,4106532⟩,
  ⟨3844863,4106417⟩,
  ⟨3844740,4106301⟩,
  ⟨3844617,4106185⟩,
  ⟨3844494,4106069⟩,
  ⟨3844371,4105954⟩,
  ⟨3844249,4105838⟩,
  ⟨3844126,4105722⟩,
  ⟨3844003,4105607⟩,
  ⟨3843880,4105491⟩
]

theorem screenA142000Block03968_04000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03968 screenA142000Boundary04000 screenA142000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3968 screenA142000Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04000_04032 : List CellEndpoint := [
  ⟨3843758,4105375⟩,
  ⟨3843635,4105260⟩,
  ⟨3843513,4105144⟩,
  ⟨3843390,4105029⟩,
  ⟨3843267,4104913⟩,
  ⟨3843145,4104798⟩,
  ⟨3843022,4104682⟩,
  ⟨3842900,4104567⟩,
  ⟨3842778,4104452⟩,
  ⟨3842655,4104336⟩,
  ⟨3842533,4104221⟩,
  ⟨3842410,4104106⟩,
  ⟨3842288,4103990⟩,
  ⟨3842166,4103875⟩,
  ⟨3842044,4103760⟩,
  ⟨3841921,4103645⟩,
  ⟨3841799,4103530⟩,
  ⟨3841677,4103414⟩,
  ⟨3841555,4103299⟩,
  ⟨3841433,4103184⟩,
  ⟨3841311,4103069⟩,
  ⟨3841189,4102954⟩,
  ⟨3841066,4102839⟩,
  ⟨3840944,4102724⟩,
  ⟨3840822,4102609⟩,
  ⟨3840700,4102494⟩,
  ⟨3840579,4102379⟩,
  ⟨3840457,4102264⟩,
  ⟨3840335,4102149⟩,
  ⟨3840213,4102035⟩,
  ⟨3840091,4101920⟩,
  ⟨3839969,4101805⟩
]

theorem screenA142000Block04000_04032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04000 screenA142000Boundary04032 screenA142000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4000 screenA142000Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04032_04064 : List CellEndpoint := [
  ⟨3839847,4101690⟩,
  ⟨3839726,4101575⟩,
  ⟨3839604,4101461⟩,
  ⟨3839482,4101346⟩,
  ⟨3839361,4101231⟩,
  ⟨3839239,4101117⟩,
  ⟨3839117,4101002⟩,
  ⟨3838996,4100888⟩,
  ⟨3838874,4100773⟩,
  ⟨3838753,4100658⟩,
  ⟨3838631,4100544⟩,
  ⟨3838510,4100429⟩,
  ⟨3838388,4100315⟩,
  ⟨3838267,4100201⟩,
  ⟨3838145,4100086⟩,
  ⟨3838024,4099972⟩,
  ⟨3837903,4099857⟩,
  ⟨3837781,4099743⟩,
  ⟨3837660,4099629⟩,
  ⟨3837539,4099515⟩,
  ⟨3837417,4099400⟩,
  ⟨3837296,4099286⟩,
  ⟨3837175,4099172⟩,
  ⟨3837054,4099058⟩,
  ⟨3836933,4098943⟩,
  ⟨3836812,4098829⟩,
  ⟨3836690,4098715⟩,
  ⟨3836569,4098601⟩,
  ⟨3836448,4098487⟩,
  ⟨3836327,4098373⟩,
  ⟨3836206,4098259⟩,
  ⟨3836085,4098145⟩
]

theorem screenA142000Block04032_04064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04032 screenA142000Boundary04064 screenA142000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4032 screenA142000Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04064_04096 : List CellEndpoint := [
  ⟨3835964,4098031⟩,
  ⟨3835844,4097917⟩,
  ⟨3835723,4097803⟩,
  ⟨3835602,4097689⟩,
  ⟨3835481,4097576⟩,
  ⟨3835360,4097462⟩,
  ⟨3835239,4097348⟩,
  ⟨3835119,4097234⟩,
  ⟨3834998,4097120⟩,
  ⟨3834877,4097007⟩,
  ⟨3834757,4096893⟩,
  ⟨3834636,4096779⟩,
  ⟨3834515,4096666⟩,
  ⟨3834395,4096552⟩,
  ⟨3834274,4096438⟩,
  ⟨3834154,4096325⟩,
  ⟨3834033,4096211⟩,
  ⟨3833913,4096098⟩,
  ⟨3833792,4095984⟩,
  ⟨3833672,4095871⟩,
  ⟨3833551,4095757⟩,
  ⟨3833431,4095644⟩,
  ⟨3833311,4095531⟩,
  ⟨3833190,4095417⟩,
  ⟨3833070,4095304⟩,
  ⟨3832950,4095190⟩,
  ⟨3832829,4095077⟩,
  ⟨3832709,4094964⟩,
  ⟨3832589,4094851⟩,
  ⟨3832469,4094737⟩,
  ⟨3832349,4094624⟩,
  ⟨3832228,4094511⟩
]

theorem screenA142000Block04064_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04064 screenA142000Boundary04096 screenA142000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4064 screenA142000Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03584_03648 : List CellEndpoint := screenA142000Rows03584_03616++screenA142000Rows03616_03648
theorem screenA142000Block03584_03648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03584 screenA142000Boundary03648 screenA142000Rows03584_03648 :=
  screenA142000Block03584_03616.append screenA142000Block03616_03648

def screenA142000Rows03648_03712 : List CellEndpoint := screenA142000Rows03648_03680++screenA142000Rows03680_03712
theorem screenA142000Block03648_03712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03648 screenA142000Boundary03712 screenA142000Rows03648_03712 :=
  screenA142000Block03648_03680.append screenA142000Block03680_03712

def screenA142000Rows03584_03712 : List CellEndpoint := screenA142000Rows03584_03648++screenA142000Rows03648_03712
theorem screenA142000Block03584_03712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03584 screenA142000Boundary03712 screenA142000Rows03584_03712 :=
  screenA142000Block03584_03648.append screenA142000Block03648_03712

def screenA142000Rows03712_03776 : List CellEndpoint := screenA142000Rows03712_03744++screenA142000Rows03744_03776
theorem screenA142000Block03712_03776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03712 screenA142000Boundary03776 screenA142000Rows03712_03776 :=
  screenA142000Block03712_03744.append screenA142000Block03744_03776

def screenA142000Rows03776_03840 : List CellEndpoint := screenA142000Rows03776_03808++screenA142000Rows03808_03840
theorem screenA142000Block03776_03840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03776 screenA142000Boundary03840 screenA142000Rows03776_03840 :=
  screenA142000Block03776_03808.append screenA142000Block03808_03840

def screenA142000Rows03712_03840 : List CellEndpoint := screenA142000Rows03712_03776++screenA142000Rows03776_03840
theorem screenA142000Block03712_03840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03712 screenA142000Boundary03840 screenA142000Rows03712_03840 :=
  screenA142000Block03712_03776.append screenA142000Block03776_03840

def screenA142000Rows03584_03840 : List CellEndpoint := screenA142000Rows03584_03712++screenA142000Rows03712_03840
theorem screenA142000Block03584_03840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03584 screenA142000Boundary03840 screenA142000Rows03584_03840 :=
  screenA142000Block03584_03712.append screenA142000Block03712_03840

def screenA142000Rows03840_03904 : List CellEndpoint := screenA142000Rows03840_03872++screenA142000Rows03872_03904
theorem screenA142000Block03840_03904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03840 screenA142000Boundary03904 screenA142000Rows03840_03904 :=
  screenA142000Block03840_03872.append screenA142000Block03872_03904

def screenA142000Rows03904_03968 : List CellEndpoint := screenA142000Rows03904_03936++screenA142000Rows03936_03968
theorem screenA142000Block03904_03968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03904 screenA142000Boundary03968 screenA142000Rows03904_03968 :=
  screenA142000Block03904_03936.append screenA142000Block03936_03968

def screenA142000Rows03840_03968 : List CellEndpoint := screenA142000Rows03840_03904++screenA142000Rows03904_03968
theorem screenA142000Block03840_03968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03840 screenA142000Boundary03968 screenA142000Rows03840_03968 :=
  screenA142000Block03840_03904.append screenA142000Block03904_03968

def screenA142000Rows03968_04032 : List CellEndpoint := screenA142000Rows03968_04000++screenA142000Rows04000_04032
theorem screenA142000Block03968_04032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03968 screenA142000Boundary04032 screenA142000Rows03968_04032 :=
  screenA142000Block03968_04000.append screenA142000Block04000_04032

def screenA142000Rows04032_04096 : List CellEndpoint := screenA142000Rows04032_04064++screenA142000Rows04064_04096
theorem screenA142000Block04032_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04032 screenA142000Boundary04096 screenA142000Rows04032_04096 :=
  screenA142000Block04032_04064.append screenA142000Block04064_04096

def screenA142000Rows03968_04096 : List CellEndpoint := screenA142000Rows03968_04032++screenA142000Rows04032_04096
theorem screenA142000Block03968_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03968 screenA142000Boundary04096 screenA142000Rows03968_04096 :=
  screenA142000Block03968_04032.append screenA142000Block04032_04096

def screenA142000Rows03840_04096 : List CellEndpoint := screenA142000Rows03840_03968++screenA142000Rows03968_04096
theorem screenA142000Block03840_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03840 screenA142000Boundary04096 screenA142000Rows03840_04096 :=
  screenA142000Block03840_03968.append screenA142000Block03968_04096

def screenA142000Rows03584_04096 : List CellEndpoint := screenA142000Rows03584_03840++screenA142000Rows03840_04096
theorem screenA142000Block03584_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03584 screenA142000Boundary04096 screenA142000Rows03584_04096 :=
  screenA142000Block03584_03840.append screenA142000Block03840_04096

end V8.RealModel.ScreenGrid
