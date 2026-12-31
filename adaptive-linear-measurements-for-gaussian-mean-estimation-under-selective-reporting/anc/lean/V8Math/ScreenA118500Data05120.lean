import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows05120_05152 : List CellEndpoint := [
  ⟨3671219,3943161⟩,
  ⟨3671120,3943067⟩,
  ⟨3671020,3942973⟩,
  ⟨3670920,3942880⟩,
  ⟨3670820,3942786⟩,
  ⟨3670720,3942693⟩,
  ⟨3670620,3942599⟩,
  ⟨3670521,3942506⟩,
  ⟨3670421,3942412⟩,
  ⟨3670321,3942319⟩,
  ⟨3670221,3942225⟩,
  ⟨3670122,3942132⟩,
  ⟨3670022,3942038⟩,
  ⟨3669922,3941945⟩,
  ⟨3669823,3941851⟩,
  ⟨3669723,3941758⟩,
  ⟨3669623,3941665⟩,
  ⟨3669524,3941571⟩,
  ⟨3669424,3941478⟩,
  ⟨3669325,3941384⟩,
  ⟨3669225,3941291⟩,
  ⟨3669126,3941198⟩,
  ⟨3669026,3941105⟩,
  ⟨3668927,3941011⟩,
  ⟨3668827,3940918⟩,
  ⟨3668728,3940825⟩,
  ⟨3668628,3940732⟩,
  ⟨3668529,3940638⟩,
  ⟨3668429,3940545⟩,
  ⟨3668330,3940452⟩,
  ⟨3668231,3940359⟩,
  ⟨3668131,3940266⟩
]

theorem screenA118500Block05120_05152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary05152 screenA118500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5120 screenA118500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05152_05184 : List CellEndpoint := [
  ⟨3668032,3940172⟩,
  ⟨3667933,3940079⟩,
  ⟨3667833,3939986⟩,
  ⟨3667734,3939893⟩,
  ⟨3667635,3939800⟩,
  ⟨3667535,3939707⟩,
  ⟨3667436,3939614⟩,
  ⟨3667337,3939521⟩,
  ⟨3667238,3939428⟩,
  ⟨3667138,3939335⟩,
  ⟨3667039,3939242⟩,
  ⟨3666940,3939149⟩,
  ⟨3666841,3939056⟩,
  ⟨3666742,3938963⟩,
  ⟨3666643,3938870⟩,
  ⟨3666544,3938777⟩,
  ⟨3666445,3938685⟩,
  ⟨3666345,3938592⟩,
  ⟨3666246,3938499⟩,
  ⟨3666147,3938406⟩,
  ⟨3666048,3938313⟩,
  ⟨3665949,3938220⟩,
  ⟨3665850,3938128⟩,
  ⟨3665751,3938035⟩,
  ⟨3665653,3937942⟩,
  ⟨3665554,3937849⟩,
  ⟨3665455,3937757⟩,
  ⟨3665356,3937664⟩,
  ⟨3665257,3937571⟩,
  ⟨3665158,3937479⟩,
  ⟨3665059,3937386⟩,
  ⟨3664960,3937293⟩
]

theorem screenA118500Block05152_05184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05152 screenA118500Boundary05184 screenA118500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5152 screenA118500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05184_05216 : List CellEndpoint := [
  ⟨3664862,3937201⟩,
  ⟨3664763,3937108⟩,
  ⟨3664664,3937016⟩,
  ⟨3664565,3936923⟩,
  ⟨3664466,3936830⟩,
  ⟨3664368,3936738⟩,
  ⟨3664269,3936645⟩,
  ⟨3664170,3936553⟩,
  ⟨3664072,3936460⟩,
  ⟨3663973,3936368⟩,
  ⟨3663874,3936275⟩,
  ⟨3663776,3936183⟩,
  ⟨3663677,3936090⟩,
  ⟨3663578,3935998⟩,
  ⟨3663480,3935906⟩,
  ⟨3663381,3935813⟩,
  ⟨3663283,3935721⟩,
  ⟨3663184,3935629⟩,
  ⟨3663086,3935536⟩,
  ⟨3662987,3935444⟩,
  ⟨3662889,3935352⟩,
  ⟨3662790,3935259⟩,
  ⟨3662692,3935167⟩,
  ⟨3662593,3935075⟩,
  ⟨3662495,3934983⟩,
  ⟨3662397,3934890⟩,
  ⟨3662298,3934798⟩,
  ⟨3662200,3934706⟩,
  ⟨3662101,3934614⟩,
  ⟨3662003,3934522⟩,
  ⟨3661905,3934429⟩,
  ⟨3661806,3934337⟩
]

theorem screenA118500Block05184_05216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05184 screenA118500Boundary05216 screenA118500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5184 screenA118500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05216_05248 : List CellEndpoint := [
  ⟨3661708,3934245⟩,
  ⟨3661610,3934153⟩,
  ⟨3661512,3934061⟩,
  ⟨3661413,3933969⟩,
  ⟨3661315,3933877⟩,
  ⟨3661217,3933785⟩,
  ⟨3661119,3933693⟩,
  ⟨3661021,3933601⟩,
  ⟨3660922,3933509⟩,
  ⟨3660824,3933417⟩,
  ⟨3660726,3933325⟩,
  ⟨3660628,3933233⟩,
  ⟨3660530,3933141⟩,
  ⟨3660432,3933049⟩,
  ⟨3660334,3932957⟩,
  ⟨3660236,3932865⟩,
  ⟨3660138,3932774⟩,
  ⟨3660040,3932682⟩,
  ⟨3659942,3932590⟩,
  ⟨3659844,3932498⟩,
  ⟨3659746,3932406⟩,
  ⟨3659648,3932314⟩,
  ⟨3659550,3932223⟩,
  ⟨3659452,3932131⟩,
  ⟨3659354,3932039⟩,
  ⟨3659256,3931947⟩,
  ⟨3659158,3931856⟩,
  ⟨3659061,3931764⟩,
  ⟨3658963,3931672⟩,
  ⟨3658865,3931581⟩,
  ⟨3658767,3931489⟩,
  ⟨3658669,3931397⟩
]

theorem screenA118500Block05216_05248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05216 screenA118500Boundary05248 screenA118500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5216 screenA118500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05248_05280 : List CellEndpoint := [
  ⟨3658572,3931306⟩,
  ⟨3658474,3931214⟩,
  ⟨3658376,3931123⟩,
  ⟨3658278,3931031⟩,
  ⟨3658181,3930940⟩,
  ⟨3658083,3930848⟩,
  ⟨3657985,3930756⟩,
  ⟨3657888,3930665⟩,
  ⟨3657790,3930573⟩,
  ⟨3657692,3930482⟩,
  ⟨3657595,3930391⟩,
  ⟨3657497,3930299⟩,
  ⟨3657400,3930208⟩,
  ⟨3657302,3930116⟩,
  ⟨3657205,3930025⟩,
  ⟨3657107,3929933⟩,
  ⟨3657009,3929842⟩,
  ⟨3656912,3929751⟩,
  ⟨3656815,3929659⟩,
  ⟨3656717,3929568⟩,
  ⟨3656620,3929477⟩,
  ⟨3656522,3929386⟩,
  ⟨3656425,3929294⟩,
  ⟨3656327,3929203⟩,
  ⟨3656230,3929112⟩,
  ⟨3656133,3929020⟩,
  ⟨3656035,3928929⟩,
  ⟨3655938,3928838⟩,
  ⟨3655841,3928747⟩,
  ⟨3655743,3928656⟩,
  ⟨3655646,3928565⟩,
  ⟨3655549,3928473⟩
]

theorem screenA118500Block05248_05280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05248 screenA118500Boundary05280 screenA118500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5248 screenA118500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05280_05312 : List CellEndpoint := [
  ⟨3655452,3928382⟩,
  ⟨3655354,3928291⟩,
  ⟨3655257,3928200⟩,
  ⟨3655160,3928109⟩,
  ⟨3655063,3928018⟩,
  ⟨3654966,3927927⟩,
  ⟨3654868,3927836⟩,
  ⟨3654771,3927745⟩,
  ⟨3654674,3927654⟩,
  ⟨3654577,3927563⟩,
  ⟨3654480,3927472⟩,
  ⟨3654383,3927381⟩,
  ⟨3654286,3927290⟩,
  ⟨3654189,3927199⟩,
  ⟨3654092,3927108⟩,
  ⟨3653995,3927017⟩,
  ⟨3653898,3926927⟩,
  ⟨3653801,3926836⟩,
  ⟨3653704,3926745⟩,
  ⟨3653607,3926654⟩,
  ⟨3653510,3926563⟩,
  ⟨3653413,3926472⟩,
  ⟨3653316,3926382⟩,
  ⟨3653219,3926291⟩,
  ⟨3653122,3926200⟩,
  ⟨3653026,3926109⟩,
  ⟨3652929,3926019⟩,
  ⟨3652832,3925928⟩,
  ⟨3652735,3925837⟩,
  ⟨3652638,3925747⟩,
  ⟨3652542,3925656⟩,
  ⟨3652445,3925565⟩
]

theorem screenA118500Block05280_05312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05280 screenA118500Boundary05312 screenA118500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5280 screenA118500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05312_05344 : List CellEndpoint := [
  ⟨3652348,3925475⟩,
  ⟨3652251,3925384⟩,
  ⟨3652155,3925293⟩,
  ⟨3652058,3925203⟩,
  ⟨3651961,3925112⟩,
  ⟨3651865,3925022⟩,
  ⟨3651768,3924931⟩,
  ⟨3651671,3924841⟩,
  ⟨3651575,3924750⟩,
  ⟨3651478,3924660⟩,
  ⟨3651381,3924569⟩,
  ⟨3651285,3924479⟩,
  ⟨3651188,3924388⟩,
  ⟨3651092,3924298⟩,
  ⟨3650995,3924207⟩,
  ⟨3650899,3924117⟩,
  ⟨3650802,3924027⟩,
  ⟨3650706,3923936⟩,
  ⟨3650609,3923846⟩,
  ⟨3650513,3923755⟩,
  ⟨3650416,3923665⟩,
  ⟨3650320,3923575⟩,
  ⟨3650224,3923485⟩,
  ⟨3650127,3923394⟩,
  ⟨3650031,3923304⟩,
  ⟨3649935,3923214⟩,
  ⟨3649838,3923123⟩,
  ⟨3649742,3923033⟩,
  ⟨3649646,3922943⟩,
  ⟨3649549,3922853⟩,
  ⟨3649453,3922763⟩,
  ⟨3649357,3922673⟩
]

theorem screenA118500Block05312_05344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05312 screenA118500Boundary05344 screenA118500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5312 screenA118500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05344_05376 : List CellEndpoint := [
  ⟨3649261,3922582⟩,
  ⟨3649164,3922492⟩,
  ⟨3649068,3922402⟩,
  ⟨3648972,3922312⟩,
  ⟨3648876,3922222⟩,
  ⟨3648780,3922132⟩,
  ⟨3648683,3922042⟩,
  ⟨3648587,3921952⟩,
  ⟨3648491,3921862⟩,
  ⟨3648395,3921772⟩,
  ⟨3648299,3921682⟩,
  ⟨3648203,3921592⟩,
  ⟨3648107,3921502⟩,
  ⟨3648011,3921412⟩,
  ⟨3647915,3921322⟩,
  ⟨3647819,3921232⟩,
  ⟨3647723,3921142⟩,
  ⟨3647627,3921052⟩,
  ⟨3647531,3920962⟩,
  ⟨3647435,3920872⟩,
  ⟨3647339,3920783⟩,
  ⟨3647243,3920693⟩,
  ⟨3647147,3920603⟩,
  ⟨3647051,3920513⟩,
  ⟨3646955,3920423⟩,
  ⟨3646860,3920334⟩,
  ⟨3646764,3920244⟩,
  ⟨3646668,3920154⟩,
  ⟨3646572,3920064⟩,
  ⟨3646476,3919975⟩,
  ⟨3646381,3919885⟩,
  ⟨3646285,3919795⟩
]

theorem screenA118500Block05344_05376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05344 screenA118500Boundary05376 screenA118500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5344 screenA118500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05376_05408 : List CellEndpoint := [
  ⟨3646189,3919706⟩,
  ⟨3646093,3919616⟩,
  ⟨3645998,3919526⟩,
  ⟨3645902,3919437⟩,
  ⟨3645806,3919347⟩,
  ⟨3645711,3919257⟩,
  ⟨3645615,3919168⟩,
  ⟨3645519,3919078⟩,
  ⟨3645424,3918989⟩,
  ⟨3645328,3918899⟩,
  ⟨3645233,3918810⟩,
  ⟨3645137,3918720⟩,
  ⟨3645041,3918631⟩,
  ⟨3644946,3918541⟩,
  ⟨3644850,3918452⟩,
  ⟨3644755,3918362⟩,
  ⟨3644659,3918273⟩,
  ⟨3644564,3918183⟩,
  ⟨3644468,3918094⟩,
  ⟨3644373,3918005⟩,
  ⟨3644278,3917915⟩,
  ⟨3644182,3917826⟩,
  ⟨3644087,3917736⟩,
  ⟨3643991,3917647⟩,
  ⟨3643896,3917558⟩,
  ⟨3643801,3917469⟩,
  ⟨3643705,3917379⟩,
  ⟨3643610,3917290⟩,
  ⟨3643515,3917201⟩,
  ⟨3643419,3917111⟩,
  ⟨3643324,3917022⟩,
  ⟨3643229,3916933⟩
]

theorem screenA118500Block05376_05408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05376 screenA118500Boundary05408 screenA118500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5376 screenA118500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05408_05440 : List CellEndpoint := [
  ⟨3643134,3916844⟩,
  ⟨3643038,3916755⟩,
  ⟨3642943,3916665⟩,
  ⟨3642848,3916576⟩,
  ⟨3642753,3916487⟩,
  ⟨3642658,3916398⟩,
  ⟨3642562,3916309⟩,
  ⟨3642467,3916220⟩,
  ⟨3642372,3916131⟩,
  ⟨3642277,3916042⟩,
  ⟨3642182,3915953⟩,
  ⟨3642087,3915864⟩,
  ⟨3641992,3915775⟩,
  ⟨3641897,3915686⟩,
  ⟨3641802,3915597⟩,
  ⟨3641707,3915508⟩,
  ⟨3641612,3915419⟩,
  ⟨3641517,3915330⟩,
  ⟨3641422,3915241⟩,
  ⟨3641327,3915152⟩,
  ⟨3641232,3915063⟩,
  ⟨3641137,3914974⟩,
  ⟨3641042,3914885⟩,
  ⟨3640947,3914796⟩,
  ⟨3640852,3914707⟩,
  ⟨3640757,3914619⟩,
  ⟨3640663,3914530⟩,
  ⟨3640568,3914441⟩,
  ⟨3640473,3914352⟩,
  ⟨3640378,3914263⟩,
  ⟨3640283,3914175⟩,
  ⟨3640188,3914086⟩
]

theorem screenA118500Block05408_05440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05408 screenA118500Boundary05440 screenA118500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5408 screenA118500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05440_05472 : List CellEndpoint := [
  ⟨3640094,3913997⟩,
  ⟨3639999,3913908⟩,
  ⟨3639904,3913820⟩,
  ⟨3639809,3913731⟩,
  ⟨3639715,3913642⟩,
  ⟨3639620,3913554⟩,
  ⟨3639525,3913465⟩,
  ⟨3639431,3913376⟩,
  ⟨3639336,3913288⟩,
  ⟨3639241,3913199⟩,
  ⟨3639147,3913111⟩,
  ⟨3639052,3913022⟩,
  ⟨3638958,3912934⟩,
  ⟨3638863,3912845⟩,
  ⟨3638769,3912756⟩,
  ⟨3638674,3912668⟩,
  ⟨3638579,3912579⟩,
  ⟨3638485,3912491⟩,
  ⟨3638390,3912403⟩,
  ⟨3638296,3912314⟩,
  ⟨3638202,3912226⟩,
  ⟨3638107,3912137⟩,
  ⟨3638013,3912049⟩,
  ⟨3637918,3911960⟩,
  ⟨3637824,3911872⟩,
  ⟨3637729,3911784⟩,
  ⟨3637635,3911695⟩,
  ⟨3637541,3911607⟩,
  ⟨3637446,3911519⟩,
  ⟨3637352,3911430⟩,
  ⟨3637258,3911342⟩,
  ⟨3637163,3911254⟩
]

theorem screenA118500Block05440_05472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05440 screenA118500Boundary05472 screenA118500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5440 screenA118500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05472_05504 : List CellEndpoint := [
  ⟨3637069,3911165⟩,
  ⟨3636975,3911077⟩,
  ⟨3636881,3910989⟩,
  ⟨3636786,3910901⟩,
  ⟨3636692,3910812⟩,
  ⟨3636598,3910724⟩,
  ⟨3636504,3910636⟩,
  ⟨3636410,3910548⟩,
  ⟨3636315,3910460⟩,
  ⟨3636221,3910372⟩,
  ⟨3636127,3910283⟩,
  ⟨3636033,3910195⟩,
  ⟨3635939,3910107⟩,
  ⟨3635845,3910019⟩,
  ⟨3635751,3909931⟩,
  ⟨3635657,3909843⟩,
  ⟨3635563,3909755⟩,
  ⟨3635469,3909667⟩,
  ⟨3635375,3909579⟩,
  ⟨3635281,3909491⟩,
  ⟨3635187,3909403⟩,
  ⟨3635093,3909315⟩,
  ⟨3634999,3909227⟩,
  ⟨3634905,3909139⟩,
  ⟨3634811,3909051⟩,
  ⟨3634717,3908963⟩,
  ⟨3634623,3908875⟩,
  ⟨3634529,3908788⟩,
  ⟨3634435,3908700⟩,
  ⟨3634342,3908612⟩,
  ⟨3634248,3908524⟩,
  ⟨3634154,3908436⟩
]

theorem screenA118500Block05472_05504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05472 screenA118500Boundary05504 screenA118500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5472 screenA118500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05504_05536 : List CellEndpoint := [
  ⟨3634060,3908348⟩,
  ⟨3633966,3908261⟩,
  ⟨3633872,3908173⟩,
  ⟨3633779,3908085⟩,
  ⟨3633685,3907997⟩,
  ⟨3633591,3907909⟩,
  ⟨3633498,3907822⟩,
  ⟨3633404,3907734⟩,
  ⟨3633310,3907646⟩,
  ⟨3633216,3907559⟩,
  ⟨3633123,3907471⟩,
  ⟨3633029,3907383⟩,
  ⟨3632936,3907296⟩,
  ⟨3632842,3907208⟩,
  ⟨3632748,3907120⟩,
  ⟨3632655,3907033⟩,
  ⟨3632561,3906945⟩,
  ⟨3632468,3906858⟩,
  ⟨3632374,3906770⟩,
  ⟨3632281,3906683⟩,
  ⟨3632187,3906595⟩,
  ⟨3632094,3906507⟩,
  ⟨3632000,3906420⟩,
  ⟨3631907,3906332⟩,
  ⟨3631813,3906245⟩,
  ⟨3631720,3906158⟩,
  ⟨3631626,3906070⟩,
  ⟨3631533,3905983⟩,
  ⟨3631439,3905895⟩,
  ⟨3631346,3905808⟩,
  ⟨3631253,3905720⟩,
  ⟨3631159,3905633⟩
]

theorem screenA118500Block05504_05536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05504 screenA118500Boundary05536 screenA118500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5504 screenA118500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05536_05568 : List CellEndpoint := [
  ⟨3631066,3905546⟩,
  ⟨3630973,3905458⟩,
  ⟨3630879,3905371⟩,
  ⟨3630786,3905284⟩,
  ⟨3630693,3905196⟩,
  ⟨3630600,3905109⟩,
  ⟨3630506,3905022⟩,
  ⟨3630413,3904935⟩,
  ⟨3630320,3904847⟩,
  ⟨3630227,3904760⟩,
  ⟨3630133,3904673⟩,
  ⟨3630040,3904586⟩,
  ⟨3629947,3904498⟩,
  ⟨3629854,3904411⟩,
  ⟨3629761,3904324⟩,
  ⟨3629668,3904237⟩,
  ⟨3629575,3904150⟩,
  ⟨3629481,3904063⟩,
  ⟨3629388,3903976⟩,
  ⟨3629295,3903888⟩,
  ⟨3629202,3903801⟩,
  ⟨3629109,3903714⟩,
  ⟨3629016,3903627⟩,
  ⟨3628923,3903540⟩,
  ⟨3628830,3903453⟩,
  ⟨3628737,3903366⟩,
  ⟨3628644,3903279⟩,
  ⟨3628551,3903192⟩,
  ⟨3628458,3903105⟩,
  ⟨3628366,3903018⟩,
  ⟨3628273,3902931⟩,
  ⟨3628180,3902844⟩
]

theorem screenA118500Block05536_05568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05536 screenA118500Boundary05568 screenA118500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5536 screenA118500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05568_05600 : List CellEndpoint := [
  ⟨3628087,3902757⟩,
  ⟨3627994,3902671⟩,
  ⟨3627901,3902584⟩,
  ⟨3627808,3902497⟩,
  ⟨3627715,3902410⟩,
  ⟨3627623,3902323⟩,
  ⟨3627530,3902236⟩,
  ⟨3627437,3902149⟩,
  ⟨3627344,3902063⟩,
  ⟨3627252,3901976⟩,
  ⟨3627159,3901889⟩,
  ⟨3627066,3901802⟩,
  ⟨3626973,3901716⟩,
  ⟨3626881,3901629⟩,
  ⟨3626788,3901542⟩,
  ⟨3626695,3901455⟩,
  ⟨3626603,3901369⟩,
  ⟨3626510,3901282⟩,
  ⟨3626418,3901195⟩,
  ⟨3626325,3901109⟩,
  ⟨3626232,3901022⟩,
  ⟨3626140,3900935⟩,
  ⟨3626047,3900849⟩,
  ⟨3625955,3900762⟩,
  ⟨3625862,3900676⟩,
  ⟨3625770,3900589⟩,
  ⟨3625677,3900503⟩,
  ⟨3625585,3900416⟩,
  ⟨3625492,3900329⟩,
  ⟨3625400,3900243⟩,
  ⟨3625307,3900156⟩,
  ⟨3625215,3900070⟩
]

theorem screenA118500Block05568_05600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05568 screenA118500Boundary05600 screenA118500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5568 screenA118500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05600_05632 : List CellEndpoint := [
  ⟨3625123,3899983⟩,
  ⟨3625030,3899897⟩,
  ⟨3624938,3899811⟩,
  ⟨3624845,3899724⟩,
  ⟨3624753,3899638⟩,
  ⟨3624661,3899551⟩,
  ⟨3624568,3899465⟩,
  ⟨3624476,3899379⟩,
  ⟨3624384,3899292⟩,
  ⟨3624291,3899206⟩,
  ⟨3624199,3899119⟩,
  ⟨3624107,3899033⟩,
  ⟨3624015,3898947⟩,
  ⟨3623922,3898861⟩,
  ⟨3623830,3898774⟩,
  ⟨3623738,3898688⟩,
  ⟨3623646,3898602⟩,
  ⟨3623554,3898515⟩,
  ⟨3623462,3898429⟩,
  ⟨3623369,3898343⟩,
  ⟨3623277,3898257⟩,
  ⟨3623185,3898171⟩,
  ⟨3623093,3898084⟩,
  ⟨3623001,3897998⟩,
  ⟨3622909,3897912⟩,
  ⟨3622817,3897826⟩,
  ⟨3622725,3897740⟩,
  ⟨3622633,3897654⟩,
  ⟨3622541,3897568⟩,
  ⟨3622449,3897482⟩,
  ⟨3622357,3897396⟩,
  ⟨3622265,3897310⟩
]

theorem screenA118500Block05600_05632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05600 screenA118500Boundary05632 screenA118500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5600 screenA118500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05120_05184 : List CellEndpoint := screenA118500Rows05120_05152++screenA118500Rows05152_05184
theorem screenA118500Block05120_05184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary05184 screenA118500Rows05120_05184 :=
  screenA118500Block05120_05152.append screenA118500Block05152_05184

def screenA118500Rows05184_05248 : List CellEndpoint := screenA118500Rows05184_05216++screenA118500Rows05216_05248
theorem screenA118500Block05184_05248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05184 screenA118500Boundary05248 screenA118500Rows05184_05248 :=
  screenA118500Block05184_05216.append screenA118500Block05216_05248

def screenA118500Rows05120_05248 : List CellEndpoint := screenA118500Rows05120_05184++screenA118500Rows05184_05248
theorem screenA118500Block05120_05248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary05248 screenA118500Rows05120_05248 :=
  screenA118500Block05120_05184.append screenA118500Block05184_05248

def screenA118500Rows05248_05312 : List CellEndpoint := screenA118500Rows05248_05280++screenA118500Rows05280_05312
theorem screenA118500Block05248_05312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05248 screenA118500Boundary05312 screenA118500Rows05248_05312 :=
  screenA118500Block05248_05280.append screenA118500Block05280_05312

def screenA118500Rows05312_05376 : List CellEndpoint := screenA118500Rows05312_05344++screenA118500Rows05344_05376
theorem screenA118500Block05312_05376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05312 screenA118500Boundary05376 screenA118500Rows05312_05376 :=
  screenA118500Block05312_05344.append screenA118500Block05344_05376

def screenA118500Rows05248_05376 : List CellEndpoint := screenA118500Rows05248_05312++screenA118500Rows05312_05376
theorem screenA118500Block05248_05376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05248 screenA118500Boundary05376 screenA118500Rows05248_05376 :=
  screenA118500Block05248_05312.append screenA118500Block05312_05376

def screenA118500Rows05120_05376 : List CellEndpoint := screenA118500Rows05120_05248++screenA118500Rows05248_05376
theorem screenA118500Block05120_05376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary05376 screenA118500Rows05120_05376 :=
  screenA118500Block05120_05248.append screenA118500Block05248_05376

def screenA118500Rows05376_05440 : List CellEndpoint := screenA118500Rows05376_05408++screenA118500Rows05408_05440
theorem screenA118500Block05376_05440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05376 screenA118500Boundary05440 screenA118500Rows05376_05440 :=
  screenA118500Block05376_05408.append screenA118500Block05408_05440

def screenA118500Rows05440_05504 : List CellEndpoint := screenA118500Rows05440_05472++screenA118500Rows05472_05504
theorem screenA118500Block05440_05504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05440 screenA118500Boundary05504 screenA118500Rows05440_05504 :=
  screenA118500Block05440_05472.append screenA118500Block05472_05504

def screenA118500Rows05376_05504 : List CellEndpoint := screenA118500Rows05376_05440++screenA118500Rows05440_05504
theorem screenA118500Block05376_05504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05376 screenA118500Boundary05504 screenA118500Rows05376_05504 :=
  screenA118500Block05376_05440.append screenA118500Block05440_05504

def screenA118500Rows05504_05568 : List CellEndpoint := screenA118500Rows05504_05536++screenA118500Rows05536_05568
theorem screenA118500Block05504_05568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05504 screenA118500Boundary05568 screenA118500Rows05504_05568 :=
  screenA118500Block05504_05536.append screenA118500Block05536_05568

def screenA118500Rows05568_05632 : List CellEndpoint := screenA118500Rows05568_05600++screenA118500Rows05600_05632
theorem screenA118500Block05568_05632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05568 screenA118500Boundary05632 screenA118500Rows05568_05632 :=
  screenA118500Block05568_05600.append screenA118500Block05600_05632

def screenA118500Rows05504_05632 : List CellEndpoint := screenA118500Rows05504_05568++screenA118500Rows05568_05632
theorem screenA118500Block05504_05632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05504 screenA118500Boundary05632 screenA118500Rows05504_05632 :=
  screenA118500Block05504_05568.append screenA118500Block05568_05632

def screenA118500Rows05376_05632 : List CellEndpoint := screenA118500Rows05376_05504++screenA118500Rows05504_05632
theorem screenA118500Block05376_05632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05376 screenA118500Boundary05632 screenA118500Rows05376_05632 :=
  screenA118500Block05376_05504.append screenA118500Block05504_05632

def screenA118500Rows05120_05632 : List CellEndpoint := screenA118500Rows05120_05376++screenA118500Rows05376_05632
theorem screenA118500Block05120_05632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary05632 screenA118500Rows05120_05632 :=
  screenA118500Block05120_05376.append screenA118500Block05376_05632

end V8.RealModel.ScreenGrid
