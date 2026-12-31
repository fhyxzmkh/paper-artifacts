import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows06144_06176 : List CellEndpoint := [
  ⟨3669623,3941795⟩,
  ⟨3669539,3941717⟩,
  ⟨3669456,3941638⟩,
  ⟨3669372,3941560⟩,
  ⟨3669289,3941482⟩,
  ⟨3669206,3941404⟩,
  ⟨3669122,3941326⟩,
  ⟨3669039,3941248⟩,
  ⟨3668956,3941170⟩,
  ⟨3668872,3941092⟩,
  ⟨3668789,3941015⟩,
  ⟨3668706,3940937⟩,
  ⟨3668623,3940859⟩,
  ⟨3668539,3940781⟩,
  ⟨3668456,3940703⟩,
  ⟨3668373,3940625⟩,
  ⟨3668289,3940547⟩,
  ⟨3668206,3940469⟩,
  ⟨3668123,3940391⟩,
  ⟨3668040,3940313⟩,
  ⟨3667957,3940236⟩,
  ⟨3667874,3940158⟩,
  ⟨3667790,3940080⟩,
  ⟨3667707,3940002⟩,
  ⟨3667624,3939924⟩,
  ⟨3667541,3939847⟩,
  ⟨3667458,3939769⟩,
  ⟨3667375,3939691⟩,
  ⟨3667292,3939613⟩,
  ⟨3667209,3939536⟩,
  ⟨3667125,3939458⟩,
  ⟨3667042,3939380⟩
]

theorem screenA165100Block06144_06176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary06176 screenA165100Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6144 screenA165100Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06176_06208 : List CellEndpoint := [
  ⟨3666959,3939302⟩,
  ⟨3666876,3939225⟩,
  ⟨3666793,3939147⟩,
  ⟨3666710,3939069⟩,
  ⟨3666627,3938992⟩,
  ⟨3666544,3938914⟩,
  ⟨3666461,3938836⟩,
  ⟨3666378,3938759⟩,
  ⟨3666295,3938681⟩,
  ⟨3666212,3938604⟩,
  ⟨3666129,3938526⟩,
  ⟨3666047,3938448⟩,
  ⟨3665964,3938371⟩,
  ⟨3665881,3938293⟩,
  ⟨3665798,3938216⟩,
  ⟨3665715,3938138⟩,
  ⟨3665632,3938061⟩,
  ⟨3665549,3937983⟩,
  ⟨3665466,3937906⟩,
  ⟨3665384,3937828⟩,
  ⟨3665301,3937751⟩,
  ⟨3665218,3937673⟩,
  ⟨3665135,3937596⟩,
  ⟨3665052,3937518⟩,
  ⟨3664970,3937441⟩,
  ⟨3664887,3937363⟩,
  ⟨3664804,3937286⟩,
  ⟨3664721,3937209⟩,
  ⟨3664639,3937131⟩,
  ⟨3664556,3937054⟩,
  ⟨3664473,3936976⟩,
  ⟨3664390,3936899⟩
]

theorem screenA165100Block06176_06208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06176 screenA165100Boundary06208 screenA165100Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6176 screenA165100Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06208_06240 : List CellEndpoint := [
  ⟨3664308,3936822⟩,
  ⟨3664225,3936744⟩,
  ⟨3664142,3936667⟩,
  ⟨3664060,3936590⟩,
  ⟨3663977,3936512⟩,
  ⟨3663895,3936435⟩,
  ⟨3663812,3936358⟩,
  ⟨3663729,3936281⟩,
  ⟨3663647,3936203⟩,
  ⟨3663564,3936126⟩,
  ⟨3663482,3936049⟩,
  ⟨3663399,3935972⟩,
  ⟨3663316,3935894⟩,
  ⟨3663234,3935817⟩,
  ⟨3663151,3935740⟩,
  ⟨3663069,3935663⟩,
  ⟨3662986,3935586⟩,
  ⟨3662904,3935509⟩,
  ⟨3662821,3935431⟩,
  ⟨3662739,3935354⟩,
  ⟨3662657,3935277⟩,
  ⟨3662574,3935200⟩,
  ⟨3662492,3935123⟩,
  ⟨3662409,3935046⟩,
  ⟨3662327,3934969⟩,
  ⟨3662244,3934892⟩,
  ⟨3662162,3934815⟩,
  ⟨3662080,3934738⟩,
  ⟨3661997,3934660⟩,
  ⟨3661915,3934583⟩,
  ⟨3661833,3934506⟩,
  ⟨3661750,3934429⟩
]

theorem screenA165100Block06208_06240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06208 screenA165100Boundary06240 screenA165100Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6208 screenA165100Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06240_06272 : List CellEndpoint := [
  ⟨3661668,3934352⟩,
  ⟨3661586,3934275⟩,
  ⟨3661503,3934198⟩,
  ⟨3661421,3934122⟩,
  ⟨3661339,3934045⟩,
  ⟨3661257,3933968⟩,
  ⟨3661174,3933891⟩,
  ⟨3661092,3933814⟩,
  ⟨3661010,3933737⟩,
  ⟨3660928,3933660⟩,
  ⟨3660845,3933583⟩,
  ⟨3660763,3933506⟩,
  ⟨3660681,3933429⟩,
  ⟨3660599,3933352⟩,
  ⟨3660517,3933276⟩,
  ⟨3660435,3933199⟩,
  ⟨3660353,3933122⟩,
  ⟨3660270,3933045⟩,
  ⟨3660188,3932968⟩,
  ⟨3660106,3932892⟩,
  ⟨3660024,3932815⟩,
  ⟨3659942,3932738⟩,
  ⟨3659860,3932661⟩,
  ⟨3659778,3932585⟩,
  ⟨3659696,3932508⟩,
  ⟨3659614,3932431⟩,
  ⟨3659532,3932354⟩,
  ⟨3659450,3932278⟩,
  ⟨3659368,3932201⟩,
  ⟨3659286,3932124⟩,
  ⟨3659204,3932048⟩,
  ⟨3659122,3931971⟩
]

theorem screenA165100Block06240_06272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06240 screenA165100Boundary06272 screenA165100Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6240 screenA165100Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06272_06304 : List CellEndpoint := [
  ⟨3659040,3931894⟩,
  ⟨3658958,3931818⟩,
  ⟨3658876,3931741⟩,
  ⟨3658794,3931665⟩,
  ⟨3658712,3931588⟩,
  ⟨3658630,3931511⟩,
  ⟨3658548,3931435⟩,
  ⟨3658467,3931358⟩,
  ⟨3658385,3931282⟩,
  ⟨3658303,3931205⟩,
  ⟨3658221,3931129⟩,
  ⟨3658139,3931052⟩,
  ⟨3658057,3930975⟩,
  ⟨3657975,3930899⟩,
  ⟨3657894,3930822⟩,
  ⟨3657812,3930746⟩,
  ⟨3657730,3930670⟩,
  ⟨3657648,3930593⟩,
  ⟨3657567,3930517⟩,
  ⟨3657485,3930440⟩,
  ⟨3657403,3930364⟩,
  ⟨3657321,3930287⟩,
  ⟨3657240,3930211⟩,
  ⟨3657158,3930135⟩,
  ⟨3657076,3930058⟩,
  ⟨3656995,3929982⟩,
  ⟨3656913,3929905⟩,
  ⟨3656831,3929829⟩,
  ⟨3656750,3929753⟩,
  ⟨3656668,3929676⟩,
  ⟨3656586,3929600⟩,
  ⟨3656505,3929524⟩
]

theorem screenA165100Block06272_06304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06272 screenA165100Boundary06304 screenA165100Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6272 screenA165100Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06304_06336 : List CellEndpoint := [
  ⟨3656423,3929447⟩,
  ⟨3656342,3929371⟩,
  ⟨3656260,3929295⟩,
  ⟨3656178,3929219⟩,
  ⟨3656097,3929142⟩,
  ⟨3656015,3929066⟩,
  ⟨3655934,3928990⟩,
  ⟨3655852,3928914⟩,
  ⟨3655771,3928837⟩,
  ⟨3655689,3928761⟩,
  ⟨3655608,3928685⟩,
  ⟨3655526,3928609⟩,
  ⟨3655445,3928533⟩,
  ⟨3655363,3928457⟩,
  ⟨3655282,3928380⟩,
  ⟨3655201,3928304⟩,
  ⟨3655119,3928228⟩,
  ⟨3655038,3928152⟩,
  ⟨3654956,3928076⟩,
  ⟨3654875,3928000⟩,
  ⟨3654794,3927924⟩,
  ⟨3654712,3927848⟩,
  ⟨3654631,3927772⟩,
  ⟨3654550,3927696⟩,
  ⟨3654468,3927619⟩,
  ⟨3654387,3927543⟩,
  ⟨3654306,3927467⟩,
  ⟨3654224,3927391⟩,
  ⟨3654143,3927315⟩,
  ⟨3654062,3927239⟩,
  ⟨3653980,3927163⟩,
  ⟨3653899,3927087⟩
]

theorem screenA165100Block06304_06336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06304 screenA165100Boundary06336 screenA165100Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6304 screenA165100Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06336_06368 : List CellEndpoint := [
  ⟨3653818,3927012⟩,
  ⟨3653737,3926936⟩,
  ⟨3653656,3926860⟩,
  ⟨3653574,3926784⟩,
  ⟨3653493,3926708⟩,
  ⟨3653412,3926632⟩,
  ⟨3653331,3926556⟩,
  ⟨3653250,3926480⟩,
  ⟨3653168,3926404⟩,
  ⟨3653087,3926328⟩,
  ⟨3653006,3926253⟩,
  ⟨3652925,3926177⟩,
  ⟨3652844,3926101⟩,
  ⟨3652763,3926025⟩,
  ⟨3652682,3925949⟩,
  ⟨3652601,3925873⟩,
  ⟨3652520,3925798⟩,
  ⟨3652439,3925722⟩,
  ⟨3652358,3925646⟩,
  ⟨3652276,3925570⟩,
  ⟨3652195,3925495⟩,
  ⟨3652114,3925419⟩,
  ⟨3652033,3925343⟩,
  ⟨3651952,3925267⟩,
  ⟨3651872,3925192⟩,
  ⟨3651791,3925116⟩,
  ⟨3651710,3925040⟩,
  ⟨3651629,3924965⟩,
  ⟨3651548,3924889⟩,
  ⟨3651467,3924813⟩,
  ⟨3651386,3924738⟩,
  ⟨3651305,3924662⟩
]

theorem screenA165100Block06336_06368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06336 screenA165100Boundary06368 screenA165100Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6336 screenA165100Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06368_06400 : List CellEndpoint := [
  ⟨3651224,3924587⟩,
  ⟨3651143,3924511⟩,
  ⟨3651062,3924435⟩,
  ⟨3650981,3924360⟩,
  ⟨3650901,3924284⟩,
  ⟨3650820,3924209⟩,
  ⟨3650739,3924133⟩,
  ⟨3650658,3924058⟩,
  ⟨3650577,3923982⟩,
  ⟨3650497,3923906⟩,
  ⟨3650416,3923831⟩,
  ⟨3650335,3923755⟩,
  ⟨3650254,3923680⟩,
  ⟨3650173,3923605⟩,
  ⟨3650093,3923529⟩,
  ⟨3650012,3923454⟩,
  ⟨3649931,3923378⟩,
  ⟨3649851,3923303⟩,
  ⟨3649770,3923227⟩,
  ⟨3649689,3923152⟩,
  ⟨3649608,3923076⟩,
  ⟨3649528,3923001⟩,
  ⟨3649447,3922926⟩,
  ⟨3649366,3922850⟩,
  ⟨3649286,3922775⟩,
  ⟨3649205,3922700⟩,
  ⟨3649125,3922624⟩,
  ⟨3649044,3922549⟩,
  ⟨3648963,3922474⟩,
  ⟨3648883,3922398⟩,
  ⟨3648802,3922323⟩,
  ⟨3648722,3922248⟩
]

theorem screenA165100Block06368_06400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06368 screenA165100Boundary06400 screenA165100Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6368 screenA165100Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06400_06432 : List CellEndpoint := [
  ⟨3648641,3922172⟩,
  ⟨3648561,3922097⟩,
  ⟨3648480,3922022⟩,
  ⟨3648400,3921947⟩,
  ⟨3648319,3921871⟩,
  ⟨3648239,3921796⟩,
  ⟨3648158,3921721⟩,
  ⟨3648078,3921646⟩,
  ⟨3647997,3921571⟩,
  ⟨3647917,3921495⟩,
  ⟨3647836,3921420⟩,
  ⟨3647756,3921345⟩,
  ⟨3647675,3921270⟩,
  ⟨3647595,3921195⟩,
  ⟨3647515,3921120⟩,
  ⟨3647434,3921044⟩,
  ⟨3647354,3920969⟩,
  ⟨3647273,3920894⟩,
  ⟨3647193,3920819⟩,
  ⟨3647113,3920744⟩,
  ⟨3647032,3920669⟩,
  ⟨3646952,3920594⟩,
  ⟨3646872,3920519⟩,
  ⟨3646792,3920444⟩,
  ⟨3646711,3920369⟩,
  ⟨3646631,3920294⟩,
  ⟨3646551,3920219⟩,
  ⟨3646470,3920144⟩,
  ⟨3646390,3920069⟩,
  ⟨3646310,3919994⟩,
  ⟨3646230,3919919⟩,
  ⟨3646150,3919844⟩
]

theorem screenA165100Block06400_06432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06400 screenA165100Boundary06432 screenA165100Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6400 screenA165100Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06432_06464 : List CellEndpoint := [
  ⟨3646069,3919769⟩,
  ⟨3645989,3919694⟩,
  ⟨3645909,3919619⟩,
  ⟨3645829,3919544⟩,
  ⟨3645749,3919469⟩,
  ⟨3645669,3919394⟩,
  ⟨3645588,3919319⟩,
  ⟨3645508,3919245⟩,
  ⟨3645428,3919170⟩,
  ⟨3645348,3919095⟩,
  ⟨3645268,3919020⟩,
  ⟨3645188,3918945⟩,
  ⟨3645108,3918870⟩,
  ⟨3645028,3918796⟩,
  ⟨3644948,3918721⟩,
  ⟨3644868,3918646⟩,
  ⟨3644788,3918571⟩,
  ⟨3644708,3918496⟩,
  ⟨3644628,3918422⟩,
  ⟨3644548,3918347⟩,
  ⟨3644468,3918272⟩,
  ⟨3644388,3918197⟩,
  ⟨3644308,3918123⟩,
  ⟨3644228,3918048⟩,
  ⟨3644148,3917973⟩,
  ⟨3644068,3917899⟩,
  ⟨3643988,3917824⟩,
  ⟨3643908,3917749⟩,
  ⟨3643828,3917675⟩,
  ⟨3643748,3917600⟩,
  ⟨3643668,3917525⟩,
  ⟨3643589,3917451⟩
]

theorem screenA165100Block06432_06464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06432 screenA165100Boundary06464 screenA165100Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6432 screenA165100Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06464_06496 : List CellEndpoint := [
  ⟨3643509,3917376⟩,
  ⟨3643429,3917302⟩,
  ⟨3643349,3917227⟩,
  ⟨3643269,3917152⟩,
  ⟨3643189,3917078⟩,
  ⟨3643110,3917003⟩,
  ⟨3643030,3916929⟩,
  ⟨3642950,3916854⟩,
  ⟨3642870,3916780⟩,
  ⟨3642790,3916705⟩,
  ⟨3642711,3916631⟩,
  ⟨3642631,3916556⟩,
  ⟨3642551,3916482⟩,
  ⟨3642471,3916407⟩,
  ⟨3642392,3916333⟩,
  ⟨3642312,3916258⟩,
  ⟨3642232,3916184⟩,
  ⟨3642153,3916109⟩,
  ⟨3642073,3916035⟩,
  ⟨3641993,3915960⟩,
  ⟨3641914,3915886⟩,
  ⟨3641834,3915812⟩,
  ⟨3641754,3915737⟩,
  ⟨3641675,3915663⟩,
  ⟨3641595,3915588⟩,
  ⟨3641516,3915514⟩,
  ⟨3641436,3915440⟩,
  ⟨3641356,3915365⟩,
  ⟨3641277,3915291⟩,
  ⟨3641197,3915217⟩,
  ⟨3641118,3915142⟩,
  ⟨3641038,3915068⟩
]

theorem screenA165100Block06464_06496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06464 screenA165100Boundary06496 screenA165100Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6464 screenA165100Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06496_06528 : List CellEndpoint := [
  ⟨3640959,3914994⟩,
  ⟨3640879,3914920⟩,
  ⟨3640800,3914845⟩,
  ⟨3640720,3914771⟩,
  ⟨3640641,3914697⟩,
  ⟨3640561,3914622⟩,
  ⟨3640482,3914548⟩,
  ⟨3640402,3914474⟩,
  ⟨3640323,3914400⟩,
  ⟨3640243,3914326⟩,
  ⟨3640164,3914251⟩,
  ⟨3640085,3914177⟩,
  ⟨3640005,3914103⟩,
  ⟨3639926,3914029⟩,
  ⟨3639846,3913955⟩,
  ⟨3639767,3913881⟩,
  ⟨3639688,3913807⟩,
  ⟨3639608,3913732⟩,
  ⟨3639529,3913658⟩,
  ⟨3639450,3913584⟩,
  ⟨3639370,3913510⟩,
  ⟨3639291,3913436⟩,
  ⟨3639212,3913362⟩,
  ⟨3639132,3913288⟩,
  ⟨3639053,3913214⟩,
  ⟨3638974,3913140⟩,
  ⟨3638895,3913066⟩,
  ⟨3638815,3912992⟩,
  ⟨3638736,3912918⟩,
  ⟨3638657,3912844⟩,
  ⟨3638578,3912770⟩,
  ⟨3638499,3912696⟩
]

theorem screenA165100Block06496_06528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06496 screenA165100Boundary06528 screenA165100Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6496 screenA165100Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06528_06560 : List CellEndpoint := [
  ⟨3638419,3912622⟩,
  ⟨3638340,3912548⟩,
  ⟨3638261,3912474⟩,
  ⟨3638182,3912400⟩,
  ⟨3638103,3912326⟩,
  ⟨3638024,3912252⟩,
  ⟨3637944,3912178⟩,
  ⟨3637865,3912104⟩,
  ⟨3637786,3912031⟩,
  ⟨3637707,3911957⟩,
  ⟨3637628,3911883⟩,
  ⟨3637549,3911809⟩,
  ⟨3637470,3911735⟩,
  ⟨3637391,3911661⟩,
  ⟨3637312,3911587⟩,
  ⟨3637233,3911514⟩,
  ⟨3637154,3911440⟩,
  ⟨3637075,3911366⟩,
  ⟨3636996,3911292⟩,
  ⟨3636917,3911218⟩,
  ⟨3636838,3911145⟩,
  ⟨3636759,3911071⟩,
  ⟨3636680,3910997⟩,
  ⟨3636601,3910923⟩,
  ⟨3636522,3910850⟩,
  ⟨3636443,3910776⟩,
  ⟨3636364,3910702⟩,
  ⟨3636285,3910629⟩,
  ⟨3636206,3910555⟩,
  ⟨3636127,3910481⟩,
  ⟨3636049,3910408⟩,
  ⟨3635970,3910334⟩
]

theorem screenA165100Block06528_06560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06528 screenA165100Boundary06560 screenA165100Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6528 screenA165100Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06560_06592 : List CellEndpoint := [
  ⟨3635891,3910260⟩,
  ⟨3635812,3910187⟩,
  ⟨3635733,3910113⟩,
  ⟨3635654,3910039⟩,
  ⟨3635575,3909966⟩,
  ⟨3635497,3909892⟩,
  ⟨3635418,3909819⟩,
  ⟨3635339,3909745⟩,
  ⟨3635260,3909671⟩,
  ⟨3635182,3909598⟩,
  ⟨3635103,3909524⟩,
  ⟨3635024,3909451⟩,
  ⟨3634945,3909377⟩,
  ⟨3634867,3909304⟩,
  ⟨3634788,3909230⟩,
  ⟨3634709,3909157⟩,
  ⟨3634630,3909083⟩,
  ⟨3634552,3909010⟩,
  ⟨3634473,3908936⟩,
  ⟨3634394,3908863⟩,
  ⟨3634316,3908789⟩,
  ⟨3634237,3908716⟩,
  ⟨3634159,3908643⟩,
  ⟨3634080,3908569⟩,
  ⟨3634001,3908496⟩,
  ⟨3633923,3908422⟩,
  ⟨3633844,3908349⟩,
  ⟨3633765,3908276⟩,
  ⟨3633687,3908202⟩,
  ⟨3633608,3908129⟩,
  ⟨3633530,3908056⟩,
  ⟨3633451,3907982⟩
]

theorem screenA165100Block06560_06592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06560 screenA165100Boundary06592 screenA165100Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6560 screenA165100Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06592_06624 : List CellEndpoint := [
  ⟨3633373,3907909⟩,
  ⟨3633294,3907836⟩,
  ⟨3633216,3907762⟩,
  ⟨3633137,3907689⟩,
  ⟨3633059,3907616⟩,
  ⟨3632980,3907542⟩,
  ⟨3632902,3907469⟩,
  ⟨3632823,3907396⟩,
  ⟨3632745,3907323⟩,
  ⟨3632666,3907249⟩,
  ⟨3632588,3907176⟩,
  ⟨3632509,3907103⟩,
  ⟨3632431,3907030⟩,
  ⟨3632353,3906957⟩,
  ⟨3632274,3906883⟩,
  ⟨3632196,3906810⟩,
  ⟨3632118,3906737⟩,
  ⟨3632039,3906664⟩,
  ⟨3631961,3906591⟩,
  ⟨3631882,3906518⟩,
  ⟨3631804,3906444⟩,
  ⟨3631726,3906371⟩,
  ⟨3631647,3906298⟩,
  ⟨3631569,3906225⟩,
  ⟨3631491,3906152⟩,
  ⟨3631413,3906079⟩,
  ⟨3631334,3906006⟩,
  ⟨3631256,3905933⟩,
  ⟨3631178,3905860⟩,
  ⟨3631100,3905787⟩,
  ⟨3631021,3905714⟩,
  ⟨3630943,3905641⟩
]

theorem screenA165100Block06592_06624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06592 screenA165100Boundary06624 screenA165100Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6592 screenA165100Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06624_06656 : List CellEndpoint := [
  ⟨3630865,3905568⟩,
  ⟨3630787,3905495⟩,
  ⟨3630709,3905422⟩,
  ⟨3630630,3905349⟩,
  ⟨3630552,3905276⟩,
  ⟨3630474,3905203⟩,
  ⟨3630396,3905130⟩,
  ⟨3630318,3905057⟩,
  ⟨3630240,3904984⟩,
  ⟨3630162,3904911⟩,
  ⟨3630083,3904838⟩,
  ⟨3630005,3904765⟩,
  ⟨3629927,3904692⟩,
  ⟨3629849,3904619⟩,
  ⟨3629771,3904547⟩,
  ⟨3629693,3904474⟩,
  ⟨3629615,3904401⟩,
  ⟨3629537,3904328⟩,
  ⟨3629459,3904255⟩,
  ⟨3629381,3904182⟩,
  ⟨3629303,3904109⟩,
  ⟨3629225,3904037⟩,
  ⟨3629147,3903964⟩,
  ⟨3629069,3903891⟩,
  ⟨3628991,3903818⟩,
  ⟨3628913,3903746⟩,
  ⟨3628835,3903673⟩,
  ⟨3628757,3903600⟩,
  ⟨3628679,3903527⟩,
  ⟨3628601,3903455⟩,
  ⟨3628523,3903382⟩,
  ⟨3628446,3903309⟩
]

theorem screenA165100Block06624_06656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06624 screenA165100Boundary06656 screenA165100Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6624 screenA165100Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06144_06208 : List CellEndpoint := screenA165100Rows06144_06176++screenA165100Rows06176_06208
theorem screenA165100Block06144_06208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary06208 screenA165100Rows06144_06208 :=
  screenA165100Block06144_06176.append screenA165100Block06176_06208

def screenA165100Rows06208_06272 : List CellEndpoint := screenA165100Rows06208_06240++screenA165100Rows06240_06272
theorem screenA165100Block06208_06272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06208 screenA165100Boundary06272 screenA165100Rows06208_06272 :=
  screenA165100Block06208_06240.append screenA165100Block06240_06272

def screenA165100Rows06144_06272 : List CellEndpoint := screenA165100Rows06144_06208++screenA165100Rows06208_06272
theorem screenA165100Block06144_06272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary06272 screenA165100Rows06144_06272 :=
  screenA165100Block06144_06208.append screenA165100Block06208_06272

def screenA165100Rows06272_06336 : List CellEndpoint := screenA165100Rows06272_06304++screenA165100Rows06304_06336
theorem screenA165100Block06272_06336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06272 screenA165100Boundary06336 screenA165100Rows06272_06336 :=
  screenA165100Block06272_06304.append screenA165100Block06304_06336

def screenA165100Rows06336_06400 : List CellEndpoint := screenA165100Rows06336_06368++screenA165100Rows06368_06400
theorem screenA165100Block06336_06400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06336 screenA165100Boundary06400 screenA165100Rows06336_06400 :=
  screenA165100Block06336_06368.append screenA165100Block06368_06400

def screenA165100Rows06272_06400 : List CellEndpoint := screenA165100Rows06272_06336++screenA165100Rows06336_06400
theorem screenA165100Block06272_06400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06272 screenA165100Boundary06400 screenA165100Rows06272_06400 :=
  screenA165100Block06272_06336.append screenA165100Block06336_06400

def screenA165100Rows06144_06400 : List CellEndpoint := screenA165100Rows06144_06272++screenA165100Rows06272_06400
theorem screenA165100Block06144_06400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary06400 screenA165100Rows06144_06400 :=
  screenA165100Block06144_06272.append screenA165100Block06272_06400

def screenA165100Rows06400_06464 : List CellEndpoint := screenA165100Rows06400_06432++screenA165100Rows06432_06464
theorem screenA165100Block06400_06464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06400 screenA165100Boundary06464 screenA165100Rows06400_06464 :=
  screenA165100Block06400_06432.append screenA165100Block06432_06464

def screenA165100Rows06464_06528 : List CellEndpoint := screenA165100Rows06464_06496++screenA165100Rows06496_06528
theorem screenA165100Block06464_06528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06464 screenA165100Boundary06528 screenA165100Rows06464_06528 :=
  screenA165100Block06464_06496.append screenA165100Block06496_06528

def screenA165100Rows06400_06528 : List CellEndpoint := screenA165100Rows06400_06464++screenA165100Rows06464_06528
theorem screenA165100Block06400_06528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06400 screenA165100Boundary06528 screenA165100Rows06400_06528 :=
  screenA165100Block06400_06464.append screenA165100Block06464_06528

def screenA165100Rows06528_06592 : List CellEndpoint := screenA165100Rows06528_06560++screenA165100Rows06560_06592
theorem screenA165100Block06528_06592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06528 screenA165100Boundary06592 screenA165100Rows06528_06592 :=
  screenA165100Block06528_06560.append screenA165100Block06560_06592

def screenA165100Rows06592_06656 : List CellEndpoint := screenA165100Rows06592_06624++screenA165100Rows06624_06656
theorem screenA165100Block06592_06656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06592 screenA165100Boundary06656 screenA165100Rows06592_06656 :=
  screenA165100Block06592_06624.append screenA165100Block06624_06656

def screenA165100Rows06528_06656 : List CellEndpoint := screenA165100Rows06528_06592++screenA165100Rows06592_06656
theorem screenA165100Block06528_06656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06528 screenA165100Boundary06656 screenA165100Rows06528_06656 :=
  screenA165100Block06528_06592.append screenA165100Block06592_06656

def screenA165100Rows06400_06656 : List CellEndpoint := screenA165100Rows06400_06528++screenA165100Rows06528_06656
theorem screenA165100Block06400_06656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06400 screenA165100Boundary06656 screenA165100Rows06400_06656 :=
  screenA165100Block06400_06528.append screenA165100Block06528_06656

def screenA165100Rows06144_06656 : List CellEndpoint := screenA165100Rows06144_06400++screenA165100Rows06400_06656
theorem screenA165100Block06144_06656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary06656 screenA165100Rows06144_06656 :=
  screenA165100Block06144_06400.append screenA165100Block06400_06656

end V8.RealModel.ScreenGrid
