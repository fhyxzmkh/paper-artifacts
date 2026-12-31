import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows06656_06688 : List CellEndpoint := [
  ⟨3678291,3949957⟩,
  ⟨3678215,3949885⟩,
  ⟨3678138,3949813⟩,
  ⟨3678061,3949741⟩,
  ⟨3677984,3949669⟩,
  ⟨3677907,3949598⟩,
  ⟨3677830,3949526⟩,
  ⟨3677753,3949454⟩,
  ⟨3677677,3949382⟩,
  ⟨3677600,3949310⟩,
  ⟨3677523,3949238⟩,
  ⟨3677446,3949167⟩,
  ⟨3677369,3949095⟩,
  ⟨3677293,3949023⟩,
  ⟨3677216,3948951⟩,
  ⟨3677139,3948879⟩,
  ⟨3677062,3948808⟩,
  ⟨3676986,3948736⟩,
  ⟨3676909,3948664⟩,
  ⟨3676832,3948592⟩,
  ⟨3676756,3948521⟩,
  ⟨3676679,3948449⟩,
  ⟨3676602,3948377⟩,
  ⟨3676526,3948305⟩,
  ⟨3676449,3948234⟩,
  ⟨3676372,3948162⟩,
  ⟨3676296,3948090⟩,
  ⟨3676219,3948019⟩,
  ⟨3676142,3947947⟩,
  ⟨3676066,3947875⟩,
  ⟨3675989,3947804⟩,
  ⟨3675913,3947732⟩
]

theorem screenA198400Block06656_06688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06656 screenA198400Boundary06688 screenA198400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6656 screenA198400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06688_06720 : List CellEndpoint := [
  ⟨3675836,3947661⟩,
  ⟨3675759,3947589⟩,
  ⟨3675683,3947517⟩,
  ⟨3675606,3947446⟩,
  ⟨3675530,3947374⟩,
  ⟨3675453,3947303⟩,
  ⟨3675377,3947231⟩,
  ⟨3675300,3947159⟩,
  ⟨3675224,3947088⟩,
  ⟨3675147,3947016⟩,
  ⟨3675071,3946945⟩,
  ⟨3674994,3946873⟩,
  ⟨3674918,3946802⟩,
  ⟨3674841,3946730⟩,
  ⟨3674765,3946659⟩,
  ⟨3674688,3946587⟩,
  ⟨3674612,3946516⟩,
  ⟨3674536,3946444⟩,
  ⟨3674459,3946373⟩,
  ⟨3674383,3946302⟩,
  ⟨3674306,3946230⟩,
  ⟨3674230,3946159⟩,
  ⟨3674154,3946087⟩,
  ⟨3674077,3946016⟩,
  ⟨3674001,3945944⟩,
  ⟨3673925,3945873⟩,
  ⟨3673848,3945802⟩,
  ⟨3673772,3945730⟩,
  ⟨3673696,3945659⟩,
  ⟨3673619,3945588⟩,
  ⟨3673543,3945516⟩,
  ⟨3673467,3945445⟩
]

theorem screenA198400Block06688_06720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06688 screenA198400Boundary06720 screenA198400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6688 screenA198400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06720_06752 : List CellEndpoint := [
  ⟨3673391,3945374⟩,
  ⟨3673314,3945302⟩,
  ⟨3673238,3945231⟩,
  ⟨3673162,3945160⟩,
  ⟨3673086,3945089⟩,
  ⟨3673009,3945017⟩,
  ⟨3672933,3944946⟩,
  ⟨3672857,3944875⟩,
  ⟨3672781,3944804⟩,
  ⟨3672705,3944732⟩,
  ⟨3672628,3944661⟩,
  ⟨3672552,3944590⟩,
  ⟨3672476,3944519⟩,
  ⟨3672400,3944447⟩,
  ⟨3672324,3944376⟩,
  ⟨3672248,3944305⟩,
  ⟨3672172,3944234⟩,
  ⟨3672095,3944163⟩,
  ⟨3672019,3944092⟩,
  ⟨3671943,3944021⟩,
  ⟨3671867,3943949⟩,
  ⟨3671791,3943878⟩,
  ⟨3671715,3943807⟩,
  ⟨3671639,3943736⟩,
  ⟨3671563,3943665⟩,
  ⟨3671487,3943594⟩,
  ⟨3671411,3943523⟩,
  ⟨3671335,3943452⟩,
  ⟨3671259,3943381⟩,
  ⟨3671183,3943310⟩,
  ⟨3671107,3943239⟩,
  ⟨3671031,3943168⟩
]

theorem screenA198400Block06720_06752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06720 screenA198400Boundary06752 screenA198400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6720 screenA198400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06752_06784 : List CellEndpoint := [
  ⟨3670955,3943097⟩,
  ⟨3670879,3943026⟩,
  ⟨3670803,3942955⟩,
  ⟨3670727,3942884⟩,
  ⟨3670651,3942813⟩,
  ⟨3670576,3942742⟩,
  ⟨3670500,3942671⟩,
  ⟨3670424,3942600⟩,
  ⟨3670348,3942529⟩,
  ⟨3670272,3942458⟩,
  ⟨3670196,3942387⟩,
  ⟨3670120,3942316⟩,
  ⟨3670044,3942245⟩,
  ⟨3669969,3942174⟩,
  ⟨3669893,3942103⟩,
  ⟨3669817,3942033⟩,
  ⟨3669741,3941962⟩,
  ⟨3669665,3941891⟩,
  ⟨3669590,3941820⟩,
  ⟨3669514,3941749⟩,
  ⟨3669438,3941678⟩,
  ⟨3669362,3941607⟩,
  ⟨3669287,3941537⟩,
  ⟨3669211,3941466⟩,
  ⟨3669135,3941395⟩,
  ⟨3669059,3941324⟩,
  ⟨3668984,3941254⟩,
  ⟨3668908,3941183⟩,
  ⟨3668832,3941112⟩,
  ⟨3668757,3941041⟩,
  ⟨3668681,3940971⟩,
  ⟨3668605,3940900⟩
]

theorem screenA198400Block06752_06784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06752 screenA198400Boundary06784 screenA198400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6752 screenA198400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06784_06816 : List CellEndpoint := [
  ⟨3668530,3940829⟩,
  ⟨3668454,3940758⟩,
  ⟨3668378,3940688⟩,
  ⟨3668303,3940617⟩,
  ⟨3668227,3940546⟩,
  ⟨3668152,3940476⟩,
  ⟨3668076,3940405⟩,
  ⟨3668000,3940334⟩,
  ⟨3667925,3940264⟩,
  ⟨3667849,3940193⟩,
  ⟨3667774,3940122⟩,
  ⟨3667698,3940052⟩,
  ⟨3667623,3939981⟩,
  ⟨3667547,3939911⟩,
  ⟨3667471,3939840⟩,
  ⟨3667396,3939769⟩,
  ⟨3667320,3939699⟩,
  ⟨3667245,3939628⟩,
  ⟨3667169,3939558⟩,
  ⟨3667094,3939487⟩,
  ⟨3667019,3939417⟩,
  ⟨3666943,3939346⟩,
  ⟨3666868,3939276⟩,
  ⟨3666792,3939205⟩,
  ⟨3666717,3939135⟩,
  ⟨3666641,3939064⟩,
  ⟨3666566,3938994⟩,
  ⟨3666491,3938923⟩,
  ⟨3666415,3938853⟩,
  ⟨3666340,3938782⟩,
  ⟨3666264,3938712⟩,
  ⟨3666189,3938641⟩
]

theorem screenA198400Block06784_06816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06784 screenA198400Boundary06816 screenA198400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6784 screenA198400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06816_06848 : List CellEndpoint := [
  ⟨3666114,3938571⟩,
  ⟨3666038,3938501⟩,
  ⟨3665963,3938430⟩,
  ⟨3665888,3938360⟩,
  ⟨3665812,3938289⟩,
  ⟨3665737,3938219⟩,
  ⟨3665662,3938149⟩,
  ⟨3665587,3938078⟩,
  ⟨3665511,3938008⟩,
  ⟨3665436,3937938⟩,
  ⟨3665361,3937867⟩,
  ⟨3665286,3937797⟩,
  ⟨3665210,3937727⟩,
  ⟨3665135,3937656⟩,
  ⟨3665060,3937586⟩,
  ⟨3664985,3937516⟩,
  ⟨3664909,3937446⟩,
  ⟨3664834,3937375⟩,
  ⟨3664759,3937305⟩,
  ⟨3664684,3937235⟩,
  ⟨3664609,3937165⟩,
  ⟨3664534,3937094⟩,
  ⟨3664458,3937024⟩,
  ⟨3664383,3936954⟩,
  ⟨3664308,3936884⟩,
  ⟨3664233,3936814⟩,
  ⟨3664158,3936743⟩,
  ⟨3664083,3936673⟩,
  ⟨3664008,3936603⟩,
  ⟨3663933,3936533⟩,
  ⟨3663858,3936463⟩,
  ⟨3663783,3936393⟩
]

theorem screenA198400Block06816_06848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06816 screenA198400Boundary06848 screenA198400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6816 screenA198400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06848_06880 : List CellEndpoint := [
  ⟨3663708,3936322⟩,
  ⟨3663633,3936252⟩,
  ⟨3663558,3936182⟩,
  ⟨3663483,3936112⟩,
  ⟨3663408,3936042⟩,
  ⟨3663333,3935972⟩,
  ⟨3663258,3935902⟩,
  ⟨3663183,3935832⟩,
  ⟨3663108,3935762⟩,
  ⟨3663033,3935692⟩,
  ⟨3662958,3935622⟩,
  ⟨3662883,3935552⟩,
  ⟨3662808,3935482⟩,
  ⟨3662733,3935412⟩,
  ⟨3662658,3935342⟩,
  ⟨3662583,3935272⟩,
  ⟨3662508,3935202⟩,
  ⟨3662433,3935132⟩,
  ⟨3662358,3935062⟩,
  ⟨3662284,3934992⟩,
  ⟨3662209,3934922⟩,
  ⟨3662134,3934852⟩,
  ⟨3662059,3934782⟩,
  ⟨3661984,3934712⟩,
  ⟨3661909,3934642⟩,
  ⟨3661835,3934572⟩,
  ⟨3661760,3934502⟩,
  ⟨3661685,3934432⟩,
  ⟨3661610,3934363⟩,
  ⟨3661535,3934293⟩,
  ⟨3661461,3934223⟩,
  ⟨3661386,3934153⟩
]

theorem screenA198400Block06848_06880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06848 screenA198400Boundary06880 screenA198400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6848 screenA198400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06880_06912 : List CellEndpoint := [
  ⟨3661311,3934083⟩,
  ⟨3661236,3934013⟩,
  ⟨3661162,3933944⟩,
  ⟨3661087,3933874⟩,
  ⟨3661012,3933804⟩,
  ⟨3660938,3933734⟩,
  ⟨3660863,3933664⟩,
  ⟨3660788,3933595⟩,
  ⟨3660713,3933525⟩,
  ⟨3660639,3933455⟩,
  ⟨3660564,3933385⟩,
  ⟨3660490,3933316⟩,
  ⟨3660415,3933246⟩,
  ⟨3660340,3933176⟩,
  ⟨3660266,3933106⟩,
  ⟨3660191,3933037⟩,
  ⟨3660116,3932967⟩,
  ⟨3660042,3932897⟩,
  ⟨3659967,3932828⟩,
  ⟨3659893,3932758⟩,
  ⟨3659818,3932688⟩,
  ⟨3659744,3932619⟩,
  ⟨3659669,3932549⟩,
  ⟨3659594,3932479⟩,
  ⟨3659520,3932410⟩,
  ⟨3659445,3932340⟩,
  ⟨3659371,3932271⟩,
  ⟨3659296,3932201⟩,
  ⟨3659222,3932131⟩,
  ⟨3659147,3932062⟩,
  ⟨3659073,3931992⟩,
  ⟨3658999,3931923⟩
]

theorem screenA198400Block06880_06912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06880 screenA198400Boundary06912 screenA198400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6880 screenA198400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06912_06944 : List CellEndpoint := [
  ⟨3658924,3931853⟩,
  ⟨3658850,3931784⟩,
  ⟨3658775,3931714⟩,
  ⟨3658701,3931645⟩,
  ⟨3658626,3931575⟩,
  ⟨3658552,3931506⟩,
  ⟨3658478,3931436⟩,
  ⟨3658403,3931367⟩,
  ⟨3658329,3931297⟩,
  ⟨3658254,3931228⟩,
  ⟨3658180,3931158⟩,
  ⟨3658106,3931089⟩,
  ⟨3658031,3931019⟩,
  ⟨3657957,3930950⟩,
  ⟨3657883,3930880⟩,
  ⟨3657808,3930811⟩,
  ⟨3657734,3930742⟩,
  ⟨3657660,3930672⟩,
  ⟨3657585,3930603⟩,
  ⟨3657511,3930533⟩,
  ⟨3657437,3930464⟩,
  ⟨3657363,3930395⟩,
  ⟨3657288,3930325⟩,
  ⟨3657214,3930256⟩,
  ⟨3657140,3930187⟩,
  ⟨3657066,3930117⟩,
  ⟨3656991,3930048⟩,
  ⟨3656917,3929979⟩,
  ⟨3656843,3929909⟩,
  ⟨3656769,3929840⟩,
  ⟨3656695,3929771⟩,
  ⟨3656621,3929702⟩
]

theorem screenA198400Block06912_06944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06912 screenA198400Boundary06944 screenA198400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6912 screenA198400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06944_06976 : List CellEndpoint := [
  ⟨3656546,3929632⟩,
  ⟨3656472,3929563⟩,
  ⟨3656398,3929494⟩,
  ⟨3656324,3929425⟩,
  ⟨3656250,3929355⟩,
  ⟨3656176,3929286⟩,
  ⟨3656102,3929217⟩,
  ⟨3656028,3929148⟩,
  ⟨3655953,3929079⟩,
  ⟨3655879,3929009⟩,
  ⟨3655805,3928940⟩,
  ⟨3655731,3928871⟩,
  ⟨3655657,3928802⟩,
  ⟨3655583,3928733⟩,
  ⟨3655509,3928664⟩,
  ⟨3655435,3928594⟩,
  ⟨3655361,3928525⟩,
  ⟨3655287,3928456⟩,
  ⟨3655213,3928387⟩,
  ⟨3655139,3928318⟩,
  ⟨3655065,3928249⟩,
  ⟨3654991,3928180⟩,
  ⟨3654917,3928111⟩,
  ⟨3654843,3928042⟩,
  ⟨3654769,3927973⟩,
  ⟨3654695,3927904⟩,
  ⟨3654621,3927835⟩,
  ⟨3654548,3927766⟩,
  ⟨3654474,3927697⟩,
  ⟨3654400,3927628⟩,
  ⟨3654326,3927559⟩,
  ⟨3654252,3927490⟩
]

theorem screenA198400Block06944_06976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06944 screenA198400Boundary06976 screenA198400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6944 screenA198400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06976_07008 : List CellEndpoint := [
  ⟨3654178,3927421⟩,
  ⟨3654104,3927352⟩,
  ⟨3654030,3927283⟩,
  ⟨3653957,3927214⟩,
  ⟨3653883,3927145⟩,
  ⟨3653809,3927076⟩,
  ⟨3653735,3927007⟩,
  ⟨3653661,3926938⟩,
  ⟨3653587,3926869⟩,
  ⟨3653514,3926800⟩,
  ⟨3653440,3926731⟩,
  ⟨3653366,3926662⟩,
  ⟨3653292,3926593⟩,
  ⟨3653219,3926525⟩,
  ⟨3653145,3926456⟩,
  ⟨3653071,3926387⟩,
  ⟨3652997,3926318⟩,
  ⟨3652924,3926249⟩,
  ⟨3652850,3926180⟩,
  ⟨3652776,3926112⟩,
  ⟨3652703,3926043⟩,
  ⟨3652629,3925974⟩,
  ⟨3652555,3925905⟩,
  ⟨3652482,3925836⟩,
  ⟨3652408,3925768⟩,
  ⟨3652334,3925699⟩,
  ⟨3652261,3925630⟩,
  ⟨3652187,3925561⟩,
  ⟨3652113,3925493⟩,
  ⟨3652040,3925424⟩,
  ⟨3651966,3925355⟩,
  ⟨3651893,3925287⟩
]

theorem screenA198400Block06976_07008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06976 screenA198400Boundary07008 screenA198400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6976 screenA198400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07008_07040 : List CellEndpoint := [
  ⟨3651819,3925218⟩,
  ⟨3651745,3925149⟩,
  ⟨3651672,3925080⟩,
  ⟨3651598,3925012⟩,
  ⟨3651525,3924943⟩,
  ⟨3651451,3924874⟩,
  ⟨3651378,3924806⟩,
  ⟨3651304,3924737⟩,
  ⟨3651231,3924669⟩,
  ⟨3651157,3924600⟩,
  ⟨3651084,3924531⟩,
  ⟨3651010,3924463⟩,
  ⟨3650937,3924394⟩,
  ⟨3650863,3924325⟩,
  ⟨3650790,3924257⟩,
  ⟨3650716,3924188⟩,
  ⟨3650643,3924120⟩,
  ⟨3650570,3924051⟩,
  ⟨3650496,3923983⟩,
  ⟨3650423,3923914⟩,
  ⟨3650349,3923846⟩,
  ⟨3650276,3923777⟩,
  ⟨3650202,3923709⟩,
  ⟨3650129,3923640⟩,
  ⟨3650056,3923572⟩,
  ⟨3649982,3923503⟩,
  ⟨3649909,3923435⟩,
  ⟨3649836,3923366⟩,
  ⟨3649762,3923298⟩,
  ⟨3649689,3923229⟩,
  ⟨3649616,3923161⟩,
  ⟨3649542,3923092⟩
]

theorem screenA198400Block07008_07040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07008 screenA198400Boundary07040 screenA198400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7008 screenA198400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07040_07072 : List CellEndpoint := [
  ⟨3649469,3923024⟩,
  ⟨3649396,3922956⟩,
  ⟨3649323,3922887⟩,
  ⟨3649249,3922819⟩,
  ⟨3649176,3922750⟩,
  ⟨3649103,3922682⟩,
  ⟨3649030,3922614⟩,
  ⟨3648956,3922545⟩,
  ⟨3648883,3922477⟩,
  ⟨3648810,3922409⟩,
  ⟨3648737,3922340⟩,
  ⟨3648663,3922272⟩,
  ⟨3648590,3922204⟩,
  ⟨3648517,3922135⟩,
  ⟨3648444,3922067⟩,
  ⟨3648371,3921999⟩,
  ⟨3648298,3921930⟩,
  ⟨3648224,3921862⟩,
  ⟨3648151,3921794⟩,
  ⟨3648078,3921726⟩,
  ⟨3648005,3921657⟩,
  ⟨3647932,3921589⟩,
  ⟨3647859,3921521⟩,
  ⟨3647786,3921453⟩,
  ⟨3647713,3921384⟩,
  ⟨3647639,3921316⟩,
  ⟨3647566,3921248⟩,
  ⟨3647493,3921180⟩,
  ⟨3647420,3921112⟩,
  ⟨3647347,3921043⟩,
  ⟨3647274,3920975⟩,
  ⟨3647201,3920907⟩
]

theorem screenA198400Block07040_07072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07040 screenA198400Boundary07072 screenA198400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7040 screenA198400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07072_07104 : List CellEndpoint := [
  ⟨3647128,3920839⟩,
  ⟨3647055,3920771⟩,
  ⟨3646982,3920703⟩,
  ⟨3646909,3920635⟩,
  ⟨3646836,3920567⟩,
  ⟨3646763,3920498⟩,
  ⟨3646690,3920430⟩,
  ⟨3646617,3920362⟩,
  ⟨3646544,3920294⟩,
  ⟨3646471,3920226⟩,
  ⟨3646399,3920158⟩,
  ⟨3646326,3920090⟩,
  ⟨3646253,3920022⟩,
  ⟨3646180,3919954⟩,
  ⟨3646107,3919886⟩,
  ⟨3646034,3919818⟩,
  ⟨3645961,3919750⟩,
  ⟨3645888,3919682⟩,
  ⟨3645815,3919614⟩,
  ⟨3645743,3919546⟩,
  ⟨3645670,3919478⟩,
  ⟨3645597,3919410⟩,
  ⟨3645524,3919342⟩,
  ⟨3645451,3919274⟩,
  ⟨3645379,3919206⟩,
  ⟨3645306,3919138⟩,
  ⟨3645233,3919070⟩,
  ⟨3645160,3919002⟩,
  ⟨3645087,3918934⟩,
  ⟨3645015,3918866⟩,
  ⟨3644942,3918799⟩,
  ⟨3644869,3918731⟩
]

theorem screenA198400Block07072_07104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07072 screenA198400Boundary07104 screenA198400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7072 screenA198400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07104_07136 : List CellEndpoint := [
  ⟨3644796,3918663⟩,
  ⟨3644724,3918595⟩,
  ⟨3644651,3918527⟩,
  ⟨3644578,3918459⟩,
  ⟨3644506,3918391⟩,
  ⟨3644433,3918324⟩,
  ⟨3644360,3918256⟩,
  ⟨3644287,3918188⟩,
  ⟨3644215,3918120⟩,
  ⟨3644142,3918052⟩,
  ⟨3644070,3917985⟩,
  ⟨3643997,3917917⟩,
  ⟨3643924,3917849⟩,
  ⟨3643852,3917781⟩,
  ⟨3643779,3917713⟩,
  ⟨3643706,3917646⟩,
  ⟨3643634,3917578⟩,
  ⟨3643561,3917510⟩,
  ⟨3643489,3917443⟩,
  ⟨3643416,3917375⟩,
  ⟨3643344,3917307⟩,
  ⟨3643271,3917239⟩,
  ⟨3643198,3917172⟩,
  ⟨3643126,3917104⟩,
  ⟨3643053,3917036⟩,
  ⟨3642981,3916969⟩,
  ⟨3642908,3916901⟩,
  ⟨3642836,3916833⟩,
  ⟨3642763,3916766⟩,
  ⟨3642691,3916698⟩,
  ⟨3642618,3916631⟩,
  ⟨3642546,3916563⟩
]

theorem screenA198400Block07104_07136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07104 screenA198400Boundary07136 screenA198400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7104 screenA198400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07136_07168 : List CellEndpoint := [
  ⟨3642474,3916495⟩,
  ⟨3642401,3916428⟩,
  ⟨3642329,3916360⟩,
  ⟨3642256,3916293⟩,
  ⟨3642184,3916225⟩,
  ⟨3642111,3916157⟩,
  ⟨3642039,3916090⟩,
  ⟨3641967,3916022⟩,
  ⟨3641894,3915955⟩,
  ⟨3641822,3915887⟩,
  ⟨3641749,3915820⟩,
  ⟨3641677,3915752⟩,
  ⟨3641605,3915685⟩,
  ⟨3641532,3915617⟩,
  ⟨3641460,3915550⟩,
  ⟨3641388,3915482⟩,
  ⟨3641315,3915415⟩,
  ⟨3641243,3915347⟩,
  ⟨3641171,3915280⟩,
  ⟨3641098,3915212⟩,
  ⟨3641026,3915145⟩,
  ⟨3640954,3915078⟩,
  ⟨3640882,3915010⟩,
  ⟨3640809,3914943⟩,
  ⟨3640737,3914875⟩,
  ⟨3640665,3914808⟩,
  ⟨3640593,3914741⟩,
  ⟨3640520,3914673⟩,
  ⟨3640448,3914606⟩,
  ⟨3640376,3914539⟩,
  ⟨3640304,3914471⟩,
  ⟨3640231,3914404⟩
]

theorem screenA198400Block07136_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07136 screenA198400Boundary07168 screenA198400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7136 screenA198400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06656_06720 : List CellEndpoint := screenA198400Rows06656_06688++screenA198400Rows06688_06720
theorem screenA198400Block06656_06720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06656 screenA198400Boundary06720 screenA198400Rows06656_06720 :=
  screenA198400Block06656_06688.append screenA198400Block06688_06720

def screenA198400Rows06720_06784 : List CellEndpoint := screenA198400Rows06720_06752++screenA198400Rows06752_06784
theorem screenA198400Block06720_06784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06720 screenA198400Boundary06784 screenA198400Rows06720_06784 :=
  screenA198400Block06720_06752.append screenA198400Block06752_06784

def screenA198400Rows06656_06784 : List CellEndpoint := screenA198400Rows06656_06720++screenA198400Rows06720_06784
theorem screenA198400Block06656_06784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06656 screenA198400Boundary06784 screenA198400Rows06656_06784 :=
  screenA198400Block06656_06720.append screenA198400Block06720_06784

def screenA198400Rows06784_06848 : List CellEndpoint := screenA198400Rows06784_06816++screenA198400Rows06816_06848
theorem screenA198400Block06784_06848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06784 screenA198400Boundary06848 screenA198400Rows06784_06848 :=
  screenA198400Block06784_06816.append screenA198400Block06816_06848

def screenA198400Rows06848_06912 : List CellEndpoint := screenA198400Rows06848_06880++screenA198400Rows06880_06912
theorem screenA198400Block06848_06912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06848 screenA198400Boundary06912 screenA198400Rows06848_06912 :=
  screenA198400Block06848_06880.append screenA198400Block06880_06912

def screenA198400Rows06784_06912 : List CellEndpoint := screenA198400Rows06784_06848++screenA198400Rows06848_06912
theorem screenA198400Block06784_06912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06784 screenA198400Boundary06912 screenA198400Rows06784_06912 :=
  screenA198400Block06784_06848.append screenA198400Block06848_06912

def screenA198400Rows06656_06912 : List CellEndpoint := screenA198400Rows06656_06784++screenA198400Rows06784_06912
theorem screenA198400Block06656_06912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06656 screenA198400Boundary06912 screenA198400Rows06656_06912 :=
  screenA198400Block06656_06784.append screenA198400Block06784_06912

def screenA198400Rows06912_06976 : List CellEndpoint := screenA198400Rows06912_06944++screenA198400Rows06944_06976
theorem screenA198400Block06912_06976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06912 screenA198400Boundary06976 screenA198400Rows06912_06976 :=
  screenA198400Block06912_06944.append screenA198400Block06944_06976

def screenA198400Rows06976_07040 : List CellEndpoint := screenA198400Rows06976_07008++screenA198400Rows07008_07040
theorem screenA198400Block06976_07040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06976 screenA198400Boundary07040 screenA198400Rows06976_07040 :=
  screenA198400Block06976_07008.append screenA198400Block07008_07040

def screenA198400Rows06912_07040 : List CellEndpoint := screenA198400Rows06912_06976++screenA198400Rows06976_07040
theorem screenA198400Block06912_07040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06912 screenA198400Boundary07040 screenA198400Rows06912_07040 :=
  screenA198400Block06912_06976.append screenA198400Block06976_07040

def screenA198400Rows07040_07104 : List CellEndpoint := screenA198400Rows07040_07072++screenA198400Rows07072_07104
theorem screenA198400Block07040_07104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07040 screenA198400Boundary07104 screenA198400Rows07040_07104 :=
  screenA198400Block07040_07072.append screenA198400Block07072_07104

def screenA198400Rows07104_07168 : List CellEndpoint := screenA198400Rows07104_07136++screenA198400Rows07136_07168
theorem screenA198400Block07104_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07104 screenA198400Boundary07168 screenA198400Rows07104_07168 :=
  screenA198400Block07104_07136.append screenA198400Block07136_07168

def screenA198400Rows07040_07168 : List CellEndpoint := screenA198400Rows07040_07104++screenA198400Rows07104_07168
theorem screenA198400Block07040_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07040 screenA198400Boundary07168 screenA198400Rows07040_07168 :=
  screenA198400Block07040_07104.append screenA198400Block07104_07168

def screenA198400Rows06912_07168 : List CellEndpoint := screenA198400Rows06912_07040++screenA198400Rows07040_07168
theorem screenA198400Block06912_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06912 screenA198400Boundary07168 screenA198400Rows06912_07168 :=
  screenA198400Block06912_07040.append screenA198400Block07040_07168

def screenA198400Rows06656_07168 : List CellEndpoint := screenA198400Rows06656_06912++screenA198400Rows06912_07168
theorem screenA198400Block06656_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06656 screenA198400Boundary07168 screenA198400Rows06656_07168 :=
  screenA198400Block06656_06912.append screenA198400Block06912_07168

end V8.RealModel.ScreenGrid
