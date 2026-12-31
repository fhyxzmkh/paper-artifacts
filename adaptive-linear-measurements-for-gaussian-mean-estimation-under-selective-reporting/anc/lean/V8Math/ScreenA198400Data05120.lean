import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows05120_05152 : List CellEndpoint := [
  ⟨3810240,4073803⟩,
  ⟨3810143,4073712⟩,
  ⟨3810047,4073621⟩,
  ⟨3809950,4073530⟩,
  ⟨3809854,4073439⟩,
  ⟨3809757,4073349⟩,
  ⟨3809660,4073258⟩,
  ⟨3809564,4073167⟩,
  ⟨3809467,4073076⟩,
  ⟨3809371,4072985⟩,
  ⟨3809275,4072895⟩,
  ⟨3809178,4072804⟩,
  ⟨3809082,4072713⟩,
  ⟨3808985,4072622⟩,
  ⟨3808889,4072532⟩,
  ⟨3808793,4072441⟩,
  ⟨3808696,4072350⟩,
  ⟨3808600,4072260⟩,
  ⟨3808504,4072169⟩,
  ⟨3808407,4072078⟩,
  ⟨3808311,4071988⟩,
  ⟨3808215,4071897⟩,
  ⟨3808118,4071807⟩,
  ⟨3808022,4071716⟩,
  ⟨3807926,4071625⟩,
  ⟨3807830,4071535⟩,
  ⟨3807734,4071444⟩,
  ⟨3807637,4071354⟩,
  ⟨3807541,4071263⟩,
  ⟨3807445,4071173⟩,
  ⟨3807349,4071082⟩,
  ⟨3807253,4070992⟩
]

theorem screenA198400Block05120_05152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary05152 screenA198400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5120 screenA198400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05152_05184 : List CellEndpoint := [
  ⟨3807157,4070902⟩,
  ⟨3807061,4070811⟩,
  ⟨3806965,4070721⟩,
  ⟨3806869,4070630⟩,
  ⟨3806773,4070540⟩,
  ⟨3806677,4070450⟩,
  ⟨3806581,4070359⟩,
  ⟨3806485,4070269⟩,
  ⟨3806389,4070179⟩,
  ⟨3806293,4070088⟩,
  ⟨3806197,4069998⟩,
  ⟨3806101,4069908⟩,
  ⟨3806005,4069818⟩,
  ⟨3805909,4069727⟩,
  ⟨3805813,4069637⟩,
  ⟨3805718,4069547⟩,
  ⟨3805622,4069457⟩,
  ⟨3805526,4069367⟩,
  ⟨3805430,4069276⟩,
  ⟨3805334,4069186⟩,
  ⟨3805239,4069096⟩,
  ⟨3805143,4069006⟩,
  ⟨3805047,4068916⟩,
  ⟨3804951,4068826⟩,
  ⟨3804856,4068736⟩,
  ⟨3804760,4068646⟩,
  ⟨3804664,4068556⟩,
  ⟨3804569,4068466⟩,
  ⟨3804473,4068376⟩,
  ⟨3804377,4068286⟩,
  ⟨3804282,4068196⟩,
  ⟨3804186,4068106⟩
]

theorem screenA198400Block05152_05184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05152 screenA198400Boundary05184 screenA198400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5152 screenA198400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05184_05216 : List CellEndpoint := [
  ⟨3804091,4068016⟩,
  ⟨3803995,4067926⟩,
  ⟨3803900,4067836⟩,
  ⟨3803804,4067746⟩,
  ⟨3803709,4067657⟩,
  ⟨3803613,4067567⟩,
  ⟨3803518,4067477⟩,
  ⟨3803422,4067387⟩,
  ⟨3803327,4067297⟩,
  ⟨3803231,4067207⟩,
  ⟨3803136,4067118⟩,
  ⟨3803041,4067028⟩,
  ⟨3802945,4066938⟩,
  ⟨3802850,4066848⟩,
  ⟨3802755,4066759⟩,
  ⟨3802659,4066669⟩,
  ⟨3802564,4066579⟩,
  ⟨3802469,4066490⟩,
  ⟨3802373,4066400⟩,
  ⟨3802278,4066310⟩,
  ⟨3802183,4066221⟩,
  ⟨3802088,4066131⟩,
  ⟨3801992,4066042⟩,
  ⟨3801897,4065952⟩,
  ⟨3801802,4065862⟩,
  ⟨3801707,4065773⟩,
  ⟨3801612,4065683⟩,
  ⟨3801517,4065594⟩,
  ⟨3801421,4065504⟩,
  ⟨3801326,4065415⟩,
  ⟨3801231,4065325⟩,
  ⟨3801136,4065236⟩
]

theorem screenA198400Block05184_05216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05184 screenA198400Boundary05216 screenA198400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5184 screenA198400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05216_05248 : List CellEndpoint := [
  ⟨3801041,4065147⟩,
  ⟨3800946,4065057⟩,
  ⟨3800851,4064968⟩,
  ⟨3800756,4064878⟩,
  ⟨3800661,4064789⟩,
  ⟨3800566,4064700⟩,
  ⟨3800471,4064610⟩,
  ⟨3800376,4064521⟩,
  ⟨3800281,4064432⟩,
  ⟨3800186,4064342⟩,
  ⟨3800092,4064253⟩,
  ⟨3799997,4064164⟩,
  ⟨3799902,4064075⟩,
  ⟨3799807,4063985⟩,
  ⟨3799712,4063896⟩,
  ⟨3799617,4063807⟩,
  ⟨3799522,4063718⟩,
  ⟨3799428,4063629⟩,
  ⟨3799333,4063539⟩,
  ⟨3799238,4063450⟩,
  ⟨3799143,4063361⟩,
  ⟨3799049,4063272⟩,
  ⟨3798954,4063183⟩,
  ⟨3798859,4063094⟩,
  ⟨3798765,4063005⟩,
  ⟨3798670,4062916⟩,
  ⟨3798575,4062827⟩,
  ⟨3798481,4062738⟩,
  ⟨3798386,4062649⟩,
  ⟨3798292,4062560⟩,
  ⟨3798197,4062471⟩,
  ⟨3798102,4062382⟩
]

theorem screenA198400Block05216_05248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05216 screenA198400Boundary05248 screenA198400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5216 screenA198400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05248_05280 : List CellEndpoint := [
  ⟨3798008,4062293⟩,
  ⟨3797913,4062204⟩,
  ⟨3797819,4062115⟩,
  ⟨3797724,4062026⟩,
  ⟨3797630,4061937⟩,
  ⟨3797535,4061848⟩,
  ⟨3797441,4061759⟩,
  ⟨3797347,4061671⟩,
  ⟨3797252,4061582⟩,
  ⟨3797158,4061493⟩,
  ⟨3797063,4061404⟩,
  ⟨3796969,4061315⟩,
  ⟨3796875,4061227⟩,
  ⟨3796780,4061138⟩,
  ⟨3796686,4061049⟩,
  ⟨3796592,4060960⟩,
  ⟨3796497,4060872⟩,
  ⟨3796403,4060783⟩,
  ⟨3796309,4060694⟩,
  ⟨3796215,4060606⟩,
  ⟨3796120,4060517⟩,
  ⟨3796026,4060428⟩,
  ⟨3795932,4060340⟩,
  ⟨3795838,4060251⟩,
  ⟨3795744,4060163⟩,
  ⟨3795650,4060074⟩,
  ⟨3795555,4059985⟩,
  ⟨3795461,4059897⟩,
  ⟨3795367,4059808⟩,
  ⟨3795273,4059720⟩,
  ⟨3795179,4059631⟩,
  ⟨3795085,4059543⟩
]

theorem screenA198400Block05248_05280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05248 screenA198400Boundary05280 screenA198400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5248 screenA198400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05280_05312 : List CellEndpoint := [
  ⟨3794991,4059455⟩,
  ⟨3794897,4059366⟩,
  ⟨3794803,4059278⟩,
  ⟨3794709,4059189⟩,
  ⟨3794615,4059101⟩,
  ⟨3794521,4059012⟩,
  ⟨3794427,4058924⟩,
  ⟨3794333,4058836⟩,
  ⟨3794239,4058747⟩,
  ⟨3794145,4058659⟩,
  ⟨3794051,4058571⟩,
  ⟨3793958,4058482⟩,
  ⟨3793864,4058394⟩,
  ⟨3793770,4058306⟩,
  ⟨3793676,4058218⟩,
  ⟨3793582,4058129⟩,
  ⟨3793488,4058041⟩,
  ⟨3793395,4057953⟩,
  ⟨3793301,4057865⟩,
  ⟨3793207,4057777⟩,
  ⟨3793113,4057688⟩,
  ⟨3793020,4057600⟩,
  ⟨3792926,4057512⟩,
  ⟨3792832,4057424⟩,
  ⟨3792739,4057336⟩,
  ⟨3792645,4057248⟩,
  ⟨3792551,4057160⟩,
  ⟨3792458,4057072⟩,
  ⟨3792364,4056984⟩,
  ⟨3792271,4056896⟩,
  ⟨3792177,4056808⟩,
  ⟨3792084,4056720⟩
]

theorem screenA198400Block05280_05312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05280 screenA198400Boundary05312 screenA198400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5280 screenA198400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05312_05344 : List CellEndpoint := [
  ⟨3791990,4056632⟩,
  ⟨3791896,4056544⟩,
  ⟨3791803,4056456⟩,
  ⟨3791709,4056368⟩,
  ⟨3791616,4056280⟩,
  ⟨3791523,4056192⟩,
  ⟨3791429,4056104⟩,
  ⟨3791336,4056016⟩,
  ⟨3791242,4055928⟩,
  ⟨3791149,4055840⟩,
  ⟨3791055,4055753⟩,
  ⟨3790962,4055665⟩,
  ⟨3790869,4055577⟩,
  ⟨3790775,4055489⟩,
  ⟨3790682,4055401⟩,
  ⟨3790589,4055314⟩,
  ⟨3790495,4055226⟩,
  ⟨3790402,4055138⟩,
  ⟨3790309,4055050⟩,
  ⟨3790216,4054963⟩,
  ⟨3790122,4054875⟩,
  ⟨3790029,4054787⟩,
  ⟨3789936,4054700⟩,
  ⟨3789843,4054612⟩,
  ⟨3789750,4054524⟩,
  ⟨3789656,4054437⟩,
  ⟨3789563,4054349⟩,
  ⟨3789470,4054262⟩,
  ⟨3789377,4054174⟩,
  ⟨3789284,4054087⟩,
  ⟨3789191,4053999⟩,
  ⟨3789098,4053911⟩
]

theorem screenA198400Block05312_05344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05312 screenA198400Boundary05344 screenA198400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5312 screenA198400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05344_05376 : List CellEndpoint := [
  ⟨3789005,4053824⟩,
  ⟨3788912,4053736⟩,
  ⟨3788819,4053649⟩,
  ⟨3788726,4053562⟩,
  ⟨3788633,4053474⟩,
  ⟨3788540,4053387⟩,
  ⟨3788447,4053299⟩,
  ⟨3788354,4053212⟩,
  ⟨3788261,4053124⟩,
  ⟨3788168,4053037⟩,
  ⟨3788075,4052950⟩,
  ⟨3787982,4052862⟩,
  ⟨3787889,4052775⟩,
  ⟨3787797,4052688⟩,
  ⟨3787704,4052600⟩,
  ⟨3787611,4052513⟩,
  ⟨3787518,4052426⟩,
  ⟨3787425,4052338⟩,
  ⟨3787332,4052251⟩,
  ⟨3787240,4052164⟩,
  ⟨3787147,4052077⟩,
  ⟨3787054,4051990⟩,
  ⟨3786962,4051902⟩,
  ⟨3786869,4051815⟩,
  ⟨3786776,4051728⟩,
  ⟨3786683,4051641⟩,
  ⟨3786591,4051554⟩,
  ⟨3786498,4051467⟩,
  ⟨3786406,4051380⟩,
  ⟨3786313,4051292⟩,
  ⟨3786220,4051205⟩,
  ⟨3786128,4051118⟩
]

theorem screenA198400Block05344_05376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05344 screenA198400Boundary05376 screenA198400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5344 screenA198400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05376_05408 : List CellEndpoint := [
  ⟨3786035,4051031⟩,
  ⟨3785943,4050944⟩,
  ⟨3785850,4050857⟩,
  ⟨3785758,4050770⟩,
  ⟨3785665,4050683⟩,
  ⟨3785573,4050596⟩,
  ⟨3785480,4050509⟩,
  ⟨3785388,4050422⟩,
  ⟨3785295,4050335⟩,
  ⟨3785203,4050249⟩,
  ⟨3785110,4050162⟩,
  ⟨3785018,4050075⟩,
  ⟨3784926,4049988⟩,
  ⟨3784833,4049901⟩,
  ⟨3784741,4049814⟩,
  ⟨3784649,4049727⟩,
  ⟨3784556,4049641⟩,
  ⟨3784464,4049554⟩,
  ⟨3784372,4049467⟩,
  ⟨3784279,4049380⟩,
  ⟨3784187,4049293⟩,
  ⟨3784095,4049207⟩,
  ⟨3784003,4049120⟩,
  ⟨3783910,4049033⟩,
  ⟨3783818,4048947⟩,
  ⟨3783726,4048860⟩,
  ⟨3783634,4048773⟩,
  ⟨3783542,4048687⟩,
  ⟨3783450,4048600⟩,
  ⟨3783357,4048513⟩,
  ⟨3783265,4048427⟩,
  ⟨3783173,4048340⟩
]

theorem screenA198400Block05376_05408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05376 screenA198400Boundary05408 screenA198400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5376 screenA198400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05408_05440 : List CellEndpoint := [
  ⟨3783081,4048253⟩,
  ⟨3782989,4048167⟩,
  ⟨3782897,4048080⟩,
  ⟨3782805,4047994⟩,
  ⟨3782713,4047907⟩,
  ⟨3782621,4047821⟩,
  ⟨3782529,4047734⟩,
  ⟨3782437,4047648⟩,
  ⟨3782345,4047561⟩,
  ⟨3782253,4047475⟩,
  ⟨3782161,4047388⟩,
  ⟨3782069,4047302⟩,
  ⟨3781977,4047216⟩,
  ⟨3781885,4047129⟩,
  ⟨3781794,4047043⟩,
  ⟨3781702,4046956⟩,
  ⟨3781610,4046870⟩,
  ⟨3781518,4046784⟩,
  ⟨3781426,4046697⟩,
  ⟨3781334,4046611⟩,
  ⟨3781243,4046525⟩,
  ⟨3781151,4046439⟩,
  ⟨3781059,4046352⟩,
  ⟨3780967,4046266⟩,
  ⟨3780876,4046180⟩,
  ⟨3780784,4046094⟩,
  ⟨3780692,4046007⟩,
  ⟨3780601,4045921⟩,
  ⟨3780509,4045835⟩,
  ⟨3780417,4045749⟩,
  ⟨3780326,4045663⟩,
  ⟨3780234,4045576⟩
]

theorem screenA198400Block05408_05440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05408 screenA198400Boundary05440 screenA198400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5408 screenA198400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05440_05472 : List CellEndpoint := [
  ⟨3780142,4045490⟩,
  ⟨3780051,4045404⟩,
  ⟨3779959,4045318⟩,
  ⟨3779868,4045232⟩,
  ⟨3779776,4045146⟩,
  ⟨3779685,4045060⟩,
  ⟨3779593,4044974⟩,
  ⟨3779502,4044888⟩,
  ⟨3779410,4044802⟩,
  ⟨3779319,4044716⟩,
  ⟨3779227,4044630⟩,
  ⟨3779136,4044544⟩,
  ⟨3779044,4044458⟩,
  ⟨3778953,4044372⟩,
  ⟨3778861,4044286⟩,
  ⟨3778770,4044200⟩,
  ⟨3778679,4044114⟩,
  ⟨3778587,4044028⟩,
  ⟨3778496,4043942⟩,
  ⟨3778405,4043857⟩,
  ⟨3778313,4043771⟩,
  ⟨3778222,4043685⟩,
  ⟨3778131,4043599⟩,
  ⟨3778039,4043513⟩,
  ⟨3777948,4043428⟩,
  ⟨3777857,4043342⟩,
  ⟨3777766,4043256⟩,
  ⟨3777674,4043170⟩,
  ⟨3777583,4043085⟩,
  ⟨3777492,4042999⟩,
  ⟨3777401,4042913⟩,
  ⟨3777310,4042827⟩
]

theorem screenA198400Block05440_05472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05440 screenA198400Boundary05472 screenA198400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5440 screenA198400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05472_05504 : List CellEndpoint := [
  ⟨3777219,4042742⟩,
  ⟨3777128,4042656⟩,
  ⟨3777036,4042570⟩,
  ⟨3776945,4042485⟩,
  ⟨3776854,4042399⟩,
  ⟨3776763,4042314⟩,
  ⟨3776672,4042228⟩,
  ⟨3776581,4042142⟩,
  ⟨3776490,4042057⟩,
  ⟨3776399,4041971⟩,
  ⟨3776308,4041886⟩,
  ⟨3776217,4041800⟩,
  ⟨3776126,4041715⟩,
  ⟨3776035,4041629⟩,
  ⟨3775944,4041544⟩,
  ⟨3775853,4041458⟩,
  ⟨3775762,4041373⟩,
  ⟨3775672,4041287⟩,
  ⟨3775581,4041202⟩,
  ⟨3775490,4041117⟩,
  ⟨3775399,4041031⟩,
  ⟨3775308,4040946⟩,
  ⟨3775217,4040860⟩,
  ⟨3775127,4040775⟩,
  ⟨3775036,4040690⟩,
  ⟨3774945,4040604⟩,
  ⟨3774854,4040519⟩,
  ⟨3774763,4040434⟩,
  ⟨3774673,4040348⟩,
  ⟨3774582,4040263⟩,
  ⟨3774491,4040178⟩,
  ⟨3774401,4040093⟩
]

theorem screenA198400Block05472_05504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05472 screenA198400Boundary05504 screenA198400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5472 screenA198400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05504_05536 : List CellEndpoint := [
  ⟨3774310,4040007⟩,
  ⟨3774219,4039922⟩,
  ⟨3774129,4039837⟩,
  ⟨3774038,4039752⟩,
  ⟨3773947,4039667⟩,
  ⟨3773857,4039582⟩,
  ⟨3773766,4039496⟩,
  ⟨3773676,4039411⟩,
  ⟨3773585,4039326⟩,
  ⟨3773494,4039241⟩,
  ⟨3773404,4039156⟩,
  ⟨3773313,4039071⟩,
  ⟨3773223,4038986⟩,
  ⟨3773132,4038901⟩,
  ⟨3773042,4038816⟩,
  ⟨3772952,4038731⟩,
  ⟨3772861,4038646⟩,
  ⟨3772771,4038561⟩,
  ⟨3772680,4038476⟩,
  ⟨3772590,4038391⟩,
  ⟨3772499,4038306⟩,
  ⟨3772409,4038221⟩,
  ⟨3772319,4038136⟩,
  ⟨3772228,4038051⟩,
  ⟨3772138,4037966⟩,
  ⟨3772048,4037881⟩,
  ⟨3771957,4037796⟩,
  ⟨3771867,4037711⟩,
  ⟨3771777,4037627⟩,
  ⟨3771687,4037542⟩,
  ⟨3771596,4037457⟩,
  ⟨3771506,4037372⟩
]

theorem screenA198400Block05504_05536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05504 screenA198400Boundary05536 screenA198400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5504 screenA198400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05536_05568 : List CellEndpoint := [
  ⟨3771416,4037287⟩,
  ⟨3771326,4037203⟩,
  ⟨3771236,4037118⟩,
  ⟨3771145,4037033⟩,
  ⟨3771055,4036948⟩,
  ⟨3770965,4036864⟩,
  ⟨3770875,4036779⟩,
  ⟨3770785,4036694⟩,
  ⟨3770695,4036610⟩,
  ⟨3770605,4036525⟩,
  ⟨3770515,4036440⟩,
  ⟨3770424,4036356⟩,
  ⟨3770334,4036271⟩,
  ⟨3770244,4036186⟩,
  ⟨3770154,4036102⟩,
  ⟨3770064,4036017⟩,
  ⟨3769974,4035933⟩,
  ⟨3769884,4035848⟩,
  ⟨3769794,4035764⟩,
  ⟨3769704,4035679⟩,
  ⟨3769615,4035594⟩,
  ⟨3769525,4035510⟩,
  ⟨3769435,4035425⟩,
  ⟨3769345,4035341⟩,
  ⟨3769255,4035257⟩,
  ⟨3769165,4035172⟩,
  ⟨3769075,4035088⟩,
  ⟨3768985,4035003⟩,
  ⟨3768896,4034919⟩,
  ⟨3768806,4034834⟩,
  ⟨3768716,4034750⟩,
  ⟨3768626,4034666⟩
]

theorem screenA198400Block05536_05568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05536 screenA198400Boundary05568 screenA198400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5536 screenA198400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05568_05600 : List CellEndpoint := [
  ⟨3768536,4034581⟩,
  ⟨3768447,4034497⟩,
  ⟨3768357,4034413⟩,
  ⟨3768267,4034328⟩,
  ⟨3768178,4034244⟩,
  ⟨3768088,4034160⟩,
  ⟨3767998,4034075⟩,
  ⟨3767909,4033991⟩,
  ⟨3767819,4033907⟩,
  ⟨3767729,4033823⟩,
  ⟨3767640,4033739⟩,
  ⟨3767550,4033654⟩,
  ⟨3767460,4033570⟩,
  ⟨3767371,4033486⟩,
  ⟨3767281,4033402⟩,
  ⟨3767192,4033318⟩,
  ⟨3767102,4033234⟩,
  ⟨3767013,4033149⟩,
  ⟨3766923,4033065⟩,
  ⟨3766834,4032981⟩,
  ⟨3766744,4032897⟩,
  ⟨3766655,4032813⟩,
  ⟨3766565,4032729⟩,
  ⟨3766476,4032645⟩,
  ⟨3766386,4032561⟩,
  ⟨3766297,4032477⟩,
  ⟨3766208,4032393⟩,
  ⟨3766118,4032309⟩,
  ⟨3766029,4032225⟩,
  ⟨3765940,4032141⟩,
  ⟨3765850,4032057⟩,
  ⟨3765761,4031973⟩
]

theorem screenA198400Block05568_05600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05568 screenA198400Boundary05600 screenA198400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5568 screenA198400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05600_05632 : List CellEndpoint := [
  ⟨3765672,4031889⟩,
  ⟨3765582,4031805⟩,
  ⟨3765493,4031721⟩,
  ⟨3765404,4031637⟩,
  ⟨3765314,4031554⟩,
  ⟨3765225,4031470⟩,
  ⟨3765136,4031386⟩,
  ⟨3765047,4031302⟩,
  ⟨3764957,4031218⟩,
  ⟨3764868,4031134⟩,
  ⟨3764779,4031051⟩,
  ⟨3764690,4030967⟩,
  ⟨3764601,4030883⟩,
  ⟨3764512,4030799⟩,
  ⟨3764423,4030716⟩,
  ⟨3764333,4030632⟩,
  ⟨3764244,4030548⟩,
  ⟨3764155,4030465⟩,
  ⟨3764066,4030381⟩,
  ⟨3763977,4030297⟩,
  ⟨3763888,4030214⟩,
  ⟨3763799,4030130⟩,
  ⟨3763710,4030046⟩,
  ⟨3763621,4029963⟩,
  ⟨3763532,4029879⟩,
  ⟨3763443,4029795⟩,
  ⟨3763354,4029712⟩,
  ⟨3763265,4029628⟩,
  ⟨3763176,4029545⟩,
  ⟨3763087,4029461⟩,
  ⟨3762999,4029378⟩,
  ⟨3762910,4029294⟩
]

theorem screenA198400Block05600_05632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05600 screenA198400Boundary05632 screenA198400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5600 screenA198400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05120_05184 : List CellEndpoint := screenA198400Rows05120_05152++screenA198400Rows05152_05184
theorem screenA198400Block05120_05184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary05184 screenA198400Rows05120_05184 :=
  screenA198400Block05120_05152.append screenA198400Block05152_05184

def screenA198400Rows05184_05248 : List CellEndpoint := screenA198400Rows05184_05216++screenA198400Rows05216_05248
theorem screenA198400Block05184_05248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05184 screenA198400Boundary05248 screenA198400Rows05184_05248 :=
  screenA198400Block05184_05216.append screenA198400Block05216_05248

def screenA198400Rows05120_05248 : List CellEndpoint := screenA198400Rows05120_05184++screenA198400Rows05184_05248
theorem screenA198400Block05120_05248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary05248 screenA198400Rows05120_05248 :=
  screenA198400Block05120_05184.append screenA198400Block05184_05248

def screenA198400Rows05248_05312 : List CellEndpoint := screenA198400Rows05248_05280++screenA198400Rows05280_05312
theorem screenA198400Block05248_05312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05248 screenA198400Boundary05312 screenA198400Rows05248_05312 :=
  screenA198400Block05248_05280.append screenA198400Block05280_05312

def screenA198400Rows05312_05376 : List CellEndpoint := screenA198400Rows05312_05344++screenA198400Rows05344_05376
theorem screenA198400Block05312_05376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05312 screenA198400Boundary05376 screenA198400Rows05312_05376 :=
  screenA198400Block05312_05344.append screenA198400Block05344_05376

def screenA198400Rows05248_05376 : List CellEndpoint := screenA198400Rows05248_05312++screenA198400Rows05312_05376
theorem screenA198400Block05248_05376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05248 screenA198400Boundary05376 screenA198400Rows05248_05376 :=
  screenA198400Block05248_05312.append screenA198400Block05312_05376

def screenA198400Rows05120_05376 : List CellEndpoint := screenA198400Rows05120_05248++screenA198400Rows05248_05376
theorem screenA198400Block05120_05376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary05376 screenA198400Rows05120_05376 :=
  screenA198400Block05120_05248.append screenA198400Block05248_05376

def screenA198400Rows05376_05440 : List CellEndpoint := screenA198400Rows05376_05408++screenA198400Rows05408_05440
theorem screenA198400Block05376_05440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05376 screenA198400Boundary05440 screenA198400Rows05376_05440 :=
  screenA198400Block05376_05408.append screenA198400Block05408_05440

def screenA198400Rows05440_05504 : List CellEndpoint := screenA198400Rows05440_05472++screenA198400Rows05472_05504
theorem screenA198400Block05440_05504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05440 screenA198400Boundary05504 screenA198400Rows05440_05504 :=
  screenA198400Block05440_05472.append screenA198400Block05472_05504

def screenA198400Rows05376_05504 : List CellEndpoint := screenA198400Rows05376_05440++screenA198400Rows05440_05504
theorem screenA198400Block05376_05504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05376 screenA198400Boundary05504 screenA198400Rows05376_05504 :=
  screenA198400Block05376_05440.append screenA198400Block05440_05504

def screenA198400Rows05504_05568 : List CellEndpoint := screenA198400Rows05504_05536++screenA198400Rows05536_05568
theorem screenA198400Block05504_05568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05504 screenA198400Boundary05568 screenA198400Rows05504_05568 :=
  screenA198400Block05504_05536.append screenA198400Block05536_05568

def screenA198400Rows05568_05632 : List CellEndpoint := screenA198400Rows05568_05600++screenA198400Rows05600_05632
theorem screenA198400Block05568_05632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05568 screenA198400Boundary05632 screenA198400Rows05568_05632 :=
  screenA198400Block05568_05600.append screenA198400Block05600_05632

def screenA198400Rows05504_05632 : List CellEndpoint := screenA198400Rows05504_05568++screenA198400Rows05568_05632
theorem screenA198400Block05504_05632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05504 screenA198400Boundary05632 screenA198400Rows05504_05632 :=
  screenA198400Block05504_05568.append screenA198400Block05568_05632

def screenA198400Rows05376_05632 : List CellEndpoint := screenA198400Rows05376_05504++screenA198400Rows05504_05632
theorem screenA198400Block05376_05632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05376 screenA198400Boundary05632 screenA198400Rows05376_05632 :=
  screenA198400Block05376_05504.append screenA198400Block05504_05632

def screenA198400Rows05120_05632 : List CellEndpoint := screenA198400Rows05120_05376++screenA198400Rows05376_05632
theorem screenA198400Block05120_05632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary05632 screenA198400Rows05120_05632 :=
  screenA198400Block05120_05376.append screenA198400Block05376_05632

end V8.RealModel.ScreenGrid
