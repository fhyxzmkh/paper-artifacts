import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows11776_11808 : List CellEndpoint := [
  ⟨3562646,3844584⟩,
  ⟨3562600,3844543⟩,
  ⟨3562554,3844501⟩,
  ⟨3562508,3844459⟩,
  ⟨3562463,3844418⟩,
  ⟨3562417,3844376⟩,
  ⟨3562371,3844334⟩,
  ⟨3562325,3844293⟩,
  ⟨3562280,3844251⟩,
  ⟨3562234,3844210⟩,
  ⟨3562188,3844168⟩,
  ⟨3562142,3844126⟩,
  ⟨3562097,3844085⟩,
  ⟨3562051,3844043⟩,
  ⟨3562005,3844001⟩,
  ⟨3561960,3843960⟩,
  ⟨3561914,3843918⟩,
  ⟨3561868,3843877⟩,
  ⟨3561822,3843835⟩,
  ⟨3561777,3843793⟩,
  ⟨3561731,3843752⟩,
  ⟨3561685,3843710⟩,
  ⟨3561640,3843669⟩,
  ⟨3561594,3843627⟩,
  ⟨3561548,3843586⟩,
  ⟨3561503,3843544⟩,
  ⟨3561457,3843502⟩,
  ⟨3561411,3843461⟩,
  ⟨3561366,3843419⟩,
  ⟨3561320,3843378⟩,
  ⟨3561274,3843336⟩,
  ⟨3561229,3843295⟩
]

theorem screenA387000Block11776_11808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11776 screenA387000Boundary11808 screenA387000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11776 screenA387000Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11808_11840 : List CellEndpoint := [
  ⟨3561183,3843253⟩,
  ⟨3561137,3843211⟩,
  ⟨3561092,3843170⟩,
  ⟨3561046,3843128⟩,
  ⟨3561000,3843087⟩,
  ⟨3560955,3843045⟩,
  ⟨3560909,3843004⟩,
  ⟨3560863,3842962⟩,
  ⟨3560818,3842921⟩,
  ⟨3560772,3842879⟩,
  ⟨3560726,3842838⟩,
  ⟨3560681,3842796⟩,
  ⟨3560635,3842755⟩,
  ⟨3560590,3842713⟩,
  ⟨3560544,3842672⟩,
  ⟨3560498,3842630⟩,
  ⟨3560453,3842589⟩,
  ⟨3560407,3842547⟩,
  ⟨3560361,3842506⟩,
  ⟨3560316,3842464⟩,
  ⟨3560270,3842423⟩,
  ⟨3560225,3842381⟩,
  ⟨3560179,3842340⟩,
  ⟨3560133,3842298⟩,
  ⟨3560088,3842257⟩,
  ⟨3560042,3842215⟩,
  ⟨3559997,3842174⟩,
  ⟨3559951,3842132⟩,
  ⟨3559906,3842091⟩,
  ⟨3559860,3842049⟩,
  ⟨3559814,3842008⟩,
  ⟨3559769,3841966⟩
]

theorem screenA387000Block11808_11840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11808 screenA387000Boundary11840 screenA387000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11808 screenA387000Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11840_11872 : List CellEndpoint := [
  ⟨3559723,3841925⟩,
  ⟨3559678,3841884⟩,
  ⟨3559632,3841842⟩,
  ⟨3559587,3841801⟩,
  ⟨3559541,3841759⟩,
  ⟨3559495,3841718⟩,
  ⟨3559450,3841676⟩,
  ⟨3559404,3841635⟩,
  ⟨3559359,3841594⟩,
  ⟨3559313,3841552⟩,
  ⟨3559268,3841511⟩,
  ⟨3559222,3841469⟩,
  ⟨3559177,3841428⟩,
  ⟨3559131,3841386⟩,
  ⟨3559086,3841345⟩,
  ⟨3559040,3841304⟩,
  ⟨3558994,3841262⟩,
  ⟨3558949,3841221⟩,
  ⟨3558903,3841179⟩,
  ⟨3558858,3841138⟩,
  ⟨3558812,3841097⟩,
  ⟨3558767,3841055⟩,
  ⟨3558721,3841014⟩,
  ⟨3558676,3840972⟩,
  ⟨3558630,3840931⟩,
  ⟨3558585,3840890⟩,
  ⟨3558539,3840848⟩,
  ⟨3558494,3840807⟩,
  ⟨3558448,3840766⟩,
  ⟨3558403,3840724⟩,
  ⟨3558357,3840683⟩,
  ⟨3558312,3840642⟩
]

theorem screenA387000Block11840_11872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11840 screenA387000Boundary11872 screenA387000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11840 screenA387000Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11872_11904 : List CellEndpoint := [
  ⟨3558266,3840600⟩,
  ⟨3558221,3840559⟩,
  ⟨3558176,3840517⟩,
  ⟨3558130,3840476⟩,
  ⟨3558085,3840435⟩,
  ⟨3558039,3840393⟩,
  ⟨3557994,3840352⟩,
  ⟨3557948,3840311⟩,
  ⟨3557903,3840269⟩,
  ⟨3557857,3840228⟩,
  ⟨3557812,3840187⟩,
  ⟨3557766,3840145⟩,
  ⟨3557721,3840104⟩,
  ⟨3557676,3840063⟩,
  ⟨3557630,3840022⟩,
  ⟨3557585,3839980⟩,
  ⟨3557539,3839939⟩,
  ⟨3557494,3839898⟩,
  ⟨3557448,3839856⟩,
  ⟨3557403,3839815⟩,
  ⟨3557358,3839774⟩,
  ⟨3557312,3839732⟩,
  ⟨3557267,3839691⟩,
  ⟨3557221,3839650⟩,
  ⟨3557176,3839609⟩,
  ⟨3557131,3839567⟩,
  ⟨3557085,3839526⟩,
  ⟨3557040,3839485⟩,
  ⟨3556994,3839444⟩,
  ⟨3556949,3839402⟩,
  ⟨3556904,3839361⟩,
  ⟨3556858,3839320⟩
]

theorem screenA387000Block11872_11904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11872 screenA387000Boundary11904 screenA387000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11872 screenA387000Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11904_11936 : List CellEndpoint := [
  ⟨3556813,3839278⟩,
  ⟨3556768,3839237⟩,
  ⟨3556722,3839196⟩,
  ⟨3556677,3839155⟩,
  ⟨3556631,3839113⟩,
  ⟨3556586,3839072⟩,
  ⟨3556541,3839031⟩,
  ⟨3556495,3838990⟩,
  ⟨3556450,3838949⟩,
  ⟨3556405,3838907⟩,
  ⟨3556359,3838866⟩,
  ⟨3556314,3838825⟩,
  ⟨3556269,3838784⟩,
  ⟨3556223,3838742⟩,
  ⟨3556178,3838701⟩,
  ⟨3556133,3838660⟩,
  ⟨3556087,3838619⟩,
  ⟨3556042,3838578⟩,
  ⟨3555997,3838536⟩,
  ⟨3555951,3838495⟩,
  ⟨3555906,3838454⟩,
  ⟨3555861,3838413⟩,
  ⟨3555815,3838372⟩,
  ⟨3555770,3838330⟩,
  ⟨3555725,3838289⟩,
  ⟨3555679,3838248⟩,
  ⟨3555634,3838207⟩,
  ⟨3555589,3838166⟩,
  ⟨3555544,3838125⟩,
  ⟨3555498,3838083⟩,
  ⟨3555453,3838042⟩,
  ⟨3555408,3838001⟩
]

theorem screenA387000Block11904_11936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11904 screenA387000Boundary11936 screenA387000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11904 screenA387000Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11936_11968 : List CellEndpoint := [
  ⟨3555362,3837960⟩,
  ⟨3555317,3837919⟩,
  ⟨3555272,3837878⟩,
  ⟨3555227,3837836⟩,
  ⟨3555181,3837795⟩,
  ⟨3555136,3837754⟩,
  ⟨3555091,3837713⟩,
  ⟨3555046,3837672⟩,
  ⟨3555000,3837631⟩,
  ⟨3554955,3837590⟩,
  ⟨3554910,3837549⟩,
  ⟨3554865,3837507⟩,
  ⟨3554819,3837466⟩,
  ⟨3554774,3837425⟩,
  ⟨3554729,3837384⟩,
  ⟨3554684,3837343⟩,
  ⟨3554638,3837302⟩,
  ⟨3554593,3837261⟩,
  ⟨3554548,3837220⟩,
  ⟨3554503,3837179⟩,
  ⟨3554458,3837137⟩,
  ⟨3554412,3837096⟩,
  ⟨3554367,3837055⟩,
  ⟨3554322,3837014⟩,
  ⟨3554277,3836973⟩,
  ⟨3554232,3836932⟩,
  ⟨3554186,3836891⟩,
  ⟨3554141,3836850⟩,
  ⟨3554096,3836809⟩,
  ⟨3554051,3836768⟩,
  ⟨3554006,3836727⟩,
  ⟨3553960,3836686⟩
]

theorem screenA387000Block11936_11968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11936 screenA387000Boundary11968 screenA387000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11936 screenA387000Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11968_12000 : List CellEndpoint := [
  ⟨3553915,3836644⟩,
  ⟨3553870,3836603⟩,
  ⟨3553825,3836562⟩,
  ⟨3553780,3836521⟩,
  ⟨3553735,3836480⟩,
  ⟨3553689,3836439⟩,
  ⟨3553644,3836398⟩,
  ⟨3553599,3836357⟩,
  ⟨3553554,3836316⟩,
  ⟨3553509,3836275⟩,
  ⟨3553464,3836234⟩,
  ⟨3553418,3836193⟩,
  ⟨3553373,3836152⟩,
  ⟨3553328,3836111⟩,
  ⟨3553283,3836070⟩,
  ⟨3553238,3836029⟩,
  ⟨3553193,3835988⟩,
  ⟨3553148,3835947⟩,
  ⟨3553102,3835906⟩,
  ⟨3553057,3835865⟩,
  ⟨3553012,3835824⟩,
  ⟨3552967,3835783⟩,
  ⟨3552922,3835742⟩,
  ⟨3552877,3835701⟩,
  ⟨3552832,3835660⟩,
  ⟨3552787,3835619⟩,
  ⟨3552741,3835578⟩,
  ⟨3552696,3835537⟩,
  ⟨3552651,3835496⟩,
  ⟨3552606,3835455⟩,
  ⟨3552561,3835414⟩,
  ⟨3552516,3835373⟩
]

theorem screenA387000Block11968_12000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11968 screenA387000Boundary12000 screenA387000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 11968 screenA387000Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12000_12032 : List CellEndpoint := [
  ⟨3552471,3835332⟩,
  ⟨3552426,3835291⟩,
  ⟨3552381,3835250⟩,
  ⟨3552336,3835209⟩,
  ⟨3552291,3835168⟩,
  ⟨3552245,3835127⟩,
  ⟨3552200,3835086⟩,
  ⟨3552155,3835046⟩,
  ⟨3552110,3835005⟩,
  ⟨3552065,3834964⟩,
  ⟨3552020,3834923⟩,
  ⟨3551975,3834882⟩,
  ⟨3551930,3834841⟩,
  ⟨3551885,3834800⟩,
  ⟨3551840,3834759⟩,
  ⟨3551795,3834718⟩,
  ⟨3551750,3834677⟩,
  ⟨3551705,3834636⟩,
  ⟨3551660,3834595⟩,
  ⟨3551615,3834554⟩,
  ⟨3551570,3834514⟩,
  ⟨3551525,3834473⟩,
  ⟨3551480,3834432⟩,
  ⟨3551435,3834391⟩,
  ⟨3551390,3834350⟩,
  ⟨3551345,3834309⟩,
  ⟨3551300,3834268⟩,
  ⟨3551255,3834227⟩,
  ⟨3551209,3834186⟩,
  ⟨3551164,3834146⟩,
  ⟨3551119,3834105⟩,
  ⟨3551074,3834064⟩
]

theorem screenA387000Block12000_12032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12000 screenA387000Boundary12032 screenA387000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12000 screenA387000Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12032_12064 : List CellEndpoint := [
  ⟨3551029,3834023⟩,
  ⟨3550985,3833982⟩,
  ⟨3550940,3833941⟩,
  ⟨3550895,3833900⟩,
  ⟨3550850,3833860⟩,
  ⟨3550805,3833819⟩,
  ⟨3550760,3833778⟩,
  ⟨3550715,3833737⟩,
  ⟨3550670,3833696⟩,
  ⟨3550625,3833655⟩,
  ⟨3550580,3833614⟩,
  ⟨3550535,3833574⟩,
  ⟨3550490,3833533⟩,
  ⟨3550445,3833492⟩,
  ⟨3550400,3833451⟩,
  ⟨3550355,3833410⟩,
  ⟨3550310,3833370⟩,
  ⟨3550265,3833329⟩,
  ⟨3550220,3833288⟩,
  ⟨3550175,3833247⟩,
  ⟨3550130,3833206⟩,
  ⟨3550085,3833165⟩,
  ⟨3550040,3833125⟩,
  ⟨3549995,3833084⟩,
  ⟨3549950,3833043⟩,
  ⟨3549906,3833002⟩,
  ⟨3549861,3832961⟩,
  ⟨3549816,3832921⟩,
  ⟨3549771,3832880⟩,
  ⟨3549726,3832839⟩,
  ⟨3549681,3832798⟩,
  ⟨3549636,3832758⟩
]

theorem screenA387000Block12032_12064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12032 screenA387000Boundary12064 screenA387000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12032 screenA387000Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12064_12096 : List CellEndpoint := [
  ⟨3549591,3832717⟩,
  ⟨3549546,3832676⟩,
  ⟨3549501,3832635⟩,
  ⟨3549456,3832595⟩,
  ⟨3549412,3832554⟩,
  ⟨3549367,3832513⟩,
  ⟨3549322,3832472⟩,
  ⟨3549277,3832432⟩,
  ⟨3549232,3832391⟩,
  ⟨3549187,3832350⟩,
  ⟨3549142,3832309⟩,
  ⟨3549097,3832269⟩,
  ⟨3549053,3832228⟩,
  ⟨3549008,3832187⟩,
  ⟨3548963,3832146⟩,
  ⟨3548918,3832106⟩,
  ⟨3548873,3832065⟩,
  ⟨3548828,3832024⟩,
  ⟨3548783,3831983⟩,
  ⟨3548739,3831943⟩,
  ⟨3548694,3831902⟩,
  ⟨3548649,3831861⟩,
  ⟨3548604,3831821⟩,
  ⟨3548559,3831780⟩,
  ⟨3548514,3831739⟩,
  ⟨3548470,3831699⟩,
  ⟨3548425,3831658⟩,
  ⟨3548380,3831617⟩,
  ⟨3548335,3831576⟩,
  ⟨3548290,3831536⟩,
  ⟨3548246,3831495⟩,
  ⟨3548201,3831454⟩
]

theorem screenA387000Block12064_12096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12064 screenA387000Boundary12096 screenA387000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12064 screenA387000Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12096_12128 : List CellEndpoint := [
  ⟨3548156,3831414⟩,
  ⟨3548111,3831373⟩,
  ⟨3548066,3831332⟩,
  ⟨3548022,3831292⟩,
  ⟨3547977,3831251⟩,
  ⟨3547932,3831210⟩,
  ⟨3547887,3831170⟩,
  ⟨3547842,3831129⟩,
  ⟨3547798,3831088⟩,
  ⟨3547753,3831048⟩,
  ⟨3547708,3831007⟩,
  ⟨3547663,3830967⟩,
  ⟨3547619,3830926⟩,
  ⟨3547574,3830885⟩,
  ⟨3547529,3830845⟩,
  ⟨3547484,3830804⟩,
  ⟨3547440,3830763⟩,
  ⟨3547395,3830723⟩,
  ⟨3547350,3830682⟩,
  ⟨3547305,3830641⟩,
  ⟨3547261,3830601⟩,
  ⟨3547216,3830560⟩,
  ⟨3547171,3830520⟩,
  ⟨3547126,3830479⟩,
  ⟨3547082,3830438⟩,
  ⟨3547037,3830398⟩,
  ⟨3546992,3830357⟩,
  ⟨3546947,3830317⟩,
  ⟨3546903,3830276⟩,
  ⟨3546858,3830235⟩,
  ⟨3546813,3830195⟩,
  ⟨3546768,3830154⟩
]

theorem screenA387000Block12096_12128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12096 screenA387000Boundary12128 screenA387000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12096 screenA387000Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12128_12160 : List CellEndpoint := [
  ⟨3546724,3830114⟩,
  ⟨3546679,3830073⟩,
  ⟨3546634,3830033⟩,
  ⟨3546590,3829992⟩,
  ⟨3546545,3829951⟩,
  ⟨3546500,3829911⟩,
  ⟨3546456,3829870⟩,
  ⟨3546411,3829830⟩,
  ⟨3546366,3829789⟩,
  ⟨3546321,3829749⟩,
  ⟨3546277,3829708⟩,
  ⟨3546232,3829668⟩,
  ⟨3546187,3829627⟩,
  ⟨3546143,3829586⟩,
  ⟨3546098,3829546⟩,
  ⟨3546053,3829505⟩,
  ⟨3546009,3829465⟩,
  ⟨3545964,3829424⟩,
  ⟨3545919,3829384⟩,
  ⟨3545875,3829343⟩,
  ⟨3545830,3829303⟩,
  ⟨3545785,3829262⟩,
  ⟨3545741,3829222⟩,
  ⟨3545696,3829181⟩,
  ⟨3545651,3829141⟩,
  ⟨3545607,3829100⟩,
  ⟨3545562,3829060⟩,
  ⟨3545517,3829019⟩,
  ⟨3545473,3828979⟩,
  ⟨3545428,3828938⟩,
  ⟨3545384,3828898⟩,
  ⟨3545339,3828857⟩
]

theorem screenA387000Block12128_12160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12128 screenA387000Boundary12160 screenA387000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12128 screenA387000Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12160_12192 : List CellEndpoint := [
  ⟨3545294,3828817⟩,
  ⟨3545250,3828776⟩,
  ⟨3545205,3828736⟩,
  ⟨3545160,3828695⟩,
  ⟨3545116,3828655⟩,
  ⟨3545071,3828614⟩,
  ⟨3545027,3828574⟩,
  ⟨3544982,3828533⟩,
  ⟨3544937,3828493⟩,
  ⟨3544893,3828452⟩,
  ⟨3544848,3828412⟩,
  ⟨3544804,3828372⟩,
  ⟨3544759,3828331⟩,
  ⟨3544714,3828291⟩,
  ⟨3544670,3828250⟩,
  ⟨3544625,3828210⟩,
  ⟨3544581,3828169⟩,
  ⟨3544536,3828129⟩,
  ⟨3544492,3828088⟩,
  ⟨3544447,3828048⟩,
  ⟨3544402,3828008⟩,
  ⟨3544358,3827967⟩,
  ⟨3544313,3827927⟩,
  ⟨3544269,3827886⟩,
  ⟨3544224,3827846⟩,
  ⟨3544180,3827806⟩,
  ⟨3544135,3827765⟩,
  ⟨3544091,3827725⟩,
  ⟨3544046,3827684⟩,
  ⟨3544001,3827644⟩,
  ⟨3543957,3827604⟩,
  ⟨3543912,3827563⟩
]

theorem screenA387000Block12160_12192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12160 screenA387000Boundary12192 screenA387000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12160 screenA387000Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12192_12224 : List CellEndpoint := [
  ⟨3543868,3827523⟩,
  ⟨3543823,3827482⟩,
  ⟨3543779,3827442⟩,
  ⟨3543734,3827402⟩,
  ⟨3543690,3827361⟩,
  ⟨3543645,3827321⟩,
  ⟨3543601,3827280⟩,
  ⟨3543556,3827240⟩,
  ⟨3543512,3827200⟩,
  ⟨3543467,3827159⟩,
  ⟨3543423,3827119⟩,
  ⟨3543378,3827079⟩,
  ⟨3543334,3827038⟩,
  ⟨3543289,3826998⟩,
  ⟨3543245,3826958⟩,
  ⟨3543200,3826917⟩,
  ⟨3543156,3826877⟩,
  ⟨3543111,3826837⟩,
  ⟨3543067,3826796⟩,
  ⟨3543022,3826756⟩,
  ⟨3542978,3826716⟩,
  ⟨3542933,3826675⟩,
  ⟨3542889,3826635⟩,
  ⟨3542845,3826595⟩,
  ⟨3542800,3826554⟩,
  ⟨3542756,3826514⟩,
  ⟨3542711,3826474⟩,
  ⟨3542667,3826433⟩,
  ⟨3542622,3826393⟩,
  ⟨3542578,3826353⟩,
  ⟨3542533,3826312⟩,
  ⟨3542489,3826272⟩
]

theorem screenA387000Block12192_12224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12192 screenA387000Boundary12224 screenA387000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12192 screenA387000Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12224_12256 : List CellEndpoint := [
  ⟨3542445,3826232⟩,
  ⟨3542400,3826191⟩,
  ⟨3542356,3826151⟩,
  ⟨3542311,3826111⟩,
  ⟨3542267,3826071⟩,
  ⟨3542222,3826030⟩,
  ⟨3542178,3825990⟩,
  ⟨3542134,3825950⟩,
  ⟨3542089,3825909⟩,
  ⟨3542045,3825869⟩,
  ⟨3542000,3825829⟩,
  ⟨3541956,3825789⟩,
  ⟨3541912,3825748⟩,
  ⟨3541867,3825708⟩,
  ⟨3541823,3825668⟩,
  ⟨3541778,3825628⟩,
  ⟨3541734,3825587⟩,
  ⟨3541690,3825547⟩,
  ⟨3541645,3825507⟩,
  ⟨3541601,3825467⟩,
  ⟨3541556,3825426⟩,
  ⟨3541512,3825386⟩,
  ⟨3541468,3825346⟩,
  ⟨3541423,3825306⟩,
  ⟨3541379,3825265⟩,
  ⟨3541335,3825225⟩,
  ⟨3541290,3825185⟩,
  ⟨3541246,3825145⟩,
  ⟨3541202,3825105⟩,
  ⟨3541157,3825064⟩,
  ⟨3541113,3825024⟩,
  ⟨3541068,3824984⟩
]

theorem screenA387000Block12224_12256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12224 screenA387000Boundary12256 screenA387000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12224 screenA387000Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows12256_12288 : List CellEndpoint := [
  ⟨3541024,3824944⟩,
  ⟨3540980,3824904⟩,
  ⟨3540935,3824863⟩,
  ⟨3540891,3824823⟩,
  ⟨3540847,3824783⟩,
  ⟨3540802,3824743⟩,
  ⟨3540758,3824703⟩,
  ⟨3540714,3824662⟩,
  ⟨3540669,3824622⟩,
  ⟨3540625,3824582⟩,
  ⟨3540581,3824542⟩,
  ⟨3540536,3824502⟩,
  ⟨3540492,3824462⟩,
  ⟨3540448,3824421⟩,
  ⟨3540403,3824381⟩,
  ⟨3540359,3824341⟩,
  ⟨3540315,3824301⟩,
  ⟨3540271,3824261⟩,
  ⟨3540226,3824221⟩,
  ⟨3540182,3824180⟩,
  ⟨3540138,3824140⟩,
  ⟨3540093,3824100⟩,
  ⟨3540049,3824060⟩,
  ⟨3540005,3824020⟩,
  ⟨3539961,3823980⟩,
  ⟨3539916,3823940⟩,
  ⟨3539872,3823899⟩,
  ⟨3539828,3823859⟩,
  ⟨3539783,3823819⟩,
  ⟨3539739,3823779⟩,
  ⟨3539695,3823739⟩,
  ⟨3539651,3823699⟩
]

theorem screenA387000Block12256_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12256 screenA387000Boundary12288 screenA387000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 12256 screenA387000Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows11776_11840 : List CellEndpoint := screenA387000Rows11776_11808++screenA387000Rows11808_11840
theorem screenA387000Block11776_11840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11776 screenA387000Boundary11840 screenA387000Rows11776_11840 :=
  screenA387000Block11776_11808.append screenA387000Block11808_11840

def screenA387000Rows11840_11904 : List CellEndpoint := screenA387000Rows11840_11872++screenA387000Rows11872_11904
theorem screenA387000Block11840_11904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11840 screenA387000Boundary11904 screenA387000Rows11840_11904 :=
  screenA387000Block11840_11872.append screenA387000Block11872_11904

def screenA387000Rows11776_11904 : List CellEndpoint := screenA387000Rows11776_11840++screenA387000Rows11840_11904
theorem screenA387000Block11776_11904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11776 screenA387000Boundary11904 screenA387000Rows11776_11904 :=
  screenA387000Block11776_11840.append screenA387000Block11840_11904

def screenA387000Rows11904_11968 : List CellEndpoint := screenA387000Rows11904_11936++screenA387000Rows11936_11968
theorem screenA387000Block11904_11968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11904 screenA387000Boundary11968 screenA387000Rows11904_11968 :=
  screenA387000Block11904_11936.append screenA387000Block11936_11968

def screenA387000Rows11968_12032 : List CellEndpoint := screenA387000Rows11968_12000++screenA387000Rows12000_12032
theorem screenA387000Block11968_12032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11968 screenA387000Boundary12032 screenA387000Rows11968_12032 :=
  screenA387000Block11968_12000.append screenA387000Block12000_12032

def screenA387000Rows11904_12032 : List CellEndpoint := screenA387000Rows11904_11968++screenA387000Rows11968_12032
theorem screenA387000Block11904_12032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11904 screenA387000Boundary12032 screenA387000Rows11904_12032 :=
  screenA387000Block11904_11968.append screenA387000Block11968_12032

def screenA387000Rows11776_12032 : List CellEndpoint := screenA387000Rows11776_11904++screenA387000Rows11904_12032
theorem screenA387000Block11776_12032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11776 screenA387000Boundary12032 screenA387000Rows11776_12032 :=
  screenA387000Block11776_11904.append screenA387000Block11904_12032

def screenA387000Rows12032_12096 : List CellEndpoint := screenA387000Rows12032_12064++screenA387000Rows12064_12096
theorem screenA387000Block12032_12096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12032 screenA387000Boundary12096 screenA387000Rows12032_12096 :=
  screenA387000Block12032_12064.append screenA387000Block12064_12096

def screenA387000Rows12096_12160 : List CellEndpoint := screenA387000Rows12096_12128++screenA387000Rows12128_12160
theorem screenA387000Block12096_12160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12096 screenA387000Boundary12160 screenA387000Rows12096_12160 :=
  screenA387000Block12096_12128.append screenA387000Block12128_12160

def screenA387000Rows12032_12160 : List CellEndpoint := screenA387000Rows12032_12096++screenA387000Rows12096_12160
theorem screenA387000Block12032_12160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12032 screenA387000Boundary12160 screenA387000Rows12032_12160 :=
  screenA387000Block12032_12096.append screenA387000Block12096_12160

def screenA387000Rows12160_12224 : List CellEndpoint := screenA387000Rows12160_12192++screenA387000Rows12192_12224
theorem screenA387000Block12160_12224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12160 screenA387000Boundary12224 screenA387000Rows12160_12224 :=
  screenA387000Block12160_12192.append screenA387000Block12192_12224

def screenA387000Rows12224_12288 : List CellEndpoint := screenA387000Rows12224_12256++screenA387000Rows12256_12288
theorem screenA387000Block12224_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12224 screenA387000Boundary12288 screenA387000Rows12224_12288 :=
  screenA387000Block12224_12256.append screenA387000Block12256_12288

def screenA387000Rows12160_12288 : List CellEndpoint := screenA387000Rows12160_12224++screenA387000Rows12224_12288
theorem screenA387000Block12160_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12160 screenA387000Boundary12288 screenA387000Rows12160_12288 :=
  screenA387000Block12160_12224.append screenA387000Block12224_12288

def screenA387000Rows12032_12288 : List CellEndpoint := screenA387000Rows12032_12160++screenA387000Rows12160_12288
theorem screenA387000Block12032_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12032 screenA387000Boundary12288 screenA387000Rows12032_12288 :=
  screenA387000Block12032_12160.append screenA387000Block12160_12288

def screenA387000Rows11776_12288 : List CellEndpoint := screenA387000Rows11776_12032++screenA387000Rows12032_12288
theorem screenA387000Block11776_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11776 screenA387000Boundary12288 screenA387000Rows11776_12288 :=
  screenA387000Block11776_12032.append screenA387000Block12032_12288

end V8.RealModel.ScreenGrid
