import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows06656_06688 : List CellEndpoint := [
  ⟨3525425,3806939⟩,
  ⟨3525345,3806865⟩,
  ⟨3525265,3806790⟩,
  ⟨3525185,3806716⟩,
  ⟨3525106,3806642⟩,
  ⟨3525026,3806567⟩,
  ⟨3524946,3806493⟩,
  ⟨3524866,3806419⟩,
  ⟨3524786,3806345⟩,
  ⟨3524706,3806270⟩,
  ⟨3524627,3806196⟩,
  ⟨3524547,3806122⟩,
  ⟨3524467,3806048⟩,
  ⟨3524387,3805973⟩,
  ⟨3524307,3805899⟩,
  ⟨3524228,3805825⟩,
  ⟨3524148,3805751⟩,
  ⟨3524068,3805677⟩,
  ⟨3523988,3805602⟩,
  ⟨3523909,3805528⟩,
  ⟨3523829,3805454⟩,
  ⟨3523749,3805380⟩,
  ⟨3523670,3805306⟩,
  ⟨3523590,3805232⟩,
  ⟨3523510,3805158⟩,
  ⟨3523431,3805084⟩,
  ⟨3523351,3805009⟩,
  ⟨3523271,3804935⟩,
  ⟨3523192,3804861⟩,
  ⟨3523112,3804787⟩,
  ⟨3523033,3804713⟩,
  ⟨3522953,3804639⟩
]

theorem screenA114500Block06656_06688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06656 screenA114500Boundary06688 screenA114500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6656 screenA114500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06688_06720 : List CellEndpoint := [
  ⟨3522873,3804565⟩,
  ⟨3522794,3804491⟩,
  ⟨3522714,3804417⟩,
  ⟨3522635,3804343⟩,
  ⟨3522555,3804269⟩,
  ⟨3522476,3804195⟩,
  ⟨3522396,3804121⟩,
  ⟨3522317,3804047⟩,
  ⟨3522237,3803973⟩,
  ⟨3522158,3803899⟩,
  ⟨3522078,3803825⟩,
  ⟨3521999,3803751⟩,
  ⟨3521919,3803678⟩,
  ⟨3521840,3803604⟩,
  ⟨3521760,3803530⟩,
  ⟨3521681,3803456⟩,
  ⟨3521601,3803382⟩,
  ⟨3521522,3803308⟩,
  ⟨3521443,3803234⟩,
  ⟨3521363,3803160⟩,
  ⟨3521284,3803087⟩,
  ⟨3521205,3803013⟩,
  ⟨3521125,3802939⟩,
  ⟨3521046,3802865⟩,
  ⟨3520967,3802791⟩,
  ⟨3520887,3802718⟩,
  ⟨3520808,3802644⟩,
  ⟨3520729,3802570⟩,
  ⟨3520649,3802496⟩,
  ⟨3520570,3802422⟩,
  ⟨3520491,3802349⟩,
  ⟨3520411,3802275⟩
]

theorem screenA114500Block06688_06720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06688 screenA114500Boundary06720 screenA114500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6688 screenA114500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06720_06752 : List CellEndpoint := [
  ⟨3520332,3802201⟩,
  ⟨3520253,3802128⟩,
  ⟨3520174,3802054⟩,
  ⟨3520094,3801980⟩,
  ⟨3520015,3801906⟩,
  ⟨3519936,3801833⟩,
  ⟨3519857,3801759⟩,
  ⟨3519778,3801686⟩,
  ⟨3519698,3801612⟩,
  ⟨3519619,3801538⟩,
  ⟨3519540,3801465⟩,
  ⟨3519461,3801391⟩,
  ⟨3519382,3801317⟩,
  ⟨3519303,3801244⟩,
  ⟨3519224,3801170⟩,
  ⟨3519144,3801097⟩,
  ⟨3519065,3801023⟩,
  ⟨3518986,3800950⟩,
  ⟨3518907,3800876⟩,
  ⟨3518828,3800802⟩,
  ⟨3518749,3800729⟩,
  ⟨3518670,3800655⟩,
  ⟨3518591,3800582⟩,
  ⟨3518512,3800508⟩,
  ⟨3518433,3800435⟩,
  ⟨3518354,3800361⟩,
  ⟨3518275,3800288⟩,
  ⟨3518196,3800214⟩,
  ⟨3518117,3800141⟩,
  ⟨3518038,3800068⟩,
  ⟨3517959,3799994⟩,
  ⟨3517880,3799921⟩
]

theorem screenA114500Block06720_06752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06720 screenA114500Boundary06752 screenA114500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6720 screenA114500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06752_06784 : List CellEndpoint := [
  ⟨3517801,3799847⟩,
  ⟨3517722,3799774⟩,
  ⟨3517643,3799701⟩,
  ⟨3517564,3799627⟩,
  ⟨3517485,3799554⟩,
  ⟨3517407,3799480⟩,
  ⟨3517328,3799407⟩,
  ⟨3517249,3799334⟩,
  ⟨3517170,3799260⟩,
  ⟨3517091,3799187⟩,
  ⟨3517012,3799114⟩,
  ⟨3516933,3799040⟩,
  ⟨3516854,3798967⟩,
  ⟨3516776,3798894⟩,
  ⟨3516697,3798821⟩,
  ⟨3516618,3798747⟩,
  ⟨3516539,3798674⟩,
  ⟨3516460,3798601⟩,
  ⟨3516382,3798528⟩,
  ⟨3516303,3798454⟩,
  ⟨3516224,3798381⟩,
  ⟨3516145,3798308⟩,
  ⟨3516067,3798235⟩,
  ⟨3515988,3798162⟩,
  ⟨3515909,3798088⟩,
  ⟨3515831,3798015⟩,
  ⟨3515752,3797942⟩,
  ⟨3515673,3797869⟩,
  ⟨3515595,3797796⟩,
  ⟨3515516,3797723⟩,
  ⟨3515437,3797649⟩,
  ⟨3515359,3797576⟩
]

theorem screenA114500Block06752_06784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06752 screenA114500Boundary06784 screenA114500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6752 screenA114500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06784_06816 : List CellEndpoint := [
  ⟨3515280,3797503⟩,
  ⟨3515201,3797430⟩,
  ⟨3515123,3797357⟩,
  ⟨3515044,3797284⟩,
  ⟨3514966,3797211⟩,
  ⟨3514887,3797138⟩,
  ⟨3514808,3797065⟩,
  ⟨3514730,3796992⟩,
  ⟨3514651,3796919⟩,
  ⟨3514573,3796846⟩,
  ⟨3514494,3796773⟩,
  ⟨3514416,3796700⟩,
  ⟨3514337,3796627⟩,
  ⟨3514259,3796554⟩,
  ⟨3514180,3796481⟩,
  ⟨3514102,3796408⟩,
  ⟨3514023,3796335⟩,
  ⟨3513945,3796262⟩,
  ⟨3513866,3796189⟩,
  ⟨3513788,3796116⟩,
  ⟨3513709,3796043⟩,
  ⟨3513631,3795970⟩,
  ⟨3513553,3795897⟩,
  ⟨3513474,3795824⟩,
  ⟨3513396,3795752⟩,
  ⟨3513317,3795679⟩,
  ⟨3513239,3795606⟩,
  ⟨3513161,3795533⟩,
  ⟨3513082,3795460⟩,
  ⟨3513004,3795387⟩,
  ⟨3512926,3795314⟩,
  ⟨3512847,3795242⟩
]

theorem screenA114500Block06784_06816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06784 screenA114500Boundary06816 screenA114500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6784 screenA114500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06816_06848 : List CellEndpoint := [
  ⟨3512769,3795169⟩,
  ⟨3512691,3795096⟩,
  ⟨3512612,3795023⟩,
  ⟨3512534,3794950⟩,
  ⟨3512456,3794878⟩,
  ⟨3512378,3794805⟩,
  ⟨3512299,3794732⟩,
  ⟨3512221,3794659⟩,
  ⟨3512143,3794587⟩,
  ⟨3512065,3794514⟩,
  ⟨3511986,3794441⟩,
  ⟨3511908,3794369⟩,
  ⟨3511830,3794296⟩,
  ⟨3511752,3794223⟩,
  ⟨3511674,3794151⟩,
  ⟨3511595,3794078⟩,
  ⟨3511517,3794005⟩,
  ⟨3511439,3793933⟩,
  ⟨3511361,3793860⟩,
  ⟨3511283,3793787⟩,
  ⟨3511205,3793715⟩,
  ⟨3511127,3793642⟩,
  ⟨3511049,3793570⟩,
  ⟨3510970,3793497⟩,
  ⟨3510892,3793424⟩,
  ⟨3510814,3793352⟩,
  ⟨3510736,3793279⟩,
  ⟨3510658,3793207⟩,
  ⟨3510580,3793134⟩,
  ⟨3510502,3793062⟩,
  ⟨3510424,3792989⟩,
  ⟨3510346,3792917⟩
]

theorem screenA114500Block06816_06848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06816 screenA114500Boundary06848 screenA114500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6816 screenA114500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06848_06880 : List CellEndpoint := [
  ⟨3510268,3792844⟩,
  ⟨3510190,3792772⟩,
  ⟨3510112,3792699⟩,
  ⟨3510034,3792627⟩,
  ⟨3509956,3792554⟩,
  ⟨3509878,3792482⟩,
  ⟨3509800,3792409⟩,
  ⟨3509722,3792337⟩,
  ⟨3509644,3792264⟩,
  ⟨3509566,3792192⟩,
  ⟨3509488,3792120⟩,
  ⟨3509411,3792047⟩,
  ⟨3509333,3791975⟩,
  ⟨3509255,3791902⟩,
  ⟨3509177,3791830⟩,
  ⟨3509099,3791758⟩,
  ⟨3509021,3791685⟩,
  ⟨3508943,3791613⟩,
  ⟨3508865,3791541⟩,
  ⟨3508788,3791468⟩,
  ⟨3508710,3791396⟩,
  ⟨3508632,3791324⟩,
  ⟨3508554,3791251⟩,
  ⟨3508476,3791179⟩,
  ⟨3508399,3791107⟩,
  ⟨3508321,3791035⟩,
  ⟨3508243,3790962⟩,
  ⟨3508165,3790890⟩,
  ⟨3508088,3790818⟩,
  ⟨3508010,3790746⟩,
  ⟨3507932,3790673⟩,
  ⟨3507854,3790601⟩
]

theorem screenA114500Block06848_06880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06848 screenA114500Boundary06880 screenA114500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6848 screenA114500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06880_06912 : List CellEndpoint := [
  ⟨3507777,3790529⟩,
  ⟨3507699,3790457⟩,
  ⟨3507621,3790385⟩,
  ⟨3507544,3790312⟩,
  ⟨3507466,3790240⟩,
  ⟨3507388,3790168⟩,
  ⟨3507311,3790096⟩,
  ⟨3507233,3790024⟩,
  ⟨3507155,3789952⟩,
  ⟨3507078,3789880⟩,
  ⟨3507000,3789807⟩,
  ⟨3506923,3789735⟩,
  ⟨3506845,3789663⟩,
  ⟨3506767,3789591⟩,
  ⟨3506690,3789519⟩,
  ⟨3506612,3789447⟩,
  ⟨3506535,3789375⟩,
  ⟨3506457,3789303⟩,
  ⟨3506380,3789231⟩,
  ⟨3506302,3789159⟩,
  ⟨3506225,3789087⟩,
  ⟨3506147,3789015⟩,
  ⟨3506070,3788943⟩,
  ⟨3505992,3788871⟩,
  ⟨3505915,3788799⟩,
  ⟨3505837,3788727⟩,
  ⟨3505760,3788655⟩,
  ⟨3505682,3788583⟩,
  ⟨3505605,3788511⟩,
  ⟨3505527,3788439⟩,
  ⟨3505450,3788367⟩,
  ⟨3505373,3788295⟩
]

theorem screenA114500Block06880_06912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06880 screenA114500Boundary06912 screenA114500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6880 screenA114500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06912_06944 : List CellEndpoint := [
  ⟨3505295,3788223⟩,
  ⟨3505218,3788151⟩,
  ⟨3505140,3788080⟩,
  ⟨3505063,3788008⟩,
  ⟨3504986,3787936⟩,
  ⟨3504908,3787864⟩,
  ⟨3504831,3787792⟩,
  ⟨3504754,3787720⟩,
  ⟨3504676,3787648⟩,
  ⟨3504599,3787577⟩,
  ⟨3504522,3787505⟩,
  ⟨3504444,3787433⟩,
  ⟨3504367,3787361⟩,
  ⟨3504290,3787289⟩,
  ⟨3504213,3787218⟩,
  ⟨3504135,3787146⟩,
  ⟨3504058,3787074⟩,
  ⟨3503981,3787002⟩,
  ⟨3503904,3786931⟩,
  ⟨3503826,3786859⟩,
  ⟨3503749,3786787⟩,
  ⟨3503672,3786715⟩,
  ⟨3503595,3786644⟩,
  ⟨3503518,3786572⟩,
  ⟨3503440,3786500⟩,
  ⟨3503363,3786429⟩,
  ⟨3503286,3786357⟩,
  ⟨3503209,3786285⟩,
  ⟨3503132,3786214⟩,
  ⟨3503055,3786142⟩,
  ⟨3502978,3786070⟩,
  ⟨3502900,3785999⟩
]

theorem screenA114500Block06912_06944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06912 screenA114500Boundary06944 screenA114500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6912 screenA114500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06944_06976 : List CellEndpoint := [
  ⟨3502823,3785927⟩,
  ⟨3502746,3785855⟩,
  ⟨3502669,3785784⟩,
  ⟨3502592,3785712⟩,
  ⟨3502515,3785641⟩,
  ⟨3502438,3785569⟩,
  ⟨3502361,3785498⟩,
  ⟨3502284,3785426⟩,
  ⟨3502207,3785354⟩,
  ⟨3502130,3785283⟩,
  ⟨3502053,3785211⟩,
  ⟨3501976,3785140⟩,
  ⟨3501899,3785068⟩,
  ⟨3501822,3784997⟩,
  ⟨3501745,3784925⟩,
  ⟨3501668,3784854⟩,
  ⟨3501591,3784782⟩,
  ⟨3501514,3784711⟩,
  ⟨3501437,3784640⟩,
  ⟨3501360,3784568⟩,
  ⟨3501283,3784497⟩,
  ⟨3501206,3784425⟩,
  ⟨3501130,3784354⟩,
  ⟨3501053,3784282⟩,
  ⟨3500976,3784211⟩,
  ⟨3500899,3784140⟩,
  ⟨3500822,3784068⟩,
  ⟨3500745,3783997⟩,
  ⟨3500668,3783926⟩,
  ⟨3500592,3783854⟩,
  ⟨3500515,3783783⟩,
  ⟨3500438,3783711⟩
]

theorem screenA114500Block06944_06976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06944 screenA114500Boundary06976 screenA114500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6944 screenA114500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06976_07008 : List CellEndpoint := [
  ⟨3500361,3783640⟩,
  ⟨3500284,3783569⟩,
  ⟨3500207,3783498⟩,
  ⟨3500131,3783426⟩,
  ⟨3500054,3783355⟩,
  ⟨3499977,3783284⟩,
  ⟨3499900,3783212⟩,
  ⟨3499824,3783141⟩,
  ⟨3499747,3783070⟩,
  ⟨3499670,3782999⟩,
  ⟨3499594,3782927⟩,
  ⟨3499517,3782856⟩,
  ⟨3499440,3782785⟩,
  ⟨3499363,3782714⟩,
  ⟨3499287,3782643⟩,
  ⟨3499210,3782571⟩,
  ⟨3499133,3782500⟩,
  ⟨3499057,3782429⟩,
  ⟨3498980,3782358⟩,
  ⟨3498904,3782287⟩,
  ⟨3498827,3782216⟩,
  ⟨3498750,3782144⟩,
  ⟨3498674,3782073⟩,
  ⟨3498597,3782002⟩,
  ⟨3498521,3781931⟩,
  ⟨3498444,3781860⟩,
  ⟨3498367,3781789⟩,
  ⟨3498291,3781718⟩,
  ⟨3498214,3781647⟩,
  ⟨3498138,3781576⟩,
  ⟨3498061,3781505⟩,
  ⟨3497985,3781434⟩
]

theorem screenA114500Block06976_07008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06976 screenA114500Boundary07008 screenA114500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6976 screenA114500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07008_07040 : List CellEndpoint := [
  ⟨3497908,3781362⟩,
  ⟨3497832,3781291⟩,
  ⟨3497755,3781220⟩,
  ⟨3497679,3781149⟩,
  ⟨3497602,3781078⟩,
  ⟨3497526,3781007⟩,
  ⟨3497449,3780936⟩,
  ⟨3497373,3780865⟩,
  ⟨3497296,3780794⟩,
  ⟨3497220,3780724⟩,
  ⟨3497144,3780653⟩,
  ⟨3497067,3780582⟩,
  ⟨3496991,3780511⟩,
  ⟨3496914,3780440⟩,
  ⟨3496838,3780369⟩,
  ⟨3496762,3780298⟩,
  ⟨3496685,3780227⟩,
  ⟨3496609,3780156⟩,
  ⟨3496533,3780085⟩,
  ⟨3496456,3780014⟩,
  ⟨3496380,3779944⟩,
  ⟨3496304,3779873⟩,
  ⟨3496227,3779802⟩,
  ⟨3496151,3779731⟩,
  ⟨3496075,3779660⟩,
  ⟨3495998,3779589⟩,
  ⟨3495922,3779519⟩,
  ⟨3495846,3779448⟩,
  ⟨3495770,3779377⟩,
  ⟨3495693,3779306⟩,
  ⟨3495617,3779235⟩,
  ⟨3495541,3779165⟩
]

theorem screenA114500Block07008_07040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07008 screenA114500Boundary07040 screenA114500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7008 screenA114500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07040_07072 : List CellEndpoint := [
  ⟨3495465,3779094⟩,
  ⟨3495389,3779023⟩,
  ⟨3495312,3778952⟩,
  ⟨3495236,3778882⟩,
  ⟨3495160,3778811⟩,
  ⟨3495084,3778740⟩,
  ⟨3495008,3778670⟩,
  ⟨3494931,3778599⟩,
  ⟨3494855,3778528⟩,
  ⟨3494779,3778458⟩,
  ⟨3494703,3778387⟩,
  ⟨3494627,3778316⟩,
  ⟨3494551,3778246⟩,
  ⟨3494475,3778175⟩,
  ⟨3494399,3778104⟩,
  ⟨3494323,3778034⟩,
  ⟨3494247,3777963⟩,
  ⟨3494170,3777892⟩,
  ⟨3494094,3777822⟩,
  ⟨3494018,3777751⟩,
  ⟨3493942,3777681⟩,
  ⟨3493866,3777610⟩,
  ⟨3493790,3777540⟩,
  ⟨3493714,3777469⟩,
  ⟨3493638,3777399⟩,
  ⟨3493562,3777328⟩,
  ⟨3493486,3777257⟩,
  ⟨3493410,3777187⟩,
  ⟨3493334,3777116⟩,
  ⟨3493258,3777046⟩,
  ⟨3493182,3776975⟩,
  ⟨3493107,3776905⟩
]

theorem screenA114500Block07040_07072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07040 screenA114500Boundary07072 screenA114500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7040 screenA114500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07072_07104 : List CellEndpoint := [
  ⟨3493031,3776835⟩,
  ⟨3492955,3776764⟩,
  ⟨3492879,3776694⟩,
  ⟨3492803,3776623⟩,
  ⟨3492727,3776553⟩,
  ⟨3492651,3776482⟩,
  ⟨3492575,3776412⟩,
  ⟨3492499,3776341⟩,
  ⟨3492424,3776271⟩,
  ⟨3492348,3776201⟩,
  ⟨3492272,3776130⟩,
  ⟨3492196,3776060⟩,
  ⟨3492120,3775990⟩,
  ⟨3492044,3775919⟩,
  ⟨3491969,3775849⟩,
  ⟨3491893,3775778⟩,
  ⟨3491817,3775708⟩,
  ⟨3491741,3775638⟩,
  ⟨3491665,3775568⟩,
  ⟨3491590,3775497⟩,
  ⟨3491514,3775427⟩,
  ⟨3491438,3775357⟩,
  ⟨3491362,3775286⟩,
  ⟨3491287,3775216⟩,
  ⟨3491211,3775146⟩,
  ⟨3491135,3775076⟩,
  ⟨3491060,3775005⟩,
  ⟨3490984,3774935⟩,
  ⟨3490908,3774865⟩,
  ⟨3490833,3774795⟩,
  ⟨3490757,3774724⟩,
  ⟨3490681,3774654⟩
]

theorem screenA114500Block07072_07104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07072 screenA114500Boundary07104 screenA114500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7072 screenA114500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07104_07136 : List CellEndpoint := [
  ⟨3490606,3774584⟩,
  ⟨3490530,3774514⟩,
  ⟨3490454,3774444⟩,
  ⟨3490379,3774374⟩,
  ⟨3490303,3774303⟩,
  ⟨3490227,3774233⟩,
  ⟨3490152,3774163⟩,
  ⟨3490076,3774093⟩,
  ⟨3490001,3774023⟩,
  ⟨3489925,3773953⟩,
  ⟨3489850,3773883⟩,
  ⟨3489774,3773813⟩,
  ⟨3489699,3773742⟩,
  ⟨3489623,3773672⟩,
  ⟨3489548,3773602⟩,
  ⟨3489472,3773532⟩,
  ⟨3489397,3773462⟩,
  ⟨3489321,3773392⟩,
  ⟨3489246,3773322⟩,
  ⟨3489170,3773252⟩,
  ⟨3489095,3773182⟩,
  ⟨3489019,3773112⟩,
  ⟨3488944,3773042⟩,
  ⟨3488868,3772972⟩,
  ⟨3488793,3772902⟩,
  ⟨3488717,3772832⟩,
  ⟨3488642,3772762⟩,
  ⟨3488567,3772692⟩,
  ⟨3488491,3772622⟩,
  ⟨3488416,3772552⟩,
  ⟨3488340,3772482⟩,
  ⟨3488265,3772412⟩
]

theorem screenA114500Block07104_07136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07104 screenA114500Boundary07136 screenA114500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7104 screenA114500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07136_07168 : List CellEndpoint := [
  ⟨3488190,3772343⟩,
  ⟨3488114,3772273⟩,
  ⟨3488039,3772203⟩,
  ⟨3487964,3772133⟩,
  ⟨3487888,3772063⟩,
  ⟨3487813,3771993⟩,
  ⟨3487738,3771923⟩,
  ⟨3487662,3771853⟩,
  ⟨3487587,3771784⟩,
  ⟨3487512,3771714⟩,
  ⟨3487437,3771644⟩,
  ⟨3487361,3771574⟩,
  ⟨3487286,3771504⟩,
  ⟨3487211,3771434⟩,
  ⟨3487136,3771365⟩,
  ⟨3487060,3771295⟩,
  ⟨3486985,3771225⟩,
  ⟨3486910,3771155⟩,
  ⟨3486835,3771086⟩,
  ⟨3486760,3771016⟩,
  ⟨3486684,3770946⟩,
  ⟨3486609,3770876⟩,
  ⟨3486534,3770807⟩,
  ⟨3486459,3770737⟩,
  ⟨3486384,3770667⟩,
  ⟨3486309,3770598⟩,
  ⟨3486234,3770528⟩,
  ⟨3486158,3770458⟩,
  ⟨3486083,3770388⟩,
  ⟨3486008,3770319⟩,
  ⟨3485933,3770249⟩,
  ⟨3485858,3770179⟩
]

theorem screenA114500Block07136_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07136 screenA114500Boundary07168 screenA114500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7136 screenA114500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06656_06720 : List CellEndpoint := screenA114500Rows06656_06688++screenA114500Rows06688_06720
theorem screenA114500Block06656_06720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06656 screenA114500Boundary06720 screenA114500Rows06656_06720 :=
  screenA114500Block06656_06688.append screenA114500Block06688_06720

def screenA114500Rows06720_06784 : List CellEndpoint := screenA114500Rows06720_06752++screenA114500Rows06752_06784
theorem screenA114500Block06720_06784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06720 screenA114500Boundary06784 screenA114500Rows06720_06784 :=
  screenA114500Block06720_06752.append screenA114500Block06752_06784

def screenA114500Rows06656_06784 : List CellEndpoint := screenA114500Rows06656_06720++screenA114500Rows06720_06784
theorem screenA114500Block06656_06784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06656 screenA114500Boundary06784 screenA114500Rows06656_06784 :=
  screenA114500Block06656_06720.append screenA114500Block06720_06784

def screenA114500Rows06784_06848 : List CellEndpoint := screenA114500Rows06784_06816++screenA114500Rows06816_06848
theorem screenA114500Block06784_06848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06784 screenA114500Boundary06848 screenA114500Rows06784_06848 :=
  screenA114500Block06784_06816.append screenA114500Block06816_06848

def screenA114500Rows06848_06912 : List CellEndpoint := screenA114500Rows06848_06880++screenA114500Rows06880_06912
theorem screenA114500Block06848_06912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06848 screenA114500Boundary06912 screenA114500Rows06848_06912 :=
  screenA114500Block06848_06880.append screenA114500Block06880_06912

def screenA114500Rows06784_06912 : List CellEndpoint := screenA114500Rows06784_06848++screenA114500Rows06848_06912
theorem screenA114500Block06784_06912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06784 screenA114500Boundary06912 screenA114500Rows06784_06912 :=
  screenA114500Block06784_06848.append screenA114500Block06848_06912

def screenA114500Rows06656_06912 : List CellEndpoint := screenA114500Rows06656_06784++screenA114500Rows06784_06912
theorem screenA114500Block06656_06912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06656 screenA114500Boundary06912 screenA114500Rows06656_06912 :=
  screenA114500Block06656_06784.append screenA114500Block06784_06912

def screenA114500Rows06912_06976 : List CellEndpoint := screenA114500Rows06912_06944++screenA114500Rows06944_06976
theorem screenA114500Block06912_06976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06912 screenA114500Boundary06976 screenA114500Rows06912_06976 :=
  screenA114500Block06912_06944.append screenA114500Block06944_06976

def screenA114500Rows06976_07040 : List CellEndpoint := screenA114500Rows06976_07008++screenA114500Rows07008_07040
theorem screenA114500Block06976_07040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06976 screenA114500Boundary07040 screenA114500Rows06976_07040 :=
  screenA114500Block06976_07008.append screenA114500Block07008_07040

def screenA114500Rows06912_07040 : List CellEndpoint := screenA114500Rows06912_06976++screenA114500Rows06976_07040
theorem screenA114500Block06912_07040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06912 screenA114500Boundary07040 screenA114500Rows06912_07040 :=
  screenA114500Block06912_06976.append screenA114500Block06976_07040

def screenA114500Rows07040_07104 : List CellEndpoint := screenA114500Rows07040_07072++screenA114500Rows07072_07104
theorem screenA114500Block07040_07104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07040 screenA114500Boundary07104 screenA114500Rows07040_07104 :=
  screenA114500Block07040_07072.append screenA114500Block07072_07104

def screenA114500Rows07104_07168 : List CellEndpoint := screenA114500Rows07104_07136++screenA114500Rows07136_07168
theorem screenA114500Block07104_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07104 screenA114500Boundary07168 screenA114500Rows07104_07168 :=
  screenA114500Block07104_07136.append screenA114500Block07136_07168

def screenA114500Rows07040_07168 : List CellEndpoint := screenA114500Rows07040_07104++screenA114500Rows07104_07168
theorem screenA114500Block07040_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07040 screenA114500Boundary07168 screenA114500Rows07040_07168 :=
  screenA114500Block07040_07104.append screenA114500Block07104_07168

def screenA114500Rows06912_07168 : List CellEndpoint := screenA114500Rows06912_07040++screenA114500Rows07040_07168
theorem screenA114500Block06912_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06912 screenA114500Boundary07168 screenA114500Rows06912_07168 :=
  screenA114500Block06912_07040.append screenA114500Block07040_07168

def screenA114500Rows06656_07168 : List CellEndpoint := screenA114500Rows06656_06912++screenA114500Rows06912_07168
theorem screenA114500Block06656_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06656 screenA114500Boundary07168 screenA114500Rows06656_07168 :=
  screenA114500Block06656_06912.append screenA114500Block06912_07168

end V8.RealModel.ScreenGrid
