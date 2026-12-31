import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows06656_06688 : List CellEndpoint := [
  ⟨3543296,3823781⟩,
  ⟨3543217,3823707⟩,
  ⟨3543137,3823633⟩,
  ⟨3543058,3823559⟩,
  ⟨3542978,3823485⟩,
  ⟨3542898,3823411⟩,
  ⟨3542819,3823337⟩,
  ⟨3542739,3823263⟩,
  ⟨3542660,3823189⟩,
  ⟨3542580,3823115⟩,
  ⟨3542500,3823041⟩,
  ⟨3542421,3822967⟩,
  ⟨3542341,3822893⟩,
  ⟨3542262,3822819⟩,
  ⟨3542182,3822745⟩,
  ⟨3542103,3822671⟩,
  ⟨3542023,3822597⟩,
  ⟨3541944,3822524⟩,
  ⟨3541864,3822450⟩,
  ⟨3541785,3822376⟩,
  ⟨3541705,3822302⟩,
  ⟨3541626,3822228⟩,
  ⟨3541546,3822154⟩,
  ⟨3541467,3822080⟩,
  ⟨3541388,3822007⟩,
  ⟨3541308,3821933⟩,
  ⟨3541229,3821859⟩,
  ⟨3541149,3821785⟩,
  ⟨3541070,3821711⟩,
  ⟨3540991,3821638⟩,
  ⟨3540911,3821564⟩,
  ⟨3540832,3821490⟩
]

theorem screenA121100Block06656_06688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06656 screenA121100Boundary06688 screenA121100Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6656 screenA121100Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06688_06720 : List CellEndpoint := [
  ⟨3540753,3821416⟩,
  ⟨3540673,3821343⟩,
  ⟨3540594,3821269⟩,
  ⟨3540515,3821195⟩,
  ⟨3540435,3821122⟩,
  ⟨3540356,3821048⟩,
  ⟨3540277,3820974⟩,
  ⟨3540197,3820901⟩,
  ⟨3540118,3820827⟩,
  ⟨3540039,3820753⟩,
  ⟨3539960,3820680⟩,
  ⟨3539880,3820606⟩,
  ⟨3539801,3820532⟩,
  ⟨3539722,3820459⟩,
  ⟨3539643,3820385⟩,
  ⟨3539564,3820312⟩,
  ⟨3539484,3820238⟩,
  ⟨3539405,3820164⟩,
  ⟨3539326,3820091⟩,
  ⟨3539247,3820017⟩,
  ⟨3539168,3819944⟩,
  ⟨3539089,3819870⟩,
  ⟨3539010,3819797⟩,
  ⟨3538930,3819723⟩,
  ⟨3538851,3819650⟩,
  ⟨3538772,3819576⟩,
  ⟨3538693,3819503⟩,
  ⟨3538614,3819429⟩,
  ⟨3538535,3819356⟩,
  ⟨3538456,3819282⟩,
  ⟨3538377,3819209⟩,
  ⟨3538298,3819135⟩
]

theorem screenA121100Block06688_06720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06688 screenA121100Boundary06720 screenA121100Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6688 screenA121100Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06720_06752 : List CellEndpoint := [
  ⟨3538219,3819062⟩,
  ⟨3538140,3818989⟩,
  ⟨3538061,3818915⟩,
  ⟨3537982,3818842⟩,
  ⟨3537903,3818768⟩,
  ⟨3537824,3818695⟩,
  ⟨3537745,3818622⟩,
  ⟨3537666,3818548⟩,
  ⟨3537587,3818475⟩,
  ⟨3537508,3818402⟩,
  ⟨3537429,3818328⟩,
  ⟨3537350,3818255⟩,
  ⟨3537271,3818182⟩,
  ⟨3537192,3818108⟩,
  ⟨3537114,3818035⟩,
  ⟨3537035,3817962⟩,
  ⟨3536956,3817888⟩,
  ⟨3536877,3817815⟩,
  ⟨3536798,3817742⟩,
  ⟨3536719,3817669⟩,
  ⟨3536640,3817595⟩,
  ⟨3536562,3817522⟩,
  ⟨3536483,3817449⟩,
  ⟨3536404,3817376⟩,
  ⟨3536325,3817303⟩,
  ⟨3536247,3817229⟩,
  ⟨3536168,3817156⟩,
  ⟨3536089,3817083⟩,
  ⟨3536010,3817010⟩,
  ⟨3535932,3816937⟩,
  ⟨3535853,3816864⟩,
  ⟨3535774,3816790⟩
]

theorem screenA121100Block06720_06752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06720 screenA121100Boundary06752 screenA121100Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6720 screenA121100Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06752_06784 : List CellEndpoint := [
  ⟨3535695,3816717⟩,
  ⟨3535617,3816644⟩,
  ⟨3535538,3816571⟩,
  ⟨3535459,3816498⟩,
  ⟨3535381,3816425⟩,
  ⟨3535302,3816352⟩,
  ⟨3535223,3816279⟩,
  ⟨3535145,3816206⟩,
  ⟨3535066,3816133⟩,
  ⟨3534987,3816060⟩,
  ⟨3534909,3815987⟩,
  ⟨3534830,3815914⟩,
  ⟨3534752,3815841⟩,
  ⟨3534673,3815768⟩,
  ⟨3534595,3815695⟩,
  ⟨3534516,3815622⟩,
  ⟨3534437,3815549⟩,
  ⟨3534359,3815476⟩,
  ⟨3534280,3815403⟩,
  ⟨3534202,3815330⟩,
  ⟨3534123,3815257⟩,
  ⟨3534045,3815184⟩,
  ⟨3533966,3815111⟩,
  ⟨3533888,3815038⟩,
  ⟨3533809,3814965⟩,
  ⟨3533731,3814892⟩,
  ⟨3533652,3814819⟩,
  ⟨3533574,3814747⟩,
  ⟨3533496,3814674⟩,
  ⟨3533417,3814601⟩,
  ⟨3533339,3814528⟩,
  ⟨3533260,3814455⟩
]

theorem screenA121100Block06752_06784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06752 screenA121100Boundary06784 screenA121100Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6752 screenA121100Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06784_06816 : List CellEndpoint := [
  ⟨3533182,3814382⟩,
  ⟨3533104,3814310⟩,
  ⟨3533025,3814237⟩,
  ⟨3532947,3814164⟩,
  ⟨3532868,3814091⟩,
  ⟨3532790,3814019⟩,
  ⟨3532712,3813946⟩,
  ⟨3532633,3813873⟩,
  ⟨3532555,3813800⟩,
  ⟨3532477,3813728⟩,
  ⟨3532398,3813655⟩,
  ⟨3532320,3813582⟩,
  ⟨3532242,3813509⟩,
  ⟨3532164,3813437⟩,
  ⟨3532085,3813364⟩,
  ⟨3532007,3813291⟩,
  ⟨3531929,3813219⟩,
  ⟨3531851,3813146⟩,
  ⟨3531772,3813073⟩,
  ⟨3531694,3813001⟩,
  ⟨3531616,3812928⟩,
  ⟨3531538,3812856⟩,
  ⟨3531460,3812783⟩,
  ⟨3531381,3812710⟩,
  ⟨3531303,3812638⟩,
  ⟨3531225,3812565⟩,
  ⟨3531147,3812493⟩,
  ⟨3531069,3812420⟩,
  ⟨3530991,3812347⟩,
  ⟨3530913,3812275⟩,
  ⟨3530834,3812202⟩,
  ⟨3530756,3812130⟩
]

theorem screenA121100Block06784_06816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06784 screenA121100Boundary06816 screenA121100Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6784 screenA121100Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06816_06848 : List CellEndpoint := [
  ⟨3530678,3812057⟩,
  ⟨3530600,3811985⟩,
  ⟨3530522,3811912⟩,
  ⟨3530444,3811840⟩,
  ⟨3530366,3811767⟩,
  ⟨3530288,3811695⟩,
  ⟨3530210,3811622⟩,
  ⟨3530132,3811550⟩,
  ⟨3530054,3811478⟩,
  ⟨3529976,3811405⟩,
  ⟨3529898,3811333⟩,
  ⟨3529820,3811260⟩,
  ⟨3529742,3811188⟩,
  ⟨3529664,3811116⟩,
  ⟨3529586,3811043⟩,
  ⟨3529508,3810971⟩,
  ⟨3529430,3810898⟩,
  ⟨3529352,3810826⟩,
  ⟨3529274,3810754⟩,
  ⟨3529196,3810681⟩,
  ⟨3529119,3810609⟩,
  ⟨3529041,3810537⟩,
  ⟨3528963,3810464⟩,
  ⟨3528885,3810392⟩,
  ⟨3528807,3810320⟩,
  ⟨3528729,3810248⟩,
  ⟨3528651,3810175⟩,
  ⟨3528574,3810103⟩,
  ⟨3528496,3810031⟩,
  ⟨3528418,3809959⟩,
  ⟨3528340,3809886⟩,
  ⟨3528262,3809814⟩
]

theorem screenA121100Block06816_06848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06816 screenA121100Boundary06848 screenA121100Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6816 screenA121100Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06848_06880 : List CellEndpoint := [
  ⟨3528185,3809742⟩,
  ⟨3528107,3809670⟩,
  ⟨3528029,3809597⟩,
  ⟨3527951,3809525⟩,
  ⟨3527873,3809453⟩,
  ⟨3527796,3809381⟩,
  ⟨3527718,3809309⟩,
  ⟨3527640,3809237⟩,
  ⟨3527563,3809164⟩,
  ⟨3527485,3809092⟩,
  ⟨3527407,3809020⟩,
  ⟨3527330,3808948⟩,
  ⟨3527252,3808876⟩,
  ⟨3527174,3808804⟩,
  ⟨3527097,3808732⟩,
  ⟨3527019,3808660⟩,
  ⟨3526941,3808588⟩,
  ⟨3526864,3808516⟩,
  ⟨3526786,3808444⟩,
  ⟨3526708,3808372⟩,
  ⟨3526631,3808300⟩,
  ⟨3526553,3808227⟩,
  ⟨3526476,3808155⟩,
  ⟨3526398,3808083⟩,
  ⟨3526321,3808011⟩,
  ⟨3526243,3807940⟩,
  ⟨3526166,3807868⟩,
  ⟨3526088,3807796⟩,
  ⟨3526010,3807724⟩,
  ⟨3525933,3807652⟩,
  ⟨3525855,3807580⟩,
  ⟨3525778,3807508⟩
]

theorem screenA121100Block06848_06880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06848 screenA121100Boundary06880 screenA121100Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6848 screenA121100Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06880_06912 : List CellEndpoint := [
  ⟨3525701,3807436⟩,
  ⟨3525623,3807364⟩,
  ⟨3525546,3807292⟩,
  ⟨3525468,3807220⟩,
  ⟨3525391,3807148⟩,
  ⟨3525313,3807076⟩,
  ⟨3525236,3807005⟩,
  ⟨3525158,3806933⟩,
  ⟨3525081,3806861⟩,
  ⟨3525004,3806789⟩,
  ⟨3524926,3806717⟩,
  ⟨3524849,3806645⟩,
  ⟨3524772,3806574⟩,
  ⟨3524694,3806502⟩,
  ⟨3524617,3806430⟩,
  ⟨3524539,3806358⟩,
  ⟨3524462,3806286⟩,
  ⟨3524385,3806215⟩,
  ⟨3524308,3806143⟩,
  ⟨3524230,3806071⟩,
  ⟨3524153,3805999⟩,
  ⟨3524076,3805928⟩,
  ⟨3523998,3805856⟩,
  ⟨3523921,3805784⟩,
  ⟨3523844,3805713⟩,
  ⟨3523767,3805641⟩,
  ⟨3523689,3805569⟩,
  ⟨3523612,3805498⟩,
  ⟨3523535,3805426⟩,
  ⟨3523458,3805354⟩,
  ⟨3523381,3805283⟩,
  ⟨3523303,3805211⟩
]

theorem screenA121100Block06880_06912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06880 screenA121100Boundary06912 screenA121100Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6880 screenA121100Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06912_06944 : List CellEndpoint := [
  ⟨3523226,3805139⟩,
  ⟨3523149,3805068⟩,
  ⟨3523072,3804996⟩,
  ⟨3522995,3804925⟩,
  ⟨3522918,3804853⟩,
  ⟨3522840,3804781⟩,
  ⟨3522763,3804710⟩,
  ⟨3522686,3804638⟩,
  ⟨3522609,3804567⟩,
  ⟨3522532,3804495⟩,
  ⟨3522455,3804424⟩,
  ⟨3522378,3804352⟩,
  ⟨3522301,3804281⟩,
  ⟨3522224,3804209⟩,
  ⟨3522147,3804138⟩,
  ⟨3522070,3804066⟩,
  ⟨3521993,3803995⟩,
  ⟨3521916,3803923⟩,
  ⟨3521839,3803852⟩,
  ⟨3521762,3803780⟩,
  ⟨3521685,3803709⟩,
  ⟨3521608,3803637⟩,
  ⟨3521531,3803566⟩,
  ⟨3521454,3803495⟩,
  ⟨3521377,3803423⟩,
  ⟨3521300,3803352⟩,
  ⟨3521223,3803280⟩,
  ⟨3521146,3803209⟩,
  ⟨3521069,3803138⟩,
  ⟨3520992,3803066⟩,
  ⟨3520915,3802995⟩,
  ⟨3520838,3802924⟩
]

theorem screenA121100Block06912_06944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06912 screenA121100Boundary06944 screenA121100Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6912 screenA121100Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06944_06976 : List CellEndpoint := [
  ⟨3520761,3802852⟩,
  ⟨3520684,3802781⟩,
  ⟨3520608,3802710⟩,
  ⟨3520531,3802638⟩,
  ⟨3520454,3802567⟩,
  ⟨3520377,3802496⟩,
  ⟨3520300,3802424⟩,
  ⟨3520223,3802353⟩,
  ⟨3520147,3802282⟩,
  ⟨3520070,3802211⟩,
  ⟨3519993,3802139⟩,
  ⟨3519916,3802068⟩,
  ⟨3519839,3801997⟩,
  ⟨3519763,3801926⟩,
  ⟨3519686,3801855⟩,
  ⟨3519609,3801783⟩,
  ⟨3519532,3801712⟩,
  ⟨3519456,3801641⟩,
  ⟨3519379,3801570⟩,
  ⟨3519302,3801499⟩,
  ⟨3519226,3801428⟩,
  ⟨3519149,3801356⟩,
  ⟨3519072,3801285⟩,
  ⟨3518996,3801214⟩,
  ⟨3518919,3801143⟩,
  ⟨3518842,3801072⟩,
  ⟨3518766,3801001⟩,
  ⟨3518689,3800930⟩,
  ⟨3518612,3800859⟩,
  ⟨3518536,3800788⟩,
  ⟨3518459,3800717⟩,
  ⟨3518383,3800646⟩
]

theorem screenA121100Block06944_06976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06944 screenA121100Boundary06976 screenA121100Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6944 screenA121100Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06976_07008 : List CellEndpoint := [
  ⟨3518306,3800574⟩,
  ⟨3518229,3800503⟩,
  ⟨3518153,3800432⟩,
  ⟨3518076,3800361⟩,
  ⟨3518000,3800290⟩,
  ⟨3517923,3800219⟩,
  ⟨3517847,3800148⟩,
  ⟨3517770,3800077⟩,
  ⟨3517694,3800006⟩,
  ⟨3517617,3799935⟩,
  ⟨3517541,3799865⟩,
  ⟨3517464,3799794⟩,
  ⟨3517388,3799723⟩,
  ⟨3517311,3799652⟩,
  ⟨3517235,3799581⟩,
  ⟨3517158,3799510⟩,
  ⟨3517082,3799439⟩,
  ⟨3517005,3799368⟩,
  ⟨3516929,3799297⟩,
  ⟨3516853,3799226⟩,
  ⟨3516776,3799156⟩,
  ⟨3516700,3799085⟩,
  ⟨3516623,3799014⟩,
  ⟨3516547,3798943⟩,
  ⟨3516471,3798872⟩,
  ⟨3516394,3798801⟩,
  ⟨3516318,3798731⟩,
  ⟨3516242,3798660⟩,
  ⟨3516165,3798589⟩,
  ⟨3516089,3798518⟩,
  ⟨3516013,3798447⟩,
  ⟨3515936,3798377⟩
]

theorem screenA121100Block06976_07008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06976 screenA121100Boundary07008 screenA121100Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6976 screenA121100Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07008_07040 : List CellEndpoint := [
  ⟨3515860,3798306⟩,
  ⟨3515784,3798235⟩,
  ⟨3515708,3798164⟩,
  ⟨3515631,3798094⟩,
  ⟨3515555,3798023⟩,
  ⟨3515479,3797952⟩,
  ⟨3515403,3797882⟩,
  ⟨3515326,3797811⟩,
  ⟨3515250,3797740⟩,
  ⟨3515174,3797669⟩,
  ⟨3515098,3797599⟩,
  ⟨3515022,3797528⟩,
  ⟨3514945,3797457⟩,
  ⟨3514869,3797387⟩,
  ⟨3514793,3797316⟩,
  ⟨3514717,3797246⟩,
  ⟨3514641,3797175⟩,
  ⟨3514565,3797104⟩,
  ⟨3514488,3797034⟩,
  ⟨3514412,3796963⟩,
  ⟨3514336,3796893⟩,
  ⟨3514260,3796822⟩,
  ⟨3514184,3796751⟩,
  ⟨3514108,3796681⟩,
  ⟨3514032,3796610⟩,
  ⟨3513956,3796540⟩,
  ⟨3513880,3796469⟩,
  ⟨3513804,3796399⟩,
  ⟨3513728,3796328⟩,
  ⟨3513651,3796258⟩,
  ⟨3513575,3796187⟩,
  ⟨3513499,3796117⟩
]

theorem screenA121100Block07008_07040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07008 screenA121100Boundary07040 screenA121100Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7008 screenA121100Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07040_07072 : List CellEndpoint := [
  ⟨3513423,3796046⟩,
  ⟨3513347,3795976⟩,
  ⟨3513271,3795905⟩,
  ⟨3513195,3795835⟩,
  ⟨3513120,3795765⟩,
  ⟨3513044,3795694⟩,
  ⟨3512968,3795624⟩,
  ⟨3512892,3795553⟩,
  ⟨3512816,3795483⟩,
  ⟨3512740,3795413⟩,
  ⟨3512664,3795342⟩,
  ⟨3512588,3795272⟩,
  ⟨3512512,3795201⟩,
  ⟨3512436,3795131⟩,
  ⟨3512360,3795061⟩,
  ⟨3512284,3794990⟩,
  ⟨3512209,3794920⟩,
  ⟨3512133,3794850⟩,
  ⟨3512057,3794779⟩,
  ⟨3511981,3794709⟩,
  ⟨3511905,3794639⟩,
  ⟨3511829,3794569⟩,
  ⟨3511754,3794498⟩,
  ⟨3511678,3794428⟩,
  ⟨3511602,3794358⟩,
  ⟨3511526,3794287⟩,
  ⟨3511450,3794217⟩,
  ⟨3511375,3794147⟩,
  ⟨3511299,3794077⟩,
  ⟨3511223,3794007⟩,
  ⟨3511147,3793936⟩,
  ⟨3511072,3793866⟩
]

theorem screenA121100Block07040_07072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07040 screenA121100Boundary07072 screenA121100Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7040 screenA121100Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07072_07104 : List CellEndpoint := [
  ⟨3510996,3793796⟩,
  ⟨3510920,3793726⟩,
  ⟨3510845,3793656⟩,
  ⟨3510769,3793585⟩,
  ⟨3510693,3793515⟩,
  ⟨3510618,3793445⟩,
  ⟨3510542,3793375⟩,
  ⟨3510466,3793305⟩,
  ⟨3510391,3793235⟩,
  ⟨3510315,3793165⟩,
  ⟨3510239,3793095⟩,
  ⟨3510164,3793024⟩,
  ⟨3510088,3792954⟩,
  ⟨3510013,3792884⟩,
  ⟨3509937,3792814⟩,
  ⟨3509861,3792744⟩,
  ⟨3509786,3792674⟩,
  ⟨3509710,3792604⟩,
  ⟨3509635,3792534⟩,
  ⟨3509559,3792464⟩,
  ⟨3509484,3792394⟩,
  ⟨3509408,3792324⟩,
  ⟨3509333,3792254⟩,
  ⟨3509257,3792184⟩,
  ⟨3509182,3792114⟩,
  ⟨3509106,3792044⟩,
  ⟨3509031,3791974⟩,
  ⟨3508955,3791904⟩,
  ⟨3508880,3791834⟩,
  ⟨3508804,3791764⟩,
  ⟨3508729,3791694⟩,
  ⟨3508653,3791624⟩
]

theorem screenA121100Block07072_07104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07072 screenA121100Boundary07104 screenA121100Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7072 screenA121100Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07104_07136 : List CellEndpoint := [
  ⟨3508578,3791555⟩,
  ⟨3508502,3791485⟩,
  ⟨3508427,3791415⟩,
  ⟨3508352,3791345⟩,
  ⟨3508276,3791275⟩,
  ⟨3508201,3791205⟩,
  ⟨3508125,3791135⟩,
  ⟨3508050,3791065⟩,
  ⟨3507975,3790996⟩,
  ⟨3507899,3790926⟩,
  ⟨3507824,3790856⟩,
  ⟨3507749,3790786⟩,
  ⟨3507673,3790716⟩,
  ⟨3507598,3790646⟩,
  ⟨3507523,3790577⟩,
  ⟨3507447,3790507⟩,
  ⟨3507372,3790437⟩,
  ⟨3507297,3790367⟩,
  ⟨3507221,3790298⟩,
  ⟨3507146,3790228⟩,
  ⟨3507071,3790158⟩,
  ⟨3506996,3790088⟩,
  ⟨3506920,3790019⟩,
  ⟨3506845,3789949⟩,
  ⟨3506770,3789879⟩,
  ⟨3506695,3789810⟩,
  ⟨3506620,3789740⟩,
  ⟨3506544,3789670⟩,
  ⟨3506469,3789601⟩,
  ⟨3506394,3789531⟩,
  ⟨3506319,3789461⟩,
  ⟨3506244,3789392⟩
]

theorem screenA121100Block07104_07136 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07104 screenA121100Boundary07136 screenA121100Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7104 screenA121100Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows07136_07168 : List CellEndpoint := [
  ⟨3506168,3789322⟩,
  ⟨3506093,3789252⟩,
  ⟨3506018,3789183⟩,
  ⟨3505943,3789113⟩,
  ⟨3505868,3789044⟩,
  ⟨3505793,3788974⟩,
  ⟨3505718,3788904⟩,
  ⟨3505643,3788835⟩,
  ⟨3505568,3788765⟩,
  ⟨3505492,3788696⟩,
  ⟨3505417,3788626⟩,
  ⟨3505342,3788557⟩,
  ⟨3505267,3788487⟩,
  ⟨3505192,3788418⟩,
  ⟨3505117,3788348⟩,
  ⟨3505042,3788278⟩,
  ⟨3504967,3788209⟩,
  ⟨3504892,3788140⟩,
  ⟨3504817,3788070⟩,
  ⟨3504742,3788001⟩,
  ⟨3504667,3787931⟩,
  ⟨3504592,3787862⟩,
  ⟨3504517,3787792⟩,
  ⟨3504442,3787723⟩,
  ⟨3504367,3787653⟩,
  ⟨3504292,3787584⟩,
  ⟨3504218,3787515⟩,
  ⟨3504143,3787445⟩,
  ⟨3504068,3787376⟩,
  ⟨3503993,3787306⟩,
  ⟨3503918,3787237⟩,
  ⟨3503843,3787168⟩
]

theorem screenA121100Block07136_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07136 screenA121100Boundary07168 screenA121100Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 7136 screenA121100Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06656_06720 : List CellEndpoint := screenA121100Rows06656_06688++screenA121100Rows06688_06720
theorem screenA121100Block06656_06720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06656 screenA121100Boundary06720 screenA121100Rows06656_06720 :=
  screenA121100Block06656_06688.append screenA121100Block06688_06720

def screenA121100Rows06720_06784 : List CellEndpoint := screenA121100Rows06720_06752++screenA121100Rows06752_06784
theorem screenA121100Block06720_06784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06720 screenA121100Boundary06784 screenA121100Rows06720_06784 :=
  screenA121100Block06720_06752.append screenA121100Block06752_06784

def screenA121100Rows06656_06784 : List CellEndpoint := screenA121100Rows06656_06720++screenA121100Rows06720_06784
theorem screenA121100Block06656_06784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06656 screenA121100Boundary06784 screenA121100Rows06656_06784 :=
  screenA121100Block06656_06720.append screenA121100Block06720_06784

def screenA121100Rows06784_06848 : List CellEndpoint := screenA121100Rows06784_06816++screenA121100Rows06816_06848
theorem screenA121100Block06784_06848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06784 screenA121100Boundary06848 screenA121100Rows06784_06848 :=
  screenA121100Block06784_06816.append screenA121100Block06816_06848

def screenA121100Rows06848_06912 : List CellEndpoint := screenA121100Rows06848_06880++screenA121100Rows06880_06912
theorem screenA121100Block06848_06912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06848 screenA121100Boundary06912 screenA121100Rows06848_06912 :=
  screenA121100Block06848_06880.append screenA121100Block06880_06912

def screenA121100Rows06784_06912 : List CellEndpoint := screenA121100Rows06784_06848++screenA121100Rows06848_06912
theorem screenA121100Block06784_06912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06784 screenA121100Boundary06912 screenA121100Rows06784_06912 :=
  screenA121100Block06784_06848.append screenA121100Block06848_06912

def screenA121100Rows06656_06912 : List CellEndpoint := screenA121100Rows06656_06784++screenA121100Rows06784_06912
theorem screenA121100Block06656_06912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06656 screenA121100Boundary06912 screenA121100Rows06656_06912 :=
  screenA121100Block06656_06784.append screenA121100Block06784_06912

def screenA121100Rows06912_06976 : List CellEndpoint := screenA121100Rows06912_06944++screenA121100Rows06944_06976
theorem screenA121100Block06912_06976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06912 screenA121100Boundary06976 screenA121100Rows06912_06976 :=
  screenA121100Block06912_06944.append screenA121100Block06944_06976

def screenA121100Rows06976_07040 : List CellEndpoint := screenA121100Rows06976_07008++screenA121100Rows07008_07040
theorem screenA121100Block06976_07040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06976 screenA121100Boundary07040 screenA121100Rows06976_07040 :=
  screenA121100Block06976_07008.append screenA121100Block07008_07040

def screenA121100Rows06912_07040 : List CellEndpoint := screenA121100Rows06912_06976++screenA121100Rows06976_07040
theorem screenA121100Block06912_07040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06912 screenA121100Boundary07040 screenA121100Rows06912_07040 :=
  screenA121100Block06912_06976.append screenA121100Block06976_07040

def screenA121100Rows07040_07104 : List CellEndpoint := screenA121100Rows07040_07072++screenA121100Rows07072_07104
theorem screenA121100Block07040_07104 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07040 screenA121100Boundary07104 screenA121100Rows07040_07104 :=
  screenA121100Block07040_07072.append screenA121100Block07072_07104

def screenA121100Rows07104_07168 : List CellEndpoint := screenA121100Rows07104_07136++screenA121100Rows07136_07168
theorem screenA121100Block07104_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07104 screenA121100Boundary07168 screenA121100Rows07104_07168 :=
  screenA121100Block07104_07136.append screenA121100Block07136_07168

def screenA121100Rows07040_07168 : List CellEndpoint := screenA121100Rows07040_07104++screenA121100Rows07104_07168
theorem screenA121100Block07040_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07040 screenA121100Boundary07168 screenA121100Rows07040_07168 :=
  screenA121100Block07040_07104.append screenA121100Block07104_07168

def screenA121100Rows06912_07168 : List CellEndpoint := screenA121100Rows06912_07040++screenA121100Rows07040_07168
theorem screenA121100Block06912_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06912 screenA121100Boundary07168 screenA121100Rows06912_07168 :=
  screenA121100Block06912_07040.append screenA121100Block07040_07168

def screenA121100Rows06656_07168 : List CellEndpoint := screenA121100Rows06656_06912++screenA121100Rows06912_07168
theorem screenA121100Block06656_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06656 screenA121100Boundary07168 screenA121100Rows06656_07168 :=
  screenA121100Block06656_06912.append screenA121100Block06912_07168

end V8.RealModel.ScreenGrid
