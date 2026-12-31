import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows08704_08736 : List CellEndpoint := [
  ⟨3379517,3672062⟩,
  ⟨3379453,3672004⟩,
  ⟨3379389,3671945⟩,
  ⟨3379325,3671886⟩,
  ⟨3379261,3671828⟩,
  ⟨3379197,3671769⟩,
  ⟨3379133,3671710⟩,
  ⟨3379069,3671652⟩,
  ⟨3379005,3671593⟩,
  ⟨3378942,3671534⟩,
  ⟨3378878,3671476⟩,
  ⟨3378814,3671417⟩,
  ⟨3378750,3671358⟩,
  ⟨3378686,3671300⟩,
  ⟨3378622,3671241⟩,
  ⟨3378558,3671182⟩,
  ⟨3378494,3671124⟩,
  ⟨3378430,3671065⟩,
  ⟨3378366,3671007⟩,
  ⟨3378302,3670948⟩,
  ⟨3378238,3670889⟩,
  ⟨3378174,3670831⟩,
  ⟨3378110,3670772⟩,
  ⟨3378047,3670714⟩,
  ⟨3377983,3670655⟩,
  ⟨3377919,3670597⟩,
  ⟨3377855,3670538⟩,
  ⟨3377791,3670479⟩,
  ⟨3377727,3670421⟩,
  ⟨3377663,3670362⟩,
  ⟨3377600,3670304⟩,
  ⟨3377536,3670245⟩
]

theorem screenA114500Block08704_08736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08704 screenA114500Boundary08736 screenA114500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8704 screenA114500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08736_08768 : List CellEndpoint := [
  ⟨3377472,3670187⟩,
  ⟨3377408,3670128⟩,
  ⟨3377344,3670070⟩,
  ⟨3377280,3670011⟩,
  ⟨3377217,3669953⟩,
  ⟨3377153,3669894⟩,
  ⟨3377089,3669836⟩,
  ⟨3377025,3669777⟩,
  ⟨3376961,3669719⟩,
  ⟨3376898,3669660⟩,
  ⟨3376834,3669602⟩,
  ⟨3376770,3669543⟩,
  ⟨3376706,3669485⟩,
  ⟨3376643,3669427⟩,
  ⟨3376579,3669368⟩,
  ⟨3376515,3669310⟩,
  ⟨3376451,3669251⟩,
  ⟨3376388,3669193⟩,
  ⟨3376324,3669134⟩,
  ⟨3376260,3669076⟩,
  ⟨3376196,3669018⟩,
  ⟨3376133,3668959⟩,
  ⟨3376069,3668901⟩,
  ⟨3376005,3668842⟩,
  ⟨3375942,3668784⟩,
  ⟨3375878,3668726⟩,
  ⟨3375814,3668667⟩,
  ⟨3375751,3668609⟩,
  ⟨3375687,3668551⟩,
  ⟨3375623,3668492⟩,
  ⟨3375560,3668434⟩,
  ⟨3375496,3668375⟩
]

theorem screenA114500Block08736_08768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08736 screenA114500Boundary08768 screenA114500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8736 screenA114500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08768_08800 : List CellEndpoint := [
  ⟨3375432,3668317⟩,
  ⟨3375369,3668259⟩,
  ⟨3375305,3668201⟩,
  ⟨3375242,3668142⟩,
  ⟨3375178,3668084⟩,
  ⟨3375114,3668026⟩,
  ⟨3375051,3667967⟩,
  ⟨3374987,3667909⟩,
  ⟨3374923,3667851⟩,
  ⟨3374860,3667792⟩,
  ⟨3374796,3667734⟩,
  ⟨3374733,3667676⟩,
  ⟨3374669,3667618⟩,
  ⟨3374606,3667559⟩,
  ⟨3374542,3667501⟩,
  ⟨3374478,3667443⟩,
  ⟨3374415,3667385⟩,
  ⟨3374351,3667326⟩,
  ⟨3374288,3667268⟩,
  ⟨3374224,3667210⟩,
  ⟨3374161,3667152⟩,
  ⟨3374097,3667093⟩,
  ⟨3374034,3667035⟩,
  ⟨3373970,3666977⟩,
  ⟨3373907,3666919⟩,
  ⟨3373843,3666861⟩,
  ⟨3373780,3666803⟩,
  ⟨3373716,3666744⟩,
  ⟨3373653,3666686⟩,
  ⟨3373589,3666628⟩,
  ⟨3373526,3666570⟩,
  ⟨3373462,3666512⟩
]

theorem screenA114500Block08768_08800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08768 screenA114500Boundary08800 screenA114500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8768 screenA114500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08800_08832 : List CellEndpoint := [
  ⟨3373399,3666454⟩,
  ⟨3373335,3666395⟩,
  ⟨3373272,3666337⟩,
  ⟨3373208,3666279⟩,
  ⟨3373145,3666221⟩,
  ⟨3373082,3666163⟩,
  ⟨3373018,3666105⟩,
  ⟨3372955,3666047⟩,
  ⟨3372891,3665989⟩,
  ⟨3372828,3665930⟩,
  ⟨3372764,3665872⟩,
  ⟨3372701,3665814⟩,
  ⟨3372638,3665756⟩,
  ⟨3372574,3665698⟩,
  ⟨3372511,3665640⟩,
  ⟨3372448,3665582⟩,
  ⟨3372384,3665524⟩,
  ⟨3372321,3665466⟩,
  ⟨3372257,3665408⟩,
  ⟨3372194,3665350⟩,
  ⟨3372131,3665292⟩,
  ⟨3372067,3665234⟩,
  ⟨3372004,3665176⟩,
  ⟨3371941,3665118⟩,
  ⟨3371877,3665060⟩,
  ⟨3371814,3665002⟩,
  ⟨3371751,3664944⟩,
  ⟨3371687,3664886⟩,
  ⟨3371624,3664828⟩,
  ⟨3371561,3664770⟩,
  ⟨3371498,3664712⟩,
  ⟨3371434,3664654⟩
]

theorem screenA114500Block08800_08832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08800 screenA114500Boundary08832 screenA114500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8800 screenA114500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08832_08864 : List CellEndpoint := [
  ⟨3371371,3664596⟩,
  ⟨3371308,3664538⟩,
  ⟨3371244,3664480⟩,
  ⟨3371181,3664422⟩,
  ⟨3371118,3664364⟩,
  ⟨3371055,3664306⟩,
  ⟨3370991,3664248⟩,
  ⟨3370928,3664190⟩,
  ⟨3370865,3664132⟩,
  ⟨3370802,3664074⟩,
  ⟨3370739,3664017⟩,
  ⟨3370675,3663959⟩,
  ⟨3370612,3663901⟩,
  ⟨3370549,3663843⟩,
  ⟨3370486,3663785⟩,
  ⟨3370423,3663727⟩,
  ⟨3370359,3663669⟩,
  ⟨3370296,3663611⟩,
  ⟨3370233,3663553⟩,
  ⟨3370170,3663496⟩,
  ⟨3370107,3663438⟩,
  ⟨3370043,3663380⟩,
  ⟨3369980,3663322⟩,
  ⟨3369917,3663264⟩,
  ⟨3369854,3663206⟩,
  ⟨3369791,3663149⟩,
  ⟨3369728,3663091⟩,
  ⟨3369665,3663033⟩,
  ⟨3369602,3662975⟩,
  ⟨3369538,3662917⟩,
  ⟨3369475,3662860⟩,
  ⟨3369412,3662802⟩
]

theorem screenA114500Block08832_08864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08832 screenA114500Boundary08864 screenA114500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8832 screenA114500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08864_08896 : List CellEndpoint := [
  ⟨3369349,3662744⟩,
  ⟨3369286,3662686⟩,
  ⟨3369223,3662628⟩,
  ⟨3369160,3662571⟩,
  ⟨3369097,3662513⟩,
  ⟨3369034,3662455⟩,
  ⟨3368971,3662397⟩,
  ⟨3368908,3662340⟩,
  ⟨3368845,3662282⟩,
  ⟨3368782,3662224⟩,
  ⟨3368719,3662167⟩,
  ⟨3368656,3662109⟩,
  ⟨3368593,3662051⟩,
  ⟨3368530,3661993⟩,
  ⟨3368467,3661936⟩,
  ⟨3368404,3661878⟩,
  ⟨3368341,3661820⟩,
  ⟨3368278,3661763⟩,
  ⟨3368215,3661705⟩,
  ⟨3368152,3661647⟩,
  ⟨3368089,3661590⟩,
  ⟨3368026,3661532⟩,
  ⟨3367963,3661474⟩,
  ⟨3367900,3661417⟩,
  ⟨3367837,3661359⟩,
  ⟨3367774,3661301⟩,
  ⟨3367711,3661244⟩,
  ⟨3367648,3661186⟩,
  ⟨3367585,3661128⟩,
  ⟨3367522,3661071⟩,
  ⟨3367459,3661013⟩,
  ⟨3367396,3660956⟩
]

theorem screenA114500Block08864_08896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08864 screenA114500Boundary08896 screenA114500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8864 screenA114500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08896_08928 : List CellEndpoint := [
  ⟨3367333,3660898⟩,
  ⟨3367270,3660840⟩,
  ⟨3367208,3660783⟩,
  ⟨3367145,3660725⟩,
  ⟨3367082,3660668⟩,
  ⟨3367019,3660610⟩,
  ⟨3366956,3660553⟩,
  ⟨3366893,3660495⟩,
  ⟨3366830,3660437⟩,
  ⟨3366767,3660380⟩,
  ⟨3366705,3660322⟩,
  ⟨3366642,3660265⟩,
  ⟨3366579,3660207⟩,
  ⟨3366516,3660150⟩,
  ⟨3366453,3660092⟩,
  ⟨3366390,3660035⟩,
  ⟨3366327,3659977⟩,
  ⟨3366265,3659920⟩,
  ⟨3366202,3659862⟩,
  ⟨3366139,3659805⟩,
  ⟨3366076,3659747⟩,
  ⟨3366013,3659690⟩,
  ⟨3365951,3659632⟩,
  ⟨3365888,3659575⟩,
  ⟨3365825,3659517⟩,
  ⟨3365762,3659460⟩,
  ⟨3365700,3659402⟩,
  ⟨3365637,3659345⟩,
  ⟨3365574,3659288⟩,
  ⟨3365511,3659230⟩,
  ⟨3365449,3659173⟩,
  ⟨3365386,3659115⟩
]

theorem screenA114500Block08896_08928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08896 screenA114500Boundary08928 screenA114500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8896 screenA114500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08928_08960 : List CellEndpoint := [
  ⟨3365323,3659058⟩,
  ⟨3365260,3659000⟩,
  ⟨3365198,3658943⟩,
  ⟨3365135,3658886⟩,
  ⟨3365072,3658828⟩,
  ⟨3365009,3658771⟩,
  ⟨3364947,3658713⟩,
  ⟨3364884,3658656⟩,
  ⟨3364821,3658599⟩,
  ⟨3364759,3658541⟩,
  ⟨3364696,3658484⟩,
  ⟨3364633,3658427⟩,
  ⟨3364571,3658369⟩,
  ⟨3364508,3658312⟩,
  ⟨3364445,3658255⟩,
  ⟨3364383,3658197⟩,
  ⟨3364320,3658140⟩,
  ⟨3364257,3658083⟩,
  ⟨3364195,3658025⟩,
  ⟨3364132,3657968⟩,
  ⟨3364070,3657911⟩,
  ⟨3364007,3657853⟩,
  ⟨3363944,3657796⟩,
  ⟨3363882,3657739⟩,
  ⟨3363819,3657682⟩,
  ⟨3363757,3657624⟩,
  ⟨3363694,3657567⟩,
  ⟨3363631,3657510⟩,
  ⟨3363569,3657452⟩,
  ⟨3363506,3657395⟩,
  ⟨3363444,3657338⟩,
  ⟨3363381,3657281⟩
]

theorem screenA114500Block08928_08960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08928 screenA114500Boundary08960 screenA114500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8928 screenA114500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08960_08992 : List CellEndpoint := [
  ⟨3363319,3657223⟩,
  ⟨3363256,3657166⟩,
  ⟨3363193,3657109⟩,
  ⟨3363131,3657052⟩,
  ⟨3363068,3656995⟩,
  ⟨3363006,3656937⟩,
  ⟨3362943,3656880⟩,
  ⟨3362881,3656823⟩,
  ⟨3362818,3656766⟩,
  ⟨3362756,3656709⟩,
  ⟨3362693,3656651⟩,
  ⟨3362631,3656594⟩,
  ⟨3362568,3656537⟩,
  ⟨3362506,3656480⟩,
  ⟨3362443,3656423⟩,
  ⟨3362381,3656366⟩,
  ⟨3362319,3656308⟩,
  ⟨3362256,3656251⟩,
  ⟨3362194,3656194⟩,
  ⟨3362131,3656137⟩,
  ⟨3362069,3656080⟩,
  ⟨3362006,3656023⟩,
  ⟨3361944,3655966⟩,
  ⟨3361881,3655909⟩,
  ⟨3361819,3655851⟩,
  ⟨3361757,3655794⟩,
  ⟨3361694,3655737⟩,
  ⟨3361632,3655680⟩,
  ⟨3361569,3655623⟩,
  ⟨3361507,3655566⟩,
  ⟨3361445,3655509⟩,
  ⟨3361382,3655452⟩
]

theorem screenA114500Block08960_08992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08960 screenA114500Boundary08992 screenA114500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8960 screenA114500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08992_09024 : List CellEndpoint := [
  ⟨3361320,3655395⟩,
  ⟨3361258,3655338⟩,
  ⟨3361195,3655281⟩,
  ⟨3361133,3655224⟩,
  ⟨3361071,3655167⟩,
  ⟨3361008,3655110⟩,
  ⟨3360946,3655053⟩,
  ⟨3360884,3654996⟩,
  ⟨3360821,3654939⟩,
  ⟨3360759,3654882⟩,
  ⟨3360697,3654825⟩,
  ⟨3360634,3654768⟩,
  ⟨3360572,3654711⟩,
  ⟨3360510,3654654⟩,
  ⟨3360447,3654597⟩,
  ⟨3360385,3654540⟩,
  ⟨3360323,3654483⟩,
  ⟨3360260,3654426⟩,
  ⟨3360198,3654369⟩,
  ⟨3360136,3654312⟩,
  ⟨3360074,3654255⟩,
  ⟨3360011,3654198⟩,
  ⟨3359949,3654141⟩,
  ⟨3359887,3654084⟩,
  ⟨3359825,3654027⟩,
  ⟨3359762,3653970⟩,
  ⟨3359700,3653913⟩,
  ⟨3359638,3653856⟩,
  ⟨3359576,3653799⟩,
  ⟨3359513,3653742⟩,
  ⟨3359451,3653686⟩,
  ⟨3359389,3653629⟩
]

theorem screenA114500Block08992_09024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08992 screenA114500Boundary09024 screenA114500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8992 screenA114500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09024_09056 : List CellEndpoint := [
  ⟨3359327,3653572⟩,
  ⟨3359265,3653515⟩,
  ⟨3359202,3653458⟩,
  ⟨3359140,3653401⟩,
  ⟨3359078,3653344⟩,
  ⟨3359016,3653287⟩,
  ⟨3358954,3653231⟩,
  ⟨3358891,3653174⟩,
  ⟨3358829,3653117⟩,
  ⟨3358767,3653060⟩,
  ⟨3358705,3653003⟩,
  ⟨3358643,3652946⟩,
  ⟨3358581,3652890⟩,
  ⟨3358519,3652833⟩,
  ⟨3358456,3652776⟩,
  ⟨3358394,3652719⟩,
  ⟨3358332,3652662⟩,
  ⟨3358270,3652606⟩,
  ⟨3358208,3652549⟩,
  ⟨3358146,3652492⟩,
  ⟨3358084,3652435⟩,
  ⟨3358022,3652379⟩,
  ⟨3357960,3652322⟩,
  ⟨3357898,3652265⟩,
  ⟨3357836,3652208⟩,
  ⟨3357774,3652152⟩,
  ⟨3357711,3652095⟩,
  ⟨3357649,3652038⟩,
  ⟨3357587,3651981⟩,
  ⟨3357525,3651925⟩,
  ⟨3357463,3651868⟩,
  ⟨3357401,3651811⟩
]

theorem screenA114500Block09024_09056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09024 screenA114500Boundary09056 screenA114500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9024 screenA114500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09056_09088 : List CellEndpoint := [
  ⟨3357339,3651754⟩,
  ⟨3357277,3651698⟩,
  ⟨3357215,3651641⟩,
  ⟨3357153,3651584⟩,
  ⟨3357091,3651528⟩,
  ⟨3357029,3651471⟩,
  ⟨3356967,3651414⟩,
  ⟨3356905,3651358⟩,
  ⟨3356843,3651301⟩,
  ⟨3356781,3651244⟩,
  ⟨3356719,3651188⟩,
  ⟨3356657,3651131⟩,
  ⟨3356595,3651074⟩,
  ⟨3356534,3651018⟩,
  ⟨3356472,3650961⟩,
  ⟨3356410,3650905⟩,
  ⟨3356348,3650848⟩,
  ⟨3356286,3650791⟩,
  ⟨3356224,3650735⟩,
  ⟨3356162,3650678⟩,
  ⟨3356100,3650622⟩,
  ⟨3356038,3650565⟩,
  ⟨3355976,3650508⟩,
  ⟨3355914,3650452⟩,
  ⟨3355852,3650395⟩,
  ⟨3355791,3650339⟩,
  ⟨3355729,3650282⟩,
  ⟨3355667,3650225⟩,
  ⟨3355605,3650169⟩,
  ⟨3355543,3650112⟩,
  ⟨3355481,3650056⟩,
  ⟨3355419,3649999⟩
]

theorem screenA114500Block09056_09088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09056 screenA114500Boundary09088 screenA114500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9056 screenA114500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09088_09120 : List CellEndpoint := [
  ⟨3355358,3649943⟩,
  ⟨3355296,3649886⟩,
  ⟨3355234,3649830⟩,
  ⟨3355172,3649773⟩,
  ⟨3355110,3649717⟩,
  ⟨3355048,3649660⟩,
  ⟨3354987,3649604⟩,
  ⟨3354925,3649547⟩,
  ⟨3354863,3649491⟩,
  ⟨3354801,3649434⟩,
  ⟨3354739,3649378⟩,
  ⟨3354678,3649321⟩,
  ⟨3354616,3649265⟩,
  ⟨3354554,3649208⟩,
  ⟨3354492,3649152⟩,
  ⟨3354430,3649095⟩,
  ⟨3354369,3649039⟩,
  ⟨3354307,3648983⟩,
  ⟨3354245,3648926⟩,
  ⟨3354183,3648870⟩,
  ⟨3354122,3648813⟩,
  ⟨3354060,3648757⟩,
  ⟨3353998,3648700⟩,
  ⟨3353936,3648644⟩,
  ⟨3353875,3648588⟩,
  ⟨3353813,3648531⟩,
  ⟨3353751,3648475⟩,
  ⟨3353690,3648418⟩,
  ⟨3353628,3648362⟩,
  ⟨3353566,3648306⟩,
  ⟨3353504,3648249⟩,
  ⟨3353443,3648193⟩
]

theorem screenA114500Block09088_09120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09088 screenA114500Boundary09120 screenA114500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9088 screenA114500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09120_09152 : List CellEndpoint := [
  ⟨3353381,3648137⟩,
  ⟨3353319,3648080⟩,
  ⟨3353258,3648024⟩,
  ⟨3353196,3647968⟩,
  ⟨3353134,3647911⟩,
  ⟨3353073,3647855⟩,
  ⟨3353011,3647799⟩,
  ⟨3352950,3647742⟩,
  ⟨3352888,3647686⟩,
  ⟨3352826,3647630⟩,
  ⟨3352765,3647573⟩,
  ⟨3352703,3647517⟩,
  ⟨3352641,3647461⟩,
  ⟨3352580,3647404⟩,
  ⟨3352518,3647348⟩,
  ⟨3352457,3647292⟩,
  ⟨3352395,3647236⟩,
  ⟨3352333,3647179⟩,
  ⟨3352272,3647123⟩,
  ⟨3352210,3647067⟩,
  ⟨3352149,3647011⟩,
  ⟨3352087,3646954⟩,
  ⟨3352025,3646898⟩,
  ⟨3351964,3646842⟩,
  ⟨3351902,3646786⟩,
  ⟨3351841,3646729⟩,
  ⟨3351779,3646673⟩,
  ⟨3351718,3646617⟩,
  ⟨3351656,3646561⟩,
  ⟨3351595,3646505⟩,
  ⟨3351533,3646448⟩,
  ⟨3351472,3646392⟩
]

theorem screenA114500Block09120_09152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09120 screenA114500Boundary09152 screenA114500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9120 screenA114500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09152_09184 : List CellEndpoint := [
  ⟨3351410,3646336⟩,
  ⟨3351349,3646280⟩,
  ⟨3351287,3646224⟩,
  ⟨3351226,3646167⟩,
  ⟨3351164,3646111⟩,
  ⟨3351103,3646055⟩,
  ⟨3351041,3645999⟩,
  ⟨3350980,3645943⟩,
  ⟨3350918,3645887⟩,
  ⟨3350857,3645831⟩,
  ⟨3350795,3645774⟩,
  ⟨3350734,3645718⟩,
  ⟨3350673,3645662⟩,
  ⟨3350611,3645606⟩,
  ⟨3350550,3645550⟩,
  ⟨3350488,3645494⟩,
  ⟨3350427,3645438⟩,
  ⟨3350365,3645382⟩,
  ⟨3350304,3645326⟩,
  ⟨3350243,3645270⟩,
  ⟨3350181,3645213⟩,
  ⟨3350120,3645157⟩,
  ⟨3350058,3645101⟩,
  ⟨3349997,3645045⟩,
  ⟨3349936,3644989⟩,
  ⟨3349874,3644933⟩,
  ⟨3349813,3644877⟩,
  ⟨3349752,3644821⟩,
  ⟨3349690,3644765⟩,
  ⟨3349629,3644709⟩,
  ⟨3349568,3644653⟩,
  ⟨3349506,3644597⟩
]

theorem screenA114500Block09152_09184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09152 screenA114500Boundary09184 screenA114500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9152 screenA114500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09184_09216 : List CellEndpoint := [
  ⟨3349445,3644541⟩,
  ⟨3349384,3644485⟩,
  ⟨3349322,3644429⟩,
  ⟨3349261,3644373⟩,
  ⟨3349200,3644317⟩,
  ⟨3349138,3644261⟩,
  ⟨3349077,3644205⟩,
  ⟨3349016,3644149⟩,
  ⟨3348955,3644093⟩,
  ⟨3348893,3644037⟩,
  ⟨3348832,3643981⟩,
  ⟨3348771,3643925⟩,
  ⟨3348709,3643869⟩,
  ⟨3348648,3643813⟩,
  ⟨3348587,3643757⟩,
  ⟨3348526,3643701⟩,
  ⟨3348464,3643645⟩,
  ⟨3348403,3643589⟩,
  ⟨3348342,3643534⟩,
  ⟨3348281,3643478⟩,
  ⟨3348219,3643422⟩,
  ⟨3348158,3643366⟩,
  ⟨3348097,3643310⟩,
  ⟨3348036,3643254⟩,
  ⟨3347975,3643198⟩,
  ⟨3347913,3643142⟩,
  ⟨3347852,3643086⟩,
  ⟨3347791,3643031⟩,
  ⟨3347730,3642975⟩,
  ⟨3347669,3642919⟩,
  ⟨3347607,3642863⟩,
  ⟨3347546,3642807⟩
]

theorem screenA114500Block09184_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09184 screenA114500Boundary09216 screenA114500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9184 screenA114500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08704_08768 : List CellEndpoint := screenA114500Rows08704_08736++screenA114500Rows08736_08768
theorem screenA114500Block08704_08768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08704 screenA114500Boundary08768 screenA114500Rows08704_08768 :=
  screenA114500Block08704_08736.append screenA114500Block08736_08768

def screenA114500Rows08768_08832 : List CellEndpoint := screenA114500Rows08768_08800++screenA114500Rows08800_08832
theorem screenA114500Block08768_08832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08768 screenA114500Boundary08832 screenA114500Rows08768_08832 :=
  screenA114500Block08768_08800.append screenA114500Block08800_08832

def screenA114500Rows08704_08832 : List CellEndpoint := screenA114500Rows08704_08768++screenA114500Rows08768_08832
theorem screenA114500Block08704_08832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08704 screenA114500Boundary08832 screenA114500Rows08704_08832 :=
  screenA114500Block08704_08768.append screenA114500Block08768_08832

def screenA114500Rows08832_08896 : List CellEndpoint := screenA114500Rows08832_08864++screenA114500Rows08864_08896
theorem screenA114500Block08832_08896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08832 screenA114500Boundary08896 screenA114500Rows08832_08896 :=
  screenA114500Block08832_08864.append screenA114500Block08864_08896

def screenA114500Rows08896_08960 : List CellEndpoint := screenA114500Rows08896_08928++screenA114500Rows08928_08960
theorem screenA114500Block08896_08960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08896 screenA114500Boundary08960 screenA114500Rows08896_08960 :=
  screenA114500Block08896_08928.append screenA114500Block08928_08960

def screenA114500Rows08832_08960 : List CellEndpoint := screenA114500Rows08832_08896++screenA114500Rows08896_08960
theorem screenA114500Block08832_08960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08832 screenA114500Boundary08960 screenA114500Rows08832_08960 :=
  screenA114500Block08832_08896.append screenA114500Block08896_08960

def screenA114500Rows08704_08960 : List CellEndpoint := screenA114500Rows08704_08832++screenA114500Rows08832_08960
theorem screenA114500Block08704_08960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08704 screenA114500Boundary08960 screenA114500Rows08704_08960 :=
  screenA114500Block08704_08832.append screenA114500Block08832_08960

def screenA114500Rows08960_09024 : List CellEndpoint := screenA114500Rows08960_08992++screenA114500Rows08992_09024
theorem screenA114500Block08960_09024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08960 screenA114500Boundary09024 screenA114500Rows08960_09024 :=
  screenA114500Block08960_08992.append screenA114500Block08992_09024

def screenA114500Rows09024_09088 : List CellEndpoint := screenA114500Rows09024_09056++screenA114500Rows09056_09088
theorem screenA114500Block09024_09088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09024 screenA114500Boundary09088 screenA114500Rows09024_09088 :=
  screenA114500Block09024_09056.append screenA114500Block09056_09088

def screenA114500Rows08960_09088 : List CellEndpoint := screenA114500Rows08960_09024++screenA114500Rows09024_09088
theorem screenA114500Block08960_09088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08960 screenA114500Boundary09088 screenA114500Rows08960_09088 :=
  screenA114500Block08960_09024.append screenA114500Block09024_09088

def screenA114500Rows09088_09152 : List CellEndpoint := screenA114500Rows09088_09120++screenA114500Rows09120_09152
theorem screenA114500Block09088_09152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09088 screenA114500Boundary09152 screenA114500Rows09088_09152 :=
  screenA114500Block09088_09120.append screenA114500Block09120_09152

def screenA114500Rows09152_09216 : List CellEndpoint := screenA114500Rows09152_09184++screenA114500Rows09184_09216
theorem screenA114500Block09152_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09152 screenA114500Boundary09216 screenA114500Rows09152_09216 :=
  screenA114500Block09152_09184.append screenA114500Block09184_09216

def screenA114500Rows09088_09216 : List CellEndpoint := screenA114500Rows09088_09152++screenA114500Rows09152_09216
theorem screenA114500Block09088_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09088 screenA114500Boundary09216 screenA114500Rows09088_09216 :=
  screenA114500Block09088_09152.append screenA114500Block09152_09216

def screenA114500Rows08960_09216 : List CellEndpoint := screenA114500Rows08960_09088++screenA114500Rows09088_09216
theorem screenA114500Block08960_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08960 screenA114500Boundary09216 screenA114500Rows08960_09216 :=
  screenA114500Block08960_09088.append screenA114500Block09088_09216

def screenA114500Rows08704_09216 : List CellEndpoint := screenA114500Rows08704_08960++screenA114500Rows08960_09216
theorem screenA114500Block08704_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08704 screenA114500Boundary09216 screenA114500Rows08704_09216 :=
  screenA114500Block08704_08960.append screenA114500Block08960_09216

end V8.RealModel.ScreenGrid
