import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows08192_08224 : List CellEndpoint := [
  ⟨3385749,3677782⟩,
  ⟨3385681,3677720⟩,
  ⟨3385613,3677658⟩,
  ⟨3385546,3677595⟩,
  ⟨3385478,3677533⟩,
  ⟨3385410,3677471⟩,
  ⟨3385342,3677409⟩,
  ⟨3385274,3677346⟩,
  ⟨3385206,3677284⟩,
  ⟨3385139,3677222⟩,
  ⟨3385071,3677160⟩,
  ⟨3385003,3677098⟩,
  ⟨3384935,3677035⟩,
  ⟨3384867,3676973⟩,
  ⟨3384800,3676911⟩,
  ⟨3384732,3676849⟩,
  ⟨3384664,3676787⟩,
  ⟨3384596,3676724⟩,
  ⟨3384529,3676662⟩,
  ⟨3384461,3676600⟩,
  ⟨3384393,3676538⟩,
  ⟨3384325,3676476⟩,
  ⟨3384258,3676414⟩,
  ⟨3384190,3676351⟩,
  ⟨3384122,3676289⟩,
  ⟨3384055,3676227⟩,
  ⟨3383987,3676165⟩,
  ⟨3383919,3676103⟩,
  ⟨3383851,3676041⟩,
  ⟨3383784,3675979⟩,
  ⟨3383716,3675917⟩,
  ⟨3383648,3675855⟩
]

theorem screenA104000Block08192_08224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary08224 screenA104000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8192 screenA104000Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08224_08256 : List CellEndpoint := [
  ⟨3383581,3675792⟩,
  ⟨3383513,3675730⟩,
  ⟨3383445,3675668⟩,
  ⟨3383378,3675606⟩,
  ⟨3383310,3675544⟩,
  ⟨3383243,3675482⟩,
  ⟨3383175,3675420⟩,
  ⟨3383107,3675358⟩,
  ⟨3383040,3675296⟩,
  ⟨3382972,3675234⟩,
  ⟨3382905,3675172⟩,
  ⟨3382837,3675110⟩,
  ⟨3382769,3675048⟩,
  ⟨3382702,3674986⟩,
  ⟨3382634,3674924⟩,
  ⟨3382567,3674862⟩,
  ⟨3382499,3674800⟩,
  ⟨3382432,3674738⟩,
  ⟨3382364,3674676⟩,
  ⟨3382296,3674614⟩,
  ⟨3382229,3674552⟩,
  ⟨3382161,3674490⟩,
  ⟨3382094,3674428⟩,
  ⟨3382026,3674366⟩,
  ⟨3381959,3674304⟩,
  ⟨3381891,3674243⟩,
  ⟨3381824,3674181⟩,
  ⟨3381756,3674119⟩,
  ⟨3381689,3674057⟩,
  ⟨3381621,3673995⟩,
  ⟨3381554,3673933⟩,
  ⟨3381487,3673871⟩
]

theorem screenA104000Block08224_08256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08224 screenA104000Boundary08256 screenA104000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8224 screenA104000Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08256_08288 : List CellEndpoint := [
  ⟨3381419,3673809⟩,
  ⟨3381352,3673747⟩,
  ⟨3381284,3673686⟩,
  ⟨3381217,3673624⟩,
  ⟨3381149,3673562⟩,
  ⟨3381082,3673500⟩,
  ⟨3381014,3673438⟩,
  ⟨3380947,3673376⟩,
  ⟨3380880,3673315⟩,
  ⟨3380812,3673253⟩,
  ⟨3380745,3673191⟩,
  ⟨3380678,3673129⟩,
  ⟨3380610,3673067⟩,
  ⟨3380543,3673006⟩,
  ⟨3380475,3672944⟩,
  ⟨3380408,3672882⟩,
  ⟨3380341,3672820⟩,
  ⟨3380273,3672759⟩,
  ⟨3380206,3672697⟩,
  ⟨3380139,3672635⟩,
  ⟨3380071,3672573⟩,
  ⟨3380004,3672512⟩,
  ⟨3379937,3672450⟩,
  ⟨3379869,3672388⟩,
  ⟨3379802,3672326⟩,
  ⟨3379735,3672265⟩,
  ⟨3379668,3672203⟩,
  ⟨3379600,3672141⟩,
  ⟨3379533,3672080⟩,
  ⟨3379466,3672018⟩,
  ⟨3379399,3671956⟩,
  ⟨3379331,3671895⟩
]

theorem screenA104000Block08256_08288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08256 screenA104000Boundary08288 screenA104000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8256 screenA104000Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08288_08320 : List CellEndpoint := [
  ⟨3379264,3671833⟩,
  ⟨3379197,3671771⟩,
  ⟨3379130,3671710⟩,
  ⟨3379062,3671648⟩,
  ⟨3378995,3671586⟩,
  ⟨3378928,3671525⟩,
  ⟨3378861,3671463⟩,
  ⟨3378794,3671402⟩,
  ⟨3378726,3671340⟩,
  ⟨3378659,3671278⟩,
  ⟨3378592,3671217⟩,
  ⟨3378525,3671155⟩,
  ⟨3378458,3671094⟩,
  ⟨3378391,3671032⟩,
  ⟨3378323,3670970⟩,
  ⟨3378256,3670909⟩,
  ⟨3378189,3670847⟩,
  ⟨3378122,3670786⟩,
  ⟨3378055,3670724⟩,
  ⟨3377988,3670663⟩,
  ⟨3377921,3670601⟩,
  ⟨3377854,3670540⟩,
  ⟨3377786,3670478⟩,
  ⟨3377719,3670417⟩,
  ⟨3377652,3670355⟩,
  ⟨3377585,3670294⟩,
  ⟨3377518,3670232⟩,
  ⟨3377451,3670171⟩,
  ⟨3377384,3670109⟩,
  ⟨3377317,3670048⟩,
  ⟨3377250,3669986⟩,
  ⟨3377183,3669925⟩
]

theorem screenA104000Block08288_08320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08288 screenA104000Boundary08320 screenA104000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8288 screenA104000Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08320_08352 : List CellEndpoint := [
  ⟨3377116,3669863⟩,
  ⟨3377049,3669802⟩,
  ⟨3376982,3669740⟩,
  ⟨3376915,3669679⟩,
  ⟨3376848,3669618⟩,
  ⟨3376781,3669556⟩,
  ⟨3376714,3669495⟩,
  ⟨3376647,3669433⟩,
  ⟨3376580,3669372⟩,
  ⟨3376513,3669310⟩,
  ⟨3376446,3669249⟩,
  ⟨3376379,3669188⟩,
  ⟨3376312,3669126⟩,
  ⟨3376245,3669065⟩,
  ⟨3376178,3669004⟩,
  ⟨3376111,3668942⟩,
  ⟨3376044,3668881⟩,
  ⟨3375977,3668820⟩,
  ⟨3375910,3668758⟩,
  ⟨3375843,3668697⟩,
  ⟨3375777,3668636⟩,
  ⟨3375710,3668574⟩,
  ⟨3375643,3668513⟩,
  ⟨3375576,3668452⟩,
  ⟨3375509,3668390⟩,
  ⟨3375442,3668329⟩,
  ⟨3375375,3668268⟩,
  ⟨3375308,3668206⟩,
  ⟨3375242,3668145⟩,
  ⟨3375175,3668084⟩,
  ⟨3375108,3668023⟩,
  ⟨3375041,3667961⟩
]

theorem screenA104000Block08320_08352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08320 screenA104000Boundary08352 screenA104000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8320 screenA104000Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08352_08384 : List CellEndpoint := [
  ⟨3374974,3667900⟩,
  ⟨3374907,3667839⟩,
  ⟨3374841,3667778⟩,
  ⟨3374774,3667716⟩,
  ⟨3374707,3667655⟩,
  ⟨3374640,3667594⟩,
  ⟨3374573,3667533⟩,
  ⟨3374507,3667472⟩,
  ⟨3374440,3667410⟩,
  ⟨3374373,3667349⟩,
  ⟨3374306,3667288⟩,
  ⟨3374240,3667227⟩,
  ⟨3374173,3667166⟩,
  ⟨3374106,3667105⟩,
  ⟨3374039,3667043⟩,
  ⟨3373973,3666982⟩,
  ⟨3373906,3666921⟩,
  ⟨3373839,3666860⟩,
  ⟨3373772,3666799⟩,
  ⟨3373706,3666738⟩,
  ⟨3373639,3666677⟩,
  ⟨3373572,3666616⟩,
  ⟨3373506,3666554⟩,
  ⟨3373439,3666493⟩,
  ⟨3373372,3666432⟩,
  ⟨3373306,3666371⟩,
  ⟨3373239,3666310⟩,
  ⟨3373172,3666249⟩,
  ⟨3373106,3666188⟩,
  ⟨3373039,3666127⟩,
  ⟨3372972,3666066⟩,
  ⟨3372906,3666005⟩
]

theorem screenA104000Block08352_08384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08352 screenA104000Boundary08384 screenA104000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8352 screenA104000Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08384_08416 : List CellEndpoint := [
  ⟨3372839,3665944⟩,
  ⟨3372773,3665883⟩,
  ⟨3372706,3665822⟩,
  ⟨3372639,3665761⟩,
  ⟨3372573,3665700⟩,
  ⟨3372506,3665639⟩,
  ⟨3372440,3665578⟩,
  ⟨3372373,3665517⟩,
  ⟨3372306,3665456⟩,
  ⟨3372240,3665395⟩,
  ⟨3372173,3665334⟩,
  ⟨3372107,3665273⟩,
  ⟨3372040,3665212⟩,
  ⟨3371974,3665151⟩,
  ⟨3371907,3665090⟩,
  ⟨3371841,3665029⟩,
  ⟨3371774,3664968⟩,
  ⟨3371707,3664907⟩,
  ⟨3371641,3664846⟩,
  ⟨3371574,3664785⟩,
  ⟨3371508,3664724⟩,
  ⟨3371441,3664663⟩,
  ⟨3371375,3664602⟩,
  ⟨3371308,3664542⟩,
  ⟨3371242,3664481⟩,
  ⟨3371176,3664420⟩,
  ⟨3371109,3664359⟩,
  ⟨3371043,3664298⟩,
  ⟨3370976,3664237⟩,
  ⟨3370910,3664176⟩,
  ⟨3370843,3664115⟩,
  ⟨3370777,3664055⟩
]

theorem screenA104000Block08384_08416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08384 screenA104000Boundary08416 screenA104000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8384 screenA104000Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08416_08448 : List CellEndpoint := [
  ⟨3370710,3663994⟩,
  ⟨3370644,3663933⟩,
  ⟨3370578,3663872⟩,
  ⟨3370511,3663811⟩,
  ⟨3370445,3663750⟩,
  ⟨3370378,3663690⟩,
  ⟨3370312,3663629⟩,
  ⟨3370246,3663568⟩,
  ⟨3370179,3663507⟩,
  ⟨3370113,3663446⟩,
  ⟨3370047,3663386⟩,
  ⟨3369980,3663325⟩,
  ⟨3369914,3663264⟩,
  ⟨3369848,3663203⟩,
  ⟨3369781,3663143⟩,
  ⟨3369715,3663082⟩,
  ⟨3369649,3663021⟩,
  ⟨3369582,3662960⟩,
  ⟨3369516,3662900⟩,
  ⟨3369450,3662839⟩,
  ⟨3369383,3662778⟩,
  ⟨3369317,3662718⟩,
  ⟨3369251,3662657⟩,
  ⟨3369185,3662596⟩,
  ⟨3369118,3662536⟩,
  ⟨3369052,3662475⟩,
  ⟨3368986,3662414⟩,
  ⟨3368920,3662353⟩,
  ⟨3368853,3662293⟩,
  ⟨3368787,3662232⟩,
  ⟨3368721,3662172⟩,
  ⟨3368655,3662111⟩
]

theorem screenA104000Block08416_08448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08416 screenA104000Boundary08448 screenA104000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8416 screenA104000Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08448_08480 : List CellEndpoint := [
  ⟨3368588,3662050⟩,
  ⟨3368522,3661990⟩,
  ⟨3368456,3661929⟩,
  ⟨3368390,3661868⟩,
  ⟨3368324,3661808⟩,
  ⟨3368258,3661747⟩,
  ⟨3368191,3661687⟩,
  ⟨3368125,3661626⟩,
  ⟨3368059,3661565⟩,
  ⟨3367993,3661505⟩,
  ⟨3367927,3661444⟩,
  ⟨3367861,3661384⟩,
  ⟨3367794,3661323⟩,
  ⟨3367728,3661263⟩,
  ⟨3367662,3661202⟩,
  ⟨3367596,3661141⟩,
  ⟨3367530,3661081⟩,
  ⟨3367464,3661020⟩,
  ⟨3367398,3660960⟩,
  ⟨3367332,3660899⟩,
  ⟨3367266,3660839⟩,
  ⟨3367199,3660778⟩,
  ⟨3367133,3660718⟩,
  ⟨3367067,3660657⟩,
  ⟨3367001,3660597⟩,
  ⟨3366935,3660536⟩,
  ⟨3366869,3660476⟩,
  ⟨3366803,3660415⟩,
  ⟨3366737,3660355⟩,
  ⟨3366671,3660295⟩,
  ⟨3366605,3660234⟩,
  ⟨3366539,3660174⟩
]

theorem screenA104000Block08448_08480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08448 screenA104000Boundary08480 screenA104000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8448 screenA104000Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08480_08512 : List CellEndpoint := [
  ⟨3366473,3660113⟩,
  ⟨3366407,3660053⟩,
  ⟨3366341,3659992⟩,
  ⟨3366275,3659932⟩,
  ⟨3366209,3659872⟩,
  ⟨3366143,3659811⟩,
  ⟨3366077,3659751⟩,
  ⟨3366011,3659690⟩,
  ⟨3365945,3659630⟩,
  ⟨3365879,3659570⟩,
  ⟨3365813,3659509⟩,
  ⟨3365747,3659449⟩,
  ⟨3365681,3659388⟩,
  ⟨3365615,3659328⟩,
  ⟨3365549,3659268⟩,
  ⟨3365483,3659207⟩,
  ⟨3365417,3659147⟩,
  ⟨3365351,3659087⟩,
  ⟨3365286,3659026⟩,
  ⟨3365220,3658966⟩,
  ⟨3365154,3658906⟩,
  ⟨3365088,3658845⟩,
  ⟨3365022,3658785⟩,
  ⟨3364956,3658725⟩,
  ⟨3364890,3658665⟩,
  ⟨3364824,3658604⟩,
  ⟨3364758,3658544⟩,
  ⟨3364693,3658484⟩,
  ⟨3364627,3658424⟩,
  ⟨3364561,3658363⟩,
  ⟨3364495,3658303⟩,
  ⟨3364429,3658243⟩
]

theorem screenA104000Block08480_08512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08480 screenA104000Boundary08512 screenA104000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8480 screenA104000Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08512_08544 : List CellEndpoint := [
  ⟨3364363,3658183⟩,
  ⟨3364298,3658122⟩,
  ⟨3364232,3658062⟩,
  ⟨3364166,3658002⟩,
  ⟨3364100,3657942⟩,
  ⟨3364034,3657881⟩,
  ⟨3363969,3657821⟩,
  ⟨3363903,3657761⟩,
  ⟨3363837,3657701⟩,
  ⟨3363771,3657641⟩,
  ⟨3363706,3657581⟩,
  ⟨3363640,3657520⟩,
  ⟨3363574,3657460⟩,
  ⟨3363508,3657400⟩,
  ⟨3363443,3657340⟩,
  ⟨3363377,3657280⟩,
  ⟨3363311,3657220⟩,
  ⟨3363245,3657159⟩,
  ⟨3363180,3657099⟩,
  ⟨3363114,3657039⟩,
  ⟨3363048,3656979⟩,
  ⟨3362983,3656919⟩,
  ⟨3362917,3656859⟩,
  ⟨3362851,3656799⟩,
  ⟨3362786,3656739⟩,
  ⟨3362720,3656679⟩,
  ⟨3362654,3656619⟩,
  ⟨3362589,3656558⟩,
  ⟨3362523,3656498⟩,
  ⟨3362457,3656438⟩,
  ⟨3362392,3656378⟩,
  ⟨3362326,3656318⟩
]

theorem screenA104000Block08512_08544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08512 screenA104000Boundary08544 screenA104000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8512 screenA104000Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08544_08576 : List CellEndpoint := [
  ⟨3362261,3656258⟩,
  ⟨3362195,3656198⟩,
  ⟨3362129,3656138⟩,
  ⟨3362064,3656078⟩,
  ⟨3361998,3656018⟩,
  ⟨3361933,3655958⟩,
  ⟨3361867,3655898⟩,
  ⟨3361801,3655838⟩,
  ⟨3361736,3655778⟩,
  ⟨3361670,3655718⟩,
  ⟨3361605,3655658⟩,
  ⟨3361539,3655598⟩,
  ⟨3361474,3655538⟩,
  ⟨3361408,3655478⟩,
  ⟨3361343,3655418⟩,
  ⟨3361277,3655358⟩,
  ⟨3361212,3655298⟩,
  ⟨3361146,3655239⟩,
  ⟨3361080,3655179⟩,
  ⟨3361015,3655119⟩,
  ⟨3360949,3655059⟩,
  ⟨3360884,3654999⟩,
  ⟨3360818,3654939⟩,
  ⟨3360753,3654879⟩,
  ⟨3360688,3654819⟩,
  ⟨3360622,3654759⟩,
  ⟨3360557,3654699⟩,
  ⟨3360491,3654640⟩,
  ⟨3360426,3654580⟩,
  ⟨3360360,3654520⟩,
  ⟨3360295,3654460⟩,
  ⟨3360229,3654400⟩
]

theorem screenA104000Block08544_08576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08544 screenA104000Boundary08576 screenA104000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8544 screenA104000Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08576_08608 : List CellEndpoint := [
  ⟨3360164,3654340⟩,
  ⟨3360098,3654280⟩,
  ⟨3360033,3654221⟩,
  ⟨3359968,3654161⟩,
  ⟨3359902,3654101⟩,
  ⟨3359837,3654041⟩,
  ⟨3359771,3653981⟩,
  ⟨3359706,3653921⟩,
  ⟨3359641,3653862⟩,
  ⟨3359575,3653802⟩,
  ⟨3359510,3653742⟩,
  ⟨3359444,3653682⟩,
  ⟨3359379,3653623⟩,
  ⟨3359314,3653563⟩,
  ⟨3359248,3653503⟩,
  ⟨3359183,3653443⟩,
  ⟨3359118,3653384⟩,
  ⟨3359052,3653324⟩,
  ⟨3358987,3653264⟩,
  ⟨3358922,3653204⟩,
  ⟨3358856,3653145⟩,
  ⟨3358791,3653085⟩,
  ⟨3358726,3653025⟩,
  ⟨3358661,3652966⟩,
  ⟨3358595,3652906⟩,
  ⟨3358530,3652846⟩,
  ⟨3358465,3652786⟩,
  ⟨3358399,3652727⟩,
  ⟨3358334,3652667⟩,
  ⟨3358269,3652607⟩,
  ⟨3358204,3652548⟩,
  ⟨3358138,3652488⟩
]

theorem screenA104000Block08576_08608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08576 screenA104000Boundary08608 screenA104000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8576 screenA104000Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08608_08640 : List CellEndpoint := [
  ⟨3358073,3652428⟩,
  ⟨3358008,3652369⟩,
  ⟨3357943,3652309⟩,
  ⟨3357878,3652250⟩,
  ⟨3357812,3652190⟩,
  ⟨3357747,3652130⟩,
  ⟨3357682,3652071⟩,
  ⟨3357617,3652011⟩,
  ⟨3357552,3651952⟩,
  ⟨3357486,3651892⟩,
  ⟨3357421,3651832⟩,
  ⟨3357356,3651773⟩,
  ⟨3357291,3651713⟩,
  ⟨3357226,3651654⟩,
  ⟨3357161,3651594⟩,
  ⟨3357095,3651534⟩,
  ⟨3357030,3651475⟩,
  ⟨3356965,3651415⟩,
  ⟨3356900,3651356⟩,
  ⟨3356835,3651296⟩,
  ⟨3356770,3651237⟩,
  ⟨3356705,3651177⟩,
  ⟨3356640,3651118⟩,
  ⟨3356575,3651058⟩,
  ⟨3356509,3650999⟩,
  ⟨3356444,3650939⟩,
  ⟨3356379,3650880⟩,
  ⟨3356314,3650820⟩,
  ⟨3356249,3650761⟩,
  ⟨3356184,3650701⟩,
  ⟨3356119,3650642⟩,
  ⟨3356054,3650582⟩
]

theorem screenA104000Block08608_08640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08608 screenA104000Boundary08640 screenA104000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8608 screenA104000Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08640_08672 : List CellEndpoint := [
  ⟨3355989,3650523⟩,
  ⟨3355924,3650463⟩,
  ⟨3355859,3650404⟩,
  ⟨3355794,3650345⟩,
  ⟨3355729,3650285⟩,
  ⟨3355664,3650226⟩,
  ⟨3355599,3650166⟩,
  ⟨3355534,3650107⟩,
  ⟨3355469,3650048⟩,
  ⟨3355404,3649988⟩,
  ⟨3355339,3649929⟩,
  ⟨3355274,3649869⟩,
  ⟨3355209,3649810⟩,
  ⟨3355144,3649751⟩,
  ⟨3355079,3649691⟩,
  ⟨3355014,3649632⟩,
  ⟨3354949,3649572⟩,
  ⟨3354884,3649513⟩,
  ⟨3354819,3649454⟩,
  ⟨3354755,3649394⟩,
  ⟨3354690,3649335⟩,
  ⟨3354625,3649276⟩,
  ⟨3354560,3649216⟩,
  ⟨3354495,3649157⟩,
  ⟨3354430,3649098⟩,
  ⟨3354365,3649039⟩,
  ⟨3354300,3648979⟩,
  ⟨3354235,3648920⟩,
  ⟨3354170,3648861⟩,
  ⟨3354105,3648801⟩,
  ⟨3354041,3648742⟩,
  ⟨3353976,3648683⟩
]

theorem screenA104000Block08640_08672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08640 screenA104000Boundary08672 screenA104000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8640 screenA104000Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08672_08704 : List CellEndpoint := [
  ⟨3353911,3648624⟩,
  ⟨3353846,3648564⟩,
  ⟨3353781,3648505⟩,
  ⟨3353716,3648446⟩,
  ⟨3353652,3648387⟩,
  ⟨3353587,3648327⟩,
  ⟨3353522,3648268⟩,
  ⟨3353457,3648209⟩,
  ⟨3353392,3648150⟩,
  ⟨3353327,3648090⟩,
  ⟨3353263,3648031⟩,
  ⟨3353198,3647972⟩,
  ⟨3353133,3647913⟩,
  ⟨3353068,3647854⟩,
  ⟨3353004,3647794⟩,
  ⟨3352939,3647735⟩,
  ⟨3352874,3647676⟩,
  ⟨3352809,3647617⟩,
  ⟨3352745,3647558⟩,
  ⟨3352680,3647499⟩,
  ⟨3352615,3647440⟩,
  ⟨3352550,3647380⟩,
  ⟨3352486,3647321⟩,
  ⟨3352421,3647262⟩,
  ⟨3352356,3647203⟩,
  ⟨3352291,3647144⟩,
  ⟨3352227,3647085⟩,
  ⟨3352162,3647026⟩,
  ⟨3352097,3646967⟩,
  ⟨3352033,3646908⟩,
  ⟨3351968,3646848⟩,
  ⟨3351903,3646789⟩
]

theorem screenA104000Block08672_08704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08672 screenA104000Boundary08704 screenA104000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 8672 screenA104000Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows08192_08256 : List CellEndpoint := screenA104000Rows08192_08224++screenA104000Rows08224_08256
theorem screenA104000Block08192_08256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary08256 screenA104000Rows08192_08256 :=
  screenA104000Block08192_08224.append screenA104000Block08224_08256

def screenA104000Rows08256_08320 : List CellEndpoint := screenA104000Rows08256_08288++screenA104000Rows08288_08320
theorem screenA104000Block08256_08320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08256 screenA104000Boundary08320 screenA104000Rows08256_08320 :=
  screenA104000Block08256_08288.append screenA104000Block08288_08320

def screenA104000Rows08192_08320 : List CellEndpoint := screenA104000Rows08192_08256++screenA104000Rows08256_08320
theorem screenA104000Block08192_08320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary08320 screenA104000Rows08192_08320 :=
  screenA104000Block08192_08256.append screenA104000Block08256_08320

def screenA104000Rows08320_08384 : List CellEndpoint := screenA104000Rows08320_08352++screenA104000Rows08352_08384
theorem screenA104000Block08320_08384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08320 screenA104000Boundary08384 screenA104000Rows08320_08384 :=
  screenA104000Block08320_08352.append screenA104000Block08352_08384

def screenA104000Rows08384_08448 : List CellEndpoint := screenA104000Rows08384_08416++screenA104000Rows08416_08448
theorem screenA104000Block08384_08448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08384 screenA104000Boundary08448 screenA104000Rows08384_08448 :=
  screenA104000Block08384_08416.append screenA104000Block08416_08448

def screenA104000Rows08320_08448 : List CellEndpoint := screenA104000Rows08320_08384++screenA104000Rows08384_08448
theorem screenA104000Block08320_08448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08320 screenA104000Boundary08448 screenA104000Rows08320_08448 :=
  screenA104000Block08320_08384.append screenA104000Block08384_08448

def screenA104000Rows08192_08448 : List CellEndpoint := screenA104000Rows08192_08320++screenA104000Rows08320_08448
theorem screenA104000Block08192_08448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary08448 screenA104000Rows08192_08448 :=
  screenA104000Block08192_08320.append screenA104000Block08320_08448

def screenA104000Rows08448_08512 : List CellEndpoint := screenA104000Rows08448_08480++screenA104000Rows08480_08512
theorem screenA104000Block08448_08512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08448 screenA104000Boundary08512 screenA104000Rows08448_08512 :=
  screenA104000Block08448_08480.append screenA104000Block08480_08512

def screenA104000Rows08512_08576 : List CellEndpoint := screenA104000Rows08512_08544++screenA104000Rows08544_08576
theorem screenA104000Block08512_08576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08512 screenA104000Boundary08576 screenA104000Rows08512_08576 :=
  screenA104000Block08512_08544.append screenA104000Block08544_08576

def screenA104000Rows08448_08576 : List CellEndpoint := screenA104000Rows08448_08512++screenA104000Rows08512_08576
theorem screenA104000Block08448_08576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08448 screenA104000Boundary08576 screenA104000Rows08448_08576 :=
  screenA104000Block08448_08512.append screenA104000Block08512_08576

def screenA104000Rows08576_08640 : List CellEndpoint := screenA104000Rows08576_08608++screenA104000Rows08608_08640
theorem screenA104000Block08576_08640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08576 screenA104000Boundary08640 screenA104000Rows08576_08640 :=
  screenA104000Block08576_08608.append screenA104000Block08608_08640

def screenA104000Rows08640_08704 : List CellEndpoint := screenA104000Rows08640_08672++screenA104000Rows08672_08704
theorem screenA104000Block08640_08704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08640 screenA104000Boundary08704 screenA104000Rows08640_08704 :=
  screenA104000Block08640_08672.append screenA104000Block08672_08704

def screenA104000Rows08576_08704 : List CellEndpoint := screenA104000Rows08576_08640++screenA104000Rows08640_08704
theorem screenA104000Block08576_08704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08576 screenA104000Boundary08704 screenA104000Rows08576_08704 :=
  screenA104000Block08576_08640.append screenA104000Block08640_08704

def screenA104000Rows08448_08704 : List CellEndpoint := screenA104000Rows08448_08576++screenA104000Rows08576_08704
theorem screenA104000Block08448_08704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08448 screenA104000Boundary08704 screenA104000Rows08448_08704 :=
  screenA104000Block08448_08576.append screenA104000Block08576_08704

def screenA104000Rows08192_08704 : List CellEndpoint := screenA104000Rows08192_08448++screenA104000Rows08448_08704
theorem screenA104000Block08192_08704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary08704 screenA104000Rows08192_08704 :=
  screenA104000Block08192_08448.append screenA104000Block08448_08704

end V8.RealModel.ScreenGrid
