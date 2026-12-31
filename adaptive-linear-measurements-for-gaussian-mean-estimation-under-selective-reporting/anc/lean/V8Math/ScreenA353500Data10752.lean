import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows10752_10784 : List CellEndpoint := [
  ⟨3585196,3864198⟩,
  ⟨3585147,3864153⟩,
  ⟨3585097,3864107⟩,
  ⟨3585048,3864062⟩,
  ⟨3584999,3864016⟩,
  ⟨3584949,3863971⟩,
  ⟨3584900,3863926⟩,
  ⟨3584851,3863880⟩,
  ⟨3584801,3863835⟩,
  ⟨3584752,3863789⟩,
  ⟨3584703,3863744⟩,
  ⟨3584653,3863699⟩,
  ⟨3584604,3863653⟩,
  ⟨3584555,3863608⟩,
  ⟨3584505,3863563⟩,
  ⟨3584456,3863517⟩,
  ⟨3584407,3863472⟩,
  ⟨3584357,3863427⟩,
  ⟨3584308,3863381⟩,
  ⟨3584259,3863336⟩,
  ⟨3584209,3863290⟩,
  ⟨3584160,3863245⟩,
  ⟨3584111,3863200⟩,
  ⟨3584062,3863155⟩,
  ⟨3584012,3863109⟩,
  ⟨3583963,3863064⟩,
  ⟨3583914,3863019⟩,
  ⟨3583864,3862973⟩,
  ⟨3583815,3862928⟩,
  ⟨3583766,3862883⟩,
  ⟨3583717,3862837⟩,
  ⟨3583667,3862792⟩
]

theorem screenA353500Block10752_10784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10752 screenA353500Boundary10784 screenA353500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10752 screenA353500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10784_10816 : List CellEndpoint := [
  ⟨3583618,3862747⟩,
  ⟨3583569,3862701⟩,
  ⟨3583520,3862656⟩,
  ⟨3583470,3862611⟩,
  ⟨3583421,3862566⟩,
  ⟨3583372,3862520⟩,
  ⟨3583323,3862475⟩,
  ⟨3583273,3862430⟩,
  ⟨3583224,3862385⟩,
  ⟨3583175,3862339⟩,
  ⟨3583126,3862294⟩,
  ⟨3583076,3862249⟩,
  ⟨3583027,3862204⟩,
  ⟨3582978,3862158⟩,
  ⟨3582929,3862113⟩,
  ⟨3582880,3862068⟩,
  ⟨3582830,3862023⟩,
  ⟨3582781,3861977⟩,
  ⟨3582732,3861932⟩,
  ⟨3582683,3861887⟩,
  ⟨3582634,3861842⟩,
  ⟨3582584,3861796⟩,
  ⟨3582535,3861751⟩,
  ⟨3582486,3861706⟩,
  ⟨3582437,3861661⟩,
  ⟨3582388,3861616⟩,
  ⟨3582339,3861570⟩,
  ⟨3582289,3861525⟩,
  ⟨3582240,3861480⟩,
  ⟨3582191,3861435⟩,
  ⟨3582142,3861390⟩,
  ⟨3582093,3861345⟩
]

theorem screenA353500Block10784_10816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10784 screenA353500Boundary10816 screenA353500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10784 screenA353500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10816_10848 : List CellEndpoint := [
  ⟨3582044,3861299⟩,
  ⟨3581995,3861254⟩,
  ⟨3581945,3861209⟩,
  ⟨3581896,3861164⟩,
  ⟨3581847,3861119⟩,
  ⟨3581798,3861074⟩,
  ⟨3581749,3861028⟩,
  ⟨3581700,3860983⟩,
  ⟨3581651,3860938⟩,
  ⟨3581602,3860893⟩,
  ⟨3581553,3860848⟩,
  ⟨3581503,3860803⟩,
  ⟨3581454,3860758⟩,
  ⟨3581405,3860712⟩,
  ⟨3581356,3860667⟩,
  ⟨3581307,3860622⟩,
  ⟨3581258,3860577⟩,
  ⟨3581209,3860532⟩,
  ⟨3581160,3860487⟩,
  ⟨3581111,3860442⟩,
  ⟨3581062,3860397⟩,
  ⟨3581013,3860352⟩,
  ⟨3580963,3860306⟩,
  ⟨3580914,3860261⟩,
  ⟨3580865,3860216⟩,
  ⟨3580816,3860171⟩,
  ⟨3580767,3860126⟩,
  ⟨3580718,3860081⟩,
  ⟨3580669,3860036⟩,
  ⟨3580620,3859991⟩,
  ⟨3580571,3859946⟩,
  ⟨3580522,3859901⟩
]

theorem screenA353500Block10816_10848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10816 screenA353500Boundary10848 screenA353500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10816 screenA353500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10848_10880 : List CellEndpoint := [
  ⟨3580473,3859856⟩,
  ⟨3580424,3859811⟩,
  ⟨3580375,3859766⟩,
  ⟨3580326,3859721⟩,
  ⟨3580277,3859676⟩,
  ⟨3580228,3859631⟩,
  ⟨3580179,3859586⟩,
  ⟨3580130,3859540⟩,
  ⟨3580081,3859495⟩,
  ⟨3580032,3859450⟩,
  ⟨3579983,3859405⟩,
  ⟨3579934,3859360⟩,
  ⟨3579885,3859315⟩,
  ⟨3579836,3859270⟩,
  ⟨3579787,3859225⟩,
  ⟨3579738,3859180⟩,
  ⟨3579689,3859135⟩,
  ⟨3579640,3859090⟩,
  ⟨3579591,3859045⟩,
  ⟨3579542,3859000⟩,
  ⟨3579493,3858955⟩,
  ⟨3579444,3858910⟩,
  ⟨3579395,3858865⟩,
  ⟨3579346,3858821⟩,
  ⟨3579297,3858776⟩,
  ⟨3579248,3858731⟩,
  ⟨3579199,3858686⟩,
  ⟨3579151,3858641⟩,
  ⟨3579102,3858596⟩,
  ⟨3579053,3858551⟩,
  ⟨3579004,3858506⟩,
  ⟨3578955,3858461⟩
]

theorem screenA353500Block10848_10880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10848 screenA353500Boundary10880 screenA353500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10848 screenA353500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10880_10912 : List CellEndpoint := [
  ⟨3578906,3858416⟩,
  ⟨3578857,3858371⟩,
  ⟨3578808,3858326⟩,
  ⟨3578759,3858281⟩,
  ⟨3578710,3858236⟩,
  ⟨3578661,3858191⟩,
  ⟨3578613,3858146⟩,
  ⟨3578564,3858101⟩,
  ⟨3578515,3858057⟩,
  ⟨3578466,3858012⟩,
  ⟨3578417,3857967⟩,
  ⟨3578368,3857922⟩,
  ⟨3578319,3857877⟩,
  ⟨3578270,3857832⟩,
  ⟨3578222,3857787⟩,
  ⟨3578173,3857742⟩,
  ⟨3578124,3857697⟩,
  ⟨3578075,3857653⟩,
  ⟨3578026,3857608⟩,
  ⟨3577977,3857563⟩,
  ⟨3577928,3857518⟩,
  ⟨3577880,3857473⟩,
  ⟨3577831,3857428⟩,
  ⟨3577782,3857383⟩,
  ⟨3577733,3857339⟩,
  ⟨3577684,3857294⟩,
  ⟨3577636,3857249⟩,
  ⟨3577587,3857204⟩,
  ⟨3577538,3857159⟩,
  ⟨3577489,3857114⟩,
  ⟨3577440,3857070⟩,
  ⟨3577391,3857025⟩
]

theorem screenA353500Block10880_10912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10880 screenA353500Boundary10912 screenA353500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10880 screenA353500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10912_10944 : List CellEndpoint := [
  ⟨3577343,3856980⟩,
  ⟨3577294,3856935⟩,
  ⟨3577245,3856890⟩,
  ⟨3577196,3856845⟩,
  ⟨3577148,3856801⟩,
  ⟨3577099,3856756⟩,
  ⟨3577050,3856711⟩,
  ⟨3577001,3856666⟩,
  ⟨3576952,3856621⟩,
  ⟨3576904,3856577⟩,
  ⟨3576855,3856532⟩,
  ⟨3576806,3856487⟩,
  ⟨3576757,3856442⟩,
  ⟨3576709,3856398⟩,
  ⟨3576660,3856353⟩,
  ⟨3576611,3856308⟩,
  ⟨3576562,3856263⟩,
  ⟨3576514,3856218⟩,
  ⟨3576465,3856174⟩,
  ⟨3576416,3856129⟩,
  ⟨3576368,3856084⟩,
  ⟨3576319,3856039⟩,
  ⟨3576270,3855995⟩,
  ⟨3576221,3855950⟩,
  ⟨3576173,3855905⟩,
  ⟨3576124,3855861⟩,
  ⟨3576075,3855816⟩,
  ⟨3576027,3855771⟩,
  ⟨3575978,3855726⟩,
  ⟨3575929,3855682⟩,
  ⟨3575881,3855637⟩,
  ⟨3575832,3855592⟩
]

theorem screenA353500Block10912_10944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10912 screenA353500Boundary10944 screenA353500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10912 screenA353500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10944_10976 : List CellEndpoint := [
  ⟨3575783,3855548⟩,
  ⟨3575734,3855503⟩,
  ⟨3575686,3855458⟩,
  ⟨3575637,3855413⟩,
  ⟨3575588,3855369⟩,
  ⟨3575540,3855324⟩,
  ⟨3575491,3855279⟩,
  ⟨3575442,3855235⟩,
  ⟨3575394,3855190⟩,
  ⟨3575345,3855145⟩,
  ⟨3575297,3855101⟩,
  ⟨3575248,3855056⟩,
  ⟨3575199,3855011⟩,
  ⟨3575151,3854967⟩,
  ⟨3575102,3854922⟩,
  ⟨3575053,3854877⟩,
  ⟨3575005,3854833⟩,
  ⟨3574956,3854788⟩,
  ⟨3574908,3854743⟩,
  ⟨3574859,3854699⟩,
  ⟨3574810,3854654⟩,
  ⟨3574762,3854610⟩,
  ⟨3574713,3854565⟩,
  ⟨3574664,3854520⟩,
  ⟨3574616,3854476⟩,
  ⟨3574567,3854431⟩,
  ⟨3574519,3854386⟩,
  ⟨3574470,3854342⟩,
  ⟨3574422,3854297⟩,
  ⟨3574373,3854253⟩,
  ⟨3574324,3854208⟩,
  ⟨3574276,3854163⟩
]

theorem screenA353500Block10944_10976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10944 screenA353500Boundary10976 screenA353500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10944 screenA353500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10976_11008 : List CellEndpoint := [
  ⟨3574227,3854119⟩,
  ⟨3574179,3854074⟩,
  ⟨3574130,3854030⟩,
  ⟨3574082,3853985⟩,
  ⟨3574033,3853941⟩,
  ⟨3573984,3853896⟩,
  ⟨3573936,3853851⟩,
  ⟨3573887,3853807⟩,
  ⟨3573839,3853762⟩,
  ⟨3573790,3853718⟩,
  ⟨3573742,3853673⟩,
  ⟨3573693,3853629⟩,
  ⟨3573645,3853584⟩,
  ⟨3573596,3853540⟩,
  ⟨3573548,3853495⟩,
  ⟨3573499,3853450⟩,
  ⟨3573451,3853406⟩,
  ⟨3573402,3853361⟩,
  ⟨3573354,3853317⟩,
  ⟨3573305,3853272⟩,
  ⟨3573257,3853228⟩,
  ⟨3573208,3853183⟩,
  ⟨3573160,3853139⟩,
  ⟨3573111,3853094⟩,
  ⟨3573063,3853050⟩,
  ⟨3573014,3853005⟩,
  ⟨3572966,3852961⟩,
  ⟨3572917,3852916⟩,
  ⟨3572869,3852872⟩,
  ⟨3572820,3852827⟩,
  ⟨3572772,3852783⟩,
  ⟨3572723,3852738⟩
]

theorem screenA353500Block10976_11008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10976 screenA353500Boundary11008 screenA353500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10976 screenA353500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11008_11040 : List CellEndpoint := [
  ⟨3572675,3852694⟩,
  ⟨3572627,3852649⟩,
  ⟨3572578,3852605⟩,
  ⟨3572530,3852561⟩,
  ⟨3572481,3852516⟩,
  ⟨3572433,3852472⟩,
  ⟨3572384,3852427⟩,
  ⟨3572336,3852383⟩,
  ⟨3572287,3852338⟩,
  ⟨3572239,3852294⟩,
  ⟨3572191,3852249⟩,
  ⟨3572142,3852205⟩,
  ⟨3572094,3852161⟩,
  ⟨3572045,3852116⟩,
  ⟨3571997,3852072⟩,
  ⟨3571949,3852027⟩,
  ⟨3571900,3851983⟩,
  ⟨3571852,3851938⟩,
  ⟨3571803,3851894⟩,
  ⟨3571755,3851850⟩,
  ⟨3571707,3851805⟩,
  ⟨3571658,3851761⟩,
  ⟨3571610,3851716⟩,
  ⟨3571561,3851672⟩,
  ⟨3571513,3851628⟩,
  ⟨3571465,3851583⟩,
  ⟨3571416,3851539⟩,
  ⟨3571368,3851494⟩,
  ⟨3571320,3851450⟩,
  ⟨3571271,3851406⟩,
  ⟨3571223,3851361⟩,
  ⟨3571175,3851317⟩
]

theorem screenA353500Block11008_11040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11008 screenA353500Boundary11040 screenA353500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11008 screenA353500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11040_11072 : List CellEndpoint := [
  ⟨3571126,3851273⟩,
  ⟨3571078,3851228⟩,
  ⟨3571030,3851184⟩,
  ⟨3570981,3851140⟩,
  ⟨3570933,3851095⟩,
  ⟨3570885,3851051⟩,
  ⟨3570836,3851007⟩,
  ⟨3570788,3850962⟩,
  ⟨3570740,3850918⟩,
  ⟨3570691,3850874⟩,
  ⟨3570643,3850829⟩,
  ⟨3570595,3850785⟩,
  ⟨3570546,3850741⟩,
  ⟨3570498,3850696⟩,
  ⟨3570450,3850652⟩,
  ⟨3570402,3850608⟩,
  ⟨3570353,3850563⟩,
  ⟨3570305,3850519⟩,
  ⟨3570257,3850475⟩,
  ⟨3570208,3850431⟩,
  ⟨3570160,3850386⟩,
  ⟨3570112,3850342⟩,
  ⟨3570064,3850298⟩,
  ⟨3570015,3850253⟩,
  ⟨3569967,3850209⟩,
  ⟨3569919,3850165⟩,
  ⟨3569871,3850121⟩,
  ⟨3569822,3850076⟩,
  ⟨3569774,3850032⟩,
  ⟨3569726,3849988⟩,
  ⟨3569678,3849944⟩,
  ⟨3569629,3849899⟩
]

theorem screenA353500Block11040_11072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11040 screenA353500Boundary11072 screenA353500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11040 screenA353500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11072_11104 : List CellEndpoint := [
  ⟨3569581,3849855⟩,
  ⟨3569533,3849811⟩,
  ⟨3569485,3849767⟩,
  ⟨3569436,3849722⟩,
  ⟨3569388,3849678⟩,
  ⟨3569340,3849634⟩,
  ⟨3569292,3849590⟩,
  ⟨3569244,3849545⟩,
  ⟨3569195,3849501⟩,
  ⟨3569147,3849457⟩,
  ⟨3569099,3849413⟩,
  ⟨3569051,3849369⟩,
  ⟨3569003,3849324⟩,
  ⟨3568954,3849280⟩,
  ⟨3568906,3849236⟩,
  ⟨3568858,3849192⟩,
  ⟨3568810,3849148⟩,
  ⟨3568762,3849103⟩,
  ⟨3568714,3849059⟩,
  ⟨3568665,3849015⟩,
  ⟨3568617,3848971⟩,
  ⟨3568569,3848927⟩,
  ⟨3568521,3848883⟩,
  ⟨3568473,3848838⟩,
  ⟨3568425,3848794⟩,
  ⟨3568377,3848750⟩,
  ⟨3568328,3848706⟩,
  ⟨3568280,3848662⟩,
  ⟨3568232,3848618⟩,
  ⟨3568184,3848573⟩,
  ⟨3568136,3848529⟩,
  ⟨3568088,3848485⟩
]

theorem screenA353500Block11072_11104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11072 screenA353500Boundary11104 screenA353500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11072 screenA353500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11104_11136 : List CellEndpoint := [
  ⟨3568040,3848441⟩,
  ⟨3567992,3848397⟩,
  ⟨3567943,3848353⟩,
  ⟨3567895,3848309⟩,
  ⟨3567847,3848265⟩,
  ⟨3567799,3848220⟩,
  ⟨3567751,3848176⟩,
  ⟨3567703,3848132⟩,
  ⟨3567655,3848088⟩,
  ⟨3567607,3848044⟩,
  ⟨3567559,3848000⟩,
  ⟨3567511,3847956⟩,
  ⟨3567463,3847912⟩,
  ⟨3567414,3847868⟩,
  ⟨3567366,3847824⟩,
  ⟨3567318,3847779⟩,
  ⟨3567270,3847735⟩,
  ⟨3567222,3847691⟩,
  ⟨3567174,3847647⟩,
  ⟨3567126,3847603⟩,
  ⟨3567078,3847559⟩,
  ⟨3567030,3847515⟩,
  ⟨3566982,3847471⟩,
  ⟨3566934,3847427⟩,
  ⟨3566886,3847383⟩,
  ⟨3566838,3847339⟩,
  ⟨3566790,3847295⟩,
  ⟨3566742,3847251⟩,
  ⟨3566694,3847207⟩,
  ⟨3566646,3847163⟩,
  ⟨3566598,3847119⟩,
  ⟨3566550,3847075⟩
]

theorem screenA353500Block11104_11136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11104 screenA353500Boundary11136 screenA353500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11104 screenA353500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11136_11168 : List CellEndpoint := [
  ⟨3566502,3847031⟩,
  ⟨3566454,3846987⟩,
  ⟨3566406,3846943⟩,
  ⟨3566358,3846899⟩,
  ⟨3566310,3846855⟩,
  ⟨3566262,3846811⟩,
  ⟨3566214,3846767⟩,
  ⟨3566166,3846723⟩,
  ⟨3566118,3846679⟩,
  ⟨3566070,3846635⟩,
  ⟨3566022,3846591⟩,
  ⟨3565974,3846547⟩,
  ⟨3565926,3846503⟩,
  ⟨3565878,3846459⟩,
  ⟨3565830,3846415⟩,
  ⟨3565782,3846371⟩,
  ⟨3565734,3846327⟩,
  ⟨3565686,3846283⟩,
  ⟨3565638,3846239⟩,
  ⟨3565590,3846195⟩,
  ⟨3565542,3846151⟩,
  ⟨3565494,3846107⟩,
  ⟨3565446,3846063⟩,
  ⟨3565398,3846019⟩,
  ⟨3565351,3845975⟩,
  ⟨3565303,3845931⟩,
  ⟨3565255,3845887⟩,
  ⟨3565207,3845843⟩,
  ⟨3565159,3845799⟩,
  ⟨3565111,3845756⟩,
  ⟨3565063,3845712⟩,
  ⟨3565015,3845668⟩
]

theorem screenA353500Block11136_11168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11136 screenA353500Boundary11168 screenA353500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11136 screenA353500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11168_11200 : List CellEndpoint := [
  ⟨3564967,3845624⟩,
  ⟨3564919,3845580⟩,
  ⟨3564872,3845536⟩,
  ⟨3564824,3845492⟩,
  ⟨3564776,3845448⟩,
  ⟨3564728,3845404⟩,
  ⟨3564680,3845360⟩,
  ⟨3564632,3845317⟩,
  ⟨3564584,3845273⟩,
  ⟨3564536,3845229⟩,
  ⟨3564489,3845185⟩,
  ⟨3564441,3845141⟩,
  ⟨3564393,3845097⟩,
  ⟨3564345,3845053⟩,
  ⟨3564297,3845009⟩,
  ⟨3564249,3844966⟩,
  ⟨3564201,3844922⟩,
  ⟨3564154,3844878⟩,
  ⟨3564106,3844834⟩,
  ⟨3564058,3844790⟩,
  ⟨3564010,3844746⟩,
  ⟨3563962,3844702⟩,
  ⟨3563914,3844659⟩,
  ⟨3563867,3844615⟩,
  ⟨3563819,3844571⟩,
  ⟨3563771,3844527⟩,
  ⟨3563723,3844483⟩,
  ⟨3563675,3844440⟩,
  ⟨3563628,3844396⟩,
  ⟨3563580,3844352⟩,
  ⟨3563532,3844308⟩,
  ⟨3563484,3844264⟩
]

theorem screenA353500Block11168_11200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11168 screenA353500Boundary11200 screenA353500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11168 screenA353500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11200_11232 : List CellEndpoint := [
  ⟨3563436,3844221⟩,
  ⟨3563389,3844177⟩,
  ⟨3563341,3844133⟩,
  ⟨3563293,3844089⟩,
  ⟨3563245,3844045⟩,
  ⟨3563197,3844002⟩,
  ⟨3563150,3843958⟩,
  ⟨3563102,3843914⟩,
  ⟨3563054,3843870⟩,
  ⟨3563006,3843826⟩,
  ⟨3562959,3843783⟩,
  ⟨3562911,3843739⟩,
  ⟨3562863,3843695⟩,
  ⟨3562815,3843651⟩,
  ⟨3562768,3843608⟩,
  ⟨3562720,3843564⟩,
  ⟨3562672,3843520⟩,
  ⟨3562624,3843476⟩,
  ⟨3562577,3843433⟩,
  ⟨3562529,3843389⟩,
  ⟨3562481,3843345⟩,
  ⟨3562434,3843302⟩,
  ⟨3562386,3843258⟩,
  ⟨3562338,3843214⟩,
  ⟨3562290,3843170⟩,
  ⟨3562243,3843127⟩,
  ⟨3562195,3843083⟩,
  ⟨3562147,3843039⟩,
  ⟨3562100,3842996⟩,
  ⟨3562052,3842952⟩,
  ⟨3562004,3842908⟩,
  ⟨3561957,3842864⟩
]

theorem screenA353500Block11200_11232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11200 screenA353500Boundary11232 screenA353500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11200 screenA353500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11232_11264 : List CellEndpoint := [
  ⟨3561909,3842821⟩,
  ⟨3561861,3842777⟩,
  ⟨3561814,3842733⟩,
  ⟨3561766,3842690⟩,
  ⟨3561718,3842646⟩,
  ⟨3561671,3842602⟩,
  ⟨3561623,3842559⟩,
  ⟨3561575,3842515⟩,
  ⟨3561528,3842471⟩,
  ⟨3561480,3842428⟩,
  ⟨3561432,3842384⟩,
  ⟨3561385,3842340⟩,
  ⟨3561337,3842297⟩,
  ⟨3561290,3842253⟩,
  ⟨3561242,3842210⟩,
  ⟨3561194,3842166⟩,
  ⟨3561147,3842122⟩,
  ⟨3561099,3842079⟩,
  ⟨3561051,3842035⟩,
  ⟨3561004,3841991⟩,
  ⟨3560956,3841948⟩,
  ⟨3560909,3841904⟩,
  ⟨3560861,3841861⟩,
  ⟨3560813,3841817⟩,
  ⟨3560766,3841773⟩,
  ⟨3560718,3841730⟩,
  ⟨3560671,3841686⟩,
  ⟨3560623,3841643⟩,
  ⟨3560575,3841599⟩,
  ⟨3560528,3841555⟩,
  ⟨3560480,3841512⟩,
  ⟨3560433,3841468⟩
]

theorem screenA353500Block11232_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11232 screenA353500Boundary11264 screenA353500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11232 screenA353500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10752_10816 : List CellEndpoint := screenA353500Rows10752_10784++screenA353500Rows10784_10816
theorem screenA353500Block10752_10816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10752 screenA353500Boundary10816 screenA353500Rows10752_10816 :=
  screenA353500Block10752_10784.append screenA353500Block10784_10816

def screenA353500Rows10816_10880 : List CellEndpoint := screenA353500Rows10816_10848++screenA353500Rows10848_10880
theorem screenA353500Block10816_10880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10816 screenA353500Boundary10880 screenA353500Rows10816_10880 :=
  screenA353500Block10816_10848.append screenA353500Block10848_10880

def screenA353500Rows10752_10880 : List CellEndpoint := screenA353500Rows10752_10816++screenA353500Rows10816_10880
theorem screenA353500Block10752_10880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10752 screenA353500Boundary10880 screenA353500Rows10752_10880 :=
  screenA353500Block10752_10816.append screenA353500Block10816_10880

def screenA353500Rows10880_10944 : List CellEndpoint := screenA353500Rows10880_10912++screenA353500Rows10912_10944
theorem screenA353500Block10880_10944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10880 screenA353500Boundary10944 screenA353500Rows10880_10944 :=
  screenA353500Block10880_10912.append screenA353500Block10912_10944

def screenA353500Rows10944_11008 : List CellEndpoint := screenA353500Rows10944_10976++screenA353500Rows10976_11008
theorem screenA353500Block10944_11008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10944 screenA353500Boundary11008 screenA353500Rows10944_11008 :=
  screenA353500Block10944_10976.append screenA353500Block10976_11008

def screenA353500Rows10880_11008 : List CellEndpoint := screenA353500Rows10880_10944++screenA353500Rows10944_11008
theorem screenA353500Block10880_11008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10880 screenA353500Boundary11008 screenA353500Rows10880_11008 :=
  screenA353500Block10880_10944.append screenA353500Block10944_11008

def screenA353500Rows10752_11008 : List CellEndpoint := screenA353500Rows10752_10880++screenA353500Rows10880_11008
theorem screenA353500Block10752_11008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10752 screenA353500Boundary11008 screenA353500Rows10752_11008 :=
  screenA353500Block10752_10880.append screenA353500Block10880_11008

def screenA353500Rows11008_11072 : List CellEndpoint := screenA353500Rows11008_11040++screenA353500Rows11040_11072
theorem screenA353500Block11008_11072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11008 screenA353500Boundary11072 screenA353500Rows11008_11072 :=
  screenA353500Block11008_11040.append screenA353500Block11040_11072

def screenA353500Rows11072_11136 : List CellEndpoint := screenA353500Rows11072_11104++screenA353500Rows11104_11136
theorem screenA353500Block11072_11136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11072 screenA353500Boundary11136 screenA353500Rows11072_11136 :=
  screenA353500Block11072_11104.append screenA353500Block11104_11136

def screenA353500Rows11008_11136 : List CellEndpoint := screenA353500Rows11008_11072++screenA353500Rows11072_11136
theorem screenA353500Block11008_11136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11008 screenA353500Boundary11136 screenA353500Rows11008_11136 :=
  screenA353500Block11008_11072.append screenA353500Block11072_11136

def screenA353500Rows11136_11200 : List CellEndpoint := screenA353500Rows11136_11168++screenA353500Rows11168_11200
theorem screenA353500Block11136_11200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11136 screenA353500Boundary11200 screenA353500Rows11136_11200 :=
  screenA353500Block11136_11168.append screenA353500Block11168_11200

def screenA353500Rows11200_11264 : List CellEndpoint := screenA353500Rows11200_11232++screenA353500Rows11232_11264
theorem screenA353500Block11200_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11200 screenA353500Boundary11264 screenA353500Rows11200_11264 :=
  screenA353500Block11200_11232.append screenA353500Block11232_11264

def screenA353500Rows11136_11264 : List CellEndpoint := screenA353500Rows11136_11200++screenA353500Rows11200_11264
theorem screenA353500Block11136_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11136 screenA353500Boundary11264 screenA353500Rows11136_11264 :=
  screenA353500Block11136_11200.append screenA353500Block11200_11264

def screenA353500Rows11008_11264 : List CellEndpoint := screenA353500Rows11008_11136++screenA353500Rows11136_11264
theorem screenA353500Block11008_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11008 screenA353500Boundary11264 screenA353500Rows11008_11264 :=
  screenA353500Block11008_11136.append screenA353500Block11136_11264

def screenA353500Rows10752_11264 : List CellEndpoint := screenA353500Rows10752_11008++screenA353500Rows11008_11264
theorem screenA353500Block10752_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10752 screenA353500Boundary11264 screenA353500Rows10752_11264 :=
  screenA353500Block10752_11008.append screenA353500Block11008_11264

end V8.RealModel.ScreenGrid
