import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows08192_08224 : List CellEndpoint := [
  ⟨3406536,3696883⟩,
  ⟨3406469,3696821⟩,
  ⟨3406402,3696759⟩,
  ⟨3406334,3696697⟩,
  ⟨3406267,3696635⟩,
  ⟨3406199,3696573⟩,
  ⟨3406132,3696511⟩,
  ⟨3406065,3696449⟩,
  ⟨3405997,3696387⟩,
  ⟨3405930,3696325⟩,
  ⟨3405863,3696263⟩,
  ⟨3405795,3696201⟩,
  ⟨3405728,3696139⟩,
  ⟨3405661,3696077⟩,
  ⟨3405594,3696015⟩,
  ⟨3405526,3695953⟩,
  ⟨3405459,3695892⟩,
  ⟨3405392,3695830⟩,
  ⟨3405324,3695768⟩,
  ⟨3405257,3695706⟩,
  ⟨3405190,3695644⟩,
  ⟨3405123,3695582⟩,
  ⟨3405055,3695520⟩,
  ⟨3404988,3695458⟩,
  ⟨3404921,3695397⟩,
  ⟨3404854,3695335⟩,
  ⟨3404787,3695273⟩,
  ⟨3404719,3695211⟩,
  ⟨3404652,3695149⟩,
  ⟨3404585,3695087⟩,
  ⟨3404518,3695026⟩,
  ⟨3404451,3694964⟩
]

theorem screenA111900Block08192_08224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08192 screenA111900Boundary08224 screenA111900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8192 screenA111900Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08224_08256 : List CellEndpoint := [
  ⟨3404383,3694902⟩,
  ⟨3404316,3694840⟩,
  ⟨3404249,3694778⟩,
  ⟨3404182,3694717⟩,
  ⟨3404115,3694655⟩,
  ⟨3404048,3694593⟩,
  ⟨3403980,3694531⟩,
  ⟨3403913,3694470⟩,
  ⟨3403846,3694408⟩,
  ⟨3403779,3694346⟩,
  ⟨3403712,3694284⟩,
  ⟨3403645,3694223⟩,
  ⟨3403578,3694161⟩,
  ⟨3403511,3694099⟩,
  ⟨3403444,3694038⟩,
  ⟨3403376,3693976⟩,
  ⟨3403309,3693914⟩,
  ⟨3403242,3693853⟩,
  ⟨3403175,3693791⟩,
  ⟨3403108,3693729⟩,
  ⟨3403041,3693668⟩,
  ⟨3402974,3693606⟩,
  ⟨3402907,3693544⟩,
  ⟨3402840,3693483⟩,
  ⟨3402773,3693421⟩,
  ⟨3402706,3693359⟩,
  ⟨3402639,3693298⟩,
  ⟨3402572,3693236⟩,
  ⟨3402505,3693174⟩,
  ⟨3402438,3693113⟩,
  ⟨3402371,3693051⟩,
  ⟨3402304,3692990⟩
]

theorem screenA111900Block08224_08256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08224 screenA111900Boundary08256 screenA111900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8224 screenA111900Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08256_08288 : List CellEndpoint := [
  ⟨3402237,3692928⟩,
  ⟨3402170,3692866⟩,
  ⟨3402103,3692805⟩,
  ⟨3402036,3692743⟩,
  ⟨3401969,3692682⟩,
  ⟨3401903,3692620⟩,
  ⟨3401836,3692559⟩,
  ⟨3401769,3692497⟩,
  ⟨3401702,3692436⟩,
  ⟨3401635,3692374⟩,
  ⟨3401568,3692313⟩,
  ⟨3401501,3692251⟩,
  ⟨3401434,3692190⟩,
  ⟨3401367,3692128⟩,
  ⟨3401300,3692067⟩,
  ⟨3401234,3692005⟩,
  ⟨3401167,3691944⟩,
  ⟨3401100,3691882⟩,
  ⟨3401033,3691821⟩,
  ⟨3400966,3691759⟩,
  ⟨3400899,3691698⟩,
  ⟨3400833,3691636⟩,
  ⟨3400766,3691575⟩,
  ⟨3400699,3691513⟩,
  ⟨3400632,3691452⟩,
  ⟨3400565,3691391⟩,
  ⟨3400498,3691329⟩,
  ⟨3400432,3691268⟩,
  ⟨3400365,3691206⟩,
  ⟨3400298,3691145⟩,
  ⟨3400231,3691084⟩,
  ⟨3400165,3691022⟩
]

theorem screenA111900Block08256_08288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08256 screenA111900Boundary08288 screenA111900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8256 screenA111900Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08288_08320 : List CellEndpoint := [
  ⟨3400098,3690961⟩,
  ⟨3400031,3690899⟩,
  ⟨3399964,3690838⟩,
  ⟨3399898,3690777⟩,
  ⟨3399831,3690715⟩,
  ⟨3399764,3690654⟩,
  ⟨3399697,3690593⟩,
  ⟨3399631,3690531⟩,
  ⟨3399564,3690470⟩,
  ⟨3399497,3690409⟩,
  ⟨3399431,3690347⟩,
  ⟨3399364,3690286⟩,
  ⟨3399297,3690225⟩,
  ⟨3399231,3690163⟩,
  ⟨3399164,3690102⟩,
  ⟨3399097,3690041⟩,
  ⟨3399031,3689980⟩,
  ⟨3398964,3689918⟩,
  ⟨3398897,3689857⟩,
  ⟨3398831,3689796⟩,
  ⟨3398764,3689735⟩,
  ⟨3398697,3689673⟩,
  ⟨3398631,3689612⟩,
  ⟨3398564,3689551⟩,
  ⟨3398498,3689490⟩,
  ⟨3398431,3689428⟩,
  ⟨3398364,3689367⟩,
  ⟨3398298,3689306⟩,
  ⟨3398231,3689245⟩,
  ⟨3398165,3689184⟩,
  ⟨3398098,3689122⟩,
  ⟨3398032,3689061⟩
]

theorem screenA111900Block08288_08320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08288 screenA111900Boundary08320 screenA111900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8288 screenA111900Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08320_08352 : List CellEndpoint := [
  ⟨3397965,3689000⟩,
  ⟨3397899,3688939⟩,
  ⟨3397832,3688878⟩,
  ⟨3397765,3688817⟩,
  ⟨3397699,3688756⟩,
  ⟨3397632,3688694⟩,
  ⟨3397566,3688633⟩,
  ⟨3397499,3688572⟩,
  ⟨3397433,3688511⟩,
  ⟨3397366,3688450⟩,
  ⟨3397300,3688389⟩,
  ⟨3397233,3688328⟩,
  ⟨3397167,3688267⟩,
  ⟨3397101,3688206⟩,
  ⟨3397034,3688144⟩,
  ⟨3396968,3688083⟩,
  ⟨3396901,3688022⟩,
  ⟨3396835,3687961⟩,
  ⟨3396768,3687900⟩,
  ⟨3396702,3687839⟩,
  ⟨3396635,3687778⟩,
  ⟨3396569,3687717⟩,
  ⟨3396503,3687656⟩,
  ⟨3396436,3687595⟩,
  ⟨3396370,3687534⟩,
  ⟨3396303,3687473⟩,
  ⟨3396237,3687412⟩,
  ⟨3396171,3687351⟩,
  ⟨3396104,3687290⟩,
  ⟨3396038,3687229⟩,
  ⟨3395972,3687168⟩,
  ⟨3395905,3687107⟩
]

theorem screenA111900Block08320_08352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08320 screenA111900Boundary08352 screenA111900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8320 screenA111900Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08352_08384 : List CellEndpoint := [
  ⟨3395839,3687046⟩,
  ⟨3395773,3686985⟩,
  ⟨3395706,3686924⟩,
  ⟨3395640,3686863⟩,
  ⟨3395574,3686802⟩,
  ⟨3395507,3686741⟩,
  ⟨3395441,3686680⟩,
  ⟨3395375,3686620⟩,
  ⟨3395308,3686559⟩,
  ⟨3395242,3686498⟩,
  ⟨3395176,3686437⟩,
  ⟨3395110,3686376⟩,
  ⟨3395043,3686315⟩,
  ⟨3394977,3686254⟩,
  ⟨3394911,3686193⟩,
  ⟨3394845,3686132⟩,
  ⟨3394778,3686072⟩,
  ⟨3394712,3686011⟩,
  ⟨3394646,3685950⟩,
  ⟨3394580,3685889⟩,
  ⟨3394514,3685828⟩,
  ⟨3394447,3685767⟩,
  ⟨3394381,3685707⟩,
  ⟨3394315,3685646⟩,
  ⟨3394249,3685585⟩,
  ⟨3394183,3685524⟩,
  ⟨3394116,3685463⟩,
  ⟨3394050,3685403⟩,
  ⟨3393984,3685342⟩,
  ⟨3393918,3685281⟩,
  ⟨3393852,3685220⟩,
  ⟨3393786,3685159⟩
]

theorem screenA111900Block08352_08384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08352 screenA111900Boundary08384 screenA111900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8352 screenA111900Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08384_08416 : List CellEndpoint := [
  ⟨3393719,3685099⟩,
  ⟨3393653,3685038⟩,
  ⟨3393587,3684977⟩,
  ⟨3393521,3684916⟩,
  ⟨3393455,3684856⟩,
  ⟨3393389,3684795⟩,
  ⟨3393323,3684734⟩,
  ⟨3393257,3684674⟩,
  ⟨3393191,3684613⟩,
  ⟨3393124,3684552⟩,
  ⟨3393058,3684491⟩,
  ⟨3392992,3684431⟩,
  ⟨3392926,3684370⟩,
  ⟨3392860,3684309⟩,
  ⟨3392794,3684249⟩,
  ⟨3392728,3684188⟩,
  ⟨3392662,3684127⟩,
  ⟨3392596,3684067⟩,
  ⟨3392530,3684006⟩,
  ⟨3392464,3683945⟩,
  ⟨3392398,3683885⟩,
  ⟨3392332,3683824⟩,
  ⟨3392266,3683764⟩,
  ⟨3392200,3683703⟩,
  ⟨3392134,3683642⟩,
  ⟨3392068,3683582⟩,
  ⟨3392002,3683521⟩,
  ⟨3391936,3683461⟩,
  ⟨3391870,3683400⟩,
  ⟨3391804,3683339⟩,
  ⟨3391738,3683279⟩,
  ⟨3391672,3683218⟩
]

theorem screenA111900Block08384_08416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08384 screenA111900Boundary08416 screenA111900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8384 screenA111900Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08416_08448 : List CellEndpoint := [
  ⟨3391606,3683158⟩,
  ⟨3391541,3683097⟩,
  ⟨3391475,3683037⟩,
  ⟨3391409,3682976⟩,
  ⟨3391343,3682916⟩,
  ⟨3391277,3682855⟩,
  ⟨3391211,3682795⟩,
  ⟨3391145,3682734⟩,
  ⟨3391079,3682673⟩,
  ⟨3391013,3682613⟩,
  ⟨3390948,3682552⟩,
  ⟨3390882,3682492⟩,
  ⟨3390816,3682432⟩,
  ⟨3390750,3682371⟩,
  ⟨3390684,3682311⟩,
  ⟨3390618,3682250⟩,
  ⟨3390552,3682190⟩,
  ⟨3390487,3682129⟩,
  ⟨3390421,3682069⟩,
  ⟨3390355,3682008⟩,
  ⟨3390289,3681948⟩,
  ⟨3390223,3681887⟩,
  ⟨3390158,3681827⟩,
  ⟨3390092,3681767⟩,
  ⟨3390026,3681706⟩,
  ⟨3389960,3681646⟩,
  ⟨3389894,3681585⟩,
  ⟨3389829,3681525⟩,
  ⟨3389763,3681465⟩,
  ⟨3389697,3681404⟩,
  ⟨3389631,3681344⟩,
  ⟨3389566,3681284⟩
]

theorem screenA111900Block08416_08448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08416 screenA111900Boundary08448 screenA111900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8416 screenA111900Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08448_08480 : List CellEndpoint := [
  ⟨3389500,3681223⟩,
  ⟨3389434,3681163⟩,
  ⟨3389369,3681103⟩,
  ⟨3389303,3681042⟩,
  ⟨3389237,3680982⟩,
  ⟨3389171,3680922⟩,
  ⟨3389106,3680861⟩,
  ⟨3389040,3680801⟩,
  ⟨3388974,3680741⟩,
  ⟨3388909,3680680⟩,
  ⟨3388843,3680620⟩,
  ⟨3388777,3680560⟩,
  ⟨3388712,3680499⟩,
  ⟨3388646,3680439⟩,
  ⟨3388580,3680379⟩,
  ⟨3388515,3680319⟩,
  ⟨3388449,3680258⟩,
  ⟨3388383,3680198⟩,
  ⟨3388318,3680138⟩,
  ⟨3388252,3680078⟩,
  ⟨3388187,3680017⟩,
  ⟨3388121,3679957⟩,
  ⟨3388055,3679897⟩,
  ⟨3387990,3679837⟩,
  ⟨3387924,3679777⟩,
  ⟨3387859,3679716⟩,
  ⟨3387793,3679656⟩,
  ⟨3387728,3679596⟩,
  ⟨3387662,3679536⟩,
  ⟨3387596,3679476⟩,
  ⟨3387531,3679415⟩,
  ⟨3387465,3679355⟩
]

theorem screenA111900Block08448_08480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08448 screenA111900Boundary08480 screenA111900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8448 screenA111900Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08480_08512 : List CellEndpoint := [
  ⟨3387400,3679295⟩,
  ⟨3387334,3679235⟩,
  ⟨3387269,3679175⟩,
  ⟨3387203,3679115⟩,
  ⟨3387138,3679055⟩,
  ⟨3387072,3678994⟩,
  ⟨3387007,3678934⟩,
  ⟨3386941,3678874⟩,
  ⟨3386876,3678814⟩,
  ⟨3386810,3678754⟩,
  ⟨3386745,3678694⟩,
  ⟨3386679,3678634⟩,
  ⟨3386614,3678574⟩,
  ⟨3386548,3678514⟩,
  ⟨3386483,3678454⟩,
  ⟨3386418,3678394⟩,
  ⟨3386352,3678334⟩,
  ⟨3386287,3678273⟩,
  ⟨3386221,3678213⟩,
  ⟨3386156,3678153⟩,
  ⟨3386090,3678093⟩,
  ⟨3386025,3678033⟩,
  ⟨3385960,3677973⟩,
  ⟨3385894,3677913⟩,
  ⟨3385829,3677853⟩,
  ⟨3385764,3677793⟩,
  ⟨3385698,3677733⟩,
  ⟨3385633,3677673⟩,
  ⟨3385567,3677613⟩,
  ⟨3385502,3677553⟩,
  ⟨3385437,3677493⟩,
  ⟨3385371,3677433⟩
]

theorem screenA111900Block08480_08512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08480 screenA111900Boundary08512 screenA111900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8480 screenA111900Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08512_08544 : List CellEndpoint := [
  ⟨3385306,3677373⟩,
  ⟨3385241,3677313⟩,
  ⟨3385175,3677254⟩,
  ⟨3385110,3677194⟩,
  ⟨3385045,3677134⟩,
  ⟨3384980,3677074⟩,
  ⟨3384914,3677014⟩,
  ⟨3384849,3676954⟩,
  ⟨3384784,3676894⟩,
  ⟨3384718,3676834⟩,
  ⟨3384653,3676774⟩,
  ⟨3384588,3676714⟩,
  ⟨3384523,3676654⟩,
  ⟨3384457,3676595⟩,
  ⟨3384392,3676535⟩,
  ⟨3384327,3676475⟩,
  ⟨3384262,3676415⟩,
  ⟨3384196,3676355⟩,
  ⟨3384131,3676295⟩,
  ⟨3384066,3676235⟩,
  ⟨3384001,3676176⟩,
  ⟨3383936,3676116⟩,
  ⟨3383870,3676056⟩,
  ⟨3383805,3675996⟩,
  ⟨3383740,3675936⟩,
  ⟨3383675,3675877⟩,
  ⟨3383610,3675817⟩,
  ⟨3383545,3675757⟩,
  ⟨3383479,3675697⟩,
  ⟨3383414,3675637⟩,
  ⟨3383349,3675578⟩,
  ⟨3383284,3675518⟩
]

theorem screenA111900Block08512_08544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08512 screenA111900Boundary08544 screenA111900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8512 screenA111900Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08544_08576 : List CellEndpoint := [
  ⟨3383219,3675458⟩,
  ⟨3383154,3675398⟩,
  ⟨3383089,3675339⟩,
  ⟨3383023,3675279⟩,
  ⟨3382958,3675219⟩,
  ⟨3382893,3675159⟩,
  ⟨3382828,3675100⟩,
  ⟨3382763,3675040⟩,
  ⟨3382698,3674980⟩,
  ⟨3382633,3674920⟩,
  ⟨3382568,3674861⟩,
  ⟨3382503,3674801⟩,
  ⟨3382438,3674741⟩,
  ⟨3382373,3674682⟩,
  ⟨3382308,3674622⟩,
  ⟨3382242,3674562⟩,
  ⟨3382177,3674503⟩,
  ⟨3382112,3674443⟩,
  ⟨3382047,3674383⟩,
  ⟨3381982,3674324⟩,
  ⟨3381917,3674264⟩,
  ⟨3381852,3674205⟩,
  ⟨3381787,3674145⟩,
  ⟨3381722,3674085⟩,
  ⟨3381657,3674026⟩,
  ⟨3381592,3673966⟩,
  ⟨3381527,3673906⟩,
  ⟨3381462,3673847⟩,
  ⟨3381397,3673787⟩,
  ⟨3381333,3673728⟩,
  ⟨3381268,3673668⟩,
  ⟨3381203,3673609⟩
]

theorem screenA111900Block08544_08576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08544 screenA111900Boundary08576 screenA111900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8544 screenA111900Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08576_08608 : List CellEndpoint := [
  ⟨3381138,3673549⟩,
  ⟨3381073,3673489⟩,
  ⟨3381008,3673430⟩,
  ⟨3380943,3673370⟩,
  ⟨3380878,3673311⟩,
  ⟨3380813,3673251⟩,
  ⟨3380748,3673192⟩,
  ⟨3380683,3673132⟩,
  ⟨3380618,3673073⟩,
  ⟨3380553,3673013⟩,
  ⟨3380489,3672954⟩,
  ⟨3380424,3672894⟩,
  ⟨3380359,3672835⟩,
  ⟨3380294,3672775⟩,
  ⟨3380229,3672716⟩,
  ⟨3380164,3672656⟩,
  ⟨3380099,3672597⟩,
  ⟨3380035,3672537⟩,
  ⟨3379970,3672478⟩,
  ⟨3379905,3672418⟩,
  ⟨3379840,3672359⟩,
  ⟨3379775,3672299⟩,
  ⟨3379710,3672240⟩,
  ⟨3379646,3672181⟩,
  ⟨3379581,3672121⟩,
  ⟨3379516,3672062⟩,
  ⟨3379451,3672002⟩,
  ⟨3379387,3671943⟩,
  ⟨3379322,3671884⟩,
  ⟨3379257,3671824⟩,
  ⟨3379192,3671765⟩,
  ⟨3379127,3671705⟩
]

theorem screenA111900Block08576_08608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08576 screenA111900Boundary08608 screenA111900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8576 screenA111900Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08608_08640 : List CellEndpoint := [
  ⟨3379063,3671646⟩,
  ⟨3378998,3671587⟩,
  ⟨3378933,3671527⟩,
  ⟨3378869,3671468⟩,
  ⟨3378804,3671409⟩,
  ⟨3378739,3671349⟩,
  ⟨3378674,3671290⟩,
  ⟨3378610,3671231⟩,
  ⟨3378545,3671171⟩,
  ⟨3378480,3671112⟩,
  ⟨3378416,3671053⟩,
  ⟨3378351,3670993⟩,
  ⟨3378286,3670934⟩,
  ⟨3378222,3670875⟩,
  ⟨3378157,3670816⟩,
  ⟨3378092,3670756⟩,
  ⟨3378028,3670697⟩,
  ⟨3377963,3670638⟩,
  ⟨3377898,3670578⟩,
  ⟨3377834,3670519⟩,
  ⟨3377769,3670460⟩,
  ⟨3377704,3670401⟩,
  ⟨3377640,3670341⟩,
  ⟨3377575,3670282⟩,
  ⟨3377511,3670223⟩,
  ⟨3377446,3670164⟩,
  ⟨3377381,3670105⟩,
  ⟨3377317,3670045⟩,
  ⟨3377252,3669986⟩,
  ⟨3377188,3669927⟩,
  ⟨3377123,3669868⟩,
  ⟨3377059,3669809⟩
]

theorem screenA111900Block08608_08640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08608 screenA111900Boundary08640 screenA111900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8608 screenA111900Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08640_08672 : List CellEndpoint := [
  ⟨3376994,3669749⟩,
  ⟨3376929,3669690⟩,
  ⟨3376865,3669631⟩,
  ⟨3376800,3669572⟩,
  ⟨3376736,3669513⟩,
  ⟨3376671,3669454⟩,
  ⟨3376607,3669394⟩,
  ⟨3376542,3669335⟩,
  ⟨3376478,3669276⟩,
  ⟨3376413,3669217⟩,
  ⟨3376349,3669158⟩,
  ⟨3376284,3669099⟩,
  ⟨3376220,3669040⟩,
  ⟨3376155,3668981⟩,
  ⟨3376091,3668922⟩,
  ⟨3376027,3668862⟩,
  ⟨3375962,3668803⟩,
  ⟨3375898,3668744⟩,
  ⟨3375833,3668685⟩,
  ⟨3375769,3668626⟩,
  ⟨3375704,3668567⟩,
  ⟨3375640,3668508⟩,
  ⟨3375575,3668449⟩,
  ⟨3375511,3668390⟩,
  ⟨3375447,3668331⟩,
  ⟨3375382,3668272⟩,
  ⟨3375318,3668213⟩,
  ⟨3375253,3668154⟩,
  ⟨3375189,3668095⟩,
  ⟨3375125,3668036⟩,
  ⟨3375060,3667977⟩,
  ⟨3374996,3667918⟩
]

theorem screenA111900Block08640_08672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08640 screenA111900Boundary08672 screenA111900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8640 screenA111900Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08672_08704 : List CellEndpoint := [
  ⟨3374932,3667859⟩,
  ⟨3374867,3667800⟩,
  ⟨3374803,3667741⟩,
  ⟨3374739,3667682⟩,
  ⟨3374674,3667623⟩,
  ⟨3374610,3667564⟩,
  ⟨3374546,3667505⟩,
  ⟨3374481,3667446⟩,
  ⟨3374417,3667387⟩,
  ⟨3374353,3667328⟩,
  ⟨3374288,3667269⟩,
  ⟨3374224,3667210⟩,
  ⟨3374160,3667151⟩,
  ⟨3374095,3667093⟩,
  ⟨3374031,3667034⟩,
  ⟨3373967,3666975⟩,
  ⟨3373903,3666916⟩,
  ⟨3373838,3666857⟩,
  ⟨3373774,3666798⟩,
  ⟨3373710,3666739⟩,
  ⟨3373646,3666680⟩,
  ⟨3373581,3666622⟩,
  ⟨3373517,3666563⟩,
  ⟨3373453,3666504⟩,
  ⟨3373389,3666445⟩,
  ⟨3373324,3666386⟩,
  ⟨3373260,3666327⟩,
  ⟨3373196,3666268⟩,
  ⟨3373132,3666210⟩,
  ⟨3373068,3666151⟩,
  ⟨3373003,3666092⟩,
  ⟨3372939,3666033⟩
]

theorem screenA111900Block08672_08704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08672 screenA111900Boundary08704 screenA111900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8672 screenA111900Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08192_08256 : List CellEndpoint := screenA111900Rows08192_08224++screenA111900Rows08224_08256
theorem screenA111900Block08192_08256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08192 screenA111900Boundary08256 screenA111900Rows08192_08256 :=
  screenA111900Block08192_08224.append screenA111900Block08224_08256

def screenA111900Rows08256_08320 : List CellEndpoint := screenA111900Rows08256_08288++screenA111900Rows08288_08320
theorem screenA111900Block08256_08320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08256 screenA111900Boundary08320 screenA111900Rows08256_08320 :=
  screenA111900Block08256_08288.append screenA111900Block08288_08320

def screenA111900Rows08192_08320 : List CellEndpoint := screenA111900Rows08192_08256++screenA111900Rows08256_08320
theorem screenA111900Block08192_08320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08192 screenA111900Boundary08320 screenA111900Rows08192_08320 :=
  screenA111900Block08192_08256.append screenA111900Block08256_08320

def screenA111900Rows08320_08384 : List CellEndpoint := screenA111900Rows08320_08352++screenA111900Rows08352_08384
theorem screenA111900Block08320_08384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08320 screenA111900Boundary08384 screenA111900Rows08320_08384 :=
  screenA111900Block08320_08352.append screenA111900Block08352_08384

def screenA111900Rows08384_08448 : List CellEndpoint := screenA111900Rows08384_08416++screenA111900Rows08416_08448
theorem screenA111900Block08384_08448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08384 screenA111900Boundary08448 screenA111900Rows08384_08448 :=
  screenA111900Block08384_08416.append screenA111900Block08416_08448

def screenA111900Rows08320_08448 : List CellEndpoint := screenA111900Rows08320_08384++screenA111900Rows08384_08448
theorem screenA111900Block08320_08448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08320 screenA111900Boundary08448 screenA111900Rows08320_08448 :=
  screenA111900Block08320_08384.append screenA111900Block08384_08448

def screenA111900Rows08192_08448 : List CellEndpoint := screenA111900Rows08192_08320++screenA111900Rows08320_08448
theorem screenA111900Block08192_08448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08192 screenA111900Boundary08448 screenA111900Rows08192_08448 :=
  screenA111900Block08192_08320.append screenA111900Block08320_08448

def screenA111900Rows08448_08512 : List CellEndpoint := screenA111900Rows08448_08480++screenA111900Rows08480_08512
theorem screenA111900Block08448_08512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08448 screenA111900Boundary08512 screenA111900Rows08448_08512 :=
  screenA111900Block08448_08480.append screenA111900Block08480_08512

def screenA111900Rows08512_08576 : List CellEndpoint := screenA111900Rows08512_08544++screenA111900Rows08544_08576
theorem screenA111900Block08512_08576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08512 screenA111900Boundary08576 screenA111900Rows08512_08576 :=
  screenA111900Block08512_08544.append screenA111900Block08544_08576

def screenA111900Rows08448_08576 : List CellEndpoint := screenA111900Rows08448_08512++screenA111900Rows08512_08576
theorem screenA111900Block08448_08576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08448 screenA111900Boundary08576 screenA111900Rows08448_08576 :=
  screenA111900Block08448_08512.append screenA111900Block08512_08576

def screenA111900Rows08576_08640 : List CellEndpoint := screenA111900Rows08576_08608++screenA111900Rows08608_08640
theorem screenA111900Block08576_08640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08576 screenA111900Boundary08640 screenA111900Rows08576_08640 :=
  screenA111900Block08576_08608.append screenA111900Block08608_08640

def screenA111900Rows08640_08704 : List CellEndpoint := screenA111900Rows08640_08672++screenA111900Rows08672_08704
theorem screenA111900Block08640_08704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08640 screenA111900Boundary08704 screenA111900Rows08640_08704 :=
  screenA111900Block08640_08672.append screenA111900Block08672_08704

def screenA111900Rows08576_08704 : List CellEndpoint := screenA111900Rows08576_08640++screenA111900Rows08640_08704
theorem screenA111900Block08576_08704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08576 screenA111900Boundary08704 screenA111900Rows08576_08704 :=
  screenA111900Block08576_08640.append screenA111900Block08640_08704

def screenA111900Rows08448_08704 : List CellEndpoint := screenA111900Rows08448_08576++screenA111900Rows08576_08704
theorem screenA111900Block08448_08704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08448 screenA111900Boundary08704 screenA111900Rows08448_08704 :=
  screenA111900Block08448_08576.append screenA111900Block08576_08704

def screenA111900Rows08192_08704 : List CellEndpoint := screenA111900Rows08192_08448++screenA111900Rows08448_08704
theorem screenA111900Block08192_08704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08192 screenA111900Boundary08704 screenA111900Rows08192_08704 :=
  screenA111900Block08192_08448.append screenA111900Block08448_08704

end V8.RealModel.ScreenGrid
