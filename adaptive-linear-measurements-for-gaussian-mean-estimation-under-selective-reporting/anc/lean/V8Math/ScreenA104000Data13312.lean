import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows13312_13344 : List CellEndpoint := [
  ⟨3100540,3422158⟩,
  ⟨3100494,3422117⟩,
  ⟨3100447,3422076⟩,
  ⟨3100400,3422036⟩,
  ⟨3100353,3421995⟩,
  ⟨3100306,3421954⟩,
  ⟨3100259,3421913⟩,
  ⟨3100212,3421872⟩,
  ⟨3100165,3421831⟩,
  ⟨3100118,3421791⟩,
  ⟨3100072,3421750⟩,
  ⟨3100025,3421709⟩,
  ⟨3099978,3421668⟩,
  ⟨3099931,3421627⟩,
  ⟨3099884,3421587⟩,
  ⟨3099837,3421546⟩,
  ⟨3099790,3421505⟩,
  ⟨3099743,3421464⟩,
  ⟨3099697,3421423⟩,
  ⟨3099650,3421383⟩,
  ⟨3099603,3421342⟩,
  ⟨3099556,3421301⟩,
  ⟨3099509,3421260⟩,
  ⟨3099462,3421219⟩,
  ⟨3099416,3421179⟩,
  ⟨3099369,3421138⟩,
  ⟨3099322,3421097⟩,
  ⟨3099275,3421056⟩,
  ⟨3099228,3421015⟩,
  ⟨3099181,3420975⟩,
  ⟨3099135,3420934⟩,
  ⟨3099088,3420893⟩
]

theorem screenA104000Block13312_13344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary13344 screenA104000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13312 screenA104000Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13344_13376 : List CellEndpoint := [
  ⟨3099041,3420852⟩,
  ⟨3098994,3420812⟩,
  ⟨3098947,3420771⟩,
  ⟨3098900,3420730⟩,
  ⟨3098854,3420689⟩,
  ⟨3098807,3420649⟩,
  ⟨3098760,3420608⟩,
  ⟨3098713,3420567⟩,
  ⟨3098666,3420526⟩,
  ⟨3098620,3420486⟩,
  ⟨3098573,3420445⟩,
  ⟨3098526,3420404⟩,
  ⟨3098479,3420363⟩,
  ⟨3098432,3420323⟩,
  ⟨3098386,3420282⟩,
  ⟨3098339,3420241⟩,
  ⟨3098292,3420201⟩,
  ⟨3098245,3420160⟩,
  ⟨3098199,3420119⟩,
  ⟨3098152,3420078⟩,
  ⟨3098105,3420038⟩,
  ⟨3098058,3419997⟩,
  ⟨3098011,3419956⟩,
  ⟨3097965,3419916⟩,
  ⟨3097918,3419875⟩,
  ⟨3097871,3419834⟩,
  ⟨3097824,3419793⟩,
  ⟨3097778,3419753⟩,
  ⟨3097731,3419712⟩,
  ⟨3097684,3419671⟩,
  ⟨3097637,3419631⟩,
  ⟨3097591,3419590⟩
]

theorem screenA104000Block13344_13376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13344 screenA104000Boundary13376 screenA104000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13344 screenA104000Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13376_13408 : List CellEndpoint := [
  ⟨3097544,3419549⟩,
  ⟨3097497,3419509⟩,
  ⟨3097451,3419468⟩,
  ⟨3097404,3419427⟩,
  ⟨3097357,3419387⟩,
  ⟨3097310,3419346⟩,
  ⟨3097264,3419305⟩,
  ⟨3097217,3419265⟩,
  ⟨3097170,3419224⟩,
  ⟨3097123,3419183⟩,
  ⟨3097077,3419143⟩,
  ⟨3097030,3419102⟩,
  ⟨3096983,3419061⟩,
  ⟨3096937,3419021⟩,
  ⟨3096890,3418980⟩,
  ⟨3096843,3418939⟩,
  ⟨3096797,3418899⟩,
  ⟨3096750,3418858⟩,
  ⟨3096703,3418817⟩,
  ⟨3096656,3418777⟩,
  ⟨3096610,3418736⟩,
  ⟨3096563,3418696⟩,
  ⟨3096516,3418655⟩,
  ⟨3096470,3418614⟩,
  ⟨3096423,3418574⟩,
  ⟨3096376,3418533⟩,
  ⟨3096330,3418493⟩,
  ⟨3096283,3418452⟩,
  ⟨3096236,3418411⟩,
  ⟨3096190,3418371⟩,
  ⟨3096143,3418330⟩,
  ⟨3096096,3418289⟩
]

theorem screenA104000Block13376_13408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13376 screenA104000Boundary13408 screenA104000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13376 screenA104000Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13408_13440 : List CellEndpoint := [
  ⟨3096050,3418249⟩,
  ⟨3096003,3418208⟩,
  ⟨3095956,3418168⟩,
  ⟨3095910,3418127⟩,
  ⟨3095863,3418087⟩,
  ⟨3095816,3418046⟩,
  ⟨3095770,3418005⟩,
  ⟨3095723,3417965⟩,
  ⟨3095677,3417924⟩,
  ⟨3095630,3417884⟩,
  ⟨3095583,3417843⟩,
  ⟨3095537,3417802⟩,
  ⟨3095490,3417762⟩,
  ⟨3095443,3417721⟩,
  ⟨3095397,3417681⟩,
  ⟨3095350,3417640⟩,
  ⟨3095304,3417600⟩,
  ⟨3095257,3417559⟩,
  ⟨3095210,3417519⟩,
  ⟨3095164,3417478⟩,
  ⟨3095117,3417437⟩,
  ⟨3095071,3417397⟩,
  ⟨3095024,3417356⟩,
  ⟨3094977,3417316⟩,
  ⟨3094931,3417275⟩,
  ⟨3094884,3417235⟩,
  ⟨3094838,3417194⟩,
  ⟨3094791,3417154⟩,
  ⟨3094744,3417113⟩,
  ⟨3094698,3417073⟩,
  ⟨3094651,3417032⟩,
  ⟨3094605,3416992⟩
]

theorem screenA104000Block13408_13440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13408 screenA104000Boundary13440 screenA104000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13408 screenA104000Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13440_13472 : List CellEndpoint := [
  ⟨3094558,3416951⟩,
  ⟨3094511,3416911⟩,
  ⟨3094465,3416870⟩,
  ⟨3094418,3416830⟩,
  ⟨3094372,3416789⟩,
  ⟨3094325,3416749⟩,
  ⟨3094278,3416708⟩,
  ⟨3094232,3416668⟩,
  ⟨3094185,3416627⟩,
  ⟨3094139,3416587⟩,
  ⟨3094092,3416546⟩,
  ⟨3094046,3416506⟩,
  ⟨3093999,3416465⟩,
  ⟨3093953,3416425⟩,
  ⟨3093906,3416384⟩,
  ⟨3093859,3416344⟩,
  ⟨3093813,3416303⟩,
  ⟨3093766,3416263⟩,
  ⟨3093720,3416222⟩,
  ⟨3093673,3416182⟩,
  ⟨3093627,3416141⟩,
  ⟨3093580,3416101⟩,
  ⟨3093534,3416060⟩,
  ⟨3093487,3416020⟩,
  ⟨3093441,3415980⟩,
  ⟨3093394,3415939⟩,
  ⟨3093348,3415899⟩,
  ⟨3093301,3415858⟩,
  ⟨3093255,3415818⟩,
  ⟨3093208,3415777⟩,
  ⟨3093162,3415737⟩,
  ⟨3093115,3415697⟩
]

theorem screenA104000Block13440_13472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13440 screenA104000Boundary13472 screenA104000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13440 screenA104000Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13472_13504 : List CellEndpoint := [
  ⟨3093069,3415656⟩,
  ⟨3093022,3415616⟩,
  ⟨3092976,3415575⟩,
  ⟨3092929,3415535⟩,
  ⟨3092883,3415494⟩,
  ⟨3092836,3415454⟩,
  ⟨3092790,3415414⟩,
  ⟨3092743,3415373⟩,
  ⟨3092697,3415333⟩,
  ⟨3092650,3415292⟩,
  ⟨3092604,3415252⟩,
  ⟨3092557,3415211⟩,
  ⟨3092511,3415171⟩,
  ⟨3092464,3415131⟩,
  ⟨3092418,3415090⟩,
  ⟨3092371,3415050⟩,
  ⟨3092325,3415010⟩,
  ⟨3092278,3414969⟩,
  ⟨3092232,3414929⟩,
  ⟨3092186,3414888⟩,
  ⟨3092139,3414848⟩,
  ⟨3092093,3414808⟩,
  ⟨3092046,3414767⟩,
  ⟨3092000,3414727⟩,
  ⟨3091953,3414686⟩,
  ⟨3091907,3414646⟩,
  ⟨3091860,3414606⟩,
  ⟨3091814,3414565⟩,
  ⟨3091768,3414525⟩,
  ⟨3091721,3414485⟩,
  ⟨3091675,3414444⟩,
  ⟨3091628,3414404⟩
]

theorem screenA104000Block13472_13504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13472 screenA104000Boundary13504 screenA104000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13472 screenA104000Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13504_13536 : List CellEndpoint := [
  ⟨3091582,3414364⟩,
  ⟨3091535,3414323⟩,
  ⟨3091489,3414283⟩,
  ⟨3091443,3414243⟩,
  ⟨3091396,3414202⟩,
  ⟨3091350,3414162⟩,
  ⟨3091303,3414122⟩,
  ⟨3091257,3414081⟩,
  ⟨3091211,3414041⟩,
  ⟨3091164,3414001⟩,
  ⟨3091118,3413960⟩,
  ⟨3091071,3413920⟩,
  ⟨3091025,3413880⟩,
  ⟨3090979,3413839⟩,
  ⟨3090932,3413799⟩,
  ⟨3090886,3413759⟩,
  ⟨3090839,3413718⟩,
  ⟨3090793,3413678⟩,
  ⟨3090747,3413638⟩,
  ⟨3090700,3413597⟩,
  ⟨3090654,3413557⟩,
  ⟨3090608,3413517⟩,
  ⟨3090561,3413477⟩,
  ⟨3090515,3413436⟩,
  ⟨3090469,3413396⟩,
  ⟨3090422,3413356⟩,
  ⟨3090376,3413315⟩,
  ⟨3090329,3413275⟩,
  ⟨3090283,3413235⟩,
  ⟨3090237,3413195⟩,
  ⟨3090190,3413154⟩,
  ⟨3090144,3413114⟩
]

theorem screenA104000Block13504_13536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13504 screenA104000Boundary13536 screenA104000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13504 screenA104000Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13536_13568 : List CellEndpoint := [
  ⟨3090098,3413074⟩,
  ⟨3090051,3413034⟩,
  ⟨3090005,3412993⟩,
  ⟨3089959,3412953⟩,
  ⟨3089912,3412913⟩,
  ⟨3089866,3412873⟩,
  ⟨3089820,3412832⟩,
  ⟨3089773,3412792⟩,
  ⟨3089727,3412752⟩,
  ⟨3089681,3412712⟩,
  ⟨3089634,3412671⟩,
  ⟨3089588,3412631⟩,
  ⟨3089542,3412591⟩,
  ⟨3089496,3412551⟩,
  ⟨3089449,3412510⟩,
  ⟨3089403,3412470⟩,
  ⟨3089357,3412430⟩,
  ⟨3089310,3412390⟩,
  ⟨3089264,3412349⟩,
  ⟨3089218,3412309⟩,
  ⟨3089171,3412269⟩,
  ⟨3089125,3412229⟩,
  ⟨3089079,3412189⟩,
  ⟨3089033,3412148⟩,
  ⟨3088986,3412108⟩,
  ⟨3088940,3412068⟩,
  ⟨3088894,3412028⟩,
  ⟨3088847,3411988⟩,
  ⟨3088801,3411947⟩,
  ⟨3088755,3411907⟩,
  ⟨3088709,3411867⟩,
  ⟨3088662,3411827⟩
]

theorem screenA104000Block13536_13568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13536 screenA104000Boundary13568 screenA104000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13536 screenA104000Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13568_13600 : List CellEndpoint := [
  ⟨3088616,3411787⟩,
  ⟨3088570,3411746⟩,
  ⟨3088524,3411706⟩,
  ⟨3088477,3411666⟩,
  ⟨3088431,3411626⟩,
  ⟨3088385,3411586⟩,
  ⟨3088339,3411546⟩,
  ⟨3088292,3411505⟩,
  ⟨3088246,3411465⟩,
  ⟨3088200,3411425⟩,
  ⟨3088154,3411385⟩,
  ⟨3088107,3411345⟩,
  ⟨3088061,3411305⟩,
  ⟨3088015,3411264⟩,
  ⟨3087969,3411224⟩,
  ⟨3087922,3411184⟩,
  ⟨3087876,3411144⟩,
  ⟨3087830,3411104⟩,
  ⟨3087784,3411064⟩,
  ⟨3087738,3411024⟩,
  ⟨3087691,3410983⟩,
  ⟨3087645,3410943⟩,
  ⟨3087599,3410903⟩,
  ⟨3087553,3410863⟩,
  ⟨3087506,3410823⟩,
  ⟨3087460,3410783⟩,
  ⟨3087414,3410743⟩,
  ⟨3087368,3410703⟩,
  ⟨3087322,3410662⟩,
  ⟨3087275,3410622⟩,
  ⟨3087229,3410582⟩,
  ⟨3087183,3410542⟩
]

theorem screenA104000Block13568_13600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13568 screenA104000Boundary13600 screenA104000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13568 screenA104000Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13600_13632 : List CellEndpoint := [
  ⟨3087137,3410502⟩,
  ⟨3087091,3410462⟩,
  ⟨3087045,3410422⟩,
  ⟨3086998,3410382⟩,
  ⟨3086952,3410342⟩,
  ⟨3086906,3410302⟩,
  ⟨3086860,3410261⟩,
  ⟨3086814,3410221⟩,
  ⟨3086767,3410181⟩,
  ⟨3086721,3410141⟩,
  ⟨3086675,3410101⟩,
  ⟨3086629,3410061⟩,
  ⟨3086583,3410021⟩,
  ⟨3086537,3409981⟩,
  ⟨3086491,3409941⟩,
  ⟨3086444,3409901⟩,
  ⟨3086398,3409861⟩,
  ⟨3086352,3409821⟩,
  ⟨3086306,3409781⟩,
  ⟨3086260,3409741⟩,
  ⟨3086214,3409701⟩,
  ⟨3086167,3409660⟩,
  ⟨3086121,3409620⟩,
  ⟨3086075,3409580⟩,
  ⟨3086029,3409540⟩,
  ⟨3085983,3409500⟩,
  ⟨3085937,3409460⟩,
  ⟨3085891,3409420⟩,
  ⟨3085845,3409380⟩,
  ⟨3085798,3409340⟩,
  ⟨3085752,3409300⟩,
  ⟨3085706,3409260⟩
]

theorem screenA104000Block13600_13632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13600 screenA104000Boundary13632 screenA104000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13600 screenA104000Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13632_13664 : List CellEndpoint := [
  ⟨3085660,3409220⟩,
  ⟨3085614,3409180⟩,
  ⟨3085568,3409140⟩,
  ⟨3085522,3409100⟩,
  ⟨3085476,3409060⟩,
  ⟨3085430,3409020⟩,
  ⟨3085384,3408980⟩,
  ⟨3085337,3408940⟩,
  ⟨3085291,3408900⟩,
  ⟨3085245,3408860⟩,
  ⟨3085199,3408820⟩,
  ⟨3085153,3408780⟩,
  ⟨3085107,3408740⟩,
  ⟨3085061,3408700⟩,
  ⟨3085015,3408660⟩,
  ⟨3084969,3408620⟩,
  ⟨3084923,3408580⟩,
  ⟨3084877,3408540⟩,
  ⟨3084831,3408500⟩,
  ⟨3084785,3408460⟩,
  ⟨3084738,3408420⟩,
  ⟨3084692,3408380⟩,
  ⟨3084646,3408340⟩,
  ⟨3084600,3408300⟩,
  ⟨3084554,3408260⟩,
  ⟨3084508,3408220⟩,
  ⟨3084462,3408180⟩,
  ⟨3084416,3408140⟩,
  ⟨3084370,3408100⟩,
  ⟨3084324,3408061⟩,
  ⟨3084278,3408021⟩,
  ⟨3084232,3407981⟩
]

theorem screenA104000Block13632_13664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13632 screenA104000Boundary13664 screenA104000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13632 screenA104000Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13664_13696 : List CellEndpoint := [
  ⟨3084186,3407941⟩,
  ⟨3084140,3407901⟩,
  ⟨3084094,3407861⟩,
  ⟨3084048,3407821⟩,
  ⟨3084002,3407781⟩,
  ⟨3083956,3407741⟩,
  ⟨3083910,3407701⟩,
  ⟨3083864,3407661⟩,
  ⟨3083818,3407621⟩,
  ⟨3083772,3407581⟩,
  ⟨3083726,3407541⟩,
  ⟨3083680,3407501⟩,
  ⟨3083634,3407462⟩,
  ⟨3083588,3407422⟩,
  ⟨3083542,3407382⟩,
  ⟨3083496,3407342⟩,
  ⟨3083450,3407302⟩,
  ⟨3083404,3407262⟩,
  ⟨3083358,3407222⟩,
  ⟨3083312,3407182⟩,
  ⟨3083266,3407142⟩,
  ⟨3083220,3407102⟩,
  ⟨3083174,3407063⟩,
  ⟨3083128,3407023⟩,
  ⟨3083082,3406983⟩,
  ⟨3083036,3406943⟩,
  ⟨3082990,3406903⟩,
  ⟨3082944,3406863⟩,
  ⟨3082898,3406823⟩,
  ⟨3082852,3406783⟩,
  ⟨3082806,3406744⟩,
  ⟨3082760,3406704⟩
]

theorem screenA104000Block13664_13696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13664 screenA104000Boundary13696 screenA104000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13664 screenA104000Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13696_13728 : List CellEndpoint := [
  ⟨3082714,3406664⟩,
  ⟨3082668,3406624⟩,
  ⟨3082622,3406584⟩,
  ⟨3082576,3406544⟩,
  ⟨3082530,3406504⟩,
  ⟨3082484,3406465⟩,
  ⟨3082439,3406425⟩,
  ⟨3082393,3406385⟩,
  ⟨3082347,3406345⟩,
  ⟨3082301,3406305⟩,
  ⟨3082255,3406265⟩,
  ⟨3082209,3406226⟩,
  ⟨3082163,3406186⟩,
  ⟨3082117,3406146⟩,
  ⟨3082071,3406106⟩,
  ⟨3082025,3406066⟩,
  ⟨3081979,3406026⟩,
  ⟨3081933,3405987⟩,
  ⟨3081887,3405947⟩,
  ⟨3081842,3405907⟩,
  ⟨3081796,3405867⟩,
  ⟨3081750,3405827⟩,
  ⟨3081704,3405788⟩,
  ⟨3081658,3405748⟩,
  ⟨3081612,3405708⟩,
  ⟨3081566,3405668⟩,
  ⟨3081520,3405628⟩,
  ⟨3081474,3405589⟩,
  ⟨3081428,3405549⟩,
  ⟨3081383,3405509⟩,
  ⟨3081337,3405469⟩,
  ⟨3081291,3405429⟩
]

theorem screenA104000Block13696_13728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13696 screenA104000Boundary13728 screenA104000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13696 screenA104000Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13728_13760 : List CellEndpoint := [
  ⟨3081245,3405390⟩,
  ⟨3081199,3405350⟩,
  ⟨3081153,3405310⟩,
  ⟨3081107,3405270⟩,
  ⟨3081061,3405231⟩,
  ⟨3081016,3405191⟩,
  ⟨3080970,3405151⟩,
  ⟨3080924,3405111⟩,
  ⟨3080878,3405071⟩,
  ⟨3080832,3405032⟩,
  ⟨3080786,3404992⟩,
  ⟨3080740,3404952⟩,
  ⟨3080695,3404912⟩,
  ⟨3080649,3404873⟩,
  ⟨3080603,3404833⟩,
  ⟨3080557,3404793⟩,
  ⟨3080511,3404753⟩,
  ⟨3080465,3404714⟩,
  ⟨3080420,3404674⟩,
  ⟨3080374,3404634⟩,
  ⟨3080328,3404594⟩,
  ⟨3080282,3404555⟩,
  ⟨3080236,3404515⟩,
  ⟨3080190,3404475⟩,
  ⟨3080145,3404436⟩,
  ⟨3080099,3404396⟩,
  ⟨3080053,3404356⟩,
  ⟨3080007,3404316⟩,
  ⟨3079961,3404277⟩,
  ⟨3079915,3404237⟩,
  ⟨3079870,3404197⟩,
  ⟨3079824,3404158⟩
]

theorem screenA104000Block13728_13760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13728 screenA104000Boundary13760 screenA104000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13728 screenA104000Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13760_13792 : List CellEndpoint := [
  ⟨3079778,3404118⟩,
  ⟨3079732,3404078⟩,
  ⟨3079686,3404039⟩,
  ⟨3079641,3403999⟩,
  ⟨3079595,3403959⟩,
  ⟨3079549,3403919⟩,
  ⟨3079503,3403880⟩,
  ⟨3079458,3403840⟩,
  ⟨3079412,3403800⟩,
  ⟨3079366,3403761⟩,
  ⟨3079320,3403721⟩,
  ⟨3079274,3403681⟩,
  ⟨3079229,3403642⟩,
  ⟨3079183,3403602⟩,
  ⟨3079137,3403562⟩,
  ⟨3079091,3403523⟩,
  ⟨3079046,3403483⟩,
  ⟨3079000,3403443⟩,
  ⟨3078954,3403404⟩,
  ⟨3078908,3403364⟩,
  ⟨3078862,3403324⟩,
  ⟨3078817,3403285⟩,
  ⟨3078771,3403245⟩,
  ⟨3078725,3403205⟩,
  ⟨3078680,3403166⟩,
  ⟨3078634,3403126⟩,
  ⟨3078588,3403087⟩,
  ⟨3078542,3403047⟩,
  ⟨3078497,3403007⟩,
  ⟨3078451,3402968⟩,
  ⟨3078405,3402928⟩,
  ⟨3078359,3402888⟩
]

theorem screenA104000Block13760_13792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13760 screenA104000Boundary13792 screenA104000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13760 screenA104000Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13792_13824 : List CellEndpoint := [
  ⟨3078314,3402849⟩,
  ⟨3078268,3402809⟩,
  ⟨3078222,3402769⟩,
  ⟨3078176,3402730⟩,
  ⟨3078131,3402690⟩,
  ⟨3078085,3402651⟩,
  ⟨3078039,3402611⟩,
  ⟨3077994,3402571⟩,
  ⟨3077948,3402532⟩,
  ⟨3077902,3402492⟩,
  ⟨3077856,3402453⟩,
  ⟨3077811,3402413⟩,
  ⟨3077765,3402373⟩,
  ⟨3077719,3402334⟩,
  ⟨3077674,3402294⟩,
  ⟨3077628,3402255⟩,
  ⟨3077582,3402215⟩,
  ⟨3077537,3402176⟩,
  ⟨3077491,3402136⟩,
  ⟨3077445,3402096⟩,
  ⟨3077400,3402057⟩,
  ⟨3077354,3402017⟩,
  ⟨3077308,3401978⟩,
  ⟨3077263,3401938⟩,
  ⟨3077217,3401899⟩,
  ⟨3077171,3401859⟩,
  ⟨3077126,3401819⟩,
  ⟨3077080,3401780⟩,
  ⟨3077034,3401740⟩,
  ⟨3076989,3401701⟩,
  ⟨3076943,3401661⟩,
  ⟨3076897,3401622⟩
]

theorem screenA104000Block13792_13824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13792 screenA104000Boundary13824 screenA104000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13792 screenA104000Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13312_13376 : List CellEndpoint := screenA104000Rows13312_13344++screenA104000Rows13344_13376
theorem screenA104000Block13312_13376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary13376 screenA104000Rows13312_13376 :=
  screenA104000Block13312_13344.append screenA104000Block13344_13376

def screenA104000Rows13376_13440 : List CellEndpoint := screenA104000Rows13376_13408++screenA104000Rows13408_13440
theorem screenA104000Block13376_13440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13376 screenA104000Boundary13440 screenA104000Rows13376_13440 :=
  screenA104000Block13376_13408.append screenA104000Block13408_13440

def screenA104000Rows13312_13440 : List CellEndpoint := screenA104000Rows13312_13376++screenA104000Rows13376_13440
theorem screenA104000Block13312_13440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary13440 screenA104000Rows13312_13440 :=
  screenA104000Block13312_13376.append screenA104000Block13376_13440

def screenA104000Rows13440_13504 : List CellEndpoint := screenA104000Rows13440_13472++screenA104000Rows13472_13504
theorem screenA104000Block13440_13504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13440 screenA104000Boundary13504 screenA104000Rows13440_13504 :=
  screenA104000Block13440_13472.append screenA104000Block13472_13504

def screenA104000Rows13504_13568 : List CellEndpoint := screenA104000Rows13504_13536++screenA104000Rows13536_13568
theorem screenA104000Block13504_13568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13504 screenA104000Boundary13568 screenA104000Rows13504_13568 :=
  screenA104000Block13504_13536.append screenA104000Block13536_13568

def screenA104000Rows13440_13568 : List CellEndpoint := screenA104000Rows13440_13504++screenA104000Rows13504_13568
theorem screenA104000Block13440_13568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13440 screenA104000Boundary13568 screenA104000Rows13440_13568 :=
  screenA104000Block13440_13504.append screenA104000Block13504_13568

def screenA104000Rows13312_13568 : List CellEndpoint := screenA104000Rows13312_13440++screenA104000Rows13440_13568
theorem screenA104000Block13312_13568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary13568 screenA104000Rows13312_13568 :=
  screenA104000Block13312_13440.append screenA104000Block13440_13568

def screenA104000Rows13568_13632 : List CellEndpoint := screenA104000Rows13568_13600++screenA104000Rows13600_13632
theorem screenA104000Block13568_13632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13568 screenA104000Boundary13632 screenA104000Rows13568_13632 :=
  screenA104000Block13568_13600.append screenA104000Block13600_13632

def screenA104000Rows13632_13696 : List CellEndpoint := screenA104000Rows13632_13664++screenA104000Rows13664_13696
theorem screenA104000Block13632_13696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13632 screenA104000Boundary13696 screenA104000Rows13632_13696 :=
  screenA104000Block13632_13664.append screenA104000Block13664_13696

def screenA104000Rows13568_13696 : List CellEndpoint := screenA104000Rows13568_13632++screenA104000Rows13632_13696
theorem screenA104000Block13568_13696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13568 screenA104000Boundary13696 screenA104000Rows13568_13696 :=
  screenA104000Block13568_13632.append screenA104000Block13632_13696

def screenA104000Rows13696_13760 : List CellEndpoint := screenA104000Rows13696_13728++screenA104000Rows13728_13760
theorem screenA104000Block13696_13760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13696 screenA104000Boundary13760 screenA104000Rows13696_13760 :=
  screenA104000Block13696_13728.append screenA104000Block13728_13760

def screenA104000Rows13760_13824 : List CellEndpoint := screenA104000Rows13760_13792++screenA104000Rows13792_13824
theorem screenA104000Block13760_13824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13760 screenA104000Boundary13824 screenA104000Rows13760_13824 :=
  screenA104000Block13760_13792.append screenA104000Block13792_13824

def screenA104000Rows13696_13824 : List CellEndpoint := screenA104000Rows13696_13760++screenA104000Rows13760_13824
theorem screenA104000Block13696_13824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13696 screenA104000Boundary13824 screenA104000Rows13696_13824 :=
  screenA104000Block13696_13760.append screenA104000Block13760_13824

def screenA104000Rows13568_13824 : List CellEndpoint := screenA104000Rows13568_13696++screenA104000Rows13696_13824
theorem screenA104000Block13568_13824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13568 screenA104000Boundary13824 screenA104000Rows13568_13824 :=
  screenA104000Block13568_13696.append screenA104000Block13696_13824

def screenA104000Rows13312_13824 : List CellEndpoint := screenA104000Rows13312_13568++screenA104000Rows13568_13824
theorem screenA104000Block13312_13824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary13824 screenA104000Rows13312_13824 :=
  screenA104000Block13312_13568.append screenA104000Block13568_13824

end V8.RealModel.ScreenGrid
