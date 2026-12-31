import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows15360_15392 : List CellEndpoint := [
  ⟨3415190,3712223⟩,
  ⟨3415153,3712190⟩,
  ⟨3415116,3712157⟩,
  ⟨3415079,3712124⟩,
  ⟨3415041,3712091⟩,
  ⟨3415004,3712058⟩,
  ⟨3414967,3712026⟩,
  ⟨3414930,3711993⟩,
  ⟨3414893,3711960⟩,
  ⟨3414855,3711927⟩,
  ⟨3414818,3711894⟩,
  ⟨3414781,3711861⟩,
  ⟨3414744,3711828⟩,
  ⟨3414706,3711795⟩,
  ⟨3414669,3711762⟩,
  ⟨3414632,3711729⟩,
  ⟨3414595,3711696⟩,
  ⟨3414558,3711663⟩,
  ⟨3414520,3711630⟩,
  ⟨3414483,3711598⟩,
  ⟨3414446,3711565⟩,
  ⟨3414409,3711532⟩,
  ⟨3414372,3711499⟩,
  ⟨3414334,3711466⟩,
  ⟨3414297,3711433⟩,
  ⟨3414260,3711400⟩,
  ⟨3414223,3711367⟩,
  ⟨3414186,3711334⟩,
  ⟨3414148,3711301⟩,
  ⟨3414111,3711268⟩,
  ⟨3414074,3711236⟩,
  ⟨3414037,3711203⟩
]

theorem screenA387000Block15360_15392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary15392 screenA387000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15360 screenA387000Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15392_15424 : List CellEndpoint := [
  ⟨3414000,3711170⟩,
  ⟨3413962,3711137⟩,
  ⟨3413925,3711104⟩,
  ⟨3413888,3711071⟩,
  ⟨3413851,3711038⟩,
  ⟨3413814,3711005⟩,
  ⟨3413777,3710973⟩,
  ⟨3413739,3710940⟩,
  ⟨3413702,3710907⟩,
  ⟨3413665,3710874⟩,
  ⟨3413628,3710841⟩,
  ⟨3413591,3710808⟩,
  ⟨3413554,3710775⟩,
  ⟨3413516,3710742⟩,
  ⟨3413479,3710710⟩,
  ⟨3413442,3710677⟩,
  ⟨3413405,3710644⟩,
  ⟨3413368,3710611⟩,
  ⟨3413331,3710578⟩,
  ⟨3413293,3710545⟩,
  ⟨3413256,3710512⟩,
  ⟨3413219,3710480⟩,
  ⟨3413182,3710447⟩,
  ⟨3413145,3710414⟩,
  ⟨3413108,3710381⟩,
  ⟨3413071,3710348⟩,
  ⟨3413033,3710315⟩,
  ⟨3412996,3710283⟩,
  ⟨3412959,3710250⟩,
  ⟨3412922,3710217⟩,
  ⟨3412885,3710184⟩,
  ⟨3412848,3710151⟩
]

theorem screenA387000Block15392_15424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15392 screenA387000Boundary15424 screenA387000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15392 screenA387000Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15424_15456 : List CellEndpoint := [
  ⟨3412811,3710118⟩,
  ⟨3412774,3710086⟩,
  ⟨3412736,3710053⟩,
  ⟨3412699,3710020⟩,
  ⟨3412662,3709987⟩,
  ⟨3412625,3709954⟩,
  ⟨3412588,3709921⟩,
  ⟨3412551,3709889⟩,
  ⟨3412514,3709856⟩,
  ⟨3412477,3709823⟩,
  ⟨3412440,3709790⟩,
  ⟨3412402,3709757⟩,
  ⟨3412365,3709725⟩,
  ⟨3412328,3709692⟩,
  ⟨3412291,3709659⟩,
  ⟨3412254,3709626⟩,
  ⟨3412217,3709593⟩,
  ⟨3412180,3709561⟩,
  ⟨3412143,3709528⟩,
  ⟨3412106,3709495⟩,
  ⟨3412069,3709462⟩,
  ⟨3412032,3709429⟩,
  ⟨3411994,3709397⟩,
  ⟨3411957,3709364⟩,
  ⟨3411920,3709331⟩,
  ⟨3411883,3709298⟩,
  ⟨3411846,3709266⟩,
  ⟨3411809,3709233⟩,
  ⟨3411772,3709200⟩,
  ⟨3411735,3709167⟩,
  ⟨3411698,3709134⟩,
  ⟨3411661,3709102⟩
]

theorem screenA387000Block15424_15456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15424 screenA387000Boundary15456 screenA387000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15424 screenA387000Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15456_15488 : List CellEndpoint := [
  ⟨3411624,3709069⟩,
  ⟨3411587,3709036⟩,
  ⟨3411550,3709003⟩,
  ⟨3411513,3708971⟩,
  ⟨3411476,3708938⟩,
  ⟨3411438,3708905⟩,
  ⟨3411401,3708872⟩,
  ⟨3411364,3708840⟩,
  ⟨3411327,3708807⟩,
  ⟨3411290,3708774⟩,
  ⟨3411253,3708741⟩,
  ⟨3411216,3708709⟩,
  ⟨3411179,3708676⟩,
  ⟨3411142,3708643⟩,
  ⟨3411105,3708610⟩,
  ⟨3411068,3708578⟩,
  ⟨3411031,3708545⟩,
  ⟨3410994,3708512⟩,
  ⟨3410957,3708479⟩,
  ⟨3410920,3708447⟩,
  ⟨3410883,3708414⟩,
  ⟨3410846,3708381⟩,
  ⟨3410809,3708348⟩,
  ⟨3410772,3708316⟩,
  ⟨3410735,3708283⟩,
  ⟨3410698,3708250⟩,
  ⟨3410661,3708218⟩,
  ⟨3410624,3708185⟩,
  ⟨3410587,3708152⟩,
  ⟨3410550,3708119⟩,
  ⟨3410513,3708087⟩,
  ⟨3410476,3708054⟩
]

theorem screenA387000Block15456_15488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15456 screenA387000Boundary15488 screenA387000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15456 screenA387000Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15488_15520 : List CellEndpoint := [
  ⟨3410439,3708021⟩,
  ⟨3410402,3707989⟩,
  ⟨3410365,3707956⟩,
  ⟨3410328,3707923⟩,
  ⟨3410291,3707890⟩,
  ⟨3410254,3707858⟩,
  ⟨3410217,3707825⟩,
  ⟨3410180,3707792⟩,
  ⟨3410143,3707760⟩,
  ⟨3410106,3707727⟩,
  ⟨3410069,3707694⟩,
  ⟨3410032,3707662⟩,
  ⟨3409995,3707629⟩,
  ⟨3409958,3707596⟩,
  ⟨3409921,3707564⟩,
  ⟨3409884,3707531⟩,
  ⟨3409847,3707498⟩,
  ⟨3409810,3707466⟩,
  ⟨3409773,3707433⟩,
  ⟨3409736,3707400⟩,
  ⟨3409699,3707368⟩,
  ⟨3409662,3707335⟩,
  ⟨3409625,3707302⟩,
  ⟨3409588,3707270⟩,
  ⟨3409551,3707237⟩,
  ⟨3409514,3707204⟩,
  ⟨3409477,3707172⟩,
  ⟨3409440,3707139⟩,
  ⟨3409403,3707106⟩,
  ⟨3409366,3707074⟩,
  ⟨3409329,3707041⟩,
  ⟨3409292,3707008⟩
]

theorem screenA387000Block15488_15520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15488 screenA387000Boundary15520 screenA387000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15488 screenA387000Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15520_15552 : List CellEndpoint := [
  ⟨3409255,3706976⟩,
  ⟨3409218,3706943⟩,
  ⟨3409181,3706910⟩,
  ⟨3409144,3706878⟩,
  ⟨3409107,3706845⟩,
  ⟨3409070,3706812⟩,
  ⟨3409033,3706780⟩,
  ⟨3408996,3706747⟩,
  ⟨3408960,3706714⟩,
  ⟨3408923,3706682⟩,
  ⟨3408886,3706649⟩,
  ⟨3408849,3706617⟩,
  ⟨3408812,3706584⟩,
  ⟨3408775,3706551⟩,
  ⟨3408738,3706519⟩,
  ⟨3408701,3706486⟩,
  ⟨3408664,3706453⟩,
  ⟨3408627,3706421⟩,
  ⟨3408590,3706388⟩,
  ⟨3408553,3706356⟩,
  ⟨3408516,3706323⟩,
  ⟨3408480,3706290⟩,
  ⟨3408443,3706258⟩,
  ⟨3408406,3706225⟩,
  ⟨3408369,3706193⟩,
  ⟨3408332,3706160⟩,
  ⟨3408295,3706127⟩,
  ⟨3408258,3706095⟩,
  ⟨3408221,3706062⟩,
  ⟨3408184,3706030⟩,
  ⟨3408147,3705997⟩,
  ⟨3408110,3705964⟩
]

theorem screenA387000Block15520_15552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15520 screenA387000Boundary15552 screenA387000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15520 screenA387000Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15552_15584 : List CellEndpoint := [
  ⟨3408074,3705932⟩,
  ⟨3408037,3705899⟩,
  ⟨3408000,3705867⟩,
  ⟨3407963,3705834⟩,
  ⟨3407926,3705801⟩,
  ⟨3407889,3705769⟩,
  ⟨3407852,3705736⟩,
  ⟨3407815,3705704⟩,
  ⟨3407778,3705671⟩,
  ⟨3407742,3705639⟩,
  ⟨3407705,3705606⟩,
  ⟨3407668,3705573⟩,
  ⟨3407631,3705541⟩,
  ⟨3407594,3705508⟩,
  ⟨3407557,3705476⟩,
  ⟨3407520,3705443⟩,
  ⟨3407484,3705411⟩,
  ⟨3407447,3705378⟩,
  ⟨3407410,3705345⟩,
  ⟨3407373,3705313⟩,
  ⟨3407336,3705280⟩,
  ⟨3407299,3705248⟩,
  ⟨3407262,3705215⟩,
  ⟨3407226,3705183⟩,
  ⟨3407189,3705150⟩,
  ⟨3407152,3705118⟩,
  ⟨3407115,3705085⟩,
  ⟨3407078,3705053⟩,
  ⟨3407041,3705020⟩,
  ⟨3407005,3704987⟩,
  ⟨3406968,3704955⟩,
  ⟨3406931,3704922⟩
]

theorem screenA387000Block15552_15584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15552 screenA387000Boundary15584 screenA387000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15552 screenA387000Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15584_15616 : List CellEndpoint := [
  ⟨3406894,3704890⟩,
  ⟨3406857,3704857⟩,
  ⟨3406820,3704825⟩,
  ⟨3406784,3704792⟩,
  ⟨3406747,3704760⟩,
  ⟨3406710,3704727⟩,
  ⟨3406673,3704695⟩,
  ⟨3406636,3704662⟩,
  ⟨3406599,3704630⟩,
  ⟨3406563,3704597⟩,
  ⟨3406526,3704565⟩,
  ⟨3406489,3704532⟩,
  ⟨3406452,3704500⟩,
  ⟨3406415,3704467⟩,
  ⟨3406379,3704435⟩,
  ⟨3406342,3704402⟩,
  ⟨3406305,3704370⟩,
  ⟨3406268,3704337⟩,
  ⟨3406231,3704305⟩,
  ⟨3406195,3704272⟩,
  ⟨3406158,3704240⟩,
  ⟨3406121,3704207⟩,
  ⟨3406084,3704175⟩,
  ⟨3406047,3704142⟩,
  ⟨3406011,3704110⟩,
  ⟨3405974,3704077⟩,
  ⟨3405937,3704045⟩,
  ⟨3405900,3704012⟩,
  ⟨3405863,3703980⟩,
  ⟨3405827,3703947⟩,
  ⟨3405790,3703915⟩,
  ⟨3405753,3703882⟩
]

theorem screenA387000Block15584_15616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15584 screenA387000Boundary15616 screenA387000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15584 screenA387000Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15616_15648 : List CellEndpoint := [
  ⟨3405716,3703850⟩,
  ⟨3405679,3703817⟩,
  ⟨3405643,3703785⟩,
  ⟨3405606,3703752⟩,
  ⟨3405569,3703720⟩,
  ⟨3405532,3703687⟩,
  ⟨3405496,3703655⟩,
  ⟨3405459,3703623⟩,
  ⟨3405422,3703590⟩,
  ⟨3405385,3703558⟩,
  ⟨3405349,3703525⟩,
  ⟨3405312,3703493⟩,
  ⟨3405275,3703460⟩,
  ⟨3405238,3703428⟩,
  ⟨3405202,3703395⟩,
  ⟨3405165,3703363⟩,
  ⟨3405128,3703330⟩,
  ⟨3405091,3703298⟩,
  ⟨3405055,3703266⟩,
  ⟨3405018,3703233⟩,
  ⟨3404981,3703201⟩,
  ⟨3404944,3703168⟩,
  ⟨3404908,3703136⟩,
  ⟨3404871,3703103⟩,
  ⟨3404834,3703071⟩,
  ⟨3404797,3703039⟩,
  ⟨3404761,3703006⟩,
  ⟨3404724,3702974⟩,
  ⟨3404687,3702941⟩,
  ⟨3404650,3702909⟩,
  ⟨3404614,3702876⟩,
  ⟨3404577,3702844⟩
]

theorem screenA387000Block15616_15648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15616 screenA387000Boundary15648 screenA387000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15616 screenA387000Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15648_15680 : List CellEndpoint := [
  ⟨3404540,3702812⟩,
  ⟨3404504,3702779⟩,
  ⟨3404467,3702747⟩,
  ⟨3404430,3702714⟩,
  ⟨3404393,3702682⟩,
  ⟨3404357,3702650⟩,
  ⟨3404320,3702617⟩,
  ⟨3404283,3702585⟩,
  ⟨3404247,3702552⟩,
  ⟨3404210,3702520⟩,
  ⟨3404173,3702488⟩,
  ⟨3404136,3702455⟩,
  ⟨3404100,3702423⟩,
  ⟨3404063,3702390⟩,
  ⟨3404026,3702358⟩,
  ⟨3403990,3702326⟩,
  ⟨3403953,3702293⟩,
  ⟨3403916,3702261⟩,
  ⟨3403880,3702228⟩,
  ⟨3403843,3702196⟩,
  ⟨3403806,3702164⟩,
  ⟨3403769,3702131⟩,
  ⟨3403733,3702099⟩,
  ⟨3403696,3702067⟩,
  ⟨3403659,3702034⟩,
  ⟨3403623,3702002⟩,
  ⟨3403586,3701969⟩,
  ⟨3403549,3701937⟩,
  ⟨3403513,3701905⟩,
  ⟨3403476,3701872⟩,
  ⟨3403439,3701840⟩,
  ⟨3403403,3701808⟩
]

theorem screenA387000Block15648_15680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15648 screenA387000Boundary15680 screenA387000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15648 screenA387000Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15680_15712 : List CellEndpoint := [
  ⟨3403366,3701775⟩,
  ⟨3403329,3701743⟩,
  ⟨3403293,3701711⟩,
  ⟨3403256,3701678⟩,
  ⟨3403219,3701646⟩,
  ⟨3403183,3701614⟩,
  ⟨3403146,3701581⟩,
  ⟨3403110,3701549⟩,
  ⟨3403073,3701517⟩,
  ⟨3403036,3701484⟩,
  ⟨3403000,3701452⟩,
  ⟨3402963,3701420⟩,
  ⟨3402926,3701387⟩,
  ⟨3402890,3701355⟩,
  ⟨3402853,3701323⟩,
  ⟨3402816,3701290⟩,
  ⟨3402780,3701258⟩,
  ⟨3402743,3701226⟩,
  ⟨3402706,3701193⟩,
  ⟨3402670,3701161⟩,
  ⟨3402633,3701129⟩,
  ⟨3402597,3701096⟩,
  ⟨3402560,3701064⟩,
  ⟨3402523,3701032⟩,
  ⟨3402487,3700999⟩,
  ⟨3402450,3700967⟩,
  ⟨3402413,3700935⟩,
  ⟨3402377,3700902⟩,
  ⟨3402340,3700870⟩,
  ⟨3402304,3700838⟩,
  ⟨3402267,3700805⟩,
  ⟨3402230,3700773⟩
]

theorem screenA387000Block15680_15712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15680 screenA387000Boundary15712 screenA387000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15680 screenA387000Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15712_15744 : List CellEndpoint := [
  ⟨3402194,3700741⟩,
  ⟨3402157,3700709⟩,
  ⟨3402121,3700676⟩,
  ⟨3402084,3700644⟩,
  ⟨3402047,3700612⟩,
  ⟨3402011,3700579⟩,
  ⟨3401974,3700547⟩,
  ⟨3401938,3700515⟩,
  ⟨3401901,3700483⟩,
  ⟨3401864,3700450⟩,
  ⟨3401828,3700418⟩,
  ⟨3401791,3700386⟩,
  ⟨3401755,3700353⟩,
  ⟨3401718,3700321⟩,
  ⟨3401681,3700289⟩,
  ⟨3401645,3700257⟩,
  ⟨3401608,3700224⟩,
  ⟨3401572,3700192⟩,
  ⟨3401535,3700160⟩,
  ⟨3401499,3700128⟩,
  ⟨3401462,3700095⟩,
  ⟨3401425,3700063⟩,
  ⟨3401389,3700031⟩,
  ⟨3401352,3699998⟩,
  ⟨3401316,3699966⟩,
  ⟨3401279,3699934⟩,
  ⟨3401243,3699902⟩,
  ⟨3401206,3699869⟩,
  ⟨3401170,3699837⟩,
  ⟨3401133,3699805⟩,
  ⟨3401096,3699773⟩,
  ⟨3401060,3699740⟩
]

theorem screenA387000Block15712_15744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15712 screenA387000Boundary15744 screenA387000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15712 screenA387000Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15744_15776 : List CellEndpoint := [
  ⟨3401023,3699708⟩,
  ⟨3400987,3699676⟩,
  ⟨3400950,3699644⟩,
  ⟨3400914,3699612⟩,
  ⟨3400877,3699579⟩,
  ⟨3400841,3699547⟩,
  ⟨3400804,3699515⟩,
  ⟨3400768,3699483⟩,
  ⟨3400731,3699450⟩,
  ⟨3400694,3699418⟩,
  ⟨3400658,3699386⟩,
  ⟨3400621,3699354⟩,
  ⟨3400585,3699321⟩,
  ⟨3400548,3699289⟩,
  ⟨3400512,3699257⟩,
  ⟨3400475,3699225⟩,
  ⟨3400439,3699193⟩,
  ⟨3400402,3699160⟩,
  ⟨3400366,3699128⟩,
  ⟨3400329,3699096⟩,
  ⟨3400293,3699064⟩,
  ⟨3400256,3699032⟩,
  ⟨3400220,3698999⟩,
  ⟨3400183,3698967⟩,
  ⟨3400147,3698935⟩,
  ⟨3400110,3698903⟩,
  ⟨3400074,3698871⟩,
  ⟨3400037,3698838⟩,
  ⟨3400001,3698806⟩,
  ⟨3399964,3698774⟩,
  ⟨3399928,3698742⟩,
  ⟨3399891,3698710⟩
]

theorem screenA387000Block15744_15776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15744 screenA387000Boundary15776 screenA387000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15744 screenA387000Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15776_15808 : List CellEndpoint := [
  ⟨3399855,3698677⟩,
  ⟨3399818,3698645⟩,
  ⟨3399782,3698613⟩,
  ⟨3399745,3698581⟩,
  ⟨3399709,3698549⟩,
  ⟨3399672,3698517⟩,
  ⟨3399636,3698484⟩,
  ⟨3399599,3698452⟩,
  ⟨3399563,3698420⟩,
  ⟨3399526,3698388⟩,
  ⟨3399490,3698356⟩,
  ⟨3399453,3698324⟩,
  ⟨3399417,3698291⟩,
  ⟨3399380,3698259⟩,
  ⟨3399344,3698227⟩,
  ⟨3399307,3698195⟩,
  ⟨3399271,3698163⟩,
  ⟨3399234,3698131⟩,
  ⟨3399198,3698098⟩,
  ⟨3399161,3698066⟩,
  ⟨3399125,3698034⟩,
  ⟨3399089,3698002⟩,
  ⟨3399052,3697970⟩,
  ⟨3399016,3697938⟩,
  ⟨3398979,3697906⟩,
  ⟨3398943,3697873⟩,
  ⟨3398906,3697841⟩,
  ⟨3398870,3697809⟩,
  ⟨3398833,3697777⟩,
  ⟨3398797,3697745⟩,
  ⟨3398760,3697713⟩,
  ⟨3398724,3697681⟩
]

theorem screenA387000Block15776_15808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15776 screenA387000Boundary15808 screenA387000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15776 screenA387000Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15808_15840 : List CellEndpoint := [
  ⟨3398688,3697649⟩,
  ⟨3398651,3697616⟩,
  ⟨3398615,3697584⟩,
  ⟨3398578,3697552⟩,
  ⟨3398542,3697520⟩,
  ⟨3398505,3697488⟩,
  ⟨3398469,3697456⟩,
  ⟨3398433,3697424⟩,
  ⟨3398396,3697392⟩,
  ⟨3398360,3697359⟩,
  ⟨3398323,3697327⟩,
  ⟨3398287,3697295⟩,
  ⟨3398250,3697263⟩,
  ⟨3398214,3697231⟩,
  ⟨3398178,3697199⟩,
  ⟨3398141,3697167⟩,
  ⟨3398105,3697135⟩,
  ⟨3398068,3697103⟩,
  ⟨3398032,3697071⟩,
  ⟨3397996,3697038⟩,
  ⟨3397959,3697006⟩,
  ⟨3397923,3696974⟩,
  ⟨3397886,3696942⟩,
  ⟨3397850,3696910⟩,
  ⟨3397814,3696878⟩,
  ⟨3397777,3696846⟩,
  ⟨3397741,3696814⟩,
  ⟨3397704,3696782⟩,
  ⟨3397668,3696750⟩,
  ⟨3397632,3696718⟩,
  ⟨3397595,3696686⟩,
  ⟨3397559,3696654⟩
]

theorem screenA387000Block15808_15840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15808 screenA387000Boundary15840 screenA387000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15808 screenA387000Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15840_15872 : List CellEndpoint := [
  ⟨3397522,3696621⟩,
  ⟨3397486,3696589⟩,
  ⟨3397450,3696557⟩,
  ⟨3397413,3696525⟩,
  ⟨3397377,3696493⟩,
  ⟨3397341,3696461⟩,
  ⟨3397304,3696429⟩,
  ⟨3397268,3696397⟩,
  ⟨3397231,3696365⟩,
  ⟨3397195,3696333⟩,
  ⟨3397159,3696301⟩,
  ⟨3397122,3696269⟩,
  ⟨3397086,3696237⟩,
  ⟨3397050,3696205⟩,
  ⟨3397013,3696173⟩,
  ⟨3396977,3696141⟩,
  ⟨3396941,3696109⟩,
  ⟨3396904,3696077⟩,
  ⟨3396868,3696044⟩,
  ⟨3396832,3696012⟩,
  ⟨3396795,3695980⟩,
  ⟨3396759,3695948⟩,
  ⟨3396723,3695916⟩,
  ⟨3396686,3695884⟩,
  ⟨3396650,3695852⟩,
  ⟨3396614,3695820⟩,
  ⟨3396577,3695788⟩,
  ⟨3396541,3695756⟩,
  ⟨3396505,3695724⟩,
  ⟨3396468,3695692⟩,
  ⟨3396432,3695660⟩,
  ⟨3396396,3695628⟩
]

theorem screenA387000Block15840_15872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15840 screenA387000Boundary15872 screenA387000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15840 screenA387000Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15360_15424 : List CellEndpoint := screenA387000Rows15360_15392++screenA387000Rows15392_15424
theorem screenA387000Block15360_15424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary15424 screenA387000Rows15360_15424 :=
  screenA387000Block15360_15392.append screenA387000Block15392_15424

def screenA387000Rows15424_15488 : List CellEndpoint := screenA387000Rows15424_15456++screenA387000Rows15456_15488
theorem screenA387000Block15424_15488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15424 screenA387000Boundary15488 screenA387000Rows15424_15488 :=
  screenA387000Block15424_15456.append screenA387000Block15456_15488

def screenA387000Rows15360_15488 : List CellEndpoint := screenA387000Rows15360_15424++screenA387000Rows15424_15488
theorem screenA387000Block15360_15488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary15488 screenA387000Rows15360_15488 :=
  screenA387000Block15360_15424.append screenA387000Block15424_15488

def screenA387000Rows15488_15552 : List CellEndpoint := screenA387000Rows15488_15520++screenA387000Rows15520_15552
theorem screenA387000Block15488_15552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15488 screenA387000Boundary15552 screenA387000Rows15488_15552 :=
  screenA387000Block15488_15520.append screenA387000Block15520_15552

def screenA387000Rows15552_15616 : List CellEndpoint := screenA387000Rows15552_15584++screenA387000Rows15584_15616
theorem screenA387000Block15552_15616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15552 screenA387000Boundary15616 screenA387000Rows15552_15616 :=
  screenA387000Block15552_15584.append screenA387000Block15584_15616

def screenA387000Rows15488_15616 : List CellEndpoint := screenA387000Rows15488_15552++screenA387000Rows15552_15616
theorem screenA387000Block15488_15616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15488 screenA387000Boundary15616 screenA387000Rows15488_15616 :=
  screenA387000Block15488_15552.append screenA387000Block15552_15616

def screenA387000Rows15360_15616 : List CellEndpoint := screenA387000Rows15360_15488++screenA387000Rows15488_15616
theorem screenA387000Block15360_15616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary15616 screenA387000Rows15360_15616 :=
  screenA387000Block15360_15488.append screenA387000Block15488_15616

def screenA387000Rows15616_15680 : List CellEndpoint := screenA387000Rows15616_15648++screenA387000Rows15648_15680
theorem screenA387000Block15616_15680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15616 screenA387000Boundary15680 screenA387000Rows15616_15680 :=
  screenA387000Block15616_15648.append screenA387000Block15648_15680

def screenA387000Rows15680_15744 : List CellEndpoint := screenA387000Rows15680_15712++screenA387000Rows15712_15744
theorem screenA387000Block15680_15744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15680 screenA387000Boundary15744 screenA387000Rows15680_15744 :=
  screenA387000Block15680_15712.append screenA387000Block15712_15744

def screenA387000Rows15616_15744 : List CellEndpoint := screenA387000Rows15616_15680++screenA387000Rows15680_15744
theorem screenA387000Block15616_15744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15616 screenA387000Boundary15744 screenA387000Rows15616_15744 :=
  screenA387000Block15616_15680.append screenA387000Block15680_15744

def screenA387000Rows15744_15808 : List CellEndpoint := screenA387000Rows15744_15776++screenA387000Rows15776_15808
theorem screenA387000Block15744_15808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15744 screenA387000Boundary15808 screenA387000Rows15744_15808 :=
  screenA387000Block15744_15776.append screenA387000Block15776_15808

def screenA387000Rows15808_15872 : List CellEndpoint := screenA387000Rows15808_15840++screenA387000Rows15840_15872
theorem screenA387000Block15808_15872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15808 screenA387000Boundary15872 screenA387000Rows15808_15872 :=
  screenA387000Block15808_15840.append screenA387000Block15840_15872

def screenA387000Rows15744_15872 : List CellEndpoint := screenA387000Rows15744_15808++screenA387000Rows15808_15872
theorem screenA387000Block15744_15872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15744 screenA387000Boundary15872 screenA387000Rows15744_15872 :=
  screenA387000Block15744_15808.append screenA387000Block15808_15872

def screenA387000Rows15616_15872 : List CellEndpoint := screenA387000Rows15616_15744++screenA387000Rows15744_15872
theorem screenA387000Block15616_15872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15616 screenA387000Boundary15872 screenA387000Rows15616_15872 :=
  screenA387000Block15616_15744.append screenA387000Block15744_15872

def screenA387000Rows15360_15872 : List CellEndpoint := screenA387000Rows15360_15616++screenA387000Rows15616_15872
theorem screenA387000Block15360_15872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary15872 screenA387000Rows15360_15872 :=
  screenA387000Block15360_15616.append screenA387000Block15616_15872

end V8.RealModel.ScreenGrid
