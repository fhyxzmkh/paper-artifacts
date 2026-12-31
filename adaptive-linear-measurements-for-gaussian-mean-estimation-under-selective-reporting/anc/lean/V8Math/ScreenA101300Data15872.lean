import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows15872_15904 : List CellEndpoint := [
  ⟨2979182,3317972⟩,
  ⟨2979140,3317937⟩,
  ⟨2979099,3317902⟩,
  ⟨2979057,3317866⟩,
  ⟨2979015,3317831⟩,
  ⟨2978974,3317796⟩,
  ⟨2978932,3317761⟩,
  ⟨2978891,3317726⟩,
  ⟨2978849,3317690⟩,
  ⟨2978807,3317655⟩,
  ⟨2978766,3317620⟩,
  ⟨2978724,3317585⟩,
  ⟨2978683,3317550⟩,
  ⟨2978641,3317515⟩,
  ⟨2978599,3317479⟩,
  ⟨2978558,3317444⟩,
  ⟨2978516,3317409⟩,
  ⟨2978475,3317374⟩,
  ⟨2978433,3317339⟩,
  ⟨2978391,3317304⟩,
  ⟨2978350,3317268⟩,
  ⟨2978308,3317233⟩,
  ⟨2978267,3317198⟩,
  ⟨2978225,3317163⟩,
  ⟨2978183,3317128⟩,
  ⟨2978142,3317093⟩,
  ⟨2978100,3317058⟩,
  ⟨2978059,3317022⟩,
  ⟨2978017,3316987⟩,
  ⟨2977976,3316952⟩,
  ⟨2977934,3316917⟩,
  ⟨2977892,3316882⟩
]

theorem screenA101300Block15872_15904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15872 screenA101300Boundary15904 screenA101300Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15872 screenA101300Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15904_15936 : List CellEndpoint := [
  ⟨2977851,3316847⟩,
  ⟨2977809,3316812⟩,
  ⟨2977768,3316776⟩,
  ⟨2977726,3316741⟩,
  ⟨2977685,3316706⟩,
  ⟨2977643,3316671⟩,
  ⟨2977601,3316636⟩,
  ⟨2977560,3316601⟩,
  ⟨2977518,3316566⟩,
  ⟨2977477,3316531⟩,
  ⟨2977435,3316495⟩,
  ⟨2977394,3316460⟩,
  ⟨2977352,3316425⟩,
  ⟨2977311,3316390⟩,
  ⟨2977269,3316355⟩,
  ⟨2977228,3316320⟩,
  ⟨2977186,3316285⟩,
  ⟨2977144,3316250⟩,
  ⟨2977103,3316215⟩,
  ⟨2977061,3316179⟩,
  ⟨2977020,3316144⟩,
  ⟨2976978,3316109⟩,
  ⟨2976937,3316074⟩,
  ⟨2976895,3316039⟩,
  ⟨2976854,3316004⟩,
  ⟨2976812,3315969⟩,
  ⟨2976771,3315934⟩,
  ⟨2976729,3315899⟩,
  ⟨2976688,3315864⟩,
  ⟨2976646,3315829⟩,
  ⟨2976605,3315793⟩,
  ⟨2976563,3315758⟩
]

theorem screenA101300Block15904_15936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15904 screenA101300Boundary15936 screenA101300Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15904 screenA101300Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15936_15968 : List CellEndpoint := [
  ⟨2976522,3315723⟩,
  ⟨2976480,3315688⟩,
  ⟨2976439,3315653⟩,
  ⟨2976397,3315618⟩,
  ⟨2976356,3315583⟩,
  ⟨2976314,3315548⟩,
  ⟨2976273,3315513⟩,
  ⟨2976231,3315478⟩,
  ⟨2976190,3315443⟩,
  ⟨2976148,3315408⟩,
  ⟨2976107,3315373⟩,
  ⟨2976065,3315338⟩,
  ⟨2976024,3315303⟩,
  ⟨2975982,3315267⟩,
  ⟨2975941,3315232⟩,
  ⟨2975899,3315197⟩,
  ⟨2975858,3315162⟩,
  ⟨2975816,3315127⟩,
  ⟨2975775,3315092⟩,
  ⟨2975733,3315057⟩,
  ⟨2975692,3315022⟩,
  ⟨2975650,3314987⟩,
  ⟨2975609,3314952⟩,
  ⟨2975567,3314917⟩,
  ⟨2975526,3314882⟩,
  ⟨2975484,3314847⟩,
  ⟨2975443,3314812⟩,
  ⟨2975401,3314777⟩,
  ⟨2975360,3314742⟩,
  ⟨2975319,3314707⟩,
  ⟨2975277,3314672⟩,
  ⟨2975236,3314637⟩
]

theorem screenA101300Block15936_15968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15936 screenA101300Boundary15968 screenA101300Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15936 screenA101300Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15968_16000 : List CellEndpoint := [
  ⟨2975194,3314602⟩,
  ⟨2975153,3314567⟩,
  ⟨2975111,3314532⟩,
  ⟨2975070,3314497⟩,
  ⟨2975028,3314462⟩,
  ⟨2974987,3314427⟩,
  ⟨2974945,3314392⟩,
  ⟨2974904,3314357⟩,
  ⟨2974863,3314322⟩,
  ⟨2974821,3314287⟩,
  ⟨2974780,3314252⟩,
  ⟨2974738,3314217⟩,
  ⟨2974697,3314182⟩,
  ⟨2974655,3314147⟩,
  ⟨2974614,3314112⟩,
  ⟨2974573,3314077⟩,
  ⟨2974531,3314042⟩,
  ⟨2974490,3314007⟩,
  ⟨2974448,3313972⟩,
  ⟨2974407,3313937⟩,
  ⟨2974365,3313902⟩,
  ⟨2974324,3313867⟩,
  ⟨2974283,3313832⟩,
  ⟨2974241,3313797⟩,
  ⟨2974200,3313762⟩,
  ⟨2974158,3313727⟩,
  ⟨2974117,3313692⟩,
  ⟨2974076,3313657⟩,
  ⟨2974034,3313622⟩,
  ⟨2973993,3313587⟩,
  ⟨2973951,3313552⟩,
  ⟨2973910,3313517⟩
]

theorem screenA101300Block15968_16000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15968 screenA101300Boundary16000 screenA101300Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 15968 screenA101300Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16000_16032 : List CellEndpoint := [
  ⟨2973869,3313482⟩,
  ⟨2973827,3313447⟩,
  ⟨2973786,3313412⟩,
  ⟨2973744,3313377⟩,
  ⟨2973703,3313342⟩,
  ⟨2973662,3313308⟩,
  ⟨2973620,3313273⟩,
  ⟨2973579,3313238⟩,
  ⟨2973538,3313203⟩,
  ⟨2973496,3313168⟩,
  ⟨2973455,3313133⟩,
  ⟨2973413,3313098⟩,
  ⟨2973372,3313063⟩,
  ⟨2973331,3313028⟩,
  ⟨2973289,3312993⟩,
  ⟨2973248,3312958⟩,
  ⟨2973207,3312923⟩,
  ⟨2973165,3312888⟩,
  ⟨2973124,3312853⟩,
  ⟨2973082,3312818⟩,
  ⟨2973041,3312784⟩,
  ⟨2973000,3312749⟩,
  ⟨2972958,3312714⟩,
  ⟨2972917,3312679⟩,
  ⟨2972876,3312644⟩,
  ⟨2972834,3312609⟩,
  ⟨2972793,3312574⟩,
  ⟨2972752,3312539⟩,
  ⟨2972710,3312504⟩,
  ⟨2972669,3312469⟩,
  ⟨2972628,3312434⟩,
  ⟨2972586,3312400⟩
]

theorem screenA101300Block16000_16032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16000 screenA101300Boundary16032 screenA101300Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16000 screenA101300Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16032_16064 : List CellEndpoint := [
  ⟨2972545,3312365⟩,
  ⟨2972504,3312330⟩,
  ⟨2972462,3312295⟩,
  ⟨2972421,3312260⟩,
  ⟨2972380,3312225⟩,
  ⟨2972338,3312190⟩,
  ⟨2972297,3312155⟩,
  ⟨2972256,3312120⟩,
  ⟨2972214,3312086⟩,
  ⟨2972173,3312051⟩,
  ⟨2972132,3312016⟩,
  ⟨2972090,3311981⟩,
  ⟨2972049,3311946⟩,
  ⟨2972008,3311911⟩,
  ⟨2971966,3311876⟩,
  ⟨2971925,3311841⟩,
  ⟨2971884,3311807⟩,
  ⟨2971842,3311772⟩,
  ⟨2971801,3311737⟩,
  ⟨2971760,3311702⟩,
  ⟨2971718,3311667⟩,
  ⟨2971677,3311632⟩,
  ⟨2971636,3311597⟩,
  ⟨2971594,3311562⟩,
  ⟨2971553,3311528⟩,
  ⟨2971512,3311493⟩,
  ⟨2971471,3311458⟩,
  ⟨2971429,3311423⟩,
  ⟨2971388,3311388⟩,
  ⟨2971347,3311353⟩,
  ⟨2971305,3311319⟩,
  ⟨2971264,3311284⟩
]

theorem screenA101300Block16032_16064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16032 screenA101300Boundary16064 screenA101300Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16032 screenA101300Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16064_16096 : List CellEndpoint := [
  ⟨2971223,3311249⟩,
  ⟨2971181,3311214⟩,
  ⟨2971140,3311179⟩,
  ⟨2971099,3311144⟩,
  ⟨2971058,3311110⟩,
  ⟨2971016,3311075⟩,
  ⟨2970975,3311040⟩,
  ⟨2970934,3311005⟩,
  ⟨2970893,3310970⟩,
  ⟨2970851,3310935⟩,
  ⟨2970810,3310901⟩,
  ⟨2970769,3310866⟩,
  ⟨2970727,3310831⟩,
  ⟨2970686,3310796⟩,
  ⟨2970645,3310761⟩,
  ⟨2970604,3310727⟩,
  ⟨2970562,3310692⟩,
  ⟨2970521,3310657⟩,
  ⟨2970480,3310622⟩,
  ⟨2970439,3310587⟩,
  ⟨2970397,3310553⟩,
  ⟨2970356,3310518⟩,
  ⟨2970315,3310483⟩,
  ⟨2970274,3310448⟩,
  ⟨2970232,3310413⟩,
  ⟨2970191,3310379⟩,
  ⟨2970150,3310344⟩,
  ⟨2970109,3310309⟩,
  ⟨2970067,3310274⟩,
  ⟨2970026,3310239⟩,
  ⟨2969985,3310205⟩,
  ⟨2969944,3310170⟩
]

theorem screenA101300Block16064_16096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16064 screenA101300Boundary16096 screenA101300Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16064 screenA101300Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16096_16128 : List CellEndpoint := [
  ⟨2969903,3310135⟩,
  ⟨2969861,3310100⟩,
  ⟨2969820,3310065⟩,
  ⟨2969779,3310031⟩,
  ⟨2969738,3309996⟩,
  ⟨2969696,3309961⟩,
  ⟨2969655,3309926⟩,
  ⟨2969614,3309892⟩,
  ⟨2969573,3309857⟩,
  ⟨2969532,3309822⟩,
  ⟨2969490,3309787⟩,
  ⟨2969449,3309753⟩,
  ⟨2969408,3309718⟩,
  ⟨2969367,3309683⟩,
  ⟨2969326,3309648⟩,
  ⟨2969284,3309614⟩,
  ⟨2969243,3309579⟩,
  ⟨2969202,3309544⟩,
  ⟨2969161,3309509⟩,
  ⟨2969120,3309475⟩,
  ⟨2969078,3309440⟩,
  ⟨2969037,3309405⟩,
  ⟨2968996,3309370⟩,
  ⟨2968955,3309336⟩,
  ⟨2968914,3309301⟩,
  ⟨2968872,3309266⟩,
  ⟨2968831,3309231⟩,
  ⟨2968790,3309197⟩,
  ⟨2968749,3309162⟩,
  ⟨2968708,3309127⟩,
  ⟨2968667,3309093⟩,
  ⟨2968625,3309058⟩
]

theorem screenA101300Block16096_16128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16096 screenA101300Boundary16128 screenA101300Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16096 screenA101300Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16128_16160 : List CellEndpoint := [
  ⟨2968584,3309023⟩,
  ⟨2968543,3308988⟩,
  ⟨2968502,3308954⟩,
  ⟨2968461,3308919⟩,
  ⟨2968420,3308884⟩,
  ⟨2968378,3308850⟩,
  ⟨2968337,3308815⟩,
  ⟨2968296,3308780⟩,
  ⟨2968255,3308745⟩,
  ⟨2968214,3308711⟩,
  ⟨2968173,3308676⟩,
  ⟨2968131,3308641⟩,
  ⟨2968090,3308607⟩,
  ⟨2968049,3308572⟩,
  ⟨2968008,3308537⟩,
  ⟨2967967,3308502⟩,
  ⟨2967926,3308468⟩,
  ⟨2967885,3308433⟩,
  ⟨2967843,3308398⟩,
  ⟨2967802,3308364⟩,
  ⟨2967761,3308329⟩,
  ⟨2967720,3308294⟩,
  ⟨2967679,3308260⟩,
  ⟨2967638,3308225⟩,
  ⟨2967597,3308190⟩,
  ⟨2967555,3308156⟩,
  ⟨2967514,3308121⟩,
  ⟨2967473,3308086⟩,
  ⟨2967432,3308052⟩,
  ⟨2967391,3308017⟩,
  ⟨2967350,3307982⟩,
  ⟨2967309,3307948⟩
]

theorem screenA101300Block16128_16160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16128 screenA101300Boundary16160 screenA101300Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16128 screenA101300Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16160_16192 : List CellEndpoint := [
  ⟨2967268,3307913⟩,
  ⟨2967226,3307878⟩,
  ⟨2967185,3307844⟩,
  ⟨2967144,3307809⟩,
  ⟨2967103,3307774⟩,
  ⟨2967062,3307740⟩,
  ⟨2967021,3307705⟩,
  ⟨2966980,3307670⟩,
  ⟨2966939,3307636⟩,
  ⟨2966898,3307601⟩,
  ⟨2966856,3307566⟩,
  ⟨2966815,3307532⟩,
  ⟨2966774,3307497⟩,
  ⟨2966733,3307463⟩,
  ⟨2966692,3307428⟩,
  ⟨2966651,3307393⟩,
  ⟨2966610,3307359⟩,
  ⟨2966569,3307324⟩,
  ⟨2966528,3307289⟩,
  ⟨2966487,3307255⟩,
  ⟨2966446,3307220⟩,
  ⟨2966404,3307186⟩,
  ⟨2966363,3307151⟩,
  ⟨2966322,3307116⟩,
  ⟨2966281,3307082⟩,
  ⟨2966240,3307047⟩,
  ⟨2966199,3307012⟩,
  ⟨2966158,3306978⟩,
  ⟨2966117,3306943⟩,
  ⟨2966076,3306909⟩,
  ⟨2966035,3306874⟩,
  ⟨2965994,3306839⟩
]

theorem screenA101300Block16160_16192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16160 screenA101300Boundary16192 screenA101300Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16160 screenA101300Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16192_16224 : List CellEndpoint := [
  ⟨2965953,3306805⟩,
  ⟨2965912,3306770⟩,
  ⟨2965870,3306736⟩,
  ⟨2965829,3306701⟩,
  ⟨2965788,3306666⟩,
  ⟨2965747,3306632⟩,
  ⟨2965706,3306597⟩,
  ⟨2965665,3306563⟩,
  ⟨2965624,3306528⟩,
  ⟨2965583,3306493⟩,
  ⟨2965542,3306459⟩,
  ⟨2965501,3306424⟩,
  ⟨2965460,3306390⟩,
  ⟨2965419,3306355⟩,
  ⟨2965378,3306321⟩,
  ⟨2965337,3306286⟩,
  ⟨2965296,3306251⟩,
  ⟨2965255,3306217⟩,
  ⟨2965214,3306182⟩,
  ⟨2965173,3306148⟩,
  ⟨2965132,3306113⟩,
  ⟨2965091,3306079⟩,
  ⟨2965050,3306044⟩,
  ⟨2965009,3306009⟩,
  ⟨2964968,3305975⟩,
  ⟨2964927,3305940⟩,
  ⟨2964886,3305906⟩,
  ⟨2964844,3305871⟩,
  ⟨2964803,3305837⟩,
  ⟨2964762,3305802⟩,
  ⟨2964721,3305768⟩,
  ⟨2964680,3305733⟩
]

theorem screenA101300Block16192_16224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16192 screenA101300Boundary16224 screenA101300Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16192 screenA101300Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16224_16256 : List CellEndpoint := [
  ⟨2964639,3305698⟩,
  ⟨2964598,3305664⟩,
  ⟨2964557,3305629⟩,
  ⟨2964516,3305595⟩,
  ⟨2964475,3305560⟩,
  ⟨2964434,3305526⟩,
  ⟨2964393,3305491⟩,
  ⟨2964352,3305457⟩,
  ⟨2964311,3305422⟩,
  ⟨2964270,3305388⟩,
  ⟨2964229,3305353⟩,
  ⟨2964188,3305319⟩,
  ⟨2964147,3305284⟩,
  ⟨2964106,3305250⟩,
  ⟨2964065,3305215⟩,
  ⟨2964024,3305180⟩,
  ⟨2963984,3305146⟩,
  ⟨2963943,3305111⟩,
  ⟨2963902,3305077⟩,
  ⟨2963861,3305042⟩,
  ⟨2963820,3305008⟩,
  ⟨2963779,3304973⟩,
  ⟨2963738,3304939⟩,
  ⟨2963697,3304904⟩,
  ⟨2963656,3304870⟩,
  ⟨2963615,3304835⟩,
  ⟨2963574,3304801⟩,
  ⟨2963533,3304766⟩,
  ⟨2963492,3304732⟩,
  ⟨2963451,3304697⟩,
  ⟨2963410,3304663⟩,
  ⟨2963369,3304628⟩
]

theorem screenA101300Block16224_16256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16224 screenA101300Boundary16256 screenA101300Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16224 screenA101300Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16256_16288 : List CellEndpoint := [
  ⟨2963328,3304594⟩,
  ⟨2963287,3304559⟩,
  ⟨2963246,3304525⟩,
  ⟨2963205,3304491⟩,
  ⟨2963164,3304456⟩,
  ⟨2963123,3304422⟩,
  ⟨2963082,3304387⟩,
  ⟨2963041,3304353⟩,
  ⟨2963000,3304318⟩,
  ⟨2962960,3304284⟩,
  ⟨2962919,3304249⟩,
  ⟨2962878,3304215⟩,
  ⟨2962837,3304180⟩,
  ⟨2962796,3304146⟩,
  ⟨2962755,3304111⟩,
  ⟨2962714,3304077⟩,
  ⟨2962673,3304042⟩,
  ⟨2962632,3304008⟩,
  ⟨2962591,3303974⟩,
  ⟨2962550,3303939⟩,
  ⟨2962509,3303905⟩,
  ⟨2962468,3303870⟩,
  ⟨2962428,3303836⟩,
  ⟨2962387,3303801⟩,
  ⟨2962346,3303767⟩,
  ⟨2962305,3303732⟩,
  ⟨2962264,3303698⟩,
  ⟨2962223,3303664⟩,
  ⟨2962182,3303629⟩,
  ⟨2962141,3303595⟩,
  ⟨2962100,3303560⟩,
  ⟨2962059,3303526⟩
]

theorem screenA101300Block16256_16288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16256 screenA101300Boundary16288 screenA101300Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16256 screenA101300Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16288_16320 : List CellEndpoint := [
  ⟨2962018,3303491⟩,
  ⟨2961978,3303457⟩,
  ⟨2961937,3303422⟩,
  ⟨2961896,3303388⟩,
  ⟨2961855,3303354⟩,
  ⟨2961814,3303319⟩,
  ⟨2961773,3303285⟩,
  ⟨2961732,3303250⟩,
  ⟨2961691,3303216⟩,
  ⟨2961650,3303182⟩,
  ⟨2961610,3303147⟩,
  ⟨2961569,3303113⟩,
  ⟨2961528,3303078⟩,
  ⟨2961487,3303044⟩,
  ⟨2961446,3303010⟩,
  ⟨2961405,3302975⟩,
  ⟨2961364,3302941⟩,
  ⟨2961323,3302906⟩,
  ⟨2961283,3302872⟩,
  ⟨2961242,3302838⟩,
  ⟨2961201,3302803⟩,
  ⟨2961160,3302769⟩,
  ⟨2961119,3302734⟩,
  ⟨2961078,3302700⟩,
  ⟨2961037,3302666⟩,
  ⟨2960997,3302631⟩,
  ⟨2960956,3302597⟩,
  ⟨2960915,3302562⟩,
  ⟨2960874,3302528⟩,
  ⟨2960833,3302494⟩,
  ⟨2960792,3302459⟩,
  ⟨2960751,3302425⟩
]

theorem screenA101300Block16288_16320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16288 screenA101300Boundary16320 screenA101300Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16288 screenA101300Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16320_16352 : List CellEndpoint := [
  ⟨2960711,3302391⟩,
  ⟨2960670,3302356⟩,
  ⟨2960629,3302322⟩,
  ⟨2960588,3302287⟩,
  ⟨2960547,3302253⟩,
  ⟨2960506,3302219⟩,
  ⟨2960466,3302184⟩,
  ⟨2960425,3302150⟩,
  ⟨2960384,3302116⟩,
  ⟨2960343,3302081⟩,
  ⟨2960302,3302047⟩,
  ⟨2960261,3302013⟩,
  ⟨2960221,3301978⟩,
  ⟨2960180,3301944⟩,
  ⟨2960139,3301910⟩,
  ⟨2960098,3301875⟩,
  ⟨2960057,3301841⟩,
  ⟨2960016,3301807⟩,
  ⟨2959976,3301772⟩,
  ⟨2959935,3301738⟩,
  ⟨2959894,3301704⟩,
  ⟨2959853,3301669⟩,
  ⟨2959812,3301635⟩,
  ⟨2959772,3301601⟩,
  ⟨2959731,3301566⟩,
  ⟨2959690,3301532⟩,
  ⟨2959649,3301498⟩,
  ⟨2959608,3301463⟩,
  ⟨2959567,3301429⟩,
  ⟨2959527,3301395⟩,
  ⟨2959486,3301360⟩,
  ⟨2959445,3301326⟩
]

theorem screenA101300Block16320_16352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16320 screenA101300Boundary16352 screenA101300Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16320 screenA101300Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows16352_16384 : List CellEndpoint := [
  ⟨2959404,3301292⟩,
  ⟨2959364,3301257⟩,
  ⟨2959323,3301223⟩,
  ⟨2959282,3301189⟩,
  ⟨2959241,3301154⟩,
  ⟨2959200,3301120⟩,
  ⟨2959160,3301086⟩,
  ⟨2959119,3301051⟩,
  ⟨2959078,3301017⟩,
  ⟨2959037,3300983⟩,
  ⟨2958996,3300949⟩,
  ⟨2958956,3300914⟩,
  ⟨2958915,3300880⟩,
  ⟨2958874,3300846⟩,
  ⟨2958833,3300811⟩,
  ⟨2958793,3300777⟩,
  ⟨2958752,3300743⟩,
  ⟨2958711,3300709⟩,
  ⟨2958670,3300674⟩,
  ⟨2958630,3300640⟩,
  ⟨2958589,3300606⟩,
  ⟨2958548,3300571⟩,
  ⟨2958507,3300537⟩,
  ⟨2958467,3300503⟩,
  ⟨2958426,3300469⟩,
  ⟨2958385,3300434⟩,
  ⟨2958344,3300400⟩,
  ⟨2958304,3300366⟩,
  ⟨2958263,3300332⟩,
  ⟨2958222,3300297⟩,
  ⟨2958181,3300263⟩,
  ⟨2958141,3300229⟩
]

theorem screenA101300Block16352_16384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16352 screenA101300Boundary16384 screenA101300Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 16352 screenA101300Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows15872_15936 : List CellEndpoint := screenA101300Rows15872_15904++screenA101300Rows15904_15936
theorem screenA101300Block15872_15936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15872 screenA101300Boundary15936 screenA101300Rows15872_15936 :=
  screenA101300Block15872_15904.append screenA101300Block15904_15936

def screenA101300Rows15936_16000 : List CellEndpoint := screenA101300Rows15936_15968++screenA101300Rows15968_16000
theorem screenA101300Block15936_16000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15936 screenA101300Boundary16000 screenA101300Rows15936_16000 :=
  screenA101300Block15936_15968.append screenA101300Block15968_16000

def screenA101300Rows15872_16000 : List CellEndpoint := screenA101300Rows15872_15936++screenA101300Rows15936_16000
theorem screenA101300Block15872_16000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15872 screenA101300Boundary16000 screenA101300Rows15872_16000 :=
  screenA101300Block15872_15936.append screenA101300Block15936_16000

def screenA101300Rows16000_16064 : List CellEndpoint := screenA101300Rows16000_16032++screenA101300Rows16032_16064
theorem screenA101300Block16000_16064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16000 screenA101300Boundary16064 screenA101300Rows16000_16064 :=
  screenA101300Block16000_16032.append screenA101300Block16032_16064

def screenA101300Rows16064_16128 : List CellEndpoint := screenA101300Rows16064_16096++screenA101300Rows16096_16128
theorem screenA101300Block16064_16128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16064 screenA101300Boundary16128 screenA101300Rows16064_16128 :=
  screenA101300Block16064_16096.append screenA101300Block16096_16128

def screenA101300Rows16000_16128 : List CellEndpoint := screenA101300Rows16000_16064++screenA101300Rows16064_16128
theorem screenA101300Block16000_16128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16000 screenA101300Boundary16128 screenA101300Rows16000_16128 :=
  screenA101300Block16000_16064.append screenA101300Block16064_16128

def screenA101300Rows15872_16128 : List CellEndpoint := screenA101300Rows15872_16000++screenA101300Rows16000_16128
theorem screenA101300Block15872_16128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15872 screenA101300Boundary16128 screenA101300Rows15872_16128 :=
  screenA101300Block15872_16000.append screenA101300Block16000_16128

def screenA101300Rows16128_16192 : List CellEndpoint := screenA101300Rows16128_16160++screenA101300Rows16160_16192
theorem screenA101300Block16128_16192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16128 screenA101300Boundary16192 screenA101300Rows16128_16192 :=
  screenA101300Block16128_16160.append screenA101300Block16160_16192

def screenA101300Rows16192_16256 : List CellEndpoint := screenA101300Rows16192_16224++screenA101300Rows16224_16256
theorem screenA101300Block16192_16256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16192 screenA101300Boundary16256 screenA101300Rows16192_16256 :=
  screenA101300Block16192_16224.append screenA101300Block16224_16256

def screenA101300Rows16128_16256 : List CellEndpoint := screenA101300Rows16128_16192++screenA101300Rows16192_16256
theorem screenA101300Block16128_16256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16128 screenA101300Boundary16256 screenA101300Rows16128_16256 :=
  screenA101300Block16128_16192.append screenA101300Block16192_16256

def screenA101300Rows16256_16320 : List CellEndpoint := screenA101300Rows16256_16288++screenA101300Rows16288_16320
theorem screenA101300Block16256_16320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16256 screenA101300Boundary16320 screenA101300Rows16256_16320 :=
  screenA101300Block16256_16288.append screenA101300Block16288_16320

def screenA101300Rows16320_16384 : List CellEndpoint := screenA101300Rows16320_16352++screenA101300Rows16352_16384
theorem screenA101300Block16320_16384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16320 screenA101300Boundary16384 screenA101300Rows16320_16384 :=
  screenA101300Block16320_16352.append screenA101300Block16352_16384

def screenA101300Rows16256_16384 : List CellEndpoint := screenA101300Rows16256_16320++screenA101300Rows16320_16384
theorem screenA101300Block16256_16384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16256 screenA101300Boundary16384 screenA101300Rows16256_16384 :=
  screenA101300Block16256_16320.append screenA101300Block16320_16384

def screenA101300Rows16128_16384 : List CellEndpoint := screenA101300Rows16128_16256++screenA101300Rows16256_16384
theorem screenA101300Block16128_16384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary16128 screenA101300Boundary16384 screenA101300Rows16128_16384 :=
  screenA101300Block16128_16256.append screenA101300Block16256_16384

def screenA101300Rows15872_16384 : List CellEndpoint := screenA101300Rows15872_16128++screenA101300Rows16128_16384
theorem screenA101300Block15872_16384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary15872 screenA101300Boundary16384 screenA101300Rows15872_16384 :=
  screenA101300Block15872_16128.append screenA101300Block16128_16384

end V8.RealModel.ScreenGrid
