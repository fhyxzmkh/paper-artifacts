import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows09216_09248 : List CellEndpoint := [
  ⟨3333864,3630329⟩,
  ⟨3333802,3630273⟩,
  ⟨3333741,3630217⟩,
  ⟨3333679,3630161⟩,
  ⟨3333618,3630105⟩,
  ⟨3333557,3630049⟩,
  ⟨3333495,3629993⟩,
  ⟨3333434,3629937⟩,
  ⟨3333372,3629881⟩,
  ⟨3333311,3629825⟩,
  ⟨3333249,3629769⟩,
  ⟨3333188,3629713⟩,
  ⟨3333127,3629657⟩,
  ⟨3333065,3629602⟩,
  ⟨3333004,3629546⟩,
  ⟨3332942,3629490⟩,
  ⟨3332881,3629434⟩,
  ⟨3332820,3629378⟩,
  ⟨3332758,3629322⟩,
  ⟨3332697,3629266⟩,
  ⟨3332636,3629210⟩,
  ⟨3332574,3629154⟩,
  ⟨3332513,3629098⟩,
  ⟨3332451,3629042⟩,
  ⟨3332390,3628986⟩,
  ⟨3332329,3628931⟩,
  ⟨3332267,3628875⟩,
  ⟨3332206,3628819⟩,
  ⟨3332145,3628763⟩,
  ⟨3332083,3628707⟩,
  ⟨3332022,3628651⟩,
  ⟨3331961,3628595⟩
]

theorem screenA109300Block09216_09248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary09248 screenA109300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9216 screenA109300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09248_09280 : List CellEndpoint := [
  ⟨3331900,3628540⟩,
  ⟨3331838,3628484⟩,
  ⟨3331777,3628428⟩,
  ⟨3331716,3628372⟩,
  ⟨3331654,3628316⟩,
  ⟨3331593,3628260⟩,
  ⟨3331532,3628205⟩,
  ⟨3331471,3628149⟩,
  ⟨3331409,3628093⟩,
  ⟨3331348,3628037⟩,
  ⟨3331287,3627981⟩,
  ⟨3331225,3627926⟩,
  ⟨3331164,3627870⟩,
  ⟨3331103,3627814⟩,
  ⟨3331042,3627758⟩,
  ⟨3330981,3627703⟩,
  ⟨3330919,3627647⟩,
  ⟨3330858,3627591⟩,
  ⟨3330797,3627535⟩,
  ⟨3330736,3627480⟩,
  ⟨3330674,3627424⟩,
  ⟨3330613,3627368⟩,
  ⟨3330552,3627312⟩,
  ⟨3330491,3627257⟩,
  ⟨3330430,3627201⟩,
  ⟨3330368,3627145⟩,
  ⟨3330307,3627089⟩,
  ⟨3330246,3627034⟩,
  ⟨3330185,3626978⟩,
  ⟨3330124,3626922⟩,
  ⟨3330063,3626867⟩,
  ⟨3330001,3626811⟩
]

theorem screenA109300Block09248_09280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09248 screenA109300Boundary09280 screenA109300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9248 screenA109300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09280_09312 : List CellEndpoint := [
  ⟨3329940,3626755⟩,
  ⟨3329879,3626700⟩,
  ⟨3329818,3626644⟩,
  ⟨3329757,3626588⟩,
  ⟨3329696,3626533⟩,
  ⟨3329635,3626477⟩,
  ⟨3329574,3626421⟩,
  ⟨3329512,3626366⟩,
  ⟨3329451,3626310⟩,
  ⟨3329390,3626255⟩,
  ⟨3329329,3626199⟩,
  ⟨3329268,3626143⟩,
  ⟨3329207,3626088⟩,
  ⟨3329146,3626032⟩,
  ⟨3329085,3625976⟩,
  ⟨3329024,3625921⟩,
  ⟨3328963,3625865⟩,
  ⟨3328902,3625810⟩,
  ⟨3328841,3625754⟩,
  ⟨3328780,3625699⟩,
  ⟨3328719,3625643⟩,
  ⟨3328657,3625587⟩,
  ⟨3328596,3625532⟩,
  ⟨3328535,3625476⟩,
  ⟨3328474,3625421⟩,
  ⟨3328413,3625365⟩,
  ⟨3328352,3625310⟩,
  ⟨3328291,3625254⟩,
  ⟨3328230,3625199⟩,
  ⟨3328169,3625143⟩,
  ⟨3328108,3625088⟩,
  ⟨3328047,3625032⟩
]

theorem screenA109300Block09280_09312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09280 screenA109300Boundary09312 screenA109300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9280 screenA109300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09312_09344 : List CellEndpoint := [
  ⟨3327986,3624976⟩,
  ⟨3327925,3624921⟩,
  ⟨3327865,3624865⟩,
  ⟨3327804,3624810⟩,
  ⟨3327743,3624755⟩,
  ⟨3327682,3624699⟩,
  ⟨3327621,3624644⟩,
  ⟨3327560,3624588⟩,
  ⟨3327499,3624533⟩,
  ⟨3327438,3624477⟩,
  ⟨3327377,3624422⟩,
  ⟨3327316,3624366⟩,
  ⟨3327255,3624311⟩,
  ⟨3327194,3624255⟩,
  ⟨3327133,3624200⟩,
  ⟨3327072,3624144⟩,
  ⟨3327012,3624089⟩,
  ⟨3326951,3624034⟩,
  ⟨3326890,3623978⟩,
  ⟨3326829,3623923⟩,
  ⟨3326768,3623867⟩,
  ⟨3326707,3623812⟩,
  ⟨3326646,3623757⟩,
  ⟨3326585,3623701⟩,
  ⟨3326525,3623646⟩,
  ⟨3326464,3623590⟩,
  ⟨3326403,3623535⟩,
  ⟨3326342,3623480⟩,
  ⟨3326281,3623424⟩,
  ⟨3326220,3623369⟩,
  ⟨3326160,3623314⟩,
  ⟨3326099,3623258⟩
]

theorem screenA109300Block09312_09344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09312 screenA109300Boundary09344 screenA109300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9312 screenA109300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09344_09376 : List CellEndpoint := [
  ⟨3326038,3623203⟩,
  ⟨3325977,3623148⟩,
  ⟨3325916,3623092⟩,
  ⟨3325856,3623037⟩,
  ⟨3325795,3622982⟩,
  ⟨3325734,3622926⟩,
  ⟨3325673,3622871⟩,
  ⟨3325612,3622816⟩,
  ⟨3325552,3622760⟩,
  ⟨3325491,3622705⟩,
  ⟨3325430,3622650⟩,
  ⟨3325369,3622595⟩,
  ⟨3325309,3622539⟩,
  ⟨3325248,3622484⟩,
  ⟨3325187,3622429⟩,
  ⟨3325126,3622373⟩,
  ⟨3325066,3622318⟩,
  ⟨3325005,3622263⟩,
  ⟨3324944,3622208⟩,
  ⟨3324884,3622152⟩,
  ⟨3324823,3622097⟩,
  ⟨3324762,3622042⟩,
  ⟨3324701,3621987⟩,
  ⟨3324641,3621931⟩,
  ⟨3324580,3621876⟩,
  ⟨3324519,3621821⟩,
  ⟨3324459,3621766⟩,
  ⟨3324398,3621711⟩,
  ⟨3324337,3621655⟩,
  ⟨3324277,3621600⟩,
  ⟨3324216,3621545⟩,
  ⟨3324155,3621490⟩
]

theorem screenA109300Block09344_09376 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09344 screenA109300Boundary09376 screenA109300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9344 screenA109300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09376_09408 : List CellEndpoint := [
  ⟨3324095,3621435⟩,
  ⟨3324034,3621380⟩,
  ⟨3323973,3621324⟩,
  ⟨3323913,3621269⟩,
  ⟨3323852,3621214⟩,
  ⟨3323792,3621159⟩,
  ⟨3323731,3621104⟩,
  ⟨3323670,3621049⟩,
  ⟨3323610,3620993⟩,
  ⟨3323549,3620938⟩,
  ⟨3323489,3620883⟩,
  ⟨3323428,3620828⟩,
  ⟨3323367,3620773⟩,
  ⟨3323307,3620718⟩,
  ⟨3323246,3620663⟩,
  ⟨3323186,3620608⟩,
  ⟨3323125,3620553⟩,
  ⟨3323064,3620497⟩,
  ⟨3323004,3620442⟩,
  ⟨3322943,3620387⟩,
  ⟨3322883,3620332⟩,
  ⟨3322822,3620277⟩,
  ⟨3322762,3620222⟩,
  ⟨3322701,3620167⟩,
  ⟨3322641,3620112⟩,
  ⟨3322580,3620057⟩,
  ⟨3322520,3620002⟩,
  ⟨3322459,3619947⟩,
  ⟨3322399,3619892⟩,
  ⟨3322338,3619837⟩,
  ⟨3322278,3619782⟩,
  ⟨3322217,3619727⟩
]

theorem screenA109300Block09376_09408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09376 screenA109300Boundary09408 screenA109300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9376 screenA109300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09408_09440 : List CellEndpoint := [
  ⟨3322157,3619672⟩,
  ⟨3322096,3619617⟩,
  ⟨3322036,3619562⟩,
  ⟨3321975,3619507⟩,
  ⟨3321915,3619452⟩,
  ⟨3321854,3619397⟩,
  ⟨3321794,3619342⟩,
  ⟨3321733,3619287⟩,
  ⟨3321673,3619232⟩,
  ⟨3321612,3619177⟩,
  ⟨3321552,3619122⟩,
  ⟨3321492,3619067⟩,
  ⟨3321431,3619012⟩,
  ⟨3321371,3618957⟩,
  ⟨3321310,3618902⟩,
  ⟨3321250,3618847⟩,
  ⟨3321189,3618792⟩,
  ⟨3321129,3618737⟩,
  ⟨3321069,3618682⟩,
  ⟨3321008,3618627⟩,
  ⟨3320948,3618573⟩,
  ⟨3320888,3618518⟩,
  ⟨3320827,3618463⟩,
  ⟨3320767,3618408⟩,
  ⟨3320706,3618353⟩,
  ⟨3320646,3618298⟩,
  ⟨3320586,3618243⟩,
  ⟨3320525,3618188⟩,
  ⟨3320465,3618133⟩,
  ⟨3320405,3618079⟩,
  ⟨3320344,3618024⟩,
  ⟨3320284,3617969⟩
]

theorem screenA109300Block09408_09440 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09408 screenA109300Boundary09440 screenA109300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9408 screenA109300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09440_09472 : List CellEndpoint := [
  ⟨3320224,3617914⟩,
  ⟨3320163,3617859⟩,
  ⟨3320103,3617804⟩,
  ⟨3320043,3617749⟩,
  ⟨3319982,3617695⟩,
  ⟨3319922,3617640⟩,
  ⟨3319862,3617585⟩,
  ⟨3319801,3617530⟩,
  ⟨3319741,3617475⟩,
  ⟨3319681,3617421⟩,
  ⟨3319621,3617366⟩,
  ⟨3319560,3617311⟩,
  ⟨3319500,3617256⟩,
  ⟨3319440,3617201⟩,
  ⟨3319380,3617147⟩,
  ⟨3319319,3617092⟩,
  ⟨3319259,3617037⟩,
  ⟨3319199,3616982⟩,
  ⟨3319139,3616928⟩,
  ⟨3319078,3616873⟩,
  ⟨3319018,3616818⟩,
  ⟨3318958,3616763⟩,
  ⟨3318898,3616709⟩,
  ⟨3318838,3616654⟩,
  ⟨3318777,3616599⟩,
  ⟨3318717,3616544⟩,
  ⟨3318657,3616490⟩,
  ⟨3318597,3616435⟩,
  ⟨3318537,3616380⟩,
  ⟨3318476,3616326⟩,
  ⟨3318416,3616271⟩,
  ⟨3318356,3616216⟩
]

theorem screenA109300Block09440_09472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09440 screenA109300Boundary09472 screenA109300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9440 screenA109300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09472_09504 : List CellEndpoint := [
  ⟨3318296,3616161⟩,
  ⟨3318236,3616107⟩,
  ⟨3318176,3616052⟩,
  ⟨3318115,3615997⟩,
  ⟨3318055,3615943⟩,
  ⟨3317995,3615888⟩,
  ⟨3317935,3615833⟩,
  ⟨3317875,3615779⟩,
  ⟨3317815,3615724⟩,
  ⟨3317755,3615669⟩,
  ⟨3317695,3615615⟩,
  ⟨3317634,3615560⟩,
  ⟨3317574,3615506⟩,
  ⟨3317514,3615451⟩,
  ⟨3317454,3615396⟩,
  ⟨3317394,3615342⟩,
  ⟨3317334,3615287⟩,
  ⟨3317274,3615233⟩,
  ⟨3317214,3615178⟩,
  ⟨3317154,3615123⟩,
  ⟨3317094,3615069⟩,
  ⟨3317034,3615014⟩,
  ⟨3316974,3614960⟩,
  ⟨3316913,3614905⟩,
  ⟨3316853,3614850⟩,
  ⟨3316793,3614796⟩,
  ⟨3316733,3614741⟩,
  ⟨3316673,3614687⟩,
  ⟨3316613,3614632⟩,
  ⟨3316553,3614578⟩,
  ⟨3316493,3614523⟩,
  ⟨3316433,3614469⟩
]

theorem screenA109300Block09472_09504 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09472 screenA109300Boundary09504 screenA109300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9472 screenA109300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09504_09536 : List CellEndpoint := [
  ⟨3316373,3614414⟩,
  ⟨3316313,3614360⟩,
  ⟨3316253,3614305⟩,
  ⟨3316193,3614251⟩,
  ⟨3316133,3614196⟩,
  ⟨3316073,3614142⟩,
  ⟨3316013,3614087⟩,
  ⟨3315953,3614033⟩,
  ⟨3315893,3613978⟩,
  ⟨3315833,3613924⟩,
  ⟨3315773,3613869⟩,
  ⟨3315713,3613815⟩,
  ⟨3315653,3613760⟩,
  ⟨3315594,3613706⟩,
  ⟨3315534,3613651⟩,
  ⟨3315474,3613597⟩,
  ⟨3315414,3613542⟩,
  ⟨3315354,3613488⟩,
  ⟨3315294,3613433⟩,
  ⟨3315234,3613379⟩,
  ⟨3315174,3613325⟩,
  ⟨3315114,3613270⟩,
  ⟨3315054,3613216⟩,
  ⟨3314994,3613161⟩,
  ⟨3314934,3613107⟩,
  ⟨3314875,3613053⟩,
  ⟨3314815,3612998⟩,
  ⟨3314755,3612944⟩,
  ⟨3314695,3612889⟩,
  ⟨3314635,3612835⟩,
  ⟨3314575,3612781⟩,
  ⟨3314515,3612726⟩
]

theorem screenA109300Block09504_09536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09504 screenA109300Boundary09536 screenA109300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9504 screenA109300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09536_09568 : List CellEndpoint := [
  ⟨3314456,3612672⟩,
  ⟨3314396,3612617⟩,
  ⟨3314336,3612563⟩,
  ⟨3314276,3612509⟩,
  ⟨3314216,3612454⟩,
  ⟨3314156,3612400⟩,
  ⟨3314097,3612346⟩,
  ⟨3314037,3612291⟩,
  ⟨3313977,3612237⟩,
  ⟨3313917,3612183⟩,
  ⟨3313857,3612128⟩,
  ⟨3313797,3612074⟩,
  ⟨3313738,3612020⟩,
  ⟨3313678,3611965⟩,
  ⟨3313618,3611911⟩,
  ⟨3313558,3611857⟩,
  ⟨3313499,3611803⟩,
  ⟨3313439,3611748⟩,
  ⟨3313379,3611694⟩,
  ⟨3313319,3611640⟩,
  ⟨3313260,3611585⟩,
  ⟨3313200,3611531⟩,
  ⟨3313140,3611477⟩,
  ⟨3313080,3611423⟩,
  ⟨3313021,3611368⟩,
  ⟨3312961,3611314⟩,
  ⟨3312901,3611260⟩,
  ⟨3312841,3611206⟩,
  ⟨3312782,3611152⟩,
  ⟨3312722,3611097⟩,
  ⟨3312662,3611043⟩,
  ⟨3312603,3610989⟩
]

theorem screenA109300Block09536_09568 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09536 screenA109300Boundary09568 screenA109300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9536 screenA109300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09568_09600 : List CellEndpoint := [
  ⟨3312543,3610935⟩,
  ⟨3312483,3610880⟩,
  ⟨3312424,3610826⟩,
  ⟨3312364,3610772⟩,
  ⟨3312304,3610718⟩,
  ⟨3312245,3610664⟩,
  ⟨3312185,3610610⟩,
  ⟨3312125,3610555⟩,
  ⟨3312066,3610501⟩,
  ⟨3312006,3610447⟩,
  ⟨3311946,3610393⟩,
  ⟨3311887,3610339⟩,
  ⟨3311827,3610285⟩,
  ⟨3311767,3610230⟩,
  ⟨3311708,3610176⟩,
  ⟨3311648,3610122⟩,
  ⟨3311589,3610068⟩,
  ⟨3311529,3610014⟩,
  ⟨3311469,3609960⟩,
  ⟨3311410,3609906⟩,
  ⟨3311350,3609852⟩,
  ⟨3311291,3609797⟩,
  ⟨3311231,3609743⟩,
  ⟨3311171,3609689⟩,
  ⟨3311112,3609635⟩,
  ⟨3311052,3609581⟩,
  ⟨3310993,3609527⟩,
  ⟨3310933,3609473⟩,
  ⟨3310873,3609419⟩,
  ⟨3310814,3609365⟩,
  ⟨3310754,3609311⟩,
  ⟨3310695,3609257⟩
]

theorem screenA109300Block09568_09600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09568 screenA109300Boundary09600 screenA109300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9568 screenA109300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09600_09632 : List CellEndpoint := [
  ⟨3310635,3609203⟩,
  ⟨3310576,3609149⟩,
  ⟨3310516,3609094⟩,
  ⟨3310457,3609040⟩,
  ⟨3310397,3608986⟩,
  ⟨3310338,3608932⟩,
  ⟨3310278,3608878⟩,
  ⟨3310219,3608824⟩,
  ⟨3310159,3608770⟩,
  ⟨3310100,3608716⟩,
  ⟨3310040,3608662⟩,
  ⟨3309981,3608608⟩,
  ⟨3309921,3608554⟩,
  ⟨3309862,3608500⟩,
  ⟨3309802,3608446⟩,
  ⟨3309743,3608392⟩,
  ⟨3309683,3608338⟩,
  ⟨3309624,3608284⟩,
  ⟨3309564,3608230⟩,
  ⟨3309505,3608177⟩,
  ⟨3309445,3608123⟩,
  ⟨3309386,3608069⟩,
  ⟨3309327,3608015⟩,
  ⟨3309267,3607961⟩,
  ⟨3309208,3607907⟩,
  ⟨3309148,3607853⟩,
  ⟨3309089,3607799⟩,
  ⟨3309029,3607745⟩,
  ⟨3308970,3607691⟩,
  ⟨3308911,3607637⟩,
  ⟨3308851,3607583⟩,
  ⟨3308792,3607529⟩
]

theorem screenA109300Block09600_09632 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09600 screenA109300Boundary09632 screenA109300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9600 screenA109300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09632_09664 : List CellEndpoint := [
  ⟨3308733,3607476⟩,
  ⟨3308673,3607422⟩,
  ⟨3308614,3607368⟩,
  ⟨3308554,3607314⟩,
  ⟨3308495,3607260⟩,
  ⟨3308436,3607206⟩,
  ⟨3308376,3607152⟩,
  ⟨3308317,3607098⟩,
  ⟨3308258,3607045⟩,
  ⟨3308198,3606991⟩,
  ⟨3308139,3606937⟩,
  ⟨3308080,3606883⟩,
  ⟨3308020,3606829⟩,
  ⟨3307961,3606775⟩,
  ⟨3307902,3606721⟩,
  ⟨3307842,3606668⟩,
  ⟨3307783,3606614⟩,
  ⟨3307724,3606560⟩,
  ⟨3307664,3606506⟩,
  ⟨3307605,3606452⟩,
  ⟨3307546,3606399⟩,
  ⟨3307487,3606345⟩,
  ⟨3307427,3606291⟩,
  ⟨3307368,3606237⟩,
  ⟨3307309,3606183⟩,
  ⟨3307249,3606130⟩,
  ⟨3307190,3606076⟩,
  ⟨3307131,3606022⟩,
  ⟨3307072,3605968⟩,
  ⟨3307013,3605915⟩,
  ⟨3306953,3605861⟩,
  ⟨3306894,3605807⟩
]

theorem screenA109300Block09632_09664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09632 screenA109300Boundary09664 screenA109300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9632 screenA109300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09664_09696 : List CellEndpoint := [
  ⟨3306835,3605753⟩,
  ⟨3306776,3605700⟩,
  ⟨3306716,3605646⟩,
  ⟨3306657,3605592⟩,
  ⟨3306598,3605539⟩,
  ⟨3306539,3605485⟩,
  ⟨3306480,3605431⟩,
  ⟨3306420,3605377⟩,
  ⟨3306361,3605324⟩,
  ⟨3306302,3605270⟩,
  ⟨3306243,3605216⟩,
  ⟨3306184,3605163⟩,
  ⟨3306124,3605109⟩,
  ⟨3306065,3605055⟩,
  ⟨3306006,3605002⟩,
  ⟨3305947,3604948⟩,
  ⟨3305888,3604894⟩,
  ⟨3305829,3604841⟩,
  ⟨3305770,3604787⟩,
  ⟨3305710,3604733⟩,
  ⟨3305651,3604680⟩,
  ⟨3305592,3604626⟩,
  ⟨3305533,3604572⟩,
  ⟨3305474,3604519⟩,
  ⟨3305415,3604465⟩,
  ⟨3305356,3604412⟩,
  ⟨3305297,3604358⟩,
  ⟨3305238,3604304⟩,
  ⟨3305178,3604251⟩,
  ⟨3305119,3604197⟩,
  ⟨3305060,3604144⟩,
  ⟨3305001,3604090⟩
]

theorem screenA109300Block09664_09696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09664 screenA109300Boundary09696 screenA109300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9664 screenA109300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09696_09728 : List CellEndpoint := [
  ⟨3304942,3604036⟩,
  ⟨3304883,3603983⟩,
  ⟨3304824,3603929⟩,
  ⟨3304765,3603876⟩,
  ⟨3304706,3603822⟩,
  ⟨3304647,3603768⟩,
  ⟨3304588,3603715⟩,
  ⟨3304529,3603661⟩,
  ⟨3304470,3603608⟩,
  ⟨3304411,3603554⟩,
  ⟨3304352,3603501⟩,
  ⟨3304292,3603447⟩,
  ⟨3304233,3603394⟩,
  ⟨3304174,3603340⟩,
  ⟨3304115,3603287⟩,
  ⟨3304056,3603233⟩,
  ⟨3303997,3603180⟩,
  ⟨3303938,3603126⟩,
  ⟨3303879,3603073⟩,
  ⟨3303820,3603019⟩,
  ⟨3303761,3602966⟩,
  ⟨3303702,3602912⟩,
  ⟨3303643,3602859⟩,
  ⟨3303584,3602805⟩,
  ⟨3303526,3602752⟩,
  ⟨3303467,3602698⟩,
  ⟨3303408,3602645⟩,
  ⟨3303349,3602591⟩,
  ⟨3303290,3602538⟩,
  ⟨3303231,3602484⟩,
  ⟨3303172,3602431⟩,
  ⟨3303113,3602378⟩
]

theorem screenA109300Block09696_09728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09696 screenA109300Boundary09728 screenA109300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9696 screenA109300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09216_09280 : List CellEndpoint := screenA109300Rows09216_09248++screenA109300Rows09248_09280
theorem screenA109300Block09216_09280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary09280 screenA109300Rows09216_09280 :=
  screenA109300Block09216_09248.append screenA109300Block09248_09280

def screenA109300Rows09280_09344 : List CellEndpoint := screenA109300Rows09280_09312++screenA109300Rows09312_09344
theorem screenA109300Block09280_09344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09280 screenA109300Boundary09344 screenA109300Rows09280_09344 :=
  screenA109300Block09280_09312.append screenA109300Block09312_09344

def screenA109300Rows09216_09344 : List CellEndpoint := screenA109300Rows09216_09280++screenA109300Rows09280_09344
theorem screenA109300Block09216_09344 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary09344 screenA109300Rows09216_09344 :=
  screenA109300Block09216_09280.append screenA109300Block09280_09344

def screenA109300Rows09344_09408 : List CellEndpoint := screenA109300Rows09344_09376++screenA109300Rows09376_09408
theorem screenA109300Block09344_09408 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09344 screenA109300Boundary09408 screenA109300Rows09344_09408 :=
  screenA109300Block09344_09376.append screenA109300Block09376_09408

def screenA109300Rows09408_09472 : List CellEndpoint := screenA109300Rows09408_09440++screenA109300Rows09440_09472
theorem screenA109300Block09408_09472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09408 screenA109300Boundary09472 screenA109300Rows09408_09472 :=
  screenA109300Block09408_09440.append screenA109300Block09440_09472

def screenA109300Rows09344_09472 : List CellEndpoint := screenA109300Rows09344_09408++screenA109300Rows09408_09472
theorem screenA109300Block09344_09472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09344 screenA109300Boundary09472 screenA109300Rows09344_09472 :=
  screenA109300Block09344_09408.append screenA109300Block09408_09472

def screenA109300Rows09216_09472 : List CellEndpoint := screenA109300Rows09216_09344++screenA109300Rows09344_09472
theorem screenA109300Block09216_09472 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary09472 screenA109300Rows09216_09472 :=
  screenA109300Block09216_09344.append screenA109300Block09344_09472

def screenA109300Rows09472_09536 : List CellEndpoint := screenA109300Rows09472_09504++screenA109300Rows09504_09536
theorem screenA109300Block09472_09536 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09472 screenA109300Boundary09536 screenA109300Rows09472_09536 :=
  screenA109300Block09472_09504.append screenA109300Block09504_09536

def screenA109300Rows09536_09600 : List CellEndpoint := screenA109300Rows09536_09568++screenA109300Rows09568_09600
theorem screenA109300Block09536_09600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09536 screenA109300Boundary09600 screenA109300Rows09536_09600 :=
  screenA109300Block09536_09568.append screenA109300Block09568_09600

def screenA109300Rows09472_09600 : List CellEndpoint := screenA109300Rows09472_09536++screenA109300Rows09536_09600
theorem screenA109300Block09472_09600 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09472 screenA109300Boundary09600 screenA109300Rows09472_09600 :=
  screenA109300Block09472_09536.append screenA109300Block09536_09600

def screenA109300Rows09600_09664 : List CellEndpoint := screenA109300Rows09600_09632++screenA109300Rows09632_09664
theorem screenA109300Block09600_09664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09600 screenA109300Boundary09664 screenA109300Rows09600_09664 :=
  screenA109300Block09600_09632.append screenA109300Block09632_09664

def screenA109300Rows09664_09728 : List CellEndpoint := screenA109300Rows09664_09696++screenA109300Rows09696_09728
theorem screenA109300Block09664_09728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09664 screenA109300Boundary09728 screenA109300Rows09664_09728 :=
  screenA109300Block09664_09696.append screenA109300Block09696_09728

def screenA109300Rows09600_09728 : List CellEndpoint := screenA109300Rows09600_09664++screenA109300Rows09664_09728
theorem screenA109300Block09600_09728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09600 screenA109300Boundary09728 screenA109300Rows09600_09728 :=
  screenA109300Block09600_09664.append screenA109300Block09664_09728

def screenA109300Rows09472_09728 : List CellEndpoint := screenA109300Rows09472_09600++screenA109300Rows09600_09728
theorem screenA109300Block09472_09728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09472 screenA109300Boundary09728 screenA109300Rows09472_09728 :=
  screenA109300Block09472_09600.append screenA109300Block09600_09728

def screenA109300Rows09216_09728 : List CellEndpoint := screenA109300Rows09216_09472++screenA109300Rows09472_09728
theorem screenA109300Block09216_09728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary09728 screenA109300Rows09216_09728 :=
  screenA109300Block09216_09472.append screenA109300Block09472_09728

end V8.RealModel.ScreenGrid
