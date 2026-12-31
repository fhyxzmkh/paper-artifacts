import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows13824_13856 : List CellEndpoint := [
  ⟨3278540,3584926⟩,
  ⟨3278497,3584888⟩,
  ⟨3278454,3584850⟩,
  ⟨3278411,3584812⟩,
  ⟨3278369,3584775⟩,
  ⟨3278326,3584737⟩,
  ⟨3278283,3584699⟩,
  ⟨3278240,3584661⟩,
  ⟨3278197,3584624⟩,
  ⟨3278155,3584586⟩,
  ⟨3278112,3584548⟩,
  ⟨3278069,3584510⟩,
  ⟨3278026,3584473⟩,
  ⟨3277983,3584435⟩,
  ⟨3277941,3584397⟩,
  ⟨3277898,3584359⟩,
  ⟨3277855,3584322⟩,
  ⟨3277812,3584284⟩,
  ⟨3277770,3584246⟩,
  ⟨3277727,3584209⟩,
  ⟨3277684,3584171⟩,
  ⟨3277641,3584133⟩,
  ⟨3277598,3584095⟩,
  ⟨3277556,3584058⟩,
  ⟨3277513,3584020⟩,
  ⟨3277470,3583982⟩,
  ⟨3277427,3583945⟩,
  ⟨3277385,3583907⟩,
  ⟨3277342,3583869⟩,
  ⟨3277299,3583832⟩,
  ⟨3277256,3583794⟩,
  ⟨3277214,3583756⟩
]

theorem screenA198400Block13824_13856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13824 screenA198400Boundary13856 screenA198400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13824 screenA198400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13856_13888 : List CellEndpoint := [
  ⟨3277171,3583718⟩,
  ⟨3277128,3583681⟩,
  ⟨3277085,3583643⟩,
  ⟨3277043,3583605⟩,
  ⟨3277000,3583568⟩,
  ⟨3276957,3583530⟩,
  ⟨3276915,3583492⟩,
  ⟨3276872,3583455⟩,
  ⟨3276829,3583417⟩,
  ⟨3276786,3583379⟩,
  ⟨3276744,3583342⟩,
  ⟨3276701,3583304⟩,
  ⟨3276658,3583266⟩,
  ⟨3276616,3583229⟩,
  ⟨3276573,3583191⟩,
  ⟨3276530,3583154⟩,
  ⟨3276487,3583116⟩,
  ⟨3276445,3583078⟩,
  ⟨3276402,3583041⟩,
  ⟨3276359,3583003⟩,
  ⟨3276317,3582965⟩,
  ⟨3276274,3582928⟩,
  ⟨3276231,3582890⟩,
  ⟨3276189,3582852⟩,
  ⟨3276146,3582815⟩,
  ⟨3276103,3582777⟩,
  ⟨3276061,3582740⟩,
  ⟨3276018,3582702⟩,
  ⟨3275975,3582664⟩,
  ⟨3275933,3582627⟩,
  ⟨3275890,3582589⟩,
  ⟨3275847,3582551⟩
]

theorem screenA198400Block13856_13888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13856 screenA198400Boundary13888 screenA198400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13856 screenA198400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13888_13920 : List CellEndpoint := [
  ⟨3275805,3582514⟩,
  ⟨3275762,3582476⟩,
  ⟨3275719,3582439⟩,
  ⟨3275677,3582401⟩,
  ⟨3275634,3582363⟩,
  ⟨3275591,3582326⟩,
  ⟨3275549,3582288⟩,
  ⟨3275506,3582251⟩,
  ⟨3275463,3582213⟩,
  ⟨3275421,3582175⟩,
  ⟨3275378,3582138⟩,
  ⟨3275335,3582100⟩,
  ⟨3275293,3582063⟩,
  ⟨3275250,3582025⟩,
  ⟨3275207,3581988⟩,
  ⟨3275165,3581950⟩,
  ⟨3275122,3581912⟩,
  ⟨3275080,3581875⟩,
  ⟨3275037,3581837⟩,
  ⟨3274994,3581800⟩,
  ⟨3274952,3581762⟩,
  ⟨3274909,3581725⟩,
  ⟨3274866,3581687⟩,
  ⟨3274824,3581649⟩,
  ⟨3274781,3581612⟩,
  ⟨3274739,3581574⟩,
  ⟨3274696,3581537⟩,
  ⟨3274653,3581499⟩,
  ⟨3274611,3581462⟩,
  ⟨3274568,3581424⟩,
  ⟨3274526,3581387⟩,
  ⟨3274483,3581349⟩
]

theorem screenA198400Block13888_13920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13888 screenA198400Boundary13920 screenA198400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13888 screenA198400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13920_13952 : List CellEndpoint := [
  ⟨3274440,3581312⟩,
  ⟨3274398,3581274⟩,
  ⟨3274355,3581237⟩,
  ⟨3274313,3581199⟩,
  ⟨3274270,3581161⟩,
  ⟨3274227,3581124⟩,
  ⟨3274185,3581086⟩,
  ⟨3274142,3581049⟩,
  ⟨3274100,3581011⟩,
  ⟨3274057,3580974⟩,
  ⟨3274015,3580936⟩,
  ⟨3273972,3580899⟩,
  ⟨3273929,3580861⟩,
  ⟨3273887,3580824⟩,
  ⟨3273844,3580786⟩,
  ⟨3273802,3580749⟩,
  ⟨3273759,3580711⟩,
  ⟨3273717,3580674⟩,
  ⟨3273674,3580636⟩,
  ⟨3273632,3580599⟩,
  ⟨3273589,3580561⟩,
  ⟨3273546,3580524⟩,
  ⟨3273504,3580486⟩,
  ⟨3273461,3580449⟩,
  ⟨3273419,3580412⟩,
  ⟨3273376,3580374⟩,
  ⟨3273334,3580337⟩,
  ⟨3273291,3580299⟩,
  ⟨3273249,3580262⟩,
  ⟨3273206,3580224⟩,
  ⟨3273164,3580187⟩,
  ⟨3273121,3580149⟩
]

theorem screenA198400Block13920_13952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13920 screenA198400Boundary13952 screenA198400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13920 screenA198400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13952_13984 : List CellEndpoint := [
  ⟨3273079,3580112⟩,
  ⟨3273036,3580074⟩,
  ⟨3272994,3580037⟩,
  ⟨3272951,3579999⟩,
  ⟨3272908,3579962⟩,
  ⟨3272866,3579925⟩,
  ⟨3272823,3579887⟩,
  ⟨3272781,3579850⟩,
  ⟨3272738,3579812⟩,
  ⟨3272696,3579775⟩,
  ⟨3272653,3579737⟩,
  ⟨3272611,3579700⟩,
  ⟨3272568,3579662⟩,
  ⟨3272526,3579625⟩,
  ⟨3272483,3579588⟩,
  ⟨3272441,3579550⟩,
  ⟨3272398,3579513⟩,
  ⟨3272356,3579475⟩,
  ⟨3272314,3579438⟩,
  ⟨3272271,3579401⟩,
  ⟨3272229,3579363⟩,
  ⟨3272186,3579326⟩,
  ⟨3272144,3579288⟩,
  ⟨3272101,3579251⟩,
  ⟨3272059,3579213⟩,
  ⟨3272016,3579176⟩,
  ⟨3271974,3579139⟩,
  ⟨3271931,3579101⟩,
  ⟨3271889,3579064⟩,
  ⟨3271846,3579027⟩,
  ⟨3271804,3578989⟩,
  ⟨3271761,3578952⟩
]

theorem screenA198400Block13952_13984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13952 screenA198400Boundary13984 screenA198400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13952 screenA198400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13984_14016 : List CellEndpoint := [
  ⟨3271719,3578914⟩,
  ⟨3271677,3578877⟩,
  ⟨3271634,3578840⟩,
  ⟨3271592,3578802⟩,
  ⟨3271549,3578765⟩,
  ⟨3271507,3578727⟩,
  ⟨3271464,3578690⟩,
  ⟨3271422,3578653⟩,
  ⟨3271380,3578615⟩,
  ⟨3271337,3578578⟩,
  ⟨3271295,3578541⟩,
  ⟨3271252,3578503⟩,
  ⟨3271210,3578466⟩,
  ⟨3271167,3578429⟩,
  ⟨3271125,3578391⟩,
  ⟨3271083,3578354⟩,
  ⟨3271040,3578317⟩,
  ⟨3270998,3578279⟩,
  ⟨3270955,3578242⟩,
  ⟨3270913,3578205⟩,
  ⟨3270871,3578167⟩,
  ⟨3270828,3578130⟩,
  ⟨3270786,3578093⟩,
  ⟨3270743,3578055⟩,
  ⟨3270701,3578018⟩,
  ⟨3270659,3577981⟩,
  ⟨3270616,3577943⟩,
  ⟨3270574,3577906⟩,
  ⟨3270531,3577869⟩,
  ⟨3270489,3577831⟩,
  ⟨3270447,3577794⟩,
  ⟨3270404,3577757⟩
]

theorem screenA198400Block13984_14016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13984 screenA198400Boundary14016 screenA198400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 13984 screenA198400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14016_14048 : List CellEndpoint := [
  ⟨3270362,3577719⟩,
  ⟨3270320,3577682⟩,
  ⟨3270277,3577645⟩,
  ⟨3270235,3577607⟩,
  ⟨3270192,3577570⟩,
  ⟨3270150,3577533⟩,
  ⟨3270108,3577496⟩,
  ⟨3270065,3577458⟩,
  ⟨3270023,3577421⟩,
  ⟨3269981,3577384⟩,
  ⟨3269938,3577346⟩,
  ⟨3269896,3577309⟩,
  ⟨3269854,3577272⟩,
  ⟨3269811,3577234⟩,
  ⟨3269769,3577197⟩,
  ⟨3269727,3577160⟩,
  ⟨3269684,3577123⟩,
  ⟨3269642,3577085⟩,
  ⟨3269600,3577048⟩,
  ⟨3269557,3577011⟩,
  ⟨3269515,3576974⟩,
  ⟨3269473,3576936⟩,
  ⟨3269430,3576899⟩,
  ⟨3269388,3576862⟩,
  ⟨3269346,3576825⟩,
  ⟨3269303,3576787⟩,
  ⟨3269261,3576750⟩,
  ⟨3269219,3576713⟩,
  ⟨3269176,3576676⟩,
  ⟨3269134,3576638⟩,
  ⟨3269092,3576601⟩,
  ⟨3269049,3576564⟩
]

theorem screenA198400Block14016_14048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14016 screenA198400Boundary14048 screenA198400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14016 screenA198400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14048_14080 : List CellEndpoint := [
  ⟨3269007,3576527⟩,
  ⟨3268965,3576489⟩,
  ⟨3268922,3576452⟩,
  ⟨3268880,3576415⟩,
  ⟨3268838,3576378⟩,
  ⟨3268796,3576340⟩,
  ⟨3268753,3576303⟩,
  ⟨3268711,3576266⟩,
  ⟨3268669,3576229⟩,
  ⟨3268626,3576192⟩,
  ⟨3268584,3576154⟩,
  ⟨3268542,3576117⟩,
  ⟨3268500,3576080⟩,
  ⟨3268457,3576043⟩,
  ⟨3268415,3576006⟩,
  ⟨3268373,3575968⟩,
  ⟨3268331,3575931⟩,
  ⟨3268288,3575894⟩,
  ⟨3268246,3575857⟩,
  ⟨3268204,3575820⟩,
  ⟨3268162,3575782⟩,
  ⟨3268119,3575745⟩,
  ⟨3268077,3575708⟩,
  ⟨3268035,3575671⟩,
  ⟨3267992,3575634⟩,
  ⟨3267950,3575597⟩,
  ⟨3267908,3575559⟩,
  ⟨3267866,3575522⟩,
  ⟨3267824,3575485⟩,
  ⟨3267781,3575448⟩,
  ⟨3267739,3575411⟩,
  ⟨3267697,3575373⟩
]

theorem screenA198400Block14048_14080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14048 screenA198400Boundary14080 screenA198400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14048 screenA198400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14080_14112 : List CellEndpoint := [
  ⟨3267655,3575336⟩,
  ⟨3267612,3575299⟩,
  ⟨3267570,3575262⟩,
  ⟨3267528,3575225⟩,
  ⟨3267486,3575188⟩,
  ⟨3267443,3575151⟩,
  ⟨3267401,3575113⟩,
  ⟨3267359,3575076⟩,
  ⟨3267317,3575039⟩,
  ⟨3267275,3575002⟩,
  ⟨3267232,3574965⟩,
  ⟨3267190,3574928⟩,
  ⟨3267148,3574891⟩,
  ⟨3267106,3574853⟩,
  ⟨3267064,3574816⟩,
  ⟨3267021,3574779⟩,
  ⟨3266979,3574742⟩,
  ⟨3266937,3574705⟩,
  ⟨3266895,3574668⟩,
  ⟨3266853,3574631⟩,
  ⟨3266810,3574594⟩,
  ⟨3266768,3574556⟩,
  ⟨3266726,3574519⟩,
  ⟨3266684,3574482⟩,
  ⟨3266642,3574445⟩,
  ⟨3266599,3574408⟩,
  ⟨3266557,3574371⟩,
  ⟨3266515,3574334⟩,
  ⟨3266473,3574297⟩,
  ⟨3266431,3574260⟩,
  ⟨3266389,3574223⟩,
  ⟨3266346,3574185⟩
]

theorem screenA198400Block14080_14112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14080 screenA198400Boundary14112 screenA198400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14080 screenA198400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14112_14144 : List CellEndpoint := [
  ⟨3266304,3574148⟩,
  ⟨3266262,3574111⟩,
  ⟨3266220,3574074⟩,
  ⟨3266178,3574037⟩,
  ⟨3266136,3574000⟩,
  ⟨3266093,3573963⟩,
  ⟨3266051,3573926⟩,
  ⟨3266009,3573889⟩,
  ⟨3265967,3573852⟩,
  ⟨3265925,3573815⟩,
  ⟨3265883,3573778⟩,
  ⟨3265841,3573741⟩,
  ⟨3265798,3573703⟩,
  ⟨3265756,3573666⟩,
  ⟨3265714,3573629⟩,
  ⟨3265672,3573592⟩,
  ⟨3265630,3573555⟩,
  ⟨3265588,3573518⟩,
  ⟨3265546,3573481⟩,
  ⟨3265504,3573444⟩,
  ⟨3265461,3573407⟩,
  ⟨3265419,3573370⟩,
  ⟨3265377,3573333⟩,
  ⟨3265335,3573296⟩,
  ⟨3265293,3573259⟩,
  ⟨3265251,3573222⟩,
  ⟨3265209,3573185⟩,
  ⟨3265167,3573148⟩,
  ⟨3265125,3573111⟩,
  ⟨3265082,3573074⟩,
  ⟨3265040,3573037⟩,
  ⟨3264998,3573000⟩
]

theorem screenA198400Block14112_14144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14112 screenA198400Boundary14144 screenA198400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14112 screenA198400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14144_14176 : List CellEndpoint := [
  ⟨3264956,3572963⟩,
  ⟨3264914,3572926⟩,
  ⟨3264872,3572889⟩,
  ⟨3264830,3572852⟩,
  ⟨3264788,3572815⟩,
  ⟨3264746,3572778⟩,
  ⟨3264704,3572741⟩,
  ⟨3264662,3572704⟩,
  ⟨3264619,3572667⟩,
  ⟨3264577,3572630⟩,
  ⟨3264535,3572593⟩,
  ⟨3264493,3572556⟩,
  ⟨3264451,3572519⟩,
  ⟨3264409,3572482⟩,
  ⟨3264367,3572445⟩,
  ⟨3264325,3572408⟩,
  ⟨3264283,3572371⟩,
  ⟨3264241,3572334⟩,
  ⟨3264199,3572297⟩,
  ⟨3264157,3572260⟩,
  ⟨3264115,3572223⟩,
  ⟨3264073,3572186⟩,
  ⟨3264031,3572149⟩,
  ⟨3263989,3572112⟩,
  ⟨3263947,3572075⟩,
  ⟨3263905,3572038⟩,
  ⟨3263863,3572001⟩,
  ⟨3263821,3571964⟩,
  ⟨3263778,3571927⟩,
  ⟨3263736,3571890⟩,
  ⟨3263694,3571853⟩,
  ⟨3263652,3571816⟩
]

theorem screenA198400Block14144_14176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14144 screenA198400Boundary14176 screenA198400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14144 screenA198400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14176_14208 : List CellEndpoint := [
  ⟨3263610,3571779⟩,
  ⟨3263568,3571743⟩,
  ⟨3263526,3571706⟩,
  ⟨3263484,3571669⟩,
  ⟨3263442,3571632⟩,
  ⟨3263400,3571595⟩,
  ⟨3263358,3571558⟩,
  ⟨3263316,3571521⟩,
  ⟨3263274,3571484⟩,
  ⟨3263232,3571447⟩,
  ⟨3263190,3571410⟩,
  ⟨3263148,3571373⟩,
  ⟨3263106,3571336⟩,
  ⟨3263064,3571299⟩,
  ⟨3263022,3571263⟩,
  ⟨3262980,3571226⟩,
  ⟨3262938,3571189⟩,
  ⟨3262896,3571152⟩,
  ⟨3262854,3571115⟩,
  ⟨3262812,3571078⟩,
  ⟨3262771,3571041⟩,
  ⟨3262729,3571004⟩,
  ⟨3262687,3570967⟩,
  ⟨3262645,3570930⟩,
  ⟨3262603,3570894⟩,
  ⟨3262561,3570857⟩,
  ⟨3262519,3570820⟩,
  ⟨3262477,3570783⟩,
  ⟨3262435,3570746⟩,
  ⟨3262393,3570709⟩,
  ⟨3262351,3570672⟩,
  ⟨3262309,3570635⟩
]

theorem screenA198400Block14176_14208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14176 screenA198400Boundary14208 screenA198400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14176 screenA198400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14208_14240 : List CellEndpoint := [
  ⟨3262267,3570599⟩,
  ⟨3262225,3570562⟩,
  ⟨3262183,3570525⟩,
  ⟨3262141,3570488⟩,
  ⟨3262099,3570451⟩,
  ⟨3262057,3570414⟩,
  ⟨3262015,3570377⟩,
  ⟨3261973,3570340⟩,
  ⟨3261932,3570304⟩,
  ⟨3261890,3570267⟩,
  ⟨3261848,3570230⟩,
  ⟨3261806,3570193⟩,
  ⟨3261764,3570156⟩,
  ⟨3261722,3570119⟩,
  ⟨3261680,3570083⟩,
  ⟨3261638,3570046⟩,
  ⟨3261596,3570009⟩,
  ⟨3261554,3569972⟩,
  ⟨3261512,3569935⟩,
  ⟨3261470,3569898⟩,
  ⟨3261429,3569862⟩,
  ⟨3261387,3569825⟩,
  ⟨3261345,3569788⟩,
  ⟨3261303,3569751⟩,
  ⟨3261261,3569714⟩,
  ⟨3261219,3569678⟩,
  ⟨3261177,3569641⟩,
  ⟨3261135,3569604⟩,
  ⟨3261093,3569567⟩,
  ⟨3261051,3569530⟩,
  ⟨3261010,3569493⟩,
  ⟨3260968,3569457⟩
]

theorem screenA198400Block14208_14240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14208 screenA198400Boundary14240 screenA198400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14208 screenA198400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14240_14272 : List CellEndpoint := [
  ⟨3260926,3569420⟩,
  ⟨3260884,3569383⟩,
  ⟨3260842,3569346⟩,
  ⟨3260800,3569309⟩,
  ⟨3260758,3569273⟩,
  ⟨3260716,3569236⟩,
  ⟨3260675,3569199⟩,
  ⟨3260633,3569162⟩,
  ⟨3260591,3569126⟩,
  ⟨3260549,3569089⟩,
  ⟨3260507,3569052⟩,
  ⟨3260465,3569015⟩,
  ⟨3260423,3568978⟩,
  ⟨3260382,3568942⟩,
  ⟨3260340,3568905⟩,
  ⟨3260298,3568868⟩,
  ⟨3260256,3568831⟩,
  ⟨3260214,3568795⟩,
  ⟨3260172,3568758⟩,
  ⟨3260130,3568721⟩,
  ⟨3260089,3568684⟩,
  ⟨3260047,3568648⟩,
  ⟨3260005,3568611⟩,
  ⟨3259963,3568574⟩,
  ⟨3259921,3568537⟩,
  ⟨3259879,3568501⟩,
  ⟨3259838,3568464⟩,
  ⟨3259796,3568427⟩,
  ⟨3259754,3568390⟩,
  ⟨3259712,3568354⟩,
  ⟨3259670,3568317⟩,
  ⟨3259629,3568280⟩
]

theorem screenA198400Block14240_14272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14240 screenA198400Boundary14272 screenA198400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14240 screenA198400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14272_14304 : List CellEndpoint := [
  ⟨3259587,3568244⟩,
  ⟨3259545,3568207⟩,
  ⟨3259503,3568170⟩,
  ⟨3259461,3568133⟩,
  ⟨3259419,3568097⟩,
  ⟨3259378,3568060⟩,
  ⟨3259336,3568023⟩,
  ⟨3259294,3567987⟩,
  ⟨3259252,3567950⟩,
  ⟨3259210,3567913⟩,
  ⟨3259169,3567876⟩,
  ⟨3259127,3567840⟩,
  ⟨3259085,3567803⟩,
  ⟨3259043,3567766⟩,
  ⟨3259002,3567730⟩,
  ⟨3258960,3567693⟩,
  ⟨3258918,3567656⟩,
  ⟨3258876,3567620⟩,
  ⟨3258834,3567583⟩,
  ⟨3258793,3567546⟩,
  ⟨3258751,3567509⟩,
  ⟨3258709,3567473⟩,
  ⟨3258667,3567436⟩,
  ⟨3258626,3567399⟩,
  ⟨3258584,3567363⟩,
  ⟨3258542,3567326⟩,
  ⟨3258500,3567289⟩,
  ⟨3258459,3567253⟩,
  ⟨3258417,3567216⟩,
  ⟨3258375,3567179⟩,
  ⟨3258333,3567143⟩,
  ⟨3258292,3567106⟩
]

theorem screenA198400Block14272_14304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14272 screenA198400Boundary14304 screenA198400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14272 screenA198400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows14304_14336 : List CellEndpoint := [
  ⟨3258250,3567069⟩,
  ⟨3258208,3567033⟩,
  ⟨3258166,3566996⟩,
  ⟨3258125,3566960⟩,
  ⟨3258083,3566923⟩,
  ⟨3258041,3566886⟩,
  ⟨3257999,3566850⟩,
  ⟨3257958,3566813⟩,
  ⟨3257916,3566776⟩,
  ⟨3257874,3566740⟩,
  ⟨3257833,3566703⟩,
  ⟨3257791,3566666⟩,
  ⟨3257749,3566630⟩,
  ⟨3257707,3566593⟩,
  ⟨3257666,3566557⟩,
  ⟨3257624,3566520⟩,
  ⟨3257582,3566483⟩,
  ⟨3257541,3566447⟩,
  ⟨3257499,3566410⟩,
  ⟨3257457,3566373⟩,
  ⟨3257416,3566337⟩,
  ⟨3257374,3566300⟩,
  ⟨3257332,3566264⟩,
  ⟨3257290,3566227⟩,
  ⟨3257249,3566190⟩,
  ⟨3257207,3566154⟩,
  ⟨3257165,3566117⟩,
  ⟨3257124,3566081⟩,
  ⟨3257082,3566044⟩,
  ⟨3257040,3566007⟩,
  ⟨3256999,3565971⟩,
  ⟨3256957,3565934⟩
]

theorem screenA198400Block14304_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14304 screenA198400Boundary14336 screenA198400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 14304 screenA198400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows13824_13888 : List CellEndpoint := screenA198400Rows13824_13856++screenA198400Rows13856_13888
theorem screenA198400Block13824_13888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13824 screenA198400Boundary13888 screenA198400Rows13824_13888 :=
  screenA198400Block13824_13856.append screenA198400Block13856_13888

def screenA198400Rows13888_13952 : List CellEndpoint := screenA198400Rows13888_13920++screenA198400Rows13920_13952
theorem screenA198400Block13888_13952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13888 screenA198400Boundary13952 screenA198400Rows13888_13952 :=
  screenA198400Block13888_13920.append screenA198400Block13920_13952

def screenA198400Rows13824_13952 : List CellEndpoint := screenA198400Rows13824_13888++screenA198400Rows13888_13952
theorem screenA198400Block13824_13952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13824 screenA198400Boundary13952 screenA198400Rows13824_13952 :=
  screenA198400Block13824_13888.append screenA198400Block13888_13952

def screenA198400Rows13952_14016 : List CellEndpoint := screenA198400Rows13952_13984++screenA198400Rows13984_14016
theorem screenA198400Block13952_14016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13952 screenA198400Boundary14016 screenA198400Rows13952_14016 :=
  screenA198400Block13952_13984.append screenA198400Block13984_14016

def screenA198400Rows14016_14080 : List CellEndpoint := screenA198400Rows14016_14048++screenA198400Rows14048_14080
theorem screenA198400Block14016_14080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14016 screenA198400Boundary14080 screenA198400Rows14016_14080 :=
  screenA198400Block14016_14048.append screenA198400Block14048_14080

def screenA198400Rows13952_14080 : List CellEndpoint := screenA198400Rows13952_14016++screenA198400Rows14016_14080
theorem screenA198400Block13952_14080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13952 screenA198400Boundary14080 screenA198400Rows13952_14080 :=
  screenA198400Block13952_14016.append screenA198400Block14016_14080

def screenA198400Rows13824_14080 : List CellEndpoint := screenA198400Rows13824_13952++screenA198400Rows13952_14080
theorem screenA198400Block13824_14080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13824 screenA198400Boundary14080 screenA198400Rows13824_14080 :=
  screenA198400Block13824_13952.append screenA198400Block13952_14080

def screenA198400Rows14080_14144 : List CellEndpoint := screenA198400Rows14080_14112++screenA198400Rows14112_14144
theorem screenA198400Block14080_14144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14080 screenA198400Boundary14144 screenA198400Rows14080_14144 :=
  screenA198400Block14080_14112.append screenA198400Block14112_14144

def screenA198400Rows14144_14208 : List CellEndpoint := screenA198400Rows14144_14176++screenA198400Rows14176_14208
theorem screenA198400Block14144_14208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14144 screenA198400Boundary14208 screenA198400Rows14144_14208 :=
  screenA198400Block14144_14176.append screenA198400Block14176_14208

def screenA198400Rows14080_14208 : List CellEndpoint := screenA198400Rows14080_14144++screenA198400Rows14144_14208
theorem screenA198400Block14080_14208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14080 screenA198400Boundary14208 screenA198400Rows14080_14208 :=
  screenA198400Block14080_14144.append screenA198400Block14144_14208

def screenA198400Rows14208_14272 : List CellEndpoint := screenA198400Rows14208_14240++screenA198400Rows14240_14272
theorem screenA198400Block14208_14272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14208 screenA198400Boundary14272 screenA198400Rows14208_14272 :=
  screenA198400Block14208_14240.append screenA198400Block14240_14272

def screenA198400Rows14272_14336 : List CellEndpoint := screenA198400Rows14272_14304++screenA198400Rows14304_14336
theorem screenA198400Block14272_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14272 screenA198400Boundary14336 screenA198400Rows14272_14336 :=
  screenA198400Block14272_14304.append screenA198400Block14304_14336

def screenA198400Rows14208_14336 : List CellEndpoint := screenA198400Rows14208_14272++screenA198400Rows14272_14336
theorem screenA198400Block14208_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14208 screenA198400Boundary14336 screenA198400Rows14208_14336 :=
  screenA198400Block14208_14272.append screenA198400Block14272_14336

def screenA198400Rows14080_14336 : List CellEndpoint := screenA198400Rows14080_14208++screenA198400Rows14208_14336
theorem screenA198400Block14080_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14080 screenA198400Boundary14336 screenA198400Rows14080_14336 :=
  screenA198400Block14080_14208.append screenA198400Block14208_14336

def screenA198400Rows13824_14336 : List CellEndpoint := screenA198400Rows13824_14080++screenA198400Rows14080_14336
theorem screenA198400Block13824_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13824 screenA198400Boundary14336 screenA198400Rows13824_14336 :=
  screenA198400Block13824_14080.append screenA198400Block14080_14336

end V8.RealModel.ScreenGrid
