import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows10240_10272 : List CellEndpoint := [
  ⟨3254936,3558875⟩,
  ⟨3254879,3558823⟩,
  ⟨3254822,3558772⟩,
  ⟨3254764,3558721⟩,
  ⟨3254707,3558669⟩,
  ⟨3254650,3558618⟩,
  ⟨3254593,3558567⟩,
  ⟨3254536,3558516⟩,
  ⟨3254479,3558464⟩,
  ⟨3254422,3558413⟩,
  ⟨3254365,3558362⟩,
  ⟨3254308,3558310⟩,
  ⟨3254251,3558259⟩,
  ⟨3254194,3558208⟩,
  ⟨3254137,3558157⟩,
  ⟨3254080,3558105⟩,
  ⟨3254023,3558054⟩,
  ⟨3253966,3558003⟩,
  ⟨3253909,3557952⟩,
  ⟨3253852,3557901⟩,
  ⟨3253795,3557849⟩,
  ⟨3253739,3557798⟩,
  ⟨3253682,3557747⟩,
  ⟨3253625,3557696⟩,
  ⟨3253568,3557645⟩,
  ⟨3253511,3557593⟩,
  ⟨3253454,3557542⟩,
  ⟨3253397,3557491⟩,
  ⟨3253340,3557440⟩,
  ⟨3253283,3557389⟩,
  ⟨3253226,3557337⟩,
  ⟨3253169,3557286⟩
]

theorem screenA102700Block10240_10272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10240 screenA102700Boundary10272 screenA102700Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10240 screenA102700Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10272_10304 : List CellEndpoint := [
  ⟨3253112,3557235⟩,
  ⟨3253055,3557184⟩,
  ⟨3252998,3557133⟩,
  ⟨3252941,3557082⟩,
  ⟨3252884,3557030⟩,
  ⟨3252828,3556979⟩,
  ⟨3252771,3556928⟩,
  ⟨3252714,3556877⟩,
  ⟨3252657,3556826⟩,
  ⟨3252600,3556775⟩,
  ⟨3252543,3556724⟩,
  ⟨3252486,3556673⟩,
  ⟨3252429,3556621⟩,
  ⟨3252372,3556570⟩,
  ⟨3252316,3556519⟩,
  ⟨3252259,3556468⟩,
  ⟨3252202,3556417⟩,
  ⟨3252145,3556366⟩,
  ⟨3252088,3556315⟩,
  ⟨3252031,3556264⟩,
  ⟨3251974,3556213⟩,
  ⟨3251918,3556162⟩,
  ⟨3251861,3556110⟩,
  ⟨3251804,3556059⟩,
  ⟨3251747,3556008⟩,
  ⟨3251690,3555957⟩,
  ⟨3251633,3555906⟩,
  ⟨3251577,3555855⟩,
  ⟨3251520,3555804⟩,
  ⟨3251463,3555753⟩,
  ⟨3251406,3555702⟩,
  ⟨3251349,3555651⟩
]

theorem screenA102700Block10272_10304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10272 screenA102700Boundary10304 screenA102700Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10272 screenA102700Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10304_10336 : List CellEndpoint := [
  ⟨3251293,3555600⟩,
  ⟨3251236,3555549⟩,
  ⟨3251179,3555498⟩,
  ⟨3251122,3555447⟩,
  ⟨3251066,3555396⟩,
  ⟨3251009,3555345⟩,
  ⟨3250952,3555294⟩,
  ⟨3250895,3555243⟩,
  ⟨3250839,3555192⟩,
  ⟨3250782,3555141⟩,
  ⟨3250725,3555090⟩,
  ⟨3250668,3555039⟩,
  ⟨3250612,3554988⟩,
  ⟨3250555,3554937⟩,
  ⟨3250498,3554886⟩,
  ⟨3250441,3554835⟩,
  ⟨3250385,3554784⟩,
  ⟨3250328,3554733⟩,
  ⟨3250271,3554682⟩,
  ⟨3250214,3554631⟩,
  ⟨3250158,3554580⟩,
  ⟨3250101,3554529⟩,
  ⟨3250044,3554478⟩,
  ⟨3249988,3554428⟩,
  ⟨3249931,3554377⟩,
  ⟨3249874,3554326⟩,
  ⟨3249818,3554275⟩,
  ⟨3249761,3554224⟩,
  ⟨3249704,3554173⟩,
  ⟨3249648,3554122⟩,
  ⟨3249591,3554071⟩,
  ⟨3249534,3554020⟩
]

theorem screenA102700Block10304_10336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10304 screenA102700Boundary10336 screenA102700Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10304 screenA102700Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10336_10368 : List CellEndpoint := [
  ⟨3249478,3553969⟩,
  ⟨3249421,3553918⟩,
  ⟨3249364,3553868⟩,
  ⟨3249308,3553817⟩,
  ⟨3249251,3553766⟩,
  ⟨3249194,3553715⟩,
  ⟨3249138,3553664⟩,
  ⟨3249081,3553613⟩,
  ⟨3249025,3553562⟩,
  ⟨3248968,3553511⟩,
  ⟨3248911,3553461⟩,
  ⟨3248855,3553410⟩,
  ⟨3248798,3553359⟩,
  ⟨3248741,3553308⟩,
  ⟨3248685,3553257⟩,
  ⟨3248628,3553206⟩,
  ⟨3248572,3553156⟩,
  ⟨3248515,3553105⟩,
  ⟨3248459,3553054⟩,
  ⟨3248402,3553003⟩,
  ⟨3248345,3552952⟩,
  ⟨3248289,3552902⟩,
  ⟨3248232,3552851⟩,
  ⟨3248176,3552800⟩,
  ⟨3248119,3552749⟩,
  ⟨3248063,3552698⟩,
  ⟨3248006,3552648⟩,
  ⟨3247950,3552597⟩,
  ⟨3247893,3552546⟩,
  ⟨3247837,3552495⟩,
  ⟨3247780,3552445⟩,
  ⟨3247723,3552394⟩
]

theorem screenA102700Block10336_10368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10336 screenA102700Boundary10368 screenA102700Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10336 screenA102700Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10368_10400 : List CellEndpoint := [
  ⟨3247667,3552343⟩,
  ⟨3247610,3552292⟩,
  ⟨3247554,3552242⟩,
  ⟨3247497,3552191⟩,
  ⟨3247441,3552140⟩,
  ⟨3247384,3552089⟩,
  ⟨3247328,3552039⟩,
  ⟨3247271,3551988⟩,
  ⟨3247215,3551937⟩,
  ⟨3247158,3551886⟩,
  ⟨3247102,3551836⟩,
  ⟨3247046,3551785⟩,
  ⟨3246989,3551734⟩,
  ⟨3246933,3551684⟩,
  ⟨3246876,3551633⟩,
  ⟨3246820,3551582⟩,
  ⟨3246763,3551532⟩,
  ⟨3246707,3551481⟩,
  ⟨3246650,3551430⟩,
  ⟨3246594,3551380⟩,
  ⟨3246537,3551329⟩,
  ⟨3246481,3551278⟩,
  ⟨3246425,3551228⟩,
  ⟨3246368,3551177⟩,
  ⟨3246312,3551126⟩,
  ⟨3246255,3551076⟩,
  ⟨3246199,3551025⟩,
  ⟨3246142,3550974⟩,
  ⟨3246086,3550924⟩,
  ⟨3246030,3550873⟩,
  ⟨3245973,3550822⟩,
  ⟨3245917,3550772⟩
]

theorem screenA102700Block10368_10400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10368 screenA102700Boundary10400 screenA102700Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10368 screenA102700Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10400_10432 : List CellEndpoint := [
  ⟨3245860,3550721⟩,
  ⟨3245804,3550671⟩,
  ⟨3245748,3550620⟩,
  ⟨3245691,3550569⟩,
  ⟨3245635,3550519⟩,
  ⟨3245579,3550468⟩,
  ⟨3245522,3550418⟩,
  ⟨3245466,3550367⟩,
  ⟨3245409,3550316⟩,
  ⟨3245353,3550266⟩,
  ⟨3245297,3550215⟩,
  ⟨3245240,3550165⟩,
  ⟨3245184,3550114⟩,
  ⟨3245128,3550063⟩,
  ⟨3245071,3550013⟩,
  ⟨3245015,3549962⟩,
  ⟨3244959,3549912⟩,
  ⟨3244902,3549861⟩,
  ⟨3244846,3549811⟩,
  ⟨3244790,3549760⟩,
  ⟨3244733,3549710⟩,
  ⟨3244677,3549659⟩,
  ⟨3244621,3549609⟩,
  ⟨3244564,3549558⟩,
  ⟨3244508,3549508⟩,
  ⟨3244452,3549457⟩,
  ⟨3244396,3549407⟩,
  ⟨3244339,3549356⟩,
  ⟨3244283,3549306⟩,
  ⟨3244227,3549255⟩,
  ⟨3244171,3549205⟩,
  ⟨3244114,3549154⟩
]

theorem screenA102700Block10400_10432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10400 screenA102700Boundary10432 screenA102700Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10400 screenA102700Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10432_10464 : List CellEndpoint := [
  ⟨3244058,3549104⟩,
  ⟨3244002,3549053⟩,
  ⟨3243946,3549003⟩,
  ⟨3243889,3548952⟩,
  ⟨3243833,3548902⟩,
  ⟨3243777,3548851⟩,
  ⟨3243721,3548801⟩,
  ⟨3243664,3548750⟩,
  ⟨3243608,3548700⟩,
  ⟨3243552,3548649⟩,
  ⟨3243496,3548599⟩,
  ⟨3243439,3548548⟩,
  ⟨3243383,3548498⟩,
  ⟨3243327,3548448⟩,
  ⟨3243271,3548397⟩,
  ⟨3243215,3548347⟩,
  ⟨3243158,3548296⟩,
  ⟨3243102,3548246⟩,
  ⟨3243046,3548196⟩,
  ⟨3242990,3548145⟩,
  ⟨3242934,3548095⟩,
  ⟨3242878,3548044⟩,
  ⟨3242821,3547994⟩,
  ⟨3242765,3547944⟩,
  ⟨3242709,3547893⟩,
  ⟨3242653,3547843⟩,
  ⟨3242597,3547792⟩,
  ⟨3242541,3547742⟩,
  ⟨3242485,3547692⟩,
  ⟨3242428,3547641⟩,
  ⟨3242372,3547591⟩,
  ⟨3242316,3547541⟩
]

theorem screenA102700Block10432_10464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10432 screenA102700Boundary10464 screenA102700Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10432 screenA102700Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10464_10496 : List CellEndpoint := [
  ⟨3242260,3547490⟩,
  ⟨3242204,3547440⟩,
  ⟨3242148,3547390⟩,
  ⟨3242092,3547339⟩,
  ⟨3242036,3547289⟩,
  ⟨3241979,3547239⟩,
  ⟨3241923,3547188⟩,
  ⟨3241867,3547138⟩,
  ⟨3241811,3547088⟩,
  ⟨3241755,3547037⟩,
  ⟨3241699,3546987⟩,
  ⟨3241643,3546937⟩,
  ⟨3241587,3546886⟩,
  ⟨3241531,3546836⟩,
  ⟨3241475,3546786⟩,
  ⟨3241419,3546736⟩,
  ⟨3241363,3546685⟩,
  ⟨3241307,3546635⟩,
  ⟨3241250,3546585⟩,
  ⟨3241194,3546534⟩,
  ⟨3241138,3546484⟩,
  ⟨3241082,3546434⟩,
  ⟨3241026,3546384⟩,
  ⟨3240970,3546333⟩,
  ⟨3240914,3546283⟩,
  ⟨3240858,3546233⟩,
  ⟨3240802,3546183⟩,
  ⟨3240746,3546132⟩,
  ⟨3240690,3546082⟩,
  ⟨3240634,3546032⟩,
  ⟨3240578,3545982⟩,
  ⟨3240522,3545931⟩
]

theorem screenA102700Block10464_10496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10464 screenA102700Boundary10496 screenA102700Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10464 screenA102700Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10496_10528 : List CellEndpoint := [
  ⟨3240466,3545881⟩,
  ⟨3240410,3545831⟩,
  ⟨3240354,3545781⟩,
  ⟨3240298,3545731⟩,
  ⟨3240242,3545680⟩,
  ⟨3240186,3545630⟩,
  ⟨3240130,3545580⟩,
  ⟨3240074,3545530⟩,
  ⟨3240018,3545480⟩,
  ⟨3239962,3545429⟩,
  ⟨3239906,3545379⟩,
  ⟨3239850,3545329⟩,
  ⟨3239794,3545279⟩,
  ⟨3239738,3545229⟩,
  ⟨3239683,3545179⟩,
  ⟨3239627,3545129⟩,
  ⟨3239571,3545078⟩,
  ⟨3239515,3545028⟩,
  ⟨3239459,3544978⟩,
  ⟨3239403,3544928⟩,
  ⟨3239347,3544878⟩,
  ⟨3239291,3544828⟩,
  ⟨3239235,3544778⟩,
  ⟨3239179,3544727⟩,
  ⟨3239123,3544677⟩,
  ⟨3239067,3544627⟩,
  ⟨3239012,3544577⟩,
  ⟨3238956,3544527⟩,
  ⟨3238900,3544477⟩,
  ⟨3238844,3544427⟩,
  ⟨3238788,3544377⟩,
  ⟨3238732,3544327⟩
]

theorem screenA102700Block10496_10528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10496 screenA102700Boundary10528 screenA102700Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10496 screenA102700Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10528_10560 : List CellEndpoint := [
  ⟨3238676,3544277⟩,
  ⟨3238620,3544226⟩,
  ⟨3238565,3544176⟩,
  ⟨3238509,3544126⟩,
  ⟨3238453,3544076⟩,
  ⟨3238397,3544026⟩,
  ⟨3238341,3543976⟩,
  ⟨3238285,3543926⟩,
  ⟨3238229,3543876⟩,
  ⟨3238174,3543826⟩,
  ⟨3238118,3543776⟩,
  ⟨3238062,3543726⟩,
  ⟨3238006,3543676⟩,
  ⟨3237950,3543626⟩,
  ⟨3237895,3543576⟩,
  ⟨3237839,3543526⟩,
  ⟨3237783,3543476⟩,
  ⟨3237727,3543426⟩,
  ⟨3237671,3543376⟩,
  ⟨3237616,3543326⟩,
  ⟨3237560,3543276⟩,
  ⟨3237504,3543226⟩,
  ⟨3237448,3543176⟩,
  ⟨3237392,3543126⟩,
  ⟨3237337,3543076⟩,
  ⟨3237281,3543026⟩,
  ⟨3237225,3542976⟩,
  ⟨3237169,3542926⟩,
  ⟨3237114,3542876⟩,
  ⟨3237058,3542826⟩,
  ⟨3237002,3542776⟩,
  ⟨3236946,3542726⟩
]

theorem screenA102700Block10528_10560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10528 screenA102700Boundary10560 screenA102700Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10528 screenA102700Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10560_10592 : List CellEndpoint := [
  ⟨3236891,3542676⟩,
  ⟨3236835,3542626⟩,
  ⟨3236779,3542576⟩,
  ⟨3236723,3542526⟩,
  ⟨3236668,3542476⟩,
  ⟨3236612,3542426⟩,
  ⟨3236556,3542376⟩,
  ⟨3236501,3542326⟩,
  ⟨3236445,3542277⟩,
  ⟨3236389,3542227⟩,
  ⟨3236333,3542177⟩,
  ⟨3236278,3542127⟩,
  ⟨3236222,3542077⟩,
  ⟨3236166,3542027⟩,
  ⟨3236111,3541977⟩,
  ⟨3236055,3541927⟩,
  ⟨3235999,3541877⟩,
  ⟨3235944,3541827⟩,
  ⟨3235888,3541778⟩,
  ⟨3235832,3541728⟩,
  ⟨3235777,3541678⟩,
  ⟨3235721,3541628⟩,
  ⟨3235665,3541578⟩,
  ⟨3235610,3541528⟩,
  ⟨3235554,3541478⟩,
  ⟨3235498,3541429⟩,
  ⟨3235443,3541379⟩,
  ⟨3235387,3541329⟩,
  ⟨3235332,3541279⟩,
  ⟨3235276,3541229⟩,
  ⟨3235220,3541179⟩,
  ⟨3235165,3541130⟩
]

theorem screenA102700Block10560_10592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10560 screenA102700Boundary10592 screenA102700Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10560 screenA102700Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10592_10624 : List CellEndpoint := [
  ⟨3235109,3541080⟩,
  ⟨3235053,3541030⟩,
  ⟨3234998,3540980⟩,
  ⟨3234942,3540930⟩,
  ⟨3234887,3540880⟩,
  ⟨3234831,3540831⟩,
  ⟨3234775,3540781⟩,
  ⟨3234720,3540731⟩,
  ⟨3234664,3540681⟩,
  ⟨3234609,3540631⟩,
  ⟨3234553,3540582⟩,
  ⟨3234498,3540532⟩,
  ⟨3234442,3540482⟩,
  ⟨3234386,3540432⟩,
  ⟨3234331,3540383⟩,
  ⟨3234275,3540333⟩,
  ⟨3234220,3540283⟩,
  ⟨3234164,3540233⟩,
  ⟨3234109,3540184⟩,
  ⟨3234053,3540134⟩,
  ⟨3233998,3540084⟩,
  ⟨3233942,3540034⟩,
  ⟨3233887,3539985⟩,
  ⟨3233831,3539935⟩,
  ⟨3233775,3539885⟩,
  ⟨3233720,3539835⟩,
  ⟨3233664,3539786⟩,
  ⟨3233609,3539736⟩,
  ⟨3233553,3539686⟩,
  ⟨3233498,3539637⟩,
  ⟨3233442,3539587⟩,
  ⟨3233387,3539537⟩
]

theorem screenA102700Block10592_10624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10592 screenA102700Boundary10624 screenA102700Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10592 screenA102700Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10624_10656 : List CellEndpoint := [
  ⟨3233332,3539488⟩,
  ⟨3233276,3539438⟩,
  ⟨3233221,3539388⟩,
  ⟨3233165,3539339⟩,
  ⟨3233110,3539289⟩,
  ⟨3233054,3539239⟩,
  ⟨3232999,3539190⟩,
  ⟨3232943,3539140⟩,
  ⟨3232888,3539090⟩,
  ⟨3232832,3539041⟩,
  ⟨3232777,3538991⟩,
  ⟨3232722,3538941⟩,
  ⟨3232666,3538892⟩,
  ⟨3232611,3538842⟩,
  ⟨3232555,3538792⟩,
  ⟨3232500,3538743⟩,
  ⟨3232444,3538693⟩,
  ⟨3232389,3538643⟩,
  ⟨3232334,3538594⟩,
  ⟨3232278,3538544⟩,
  ⟨3232223,3538495⟩,
  ⟨3232167,3538445⟩,
  ⟨3232112,3538395⟩,
  ⟨3232057,3538346⟩,
  ⟨3232001,3538296⟩,
  ⟨3231946,3538247⟩,
  ⟨3231890,3538197⟩,
  ⟨3231835,3538147⟩,
  ⟨3231780,3538098⟩,
  ⟨3231724,3538048⟩,
  ⟨3231669,3537999⟩,
  ⟨3231614,3537949⟩
]

theorem screenA102700Block10624_10656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10624 screenA102700Boundary10656 screenA102700Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10624 screenA102700Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10656_10688 : List CellEndpoint := [
  ⟨3231558,3537900⟩,
  ⟨3231503,3537850⟩,
  ⟨3231447,3537800⟩,
  ⟨3231392,3537751⟩,
  ⟨3231337,3537701⟩,
  ⟨3231281,3537652⟩,
  ⟨3231226,3537602⟩,
  ⟨3231171,3537553⟩,
  ⟨3231115,3537503⟩,
  ⟨3231060,3537454⟩,
  ⟨3231005,3537404⟩,
  ⟨3230949,3537355⟩,
  ⟨3230894,3537305⟩,
  ⟨3230839,3537256⟩,
  ⟨3230784,3537206⟩,
  ⟨3230728,3537157⟩,
  ⟨3230673,3537107⟩,
  ⟨3230618,3537058⟩,
  ⟨3230562,3537008⟩,
  ⟨3230507,3536959⟩,
  ⟨3230452,3536909⟩,
  ⟨3230396,3536860⟩,
  ⟨3230341,3536810⟩,
  ⟨3230286,3536761⟩,
  ⟨3230231,3536711⟩,
  ⟨3230175,3536662⟩,
  ⟨3230120,3536612⟩,
  ⟨3230065,3536563⟩,
  ⟨3230010,3536514⟩,
  ⟨3229954,3536464⟩,
  ⟨3229899,3536415⟩,
  ⟨3229844,3536365⟩
]

theorem screenA102700Block10656_10688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10656 screenA102700Boundary10688 screenA102700Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10656 screenA102700Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10688_10720 : List CellEndpoint := [
  ⟨3229789,3536316⟩,
  ⟨3229733,3536266⟩,
  ⟨3229678,3536217⟩,
  ⟨3229623,3536168⟩,
  ⟨3229568,3536118⟩,
  ⟨3229513,3536069⟩,
  ⟨3229457,3536019⟩,
  ⟨3229402,3535970⟩,
  ⟨3229347,3535920⟩,
  ⟨3229292,3535871⟩,
  ⟨3229237,3535822⟩,
  ⟨3229181,3535772⟩,
  ⟨3229126,3535723⟩,
  ⟨3229071,3535674⟩,
  ⟨3229016,3535624⟩,
  ⟨3228961,3535575⟩,
  ⟨3228905,3535525⟩,
  ⟨3228850,3535476⟩,
  ⟨3228795,3535427⟩,
  ⟨3228740,3535377⟩,
  ⟨3228685,3535328⟩,
  ⟨3228630,3535279⟩,
  ⟨3228574,3535229⟩,
  ⟨3228519,3535180⟩,
  ⟨3228464,3535131⟩,
  ⟨3228409,3535081⟩,
  ⟨3228354,3535032⟩,
  ⟨3228299,3534983⟩,
  ⟨3228244,3534933⟩,
  ⟨3228189,3534884⟩,
  ⟨3228133,3534835⟩,
  ⟨3228078,3534785⟩
]

theorem screenA102700Block10688_10720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10688 screenA102700Boundary10720 screenA102700Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10688 screenA102700Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10720_10752 : List CellEndpoint := [
  ⟨3228023,3534736⟩,
  ⟨3227968,3534687⟩,
  ⟨3227913,3534637⟩,
  ⟨3227858,3534588⟩,
  ⟨3227803,3534539⟩,
  ⟨3227748,3534490⟩,
  ⟨3227693,3534440⟩,
  ⟨3227638,3534391⟩,
  ⟨3227582,3534342⟩,
  ⟨3227527,3534293⟩,
  ⟨3227472,3534243⟩,
  ⟨3227417,3534194⟩,
  ⟨3227362,3534145⟩,
  ⟨3227307,3534095⟩,
  ⟨3227252,3534046⟩,
  ⟨3227197,3533997⟩,
  ⟨3227142,3533948⟩,
  ⟨3227087,3533899⟩,
  ⟨3227032,3533849⟩,
  ⟨3226977,3533800⟩,
  ⟨3226922,3533751⟩,
  ⟨3226867,3533702⟩,
  ⟨3226812,3533652⟩,
  ⟨3226757,3533603⟩,
  ⟨3226702,3533554⟩,
  ⟨3226647,3533505⟩,
  ⟨3226592,3533456⟩,
  ⟨3226537,3533406⟩,
  ⟨3226482,3533357⟩,
  ⟨3226427,3533308⟩,
  ⟨3226372,3533259⟩,
  ⟨3226317,3533210⟩
]

theorem screenA102700Block10720_10752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10720 screenA102700Boundary10752 screenA102700Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10720 screenA102700Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10240_10304 : List CellEndpoint := screenA102700Rows10240_10272++screenA102700Rows10272_10304
theorem screenA102700Block10240_10304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10240 screenA102700Boundary10304 screenA102700Rows10240_10304 :=
  screenA102700Block10240_10272.append screenA102700Block10272_10304

def screenA102700Rows10304_10368 : List CellEndpoint := screenA102700Rows10304_10336++screenA102700Rows10336_10368
theorem screenA102700Block10304_10368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10304 screenA102700Boundary10368 screenA102700Rows10304_10368 :=
  screenA102700Block10304_10336.append screenA102700Block10336_10368

def screenA102700Rows10240_10368 : List CellEndpoint := screenA102700Rows10240_10304++screenA102700Rows10304_10368
theorem screenA102700Block10240_10368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10240 screenA102700Boundary10368 screenA102700Rows10240_10368 :=
  screenA102700Block10240_10304.append screenA102700Block10304_10368

def screenA102700Rows10368_10432 : List CellEndpoint := screenA102700Rows10368_10400++screenA102700Rows10400_10432
theorem screenA102700Block10368_10432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10368 screenA102700Boundary10432 screenA102700Rows10368_10432 :=
  screenA102700Block10368_10400.append screenA102700Block10400_10432

def screenA102700Rows10432_10496 : List CellEndpoint := screenA102700Rows10432_10464++screenA102700Rows10464_10496
theorem screenA102700Block10432_10496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10432 screenA102700Boundary10496 screenA102700Rows10432_10496 :=
  screenA102700Block10432_10464.append screenA102700Block10464_10496

def screenA102700Rows10368_10496 : List CellEndpoint := screenA102700Rows10368_10432++screenA102700Rows10432_10496
theorem screenA102700Block10368_10496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10368 screenA102700Boundary10496 screenA102700Rows10368_10496 :=
  screenA102700Block10368_10432.append screenA102700Block10432_10496

def screenA102700Rows10240_10496 : List CellEndpoint := screenA102700Rows10240_10368++screenA102700Rows10368_10496
theorem screenA102700Block10240_10496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10240 screenA102700Boundary10496 screenA102700Rows10240_10496 :=
  screenA102700Block10240_10368.append screenA102700Block10368_10496

def screenA102700Rows10496_10560 : List CellEndpoint := screenA102700Rows10496_10528++screenA102700Rows10528_10560
theorem screenA102700Block10496_10560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10496 screenA102700Boundary10560 screenA102700Rows10496_10560 :=
  screenA102700Block10496_10528.append screenA102700Block10528_10560

def screenA102700Rows10560_10624 : List CellEndpoint := screenA102700Rows10560_10592++screenA102700Rows10592_10624
theorem screenA102700Block10560_10624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10560 screenA102700Boundary10624 screenA102700Rows10560_10624 :=
  screenA102700Block10560_10592.append screenA102700Block10592_10624

def screenA102700Rows10496_10624 : List CellEndpoint := screenA102700Rows10496_10560++screenA102700Rows10560_10624
theorem screenA102700Block10496_10624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10496 screenA102700Boundary10624 screenA102700Rows10496_10624 :=
  screenA102700Block10496_10560.append screenA102700Block10560_10624

def screenA102700Rows10624_10688 : List CellEndpoint := screenA102700Rows10624_10656++screenA102700Rows10656_10688
theorem screenA102700Block10624_10688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10624 screenA102700Boundary10688 screenA102700Rows10624_10688 :=
  screenA102700Block10624_10656.append screenA102700Block10656_10688

def screenA102700Rows10688_10752 : List CellEndpoint := screenA102700Rows10688_10720++screenA102700Rows10720_10752
theorem screenA102700Block10688_10752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10688 screenA102700Boundary10752 screenA102700Rows10688_10752 :=
  screenA102700Block10688_10720.append screenA102700Block10720_10752

def screenA102700Rows10624_10752 : List CellEndpoint := screenA102700Rows10624_10688++screenA102700Rows10688_10752
theorem screenA102700Block10624_10752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10624 screenA102700Boundary10752 screenA102700Rows10624_10752 :=
  screenA102700Block10624_10688.append screenA102700Block10688_10752

def screenA102700Rows10496_10752 : List CellEndpoint := screenA102700Rows10496_10624++screenA102700Rows10624_10752
theorem screenA102700Block10496_10752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10496 screenA102700Boundary10752 screenA102700Rows10496_10752 :=
  screenA102700Block10496_10624.append screenA102700Block10624_10752

def screenA102700Rows10240_10752 : List CellEndpoint := screenA102700Rows10240_10496++screenA102700Rows10496_10752
theorem screenA102700Block10240_10752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10240 screenA102700Boundary10752 screenA102700Rows10240_10752 :=
  screenA102700Block10240_10496.append screenA102700Block10496_10752

end V8.RealModel.ScreenGrid
