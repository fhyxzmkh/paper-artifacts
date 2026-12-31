import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows07168_07200 : List CellEndpoint := [
  ⟨3589738,3867229⟩,
  ⟨3589665,3867161⟩,
  ⟨3589592,3867093⟩,
  ⟨3589518,3867025⟩,
  ⟨3589445,3866957⟩,
  ⟨3589372,3866889⟩,
  ⟨3589299,3866821⟩,
  ⟨3589226,3866753⟩,
  ⟨3589153,3866685⟩,
  ⟨3589080,3866617⟩,
  ⟨3589007,3866549⟩,
  ⟨3588934,3866481⟩,
  ⟨3588861,3866413⟩,
  ⟨3588788,3866345⟩,
  ⟨3588715,3866277⟩,
  ⟨3588642,3866209⟩,
  ⟨3588569,3866141⟩,
  ⟨3588496,3866074⟩,
  ⟨3588423,3866006⟩,
  ⟨3588350,3865938⟩,
  ⟨3588277,3865870⟩,
  ⟨3588204,3865802⟩,
  ⟨3588131,3865734⟩,
  ⟨3588058,3865666⟩,
  ⟨3587985,3865598⟩,
  ⟨3587912,3865530⟩,
  ⟨3587839,3865463⟩,
  ⟨3587766,3865395⟩,
  ⟨3587693,3865327⟩,
  ⟨3587621,3865259⟩,
  ⟨3587548,3865191⟩,
  ⟨3587475,3865123⟩
]

theorem screenA165100Block07168_07200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary07200 screenA165100Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7168 screenA165100Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07200_07232 : List CellEndpoint := [
  ⟨3587402,3865056⟩,
  ⟨3587329,3864988⟩,
  ⟨3587256,3864920⟩,
  ⟨3587183,3864852⟩,
  ⟨3587111,3864785⟩,
  ⟨3587038,3864717⟩,
  ⟨3586965,3864649⟩,
  ⟨3586892,3864581⟩,
  ⟨3586819,3864514⟩,
  ⟨3586747,3864446⟩,
  ⟨3586674,3864378⟩,
  ⟨3586601,3864310⟩,
  ⟨3586528,3864243⟩,
  ⟨3586456,3864175⟩,
  ⟨3586383,3864107⟩,
  ⟨3586310,3864040⟩,
  ⟨3586237,3863972⟩,
  ⟨3586165,3863904⟩,
  ⟨3586092,3863837⟩,
  ⟨3586019,3863769⟩,
  ⟨3585947,3863701⟩,
  ⟨3585874,3863634⟩,
  ⟨3585801,3863566⟩,
  ⟨3585729,3863498⟩,
  ⟨3585656,3863431⟩,
  ⟨3585583,3863363⟩,
  ⟨3585511,3863296⟩,
  ⟨3585438,3863228⟩,
  ⟨3585365,3863161⟩,
  ⟨3585293,3863093⟩,
  ⟨3585220,3863025⟩,
  ⟨3585148,3862958⟩
]

theorem screenA165100Block07200_07232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07200 screenA165100Boundary07232 screenA165100Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7200 screenA165100Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07232_07264 : List CellEndpoint := [
  ⟨3585075,3862890⟩,
  ⟨3585002,3862823⟩,
  ⟨3584930,3862755⟩,
  ⟨3584857,3862688⟩,
  ⟨3584785,3862620⟩,
  ⟨3584712,3862553⟩,
  ⟨3584640,3862485⟩,
  ⟨3584567,3862418⟩,
  ⟨3584495,3862350⟩,
  ⟨3584422,3862283⟩,
  ⟨3584350,3862215⟩,
  ⟨3584277,3862148⟩,
  ⟨3584205,3862081⟩,
  ⟨3584132,3862013⟩,
  ⟨3584060,3861946⟩,
  ⟨3583987,3861878⟩,
  ⟨3583915,3861811⟩,
  ⟨3583842,3861744⟩,
  ⟨3583770,3861676⟩,
  ⟨3583697,3861609⟩,
  ⟨3583625,3861541⟩,
  ⟨3583552,3861474⟩,
  ⟨3583480,3861407⟩,
  ⟨3583408,3861339⟩,
  ⟨3583335,3861272⟩,
  ⟨3583263,3861205⟩,
  ⟨3583191,3861137⟩,
  ⟨3583118,3861070⟩,
  ⟨3583046,3861003⟩,
  ⟨3582973,3860935⟩,
  ⟨3582901,3860868⟩,
  ⟨3582829,3860801⟩
]

theorem screenA165100Block07232_07264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07232 screenA165100Boundary07264 screenA165100Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7232 screenA165100Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07264_07296 : List CellEndpoint := [
  ⟨3582756,3860734⟩,
  ⟨3582684,3860666⟩,
  ⟨3582612,3860599⟩,
  ⟨3582540,3860532⟩,
  ⟨3582467,3860465⟩,
  ⟨3582395,3860397⟩,
  ⟨3582323,3860330⟩,
  ⟨3582250,3860263⟩,
  ⟨3582178,3860196⟩,
  ⟨3582106,3860128⟩,
  ⟨3582034,3860061⟩,
  ⟨3581961,3859994⟩,
  ⟨3581889,3859927⟩,
  ⟨3581817,3859860⟩,
  ⟨3581745,3859793⟩,
  ⟨3581673,3859725⟩,
  ⟨3581600,3859658⟩,
  ⟨3581528,3859591⟩,
  ⟨3581456,3859524⟩,
  ⟨3581384,3859457⟩,
  ⟨3581312,3859390⟩,
  ⟨3581240,3859323⟩,
  ⟨3581167,3859256⟩,
  ⟨3581095,3859189⟩,
  ⟨3581023,3859121⟩,
  ⟨3580951,3859054⟩,
  ⟨3580879,3858987⟩,
  ⟨3580807,3858920⟩,
  ⟨3580735,3858853⟩,
  ⟨3580663,3858786⟩,
  ⟨3580591,3858719⟩,
  ⟨3580519,3858652⟩
]

theorem screenA165100Block07264_07296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07264 screenA165100Boundary07296 screenA165100Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7264 screenA165100Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07296_07328 : List CellEndpoint := [
  ⟨3580447,3858585⟩,
  ⟨3580375,3858518⟩,
  ⟨3580302,3858451⟩,
  ⟨3580230,3858384⟩,
  ⟨3580158,3858317⟩,
  ⟨3580086,3858250⟩,
  ⟨3580014,3858183⟩,
  ⟨3579942,3858116⟩,
  ⟨3579870,3858049⟩,
  ⟨3579798,3857982⟩,
  ⟨3579726,3857916⟩,
  ⟨3579654,3857849⟩,
  ⟨3579583,3857782⟩,
  ⟨3579511,3857715⟩,
  ⟨3579439,3857648⟩,
  ⟨3579367,3857581⟩,
  ⟨3579295,3857514⟩,
  ⟨3579223,3857447⟩,
  ⟨3579151,3857380⟩,
  ⟨3579079,3857314⟩,
  ⟨3579007,3857247⟩,
  ⟨3578935,3857180⟩,
  ⟨3578863,3857113⟩,
  ⟨3578792,3857046⟩,
  ⟨3578720,3856979⟩,
  ⟨3578648,3856913⟩,
  ⟨3578576,3856846⟩,
  ⟨3578504,3856779⟩,
  ⟨3578432,3856712⟩,
  ⟨3578361,3856645⟩,
  ⟨3578289,3856579⟩,
  ⟨3578217,3856512⟩
]

theorem screenA165100Block07296_07328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07296 screenA165100Boundary07328 screenA165100Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7296 screenA165100Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07328_07360 : List CellEndpoint := [
  ⟨3578145,3856445⟩,
  ⟨3578073,3856378⟩,
  ⟨3578002,3856312⟩,
  ⟨3577930,3856245⟩,
  ⟨3577858,3856178⟩,
  ⟨3577786,3856111⟩,
  ⟨3577715,3856045⟩,
  ⟨3577643,3855978⟩,
  ⟨3577571,3855911⟩,
  ⟨3577499,3855845⟩,
  ⟨3577428,3855778⟩,
  ⟨3577356,3855711⟩,
  ⟨3577284,3855645⟩,
  ⟨3577213,3855578⟩,
  ⟨3577141,3855511⟩,
  ⟨3577069,3855445⟩,
  ⟨3576998,3855378⟩,
  ⟨3576926,3855312⟩,
  ⟨3576854,3855245⟩,
  ⟨3576783,3855178⟩,
  ⟨3576711,3855112⟩,
  ⟨3576640,3855045⟩,
  ⟨3576568,3854979⟩,
  ⟨3576496,3854912⟩,
  ⟨3576425,3854846⟩,
  ⟨3576353,3854779⟩,
  ⟨3576282,3854712⟩,
  ⟨3576210,3854646⟩,
  ⟨3576138,3854579⟩,
  ⟨3576067,3854513⟩,
  ⟨3575995,3854446⟩,
  ⟨3575924,3854380⟩
]

theorem screenA165100Block07328_07360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07328 screenA165100Boundary07360 screenA165100Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7328 screenA165100Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07360_07392 : List CellEndpoint := [
  ⟨3575852,3854313⟩,
  ⟨3575781,3854247⟩,
  ⟨3575709,3854180⟩,
  ⟨3575638,3854114⟩,
  ⟨3575566,3854047⟩,
  ⟨3575495,3853981⟩,
  ⟨3575423,3853915⟩,
  ⟨3575352,3853848⟩,
  ⟨3575280,3853782⟩,
  ⟨3575209,3853715⟩,
  ⟨3575137,3853649⟩,
  ⟨3575066,3853582⟩,
  ⟨3574995,3853516⟩,
  ⟨3574923,3853450⟩,
  ⟨3574852,3853383⟩,
  ⟨3574780,3853317⟩,
  ⟨3574709,3853251⟩,
  ⟨3574638,3853184⟩,
  ⟨3574566,3853118⟩,
  ⟨3574495,3853051⟩,
  ⟨3574424,3852985⟩,
  ⟨3574352,3852919⟩,
  ⟨3574281,3852852⟩,
  ⟨3574209,3852786⟩,
  ⟨3574138,3852720⟩,
  ⟨3574067,3852654⟩,
  ⟨3573996,3852587⟩,
  ⟨3573924,3852521⟩,
  ⟨3573853,3852455⟩,
  ⟨3573782,3852388⟩,
  ⟨3573710,3852322⟩,
  ⟨3573639,3852256⟩
]

theorem screenA165100Block07360_07392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07360 screenA165100Boundary07392 screenA165100Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7360 screenA165100Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07392_07424 : List CellEndpoint := [
  ⟨3573568,3852190⟩,
  ⟨3573497,3852123⟩,
  ⟨3573425,3852057⟩,
  ⟨3573354,3851991⟩,
  ⟨3573283,3851925⟩,
  ⟨3573212,3851859⟩,
  ⟨3573140,3851792⟩,
  ⟨3573069,3851726⟩,
  ⟨3572998,3851660⟩,
  ⟨3572927,3851594⟩,
  ⟨3572856,3851528⟩,
  ⟨3572784,3851462⟩,
  ⟨3572713,3851395⟩,
  ⟨3572642,3851329⟩,
  ⟨3572571,3851263⟩,
  ⟨3572500,3851197⟩,
  ⟨3572429,3851131⟩,
  ⟨3572358,3851065⟩,
  ⟨3572286,3850999⟩,
  ⟨3572215,3850933⟩,
  ⟨3572144,3850867⟩,
  ⟨3572073,3850801⟩,
  ⟨3572002,3850734⟩,
  ⟨3571931,3850668⟩,
  ⟨3571860,3850602⟩,
  ⟨3571789,3850536⟩,
  ⟨3571718,3850470⟩,
  ⟨3571647,3850404⟩,
  ⟨3571576,3850338⟩,
  ⟨3571505,3850272⟩,
  ⟨3571434,3850206⟩,
  ⟨3571363,3850140⟩
]

theorem screenA165100Block07392_07424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07392 screenA165100Boundary07424 screenA165100Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7392 screenA165100Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07424_07456 : List CellEndpoint := [
  ⟨3571292,3850074⟩,
  ⟨3571221,3850008⟩,
  ⟨3571150,3849942⟩,
  ⟨3571079,3849876⟩,
  ⟨3571008,3849810⟩,
  ⟨3570937,3849744⟩,
  ⟨3570866,3849679⟩,
  ⟨3570795,3849613⟩,
  ⟨3570724,3849547⟩,
  ⟨3570653,3849481⟩,
  ⟨3570582,3849415⟩,
  ⟨3570511,3849349⟩,
  ⟨3570440,3849283⟩,
  ⟨3570369,3849217⟩,
  ⟨3570298,3849151⟩,
  ⟨3570227,3849085⟩,
  ⟨3570156,3849020⟩,
  ⟨3570086,3848954⟩,
  ⟨3570015,3848888⟩,
  ⟨3569944,3848822⟩,
  ⟨3569873,3848756⟩,
  ⟨3569802,3848690⟩,
  ⟨3569731,3848625⟩,
  ⟨3569660,3848559⟩,
  ⟨3569590,3848493⟩,
  ⟨3569519,3848427⟩,
  ⟨3569448,3848361⟩,
  ⟨3569377,3848296⟩,
  ⟨3569306,3848230⟩,
  ⟨3569236,3848164⟩,
  ⟨3569165,3848098⟩,
  ⟨3569094,3848033⟩
]

theorem screenA165100Block07424_07456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07424 screenA165100Boundary07456 screenA165100Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7424 screenA165100Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07456_07488 : List CellEndpoint := [
  ⟨3569023,3847967⟩,
  ⟨3568953,3847901⟩,
  ⟨3568882,3847835⟩,
  ⟨3568811,3847770⟩,
  ⟨3568741,3847704⟩,
  ⟨3568670,3847638⟩,
  ⟨3568599,3847573⟩,
  ⟨3568528,3847507⟩,
  ⟨3568458,3847441⟩,
  ⟨3568387,3847376⟩,
  ⟨3568316,3847310⟩,
  ⟨3568246,3847244⟩,
  ⟨3568175,3847179⟩,
  ⟨3568104,3847113⟩,
  ⟨3568034,3847047⟩,
  ⟨3567963,3846982⟩,
  ⟨3567892,3846916⟩,
  ⟨3567822,3846851⟩,
  ⟨3567751,3846785⟩,
  ⟨3567681,3846719⟩,
  ⟨3567610,3846654⟩,
  ⟨3567539,3846588⟩,
  ⟨3567469,3846523⟩,
  ⟨3567398,3846457⟩,
  ⟨3567328,3846392⟩,
  ⟨3567257,3846326⟩,
  ⟨3567187,3846260⟩,
  ⟨3567116,3846195⟩,
  ⟨3567046,3846129⟩,
  ⟨3566975,3846064⟩,
  ⟨3566905,3845998⟩,
  ⟨3566834,3845933⟩
]

theorem screenA165100Block07456_07488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07456 screenA165100Boundary07488 screenA165100Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7456 screenA165100Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07488_07520 : List CellEndpoint := [
  ⟨3566764,3845867⟩,
  ⟨3566693,3845802⟩,
  ⟨3566623,3845737⟩,
  ⟨3566552,3845671⟩,
  ⟨3566482,3845606⟩,
  ⟨3566411,3845540⟩,
  ⟨3566341,3845475⟩,
  ⟨3566270,3845409⟩,
  ⟨3566200,3845344⟩,
  ⟨3566129,3845278⟩,
  ⟨3566059,3845213⟩,
  ⟨3565989,3845148⟩,
  ⟨3565918,3845082⟩,
  ⟨3565848,3845017⟩,
  ⟨3565777,3844951⟩,
  ⟨3565707,3844886⟩,
  ⟨3565637,3844821⟩,
  ⟨3565566,3844755⟩,
  ⟨3565496,3844690⟩,
  ⟨3565426,3844625⟩,
  ⟨3565355,3844559⟩,
  ⟨3565285,3844494⟩,
  ⟨3565215,3844429⟩,
  ⟨3565144,3844363⟩,
  ⟨3565074,3844298⟩,
  ⟨3565004,3844233⟩,
  ⟨3564933,3844168⟩,
  ⟨3564863,3844102⟩,
  ⟨3564793,3844037⟩,
  ⟨3564723,3843972⟩,
  ⟨3564652,3843906⟩,
  ⟨3564582,3843841⟩
]

theorem screenA165100Block07488_07520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07488 screenA165100Boundary07520 screenA165100Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7488 screenA165100Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07520_07552 : List CellEndpoint := [
  ⟨3564512,3843776⟩,
  ⟨3564442,3843711⟩,
  ⟨3564371,3843646⟩,
  ⟨3564301,3843580⟩,
  ⟨3564231,3843515⟩,
  ⟨3564161,3843450⟩,
  ⟨3564090,3843385⟩,
  ⟨3564020,3843320⟩,
  ⟨3563950,3843254⟩,
  ⟨3563880,3843189⟩,
  ⟨3563810,3843124⟩,
  ⟨3563740,3843059⟩,
  ⟨3563669,3842994⟩,
  ⟨3563599,3842929⟩,
  ⟨3563529,3842863⟩,
  ⟨3563459,3842798⟩,
  ⟨3563389,3842733⟩,
  ⟨3563319,3842668⟩,
  ⟨3563249,3842603⟩,
  ⟨3563179,3842538⟩,
  ⟨3563108,3842473⟩,
  ⟨3563038,3842408⟩,
  ⟨3562968,3842343⟩,
  ⟨3562898,3842278⟩,
  ⟨3562828,3842213⟩,
  ⟨3562758,3842148⟩,
  ⟨3562688,3842082⟩,
  ⟨3562618,3842017⟩,
  ⟨3562548,3841952⟩,
  ⟨3562478,3841887⟩,
  ⟨3562408,3841822⟩,
  ⟨3562338,3841757⟩
]

theorem screenA165100Block07520_07552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07520 screenA165100Boundary07552 screenA165100Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7520 screenA165100Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07552_07584 : List CellEndpoint := [
  ⟨3562268,3841692⟩,
  ⟨3562198,3841627⟩,
  ⟨3562128,3841562⟩,
  ⟨3562058,3841497⟩,
  ⟨3561988,3841432⟩,
  ⟨3561918,3841368⟩,
  ⟨3561848,3841303⟩,
  ⟨3561778,3841238⟩,
  ⟨3561708,3841173⟩,
  ⟨3561638,3841108⟩,
  ⟨3561568,3841043⟩,
  ⟨3561499,3840978⟩,
  ⟨3561429,3840913⟩,
  ⟨3561359,3840848⟩,
  ⟨3561289,3840783⟩,
  ⟨3561219,3840718⟩,
  ⟨3561149,3840654⟩,
  ⟨3561079,3840589⟩,
  ⟨3561009,3840524⟩,
  ⟨3560939,3840459⟩,
  ⟨3560870,3840394⟩,
  ⟨3560800,3840329⟩,
  ⟨3560730,3840264⟩,
  ⟨3560660,3840200⟩,
  ⟨3560590,3840135⟩,
  ⟨3560521,3840070⟩,
  ⟨3560451,3840005⟩,
  ⟨3560381,3839940⟩,
  ⟨3560311,3839876⟩,
  ⟨3560241,3839811⟩,
  ⟨3560172,3839746⟩,
  ⟨3560102,3839681⟩
]

theorem screenA165100Block07552_07584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07552 screenA165100Boundary07584 screenA165100Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7552 screenA165100Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07584_07616 : List CellEndpoint := [
  ⟨3560032,3839617⟩,
  ⟨3559962,3839552⟩,
  ⟨3559893,3839487⟩,
  ⟨3559823,3839422⟩,
  ⟨3559753,3839358⟩,
  ⟨3559684,3839293⟩,
  ⟨3559614,3839228⟩,
  ⟨3559544,3839164⟩,
  ⟨3559474,3839099⟩,
  ⟨3559405,3839034⟩,
  ⟨3559335,3838969⟩,
  ⟨3559265,3838905⟩,
  ⟨3559196,3838840⟩,
  ⟨3559126,3838776⟩,
  ⟨3559056,3838711⟩,
  ⟨3558987,3838646⟩,
  ⟨3558917,3838582⟩,
  ⟨3558848,3838517⟩,
  ⟨3558778,3838452⟩,
  ⟨3558708,3838388⟩,
  ⟨3558639,3838323⟩,
  ⟨3558569,3838259⟩,
  ⟨3558500,3838194⟩,
  ⟨3558430,3838129⟩,
  ⟨3558360,3838065⟩,
  ⟨3558291,3838000⟩,
  ⟨3558221,3837936⟩,
  ⟨3558152,3837871⟩,
  ⟨3558082,3837807⟩,
  ⟨3558013,3837742⟩,
  ⟨3557943,3837678⟩,
  ⟨3557874,3837613⟩
]

theorem screenA165100Block07584_07616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07584 screenA165100Boundary07616 screenA165100Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7584 screenA165100Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07616_07648 : List CellEndpoint := [
  ⟨3557804,3837549⟩,
  ⟨3557735,3837484⟩,
  ⟨3557665,3837420⟩,
  ⟨3557596,3837355⟩,
  ⟨3557526,3837291⟩,
  ⟨3557457,3837226⟩,
  ⟨3557387,3837162⟩,
  ⟨3557318,3837097⟩,
  ⟨3557248,3837033⟩,
  ⟨3557179,3836968⟩,
  ⟨3557110,3836904⟩,
  ⟨3557040,3836839⟩,
  ⟨3556971,3836775⟩,
  ⟨3556901,3836711⟩,
  ⟨3556832,3836646⟩,
  ⟨3556762,3836582⟩,
  ⟨3556693,3836517⟩,
  ⟨3556624,3836453⟩,
  ⟨3556554,3836389⟩,
  ⟨3556485,3836324⟩,
  ⟨3556416,3836260⟩,
  ⟨3556346,3836196⟩,
  ⟨3556277,3836131⟩,
  ⟨3556208,3836067⟩,
  ⟨3556138,3836003⟩,
  ⟨3556069,3835938⟩,
  ⟨3556000,3835874⟩,
  ⟨3555930,3835810⟩,
  ⟨3555861,3835745⟩,
  ⟨3555792,3835681⟩,
  ⟨3555722,3835617⟩,
  ⟨3555653,3835552⟩
]

theorem screenA165100Block07616_07648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07616 screenA165100Boundary07648 screenA165100Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7616 screenA165100Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07648_07680 : List CellEndpoint := [
  ⟨3555584,3835488⟩,
  ⟨3555515,3835424⟩,
  ⟨3555445,3835360⟩,
  ⟨3555376,3835295⟩,
  ⟨3555307,3835231⟩,
  ⟨3555238,3835167⟩,
  ⟨3555169,3835103⟩,
  ⟨3555099,3835038⟩,
  ⟨3555030,3834974⟩,
  ⟨3554961,3834910⟩,
  ⟨3554892,3834846⟩,
  ⟨3554823,3834782⟩,
  ⟨3554753,3834717⟩,
  ⟨3554684,3834653⟩,
  ⟨3554615,3834589⟩,
  ⟨3554546,3834525⟩,
  ⟨3554477,3834461⟩,
  ⟨3554408,3834397⟩,
  ⟨3554339,3834333⟩,
  ⟨3554269,3834268⟩,
  ⟨3554200,3834204⟩,
  ⟨3554131,3834140⟩,
  ⟨3554062,3834076⟩,
  ⟨3553993,3834012⟩,
  ⟨3553924,3833948⟩,
  ⟨3553855,3833884⟩,
  ⟨3553786,3833820⟩,
  ⟨3553717,3833756⟩,
  ⟨3553648,3833692⟩,
  ⟨3553579,3833627⟩,
  ⟨3553510,3833563⟩,
  ⟨3553441,3833499⟩
]

theorem screenA165100Block07648_07680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07648 screenA165100Boundary07680 screenA165100Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7648 screenA165100Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07168_07232 : List CellEndpoint := screenA165100Rows07168_07200++screenA165100Rows07200_07232
theorem screenA165100Block07168_07232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary07232 screenA165100Rows07168_07232 :=
  screenA165100Block07168_07200.append screenA165100Block07200_07232

def screenA165100Rows07232_07296 : List CellEndpoint := screenA165100Rows07232_07264++screenA165100Rows07264_07296
theorem screenA165100Block07232_07296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07232 screenA165100Boundary07296 screenA165100Rows07232_07296 :=
  screenA165100Block07232_07264.append screenA165100Block07264_07296

def screenA165100Rows07168_07296 : List CellEndpoint := screenA165100Rows07168_07232++screenA165100Rows07232_07296
theorem screenA165100Block07168_07296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary07296 screenA165100Rows07168_07296 :=
  screenA165100Block07168_07232.append screenA165100Block07232_07296

def screenA165100Rows07296_07360 : List CellEndpoint := screenA165100Rows07296_07328++screenA165100Rows07328_07360
theorem screenA165100Block07296_07360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07296 screenA165100Boundary07360 screenA165100Rows07296_07360 :=
  screenA165100Block07296_07328.append screenA165100Block07328_07360

def screenA165100Rows07360_07424 : List CellEndpoint := screenA165100Rows07360_07392++screenA165100Rows07392_07424
theorem screenA165100Block07360_07424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07360 screenA165100Boundary07424 screenA165100Rows07360_07424 :=
  screenA165100Block07360_07392.append screenA165100Block07392_07424

def screenA165100Rows07296_07424 : List CellEndpoint := screenA165100Rows07296_07360++screenA165100Rows07360_07424
theorem screenA165100Block07296_07424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07296 screenA165100Boundary07424 screenA165100Rows07296_07424 :=
  screenA165100Block07296_07360.append screenA165100Block07360_07424

def screenA165100Rows07168_07424 : List CellEndpoint := screenA165100Rows07168_07296++screenA165100Rows07296_07424
theorem screenA165100Block07168_07424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary07424 screenA165100Rows07168_07424 :=
  screenA165100Block07168_07296.append screenA165100Block07296_07424

def screenA165100Rows07424_07488 : List CellEndpoint := screenA165100Rows07424_07456++screenA165100Rows07456_07488
theorem screenA165100Block07424_07488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07424 screenA165100Boundary07488 screenA165100Rows07424_07488 :=
  screenA165100Block07424_07456.append screenA165100Block07456_07488

def screenA165100Rows07488_07552 : List CellEndpoint := screenA165100Rows07488_07520++screenA165100Rows07520_07552
theorem screenA165100Block07488_07552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07488 screenA165100Boundary07552 screenA165100Rows07488_07552 :=
  screenA165100Block07488_07520.append screenA165100Block07520_07552

def screenA165100Rows07424_07552 : List CellEndpoint := screenA165100Rows07424_07488++screenA165100Rows07488_07552
theorem screenA165100Block07424_07552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07424 screenA165100Boundary07552 screenA165100Rows07424_07552 :=
  screenA165100Block07424_07488.append screenA165100Block07488_07552

def screenA165100Rows07552_07616 : List CellEndpoint := screenA165100Rows07552_07584++screenA165100Rows07584_07616
theorem screenA165100Block07552_07616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07552 screenA165100Boundary07616 screenA165100Rows07552_07616 :=
  screenA165100Block07552_07584.append screenA165100Block07584_07616

def screenA165100Rows07616_07680 : List CellEndpoint := screenA165100Rows07616_07648++screenA165100Rows07648_07680
theorem screenA165100Block07616_07680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07616 screenA165100Boundary07680 screenA165100Rows07616_07680 :=
  screenA165100Block07616_07648.append screenA165100Block07648_07680

def screenA165100Rows07552_07680 : List CellEndpoint := screenA165100Rows07552_07616++screenA165100Rows07616_07680
theorem screenA165100Block07552_07680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07552 screenA165100Boundary07680 screenA165100Rows07552_07680 :=
  screenA165100Block07552_07616.append screenA165100Block07616_07680

def screenA165100Rows07424_07680 : List CellEndpoint := screenA165100Rows07424_07552++screenA165100Rows07552_07680
theorem screenA165100Block07424_07680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07424 screenA165100Boundary07680 screenA165100Rows07424_07680 :=
  screenA165100Block07424_07552.append screenA165100Block07552_07680

def screenA165100Rows07168_07680 : List CellEndpoint := screenA165100Rows07168_07424++screenA165100Rows07424_07680
theorem screenA165100Block07168_07680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary07680 screenA165100Rows07168_07680 :=
  screenA165100Block07168_07424.append screenA165100Block07424_07680

end V8.RealModel.ScreenGrid
