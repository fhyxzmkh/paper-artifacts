import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows15360_15392 : List CellEndpoint := [
  ⟨3070000,3398511⟩,
  ⟨3069958,3398475⟩,
  ⟨3069917,3398440⟩,
  ⟨3069875,3398404⟩,
  ⟨3069834,3398369⟩,
  ⟨3069792,3398333⟩,
  ⟨3069751,3398297⟩,
  ⟨3069709,3398262⟩,
  ⟨3069667,3398226⟩,
  ⟨3069626,3398191⟩,
  ⟨3069584,3398155⟩,
  ⟨3069543,3398119⟩,
  ⟨3069501,3398084⟩,
  ⟨3069460,3398048⟩,
  ⟨3069418,3398013⟩,
  ⟨3069377,3397977⟩,
  ⟨3069335,3397941⟩,
  ⟨3069294,3397906⟩,
  ⟨3069252,3397870⟩,
  ⟨3069210,3397835⟩,
  ⟨3069169,3397799⟩,
  ⟨3069127,3397764⟩,
  ⟨3069086,3397728⟩,
  ⟨3069044,3397692⟩,
  ⟨3069003,3397657⟩,
  ⟨3068961,3397621⟩,
  ⟨3068920,3397586⟩,
  ⟨3068878,3397550⟩,
  ⟨3068837,3397515⟩,
  ⟨3068795,3397479⟩,
  ⟨3068754,3397443⟩,
  ⟨3068712,3397408⟩
]

theorem screenA125000Block15360_15392 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary15392 screenA125000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15360 screenA125000Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15392_15424 : List CellEndpoint := [
  ⟨3068671,3397372⟩,
  ⟨3068629,3397337⟩,
  ⟨3068588,3397301⟩,
  ⟨3068546,3397266⟩,
  ⟨3068505,3397230⟩,
  ⟨3068463,3397195⟩,
  ⟨3068422,3397159⟩,
  ⟨3068380,3397123⟩,
  ⟨3068339,3397088⟩,
  ⟨3068297,3397052⟩,
  ⟨3068256,3397017⟩,
  ⟨3068214,3396981⟩,
  ⟨3068173,3396946⟩,
  ⟨3068131,3396910⟩,
  ⟨3068090,3396875⟩,
  ⟨3068048,3396839⟩,
  ⟨3068007,3396804⟩,
  ⟨3067965,3396768⟩,
  ⟨3067924,3396733⟩,
  ⟨3067882,3396697⟩,
  ⟨3067841,3396662⟩,
  ⟨3067799,3396626⟩,
  ⟨3067758,3396591⟩,
  ⟨3067716,3396555⟩,
  ⟨3067675,3396520⟩,
  ⟨3067634,3396484⟩,
  ⟨3067592,3396449⟩,
  ⟨3067551,3396413⟩,
  ⟨3067509,3396378⟩,
  ⟨3067468,3396342⟩,
  ⟨3067426,3396307⟩,
  ⟨3067385,3396271⟩
]

theorem screenA125000Block15392_15424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15392 screenA125000Boundary15424 screenA125000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15392 screenA125000Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15424_15456 : List CellEndpoint := [
  ⟨3067343,3396236⟩,
  ⟨3067302,3396200⟩,
  ⟨3067260,3396165⟩,
  ⟨3067219,3396129⟩,
  ⟨3067177,3396094⟩,
  ⟨3067136,3396058⟩,
  ⟨3067095,3396023⟩,
  ⟨3067053,3395987⟩,
  ⟨3067012,3395952⟩,
  ⟨3066970,3395916⟩,
  ⟨3066929,3395881⟩,
  ⟨3066887,3395845⟩,
  ⟨3066846,3395810⟩,
  ⟨3066805,3395774⟩,
  ⟨3066763,3395739⟩,
  ⟨3066722,3395703⟩,
  ⟨3066680,3395668⟩,
  ⟨3066639,3395633⟩,
  ⟨3066597,3395597⟩,
  ⟨3066556,3395562⟩,
  ⟨3066515,3395526⟩,
  ⟨3066473,3395491⟩,
  ⟨3066432,3395455⟩,
  ⟨3066390,3395420⟩,
  ⟨3066349,3395384⟩,
  ⟨3066308,3395349⟩,
  ⟨3066266,3395314⟩,
  ⟨3066225,3395278⟩,
  ⟨3066183,3395243⟩,
  ⟨3066142,3395207⟩,
  ⟨3066101,3395172⟩,
  ⟨3066059,3395136⟩
]

theorem screenA125000Block15424_15456 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15424 screenA125000Boundary15456 screenA125000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15424 screenA125000Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15456_15488 : List CellEndpoint := [
  ⟨3066018,3395101⟩,
  ⟨3065976,3395066⟩,
  ⟨3065935,3395030⟩,
  ⟨3065894,3394995⟩,
  ⟨3065852,3394959⟩,
  ⟨3065811,3394924⟩,
  ⟨3065770,3394888⟩,
  ⟨3065728,3394853⟩,
  ⟨3065687,3394818⟩,
  ⟨3065645,3394782⟩,
  ⟨3065604,3394747⟩,
  ⟨3065563,3394711⟩,
  ⟨3065521,3394676⟩,
  ⟨3065480,3394641⟩,
  ⟨3065439,3394605⟩,
  ⟨3065397,3394570⟩,
  ⟨3065356,3394534⟩,
  ⟨3065314,3394499⟩,
  ⟨3065273,3394464⟩,
  ⟨3065232,3394428⟩,
  ⟨3065190,3394393⟩,
  ⟨3065149,3394357⟩,
  ⟨3065108,3394322⟩,
  ⟨3065066,3394287⟩,
  ⟨3065025,3394251⟩,
  ⟨3064984,3394216⟩,
  ⟨3064942,3394181⟩,
  ⟨3064901,3394145⟩,
  ⟨3064860,3394110⟩,
  ⟨3064818,3394074⟩,
  ⟨3064777,3394039⟩,
  ⟨3064736,3394004⟩
]

theorem screenA125000Block15456_15488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15456 screenA125000Boundary15488 screenA125000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15456 screenA125000Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15488_15520 : List CellEndpoint := [
  ⟨3064694,3393968⟩,
  ⟨3064653,3393933⟩,
  ⟨3064612,3393898⟩,
  ⟨3064570,3393862⟩,
  ⟨3064529,3393827⟩,
  ⟨3064488,3393791⟩,
  ⟨3064446,3393756⟩,
  ⟨3064405,3393721⟩,
  ⟨3064364,3393685⟩,
  ⟨3064322,3393650⟩,
  ⟨3064281,3393615⟩,
  ⟨3064240,3393579⟩,
  ⟨3064198,3393544⟩,
  ⟨3064157,3393509⟩,
  ⟨3064116,3393473⟩,
  ⟨3064075,3393438⟩,
  ⟨3064033,3393403⟩,
  ⟨3063992,3393367⟩,
  ⟨3063951,3393332⟩,
  ⟨3063909,3393297⟩,
  ⟨3063868,3393261⟩,
  ⟨3063827,3393226⟩,
  ⟨3063785,3393191⟩,
  ⟨3063744,3393155⟩,
  ⟨3063703,3393120⟩,
  ⟨3063662,3393085⟩,
  ⟨3063620,3393049⟩,
  ⟨3063579,3393014⟩,
  ⟨3063538,3392979⟩,
  ⟨3063496,3392944⟩,
  ⟨3063455,3392908⟩,
  ⟨3063414,3392873⟩
]

theorem screenA125000Block15488_15520 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15488 screenA125000Boundary15520 screenA125000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15488 screenA125000Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15520_15552 : List CellEndpoint := [
  ⟨3063373,3392838⟩,
  ⟨3063331,3392802⟩,
  ⟨3063290,3392767⟩,
  ⟨3063249,3392732⟩,
  ⟨3063208,3392696⟩,
  ⟨3063166,3392661⟩,
  ⟨3063125,3392626⟩,
  ⟨3063084,3392591⟩,
  ⟨3063043,3392555⟩,
  ⟨3063001,3392520⟩,
  ⟨3062960,3392485⟩,
  ⟨3062919,3392449⟩,
  ⟨3062878,3392414⟩,
  ⟨3062836,3392379⟩,
  ⟨3062795,3392344⟩,
  ⟨3062754,3392308⟩,
  ⟨3062713,3392273⟩,
  ⟨3062671,3392238⟩,
  ⟨3062630,3392203⟩,
  ⟨3062589,3392167⟩,
  ⟨3062548,3392132⟩,
  ⟨3062506,3392097⟩,
  ⟨3062465,3392061⟩,
  ⟨3062424,3392026⟩,
  ⟨3062383,3391991⟩,
  ⟨3062342,3391956⟩,
  ⟨3062300,3391920⟩,
  ⟨3062259,3391885⟩,
  ⟨3062218,3391850⟩,
  ⟨3062177,3391815⟩,
  ⟨3062135,3391779⟩,
  ⟨3062094,3391744⟩
]

theorem screenA125000Block15520_15552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15520 screenA125000Boundary15552 screenA125000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15520 screenA125000Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15552_15584 : List CellEndpoint := [
  ⟨3062053,3391709⟩,
  ⟨3062012,3391674⟩,
  ⟨3061971,3391639⟩,
  ⟨3061929,3391603⟩,
  ⟨3061888,3391568⟩,
  ⟨3061847,3391533⟩,
  ⟨3061806,3391498⟩,
  ⟨3061765,3391462⟩,
  ⟨3061723,3391427⟩,
  ⟨3061682,3391392⟩,
  ⟨3061641,3391357⟩,
  ⟨3061600,3391322⟩,
  ⟨3061559,3391286⟩,
  ⟨3061518,3391251⟩,
  ⟨3061476,3391216⟩,
  ⟨3061435,3391181⟩,
  ⟨3061394,3391145⟩,
  ⟨3061353,3391110⟩,
  ⟨3061312,3391075⟩,
  ⟨3061270,3391040⟩,
  ⟨3061229,3391005⟩,
  ⟨3061188,3390969⟩,
  ⟨3061147,3390934⟩,
  ⟨3061106,3390899⟩,
  ⟨3061065,3390864⟩,
  ⟨3061023,3390829⟩,
  ⟨3060982,3390793⟩,
  ⟨3060941,3390758⟩,
  ⟨3060900,3390723⟩,
  ⟨3060859,3390688⟩,
  ⟨3060818,3390653⟩,
  ⟨3060776,3390618⟩
]

theorem screenA125000Block15552_15584 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15552 screenA125000Boundary15584 screenA125000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15552 screenA125000Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15584_15616 : List CellEndpoint := [
  ⟨3060735,3390582⟩,
  ⟨3060694,3390547⟩,
  ⟨3060653,3390512⟩,
  ⟨3060612,3390477⟩,
  ⟨3060571,3390442⟩,
  ⟨3060530,3390407⟩,
  ⟨3060488,3390371⟩,
  ⟨3060447,3390336⟩,
  ⟨3060406,3390301⟩,
  ⟨3060365,3390266⟩,
  ⟨3060324,3390231⟩,
  ⟨3060283,3390196⟩,
  ⟨3060242,3390160⟩,
  ⟨3060200,3390125⟩,
  ⟨3060159,3390090⟩,
  ⟨3060118,3390055⟩,
  ⟨3060077,3390020⟩,
  ⟨3060036,3389985⟩,
  ⟨3059995,3389949⟩,
  ⟨3059954,3389914⟩,
  ⟨3059913,3389879⟩,
  ⟨3059871,3389844⟩,
  ⟨3059830,3389809⟩,
  ⟨3059789,3389774⟩,
  ⟨3059748,3389739⟩,
  ⟨3059707,3389704⟩,
  ⟨3059666,3389668⟩,
  ⟨3059625,3389633⟩,
  ⟨3059584,3389598⟩,
  ⟨3059543,3389563⟩,
  ⟨3059501,3389528⟩,
  ⟨3059460,3389493⟩
]

theorem screenA125000Block15584_15616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15584 screenA125000Boundary15616 screenA125000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15584 screenA125000Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15616_15648 : List CellEndpoint := [
  ⟨3059419,3389458⟩,
  ⟨3059378,3389423⟩,
  ⟨3059337,3389387⟩,
  ⟨3059296,3389352⟩,
  ⟨3059255,3389317⟩,
  ⟨3059214,3389282⟩,
  ⟨3059173,3389247⟩,
  ⟨3059132,3389212⟩,
  ⟨3059091,3389177⟩,
  ⟨3059049,3389142⟩,
  ⟨3059008,3389107⟩,
  ⟨3058967,3389072⟩,
  ⟨3058926,3389036⟩,
  ⟨3058885,3389001⟩,
  ⟨3058844,3388966⟩,
  ⟨3058803,3388931⟩,
  ⟨3058762,3388896⟩,
  ⟨3058721,3388861⟩,
  ⟨3058680,3388826⟩,
  ⟨3058639,3388791⟩,
  ⟨3058598,3388756⟩,
  ⟨3058557,3388721⟩,
  ⟨3058516,3388686⟩,
  ⟨3058475,3388651⟩,
  ⟨3058434,3388615⟩,
  ⟨3058392,3388580⟩,
  ⟨3058351,3388545⟩,
  ⟨3058310,3388510⟩,
  ⟨3058269,3388475⟩,
  ⟨3058228,3388440⟩,
  ⟨3058187,3388405⟩,
  ⟨3058146,3388370⟩
]

theorem screenA125000Block15616_15648 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15616 screenA125000Boundary15648 screenA125000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15616 screenA125000Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15648_15680 : List CellEndpoint := [
  ⟨3058105,3388335⟩,
  ⟨3058064,3388300⟩,
  ⟨3058023,3388265⟩,
  ⟨3057982,3388230⟩,
  ⟨3057941,3388195⟩,
  ⟨3057900,3388160⟩,
  ⟨3057859,3388125⟩,
  ⟨3057818,3388090⟩,
  ⟨3057777,3388055⟩,
  ⟨3057736,3388020⟩,
  ⟨3057695,3387985⟩,
  ⟨3057654,3387950⟩,
  ⟨3057613,3387915⟩,
  ⟨3057572,3387879⟩,
  ⟨3057531,3387844⟩,
  ⟨3057490,3387809⟩,
  ⟨3057449,3387774⟩,
  ⟨3057408,3387739⟩,
  ⟨3057367,3387704⟩,
  ⟨3057326,3387669⟩,
  ⟨3057285,3387634⟩,
  ⟨3057244,3387599⟩,
  ⟨3057203,3387564⟩,
  ⟨3057162,3387529⟩,
  ⟨3057121,3387494⟩,
  ⟨3057080,3387459⟩,
  ⟨3057039,3387424⟩,
  ⟨3056998,3387389⟩,
  ⟨3056957,3387354⟩,
  ⟨3056916,3387319⟩,
  ⟨3056875,3387284⟩,
  ⟨3056834,3387249⟩
]

theorem screenA125000Block15648_15680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15648 screenA125000Boundary15680 screenA125000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15648 screenA125000Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15680_15712 : List CellEndpoint := [
  ⟨3056793,3387214⟩,
  ⟨3056752,3387179⟩,
  ⟨3056711,3387144⟩,
  ⟨3056670,3387109⟩,
  ⟨3056629,3387074⟩,
  ⟨3056588,3387039⟩,
  ⟨3056547,3387004⟩,
  ⟨3056506,3386969⟩,
  ⟨3056465,3386934⟩,
  ⟨3056424,3386899⟩,
  ⟨3056384,3386864⟩,
  ⟨3056343,3386830⟩,
  ⟨3056302,3386795⟩,
  ⟨3056261,3386760⟩,
  ⟨3056220,3386725⟩,
  ⟨3056179,3386690⟩,
  ⟨3056138,3386655⟩,
  ⟨3056097,3386620⟩,
  ⟨3056056,3386585⟩,
  ⟨3056015,3386550⟩,
  ⟨3055974,3386515⟩,
  ⟨3055933,3386480⟩,
  ⟨3055892,3386445⟩,
  ⟨3055851,3386410⟩,
  ⟨3055810,3386375⟩,
  ⟨3055769,3386340⟩,
  ⟨3055729,3386305⟩,
  ⟨3055688,3386270⟩,
  ⟨3055647,3386235⟩,
  ⟨3055606,3386200⟩,
  ⟨3055565,3386165⟩,
  ⟨3055524,3386130⟩
]

theorem screenA125000Block15680_15712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15680 screenA125000Boundary15712 screenA125000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15680 screenA125000Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15712_15744 : List CellEndpoint := [
  ⟨3055483,3386096⟩,
  ⟨3055442,3386061⟩,
  ⟨3055401,3386026⟩,
  ⟨3055360,3385991⟩,
  ⟨3055319,3385956⟩,
  ⟨3055278,3385921⟩,
  ⟨3055238,3385886⟩,
  ⟨3055197,3385851⟩,
  ⟨3055156,3385816⟩,
  ⟨3055115,3385781⟩,
  ⟨3055074,3385746⟩,
  ⟨3055033,3385711⟩,
  ⟨3054992,3385677⟩,
  ⟨3054951,3385642⟩,
  ⟨3054910,3385607⟩,
  ⟨3054869,3385572⟩,
  ⟨3054829,3385537⟩,
  ⟨3054788,3385502⟩,
  ⟨3054747,3385467⟩,
  ⟨3054706,3385432⟩,
  ⟨3054665,3385397⟩,
  ⟨3054624,3385362⟩,
  ⟨3054583,3385328⟩,
  ⟨3054542,3385293⟩,
  ⟨3054501,3385258⟩,
  ⟨3054461,3385223⟩,
  ⟨3054420,3385188⟩,
  ⟨3054379,3385153⟩,
  ⟨3054338,3385118⟩,
  ⟨3054297,3385083⟩,
  ⟨3054256,3385048⟩,
  ⟨3054215,3385014⟩
]

theorem screenA125000Block15712_15744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15712 screenA125000Boundary15744 screenA125000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15712 screenA125000Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15744_15776 : List CellEndpoint := [
  ⟨3054175,3384979⟩,
  ⟨3054134,3384944⟩,
  ⟨3054093,3384909⟩,
  ⟨3054052,3384874⟩,
  ⟨3054011,3384839⟩,
  ⟨3053970,3384804⟩,
  ⟨3053929,3384770⟩,
  ⟨3053889,3384735⟩,
  ⟨3053848,3384700⟩,
  ⟨3053807,3384665⟩,
  ⟨3053766,3384630⟩,
  ⟨3053725,3384595⟩,
  ⟨3053684,3384560⟩,
  ⟨3053643,3384526⟩,
  ⟨3053603,3384491⟩,
  ⟨3053562,3384456⟩,
  ⟨3053521,3384421⟩,
  ⟨3053480,3384386⟩,
  ⟨3053439,3384351⟩,
  ⟨3053398,3384317⟩,
  ⟨3053358,3384282⟩,
  ⟨3053317,3384247⟩,
  ⟨3053276,3384212⟩,
  ⟨3053235,3384177⟩,
  ⟨3053194,3384142⟩,
  ⟨3053154,3384108⟩,
  ⟨3053113,3384073⟩,
  ⟨3053072,3384038⟩,
  ⟨3053031,3384003⟩,
  ⟨3052990,3383968⟩,
  ⟨3052950,3383934⟩,
  ⟨3052909,3383899⟩
]

theorem screenA125000Block15744_15776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15744 screenA125000Boundary15776 screenA125000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15744 screenA125000Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15776_15808 : List CellEndpoint := [
  ⟨3052868,3383864⟩,
  ⟨3052827,3383829⟩,
  ⟨3052786,3383794⟩,
  ⟨3052746,3383759⟩,
  ⟨3052705,3383725⟩,
  ⟨3052664,3383690⟩,
  ⟨3052623,3383655⟩,
  ⟨3052582,3383620⟩,
  ⟨3052542,3383585⟩,
  ⟨3052501,3383551⟩,
  ⟨3052460,3383516⟩,
  ⟨3052419,3383481⟩,
  ⟨3052378,3383446⟩,
  ⟨3052338,3383412⟩,
  ⟨3052297,3383377⟩,
  ⟨3052256,3383342⟩,
  ⟨3052215,3383307⟩,
  ⟨3052175,3383272⟩,
  ⟨3052134,3383238⟩,
  ⟨3052093,3383203⟩,
  ⟨3052052,3383168⟩,
  ⟨3052011,3383133⟩,
  ⟨3051971,3383099⟩,
  ⟨3051930,3383064⟩,
  ⟨3051889,3383029⟩,
  ⟨3051848,3382994⟩,
  ⟨3051808,3382959⟩,
  ⟨3051767,3382925⟩,
  ⟨3051726,3382890⟩,
  ⟨3051685,3382855⟩,
  ⟨3051645,3382820⟩,
  ⟨3051604,3382786⟩
]

theorem screenA125000Block15776_15808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15776 screenA125000Boundary15808 screenA125000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15776 screenA125000Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15808_15840 : List CellEndpoint := [
  ⟨3051563,3382751⟩,
  ⟨3051522,3382716⟩,
  ⟨3051482,3382681⟩,
  ⟨3051441,3382647⟩,
  ⟨3051400,3382612⟩,
  ⟨3051360,3382577⟩,
  ⟨3051319,3382543⟩,
  ⟨3051278,3382508⟩,
  ⟨3051237,3382473⟩,
  ⟨3051197,3382438⟩,
  ⟨3051156,3382404⟩,
  ⟨3051115,3382369⟩,
  ⟨3051074,3382334⟩,
  ⟨3051034,3382299⟩,
  ⟨3050993,3382265⟩,
  ⟨3050952,3382230⟩,
  ⟨3050912,3382195⟩,
  ⟨3050871,3382161⟩,
  ⟨3050830,3382126⟩,
  ⟨3050789,3382091⟩,
  ⟨3050749,3382056⟩,
  ⟨3050708,3382022⟩,
  ⟨3050667,3381987⟩,
  ⟨3050627,3381952⟩,
  ⟨3050586,3381918⟩,
  ⟨3050545,3381883⟩,
  ⟨3050505,3381848⟩,
  ⟨3050464,3381813⟩,
  ⟨3050423,3381779⟩,
  ⟨3050382,3381744⟩,
  ⟨3050342,3381709⟩,
  ⟨3050301,3381675⟩
]

theorem screenA125000Block15808_15840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15808 screenA125000Boundary15840 screenA125000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15808 screenA125000Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15840_15872 : List CellEndpoint := [
  ⟨3050260,3381640⟩,
  ⟨3050220,3381605⟩,
  ⟨3050179,3381571⟩,
  ⟨3050138,3381536⟩,
  ⟨3050098,3381501⟩,
  ⟨3050057,3381467⟩,
  ⟨3050016,3381432⟩,
  ⟨3049976,3381397⟩,
  ⟨3049935,3381363⟩,
  ⟨3049894,3381328⟩,
  ⟨3049854,3381293⟩,
  ⟨3049813,3381259⟩,
  ⟨3049772,3381224⟩,
  ⟨3049732,3381189⟩,
  ⟨3049691,3381155⟩,
  ⟨3049650,3381120⟩,
  ⟨3049610,3381085⟩,
  ⟨3049569,3381051⟩,
  ⟨3049528,3381016⟩,
  ⟨3049488,3380981⟩,
  ⟨3049447,3380947⟩,
  ⟨3049406,3380912⟩,
  ⟨3049366,3380877⟩,
  ⟨3049325,3380843⟩,
  ⟨3049284,3380808⟩,
  ⟨3049244,3380773⟩,
  ⟨3049203,3380739⟩,
  ⟨3049163,3380704⟩,
  ⟨3049122,3380669⟩,
  ⟨3049081,3380635⟩,
  ⟨3049041,3380600⟩,
  ⟨3049000,3380566⟩
]

theorem screenA125000Block15840_15872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15840 screenA125000Boundary15872 screenA125000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15840 screenA125000Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15360_15424 : List CellEndpoint := screenA125000Rows15360_15392++screenA125000Rows15392_15424
theorem screenA125000Block15360_15424 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary15424 screenA125000Rows15360_15424 :=
  screenA125000Block15360_15392.append screenA125000Block15392_15424

def screenA125000Rows15424_15488 : List CellEndpoint := screenA125000Rows15424_15456++screenA125000Rows15456_15488
theorem screenA125000Block15424_15488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15424 screenA125000Boundary15488 screenA125000Rows15424_15488 :=
  screenA125000Block15424_15456.append screenA125000Block15456_15488

def screenA125000Rows15360_15488 : List CellEndpoint := screenA125000Rows15360_15424++screenA125000Rows15424_15488
theorem screenA125000Block15360_15488 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary15488 screenA125000Rows15360_15488 :=
  screenA125000Block15360_15424.append screenA125000Block15424_15488

def screenA125000Rows15488_15552 : List CellEndpoint := screenA125000Rows15488_15520++screenA125000Rows15520_15552
theorem screenA125000Block15488_15552 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15488 screenA125000Boundary15552 screenA125000Rows15488_15552 :=
  screenA125000Block15488_15520.append screenA125000Block15520_15552

def screenA125000Rows15552_15616 : List CellEndpoint := screenA125000Rows15552_15584++screenA125000Rows15584_15616
theorem screenA125000Block15552_15616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15552 screenA125000Boundary15616 screenA125000Rows15552_15616 :=
  screenA125000Block15552_15584.append screenA125000Block15584_15616

def screenA125000Rows15488_15616 : List CellEndpoint := screenA125000Rows15488_15552++screenA125000Rows15552_15616
theorem screenA125000Block15488_15616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15488 screenA125000Boundary15616 screenA125000Rows15488_15616 :=
  screenA125000Block15488_15552.append screenA125000Block15552_15616

def screenA125000Rows15360_15616 : List CellEndpoint := screenA125000Rows15360_15488++screenA125000Rows15488_15616
theorem screenA125000Block15360_15616 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary15616 screenA125000Rows15360_15616 :=
  screenA125000Block15360_15488.append screenA125000Block15488_15616

def screenA125000Rows15616_15680 : List CellEndpoint := screenA125000Rows15616_15648++screenA125000Rows15648_15680
theorem screenA125000Block15616_15680 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15616 screenA125000Boundary15680 screenA125000Rows15616_15680 :=
  screenA125000Block15616_15648.append screenA125000Block15648_15680

def screenA125000Rows15680_15744 : List CellEndpoint := screenA125000Rows15680_15712++screenA125000Rows15712_15744
theorem screenA125000Block15680_15744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15680 screenA125000Boundary15744 screenA125000Rows15680_15744 :=
  screenA125000Block15680_15712.append screenA125000Block15712_15744

def screenA125000Rows15616_15744 : List CellEndpoint := screenA125000Rows15616_15680++screenA125000Rows15680_15744
theorem screenA125000Block15616_15744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15616 screenA125000Boundary15744 screenA125000Rows15616_15744 :=
  screenA125000Block15616_15680.append screenA125000Block15680_15744

def screenA125000Rows15744_15808 : List CellEndpoint := screenA125000Rows15744_15776++screenA125000Rows15776_15808
theorem screenA125000Block15744_15808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15744 screenA125000Boundary15808 screenA125000Rows15744_15808 :=
  screenA125000Block15744_15776.append screenA125000Block15776_15808

def screenA125000Rows15808_15872 : List CellEndpoint := screenA125000Rows15808_15840++screenA125000Rows15840_15872
theorem screenA125000Block15808_15872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15808 screenA125000Boundary15872 screenA125000Rows15808_15872 :=
  screenA125000Block15808_15840.append screenA125000Block15840_15872

def screenA125000Rows15744_15872 : List CellEndpoint := screenA125000Rows15744_15808++screenA125000Rows15808_15872
theorem screenA125000Block15744_15872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15744 screenA125000Boundary15872 screenA125000Rows15744_15872 :=
  screenA125000Block15744_15808.append screenA125000Block15808_15872

def screenA125000Rows15616_15872 : List CellEndpoint := screenA125000Rows15616_15744++screenA125000Rows15744_15872
theorem screenA125000Block15616_15872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15616 screenA125000Boundary15872 screenA125000Rows15616_15872 :=
  screenA125000Block15616_15744.append screenA125000Block15744_15872

def screenA125000Rows15360_15872 : List CellEndpoint := screenA125000Rows15360_15616++screenA125000Rows15616_15872
theorem screenA125000Block15360_15872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary15872 screenA125000Rows15360_15872 :=
  screenA125000Block15360_15616.append screenA125000Block15616_15872

end V8.RealModel.ScreenGrid
