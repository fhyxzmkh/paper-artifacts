import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows12800_12832 : List CellEndpoint := [
  ⟨3345474,3644368⟩,
  ⟨3345429,3644328⟩,
  ⟨3345385,3644288⟩,
  ⟨3345340,3644248⟩,
  ⟨3345295,3644208⟩,
  ⟨3345250,3644168⟩,
  ⟨3345205,3644127⟩,
  ⟨3345160,3644087⟩,
  ⟨3345115,3644047⟩,
  ⟨3345070,3644007⟩,
  ⟨3345025,3643967⟩,
  ⟨3344980,3643927⟩,
  ⟨3344935,3643886⟩,
  ⟨3344890,3643846⟩,
  ⟨3344845,3643806⟩,
  ⟨3344801,3643766⟩,
  ⟨3344756,3643726⟩,
  ⟨3344711,3643686⟩,
  ⟨3344666,3643645⟩,
  ⟨3344621,3643605⟩,
  ⟨3344576,3643565⟩,
  ⟨3344531,3643525⟩,
  ⟨3344486,3643485⟩,
  ⟨3344441,3643445⟩,
  ⟨3344396,3643405⟩,
  ⟨3344352,3643365⟩,
  ⟨3344307,3643324⟩,
  ⟨3344262,3643284⟩,
  ⟨3344217,3643244⟩,
  ⟨3344172,3643204⟩,
  ⟨3344127,3643164⟩,
  ⟨3344082,3643124⟩
]

theorem screenA213700Block12800_12832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12800 screenA213700Boundary12832 screenA213700Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12800 screenA213700Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12832_12864 : List CellEndpoint := [
  ⟨3344037,3643084⟩,
  ⟨3343993,3643044⟩,
  ⟨3343948,3643004⟩,
  ⟨3343903,3642963⟩,
  ⟨3343858,3642923⟩,
  ⟨3343813,3642883⟩,
  ⟨3343768,3642843⟩,
  ⟨3343723,3642803⟩,
  ⟨3343679,3642763⟩,
  ⟨3343634,3642723⟩,
  ⟨3343589,3642683⟩,
  ⟨3343544,3642643⟩,
  ⟨3343499,3642603⟩,
  ⟨3343454,3642563⟩,
  ⟨3343410,3642523⟩,
  ⟨3343365,3642483⟩,
  ⟨3343320,3642442⟩,
  ⟨3343275,3642402⟩,
  ⟨3343230,3642362⟩,
  ⟨3343185,3642322⟩,
  ⟨3343141,3642282⟩,
  ⟨3343096,3642242⟩,
  ⟨3343051,3642202⟩,
  ⟨3343006,3642162⟩,
  ⟨3342961,3642122⟩,
  ⟨3342917,3642082⟩,
  ⟨3342872,3642042⟩,
  ⟨3342827,3642002⟩,
  ⟨3342782,3641962⟩,
  ⟨3342737,3641922⟩,
  ⟨3342693,3641882⟩,
  ⟨3342648,3641842⟩
]

theorem screenA213700Block12832_12864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12832 screenA213700Boundary12864 screenA213700Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12832 screenA213700Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12864_12896 : List CellEndpoint := [
  ⟨3342603,3641802⟩,
  ⟨3342558,3641762⟩,
  ⟨3342514,3641722⟩,
  ⟨3342469,3641682⟩,
  ⟨3342424,3641642⟩,
  ⟨3342379,3641602⟩,
  ⟨3342335,3641562⟩,
  ⟨3342290,3641522⟩,
  ⟨3342245,3641482⟩,
  ⟨3342200,3641442⟩,
  ⟨3342156,3641402⟩,
  ⟨3342111,3641362⟩,
  ⟨3342066,3641322⟩,
  ⟨3342021,3641282⟩,
  ⟨3341977,3641242⟩,
  ⟨3341932,3641202⟩,
  ⟨3341887,3641162⟩,
  ⟨3341842,3641122⟩,
  ⟨3341798,3641082⟩,
  ⟨3341753,3641042⟩,
  ⟨3341708,3641002⟩,
  ⟨3341663,3640962⟩,
  ⟨3341619,3640922⟩,
  ⟨3341574,3640882⟩,
  ⟨3341529,3640842⟩,
  ⟨3341485,3640802⟩,
  ⟨3341440,3640762⟩,
  ⟨3341395,3640722⟩,
  ⟨3341350,3640683⟩,
  ⟨3341306,3640643⟩,
  ⟨3341261,3640603⟩,
  ⟨3341216,3640563⟩
]

theorem screenA213700Block12864_12896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12864 screenA213700Boundary12896 screenA213700Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12864 screenA213700Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12896_12928 : List CellEndpoint := [
  ⟨3341172,3640523⟩,
  ⟨3341127,3640483⟩,
  ⟨3341082,3640443⟩,
  ⟨3341038,3640403⟩,
  ⟨3340993,3640363⟩,
  ⟨3340948,3640323⟩,
  ⟨3340904,3640283⟩,
  ⟨3340859,3640243⟩,
  ⟨3340814,3640203⟩,
  ⟨3340769,3640164⟩,
  ⟨3340725,3640124⟩,
  ⟨3340680,3640084⟩,
  ⟨3340635,3640044⟩,
  ⟨3340591,3640004⟩,
  ⟨3340546,3639964⟩,
  ⟨3340501,3639924⟩,
  ⟨3340457,3639884⟩,
  ⟨3340412,3639844⟩,
  ⟨3340368,3639805⟩,
  ⟨3340323,3639765⟩,
  ⟨3340278,3639725⟩,
  ⟨3340234,3639685⟩,
  ⟨3340189,3639645⟩,
  ⟨3340144,3639605⟩,
  ⟨3340100,3639565⟩,
  ⟨3340055,3639525⟩,
  ⟨3340010,3639486⟩,
  ⟨3339966,3639446⟩,
  ⟨3339921,3639406⟩,
  ⟨3339877,3639366⟩,
  ⟨3339832,3639326⟩,
  ⟨3339787,3639286⟩
]

theorem screenA213700Block12896_12928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12896 screenA213700Boundary12928 screenA213700Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12896 screenA213700Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12928_12960 : List CellEndpoint := [
  ⟨3339743,3639246⟩,
  ⟨3339698,3639207⟩,
  ⟨3339653,3639167⟩,
  ⟨3339609,3639127⟩,
  ⟨3339564,3639087⟩,
  ⟨3339520,3639047⟩,
  ⟨3339475,3639007⟩,
  ⟨3339430,3638968⟩,
  ⟨3339386,3638928⟩,
  ⟨3339341,3638888⟩,
  ⟨3339297,3638848⟩,
  ⟨3339252,3638808⟩,
  ⟨3339208,3638769⟩,
  ⟨3339163,3638729⟩,
  ⟨3339118,3638689⟩,
  ⟨3339074,3638649⟩,
  ⟨3339029,3638609⟩,
  ⟨3338985,3638570⟩,
  ⟨3338940,3638530⟩,
  ⟨3338896,3638490⟩,
  ⟨3338851,3638450⟩,
  ⟨3338806,3638410⟩,
  ⟨3338762,3638371⟩,
  ⟨3338717,3638331⟩,
  ⟨3338673,3638291⟩,
  ⟨3338628,3638251⟩,
  ⟨3338584,3638212⟩,
  ⟨3338539,3638172⟩,
  ⟨3338495,3638132⟩,
  ⟨3338450,3638092⟩,
  ⟨3338406,3638052⟩,
  ⟨3338361,3638013⟩
]

theorem screenA213700Block12928_12960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12928 screenA213700Boundary12960 screenA213700Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12928 screenA213700Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12960_12992 : List CellEndpoint := [
  ⟨3338316,3637973⟩,
  ⟨3338272,3637933⟩,
  ⟨3338227,3637893⟩,
  ⟨3338183,3637854⟩,
  ⟨3338138,3637814⟩,
  ⟨3338094,3637774⟩,
  ⟨3338049,3637734⟩,
  ⟨3338005,3637695⟩,
  ⟨3337960,3637655⟩,
  ⟨3337916,3637615⟩,
  ⟨3337871,3637576⟩,
  ⟨3337827,3637536⟩,
  ⟨3337782,3637496⟩,
  ⟨3337738,3637456⟩,
  ⟨3337693,3637417⟩,
  ⟨3337649,3637377⟩,
  ⟨3337604,3637337⟩,
  ⟨3337560,3637297⟩,
  ⟨3337515,3637258⟩,
  ⟨3337471,3637218⟩,
  ⟨3337426,3637178⟩,
  ⟨3337382,3637139⟩,
  ⟨3337338,3637099⟩,
  ⟨3337293,3637059⟩,
  ⟨3337249,3637020⟩,
  ⟨3337204,3636980⟩,
  ⟨3337160,3636940⟩,
  ⟨3337115,3636900⟩,
  ⟨3337071,3636861⟩,
  ⟨3337026,3636821⟩,
  ⟨3336982,3636781⟩,
  ⟨3336937,3636742⟩
]

theorem screenA213700Block12960_12992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12960 screenA213700Boundary12992 screenA213700Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12960 screenA213700Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12992_13024 : List CellEndpoint := [
  ⟨3336893,3636702⟩,
  ⟨3336849,3636662⟩,
  ⟨3336804,3636623⟩,
  ⟨3336760,3636583⟩,
  ⟨3336715,3636543⟩,
  ⟨3336671,3636504⟩,
  ⟨3336626,3636464⟩,
  ⟨3336582,3636424⟩,
  ⟨3336538,3636385⟩,
  ⟨3336493,3636345⟩,
  ⟨3336449,3636306⟩,
  ⟨3336404,3636266⟩,
  ⟨3336360,3636226⟩,
  ⟨3336315,3636187⟩,
  ⟨3336271,3636147⟩,
  ⟨3336227,3636107⟩,
  ⟨3336182,3636068⟩,
  ⟨3336138,3636028⟩,
  ⟨3336093,3635988⟩,
  ⟨3336049,3635949⟩,
  ⟨3336005,3635909⟩,
  ⟨3335960,3635870⟩,
  ⟨3335916,3635830⟩,
  ⟨3335872,3635790⟩,
  ⟨3335827,3635751⟩,
  ⟨3335783,3635711⟩,
  ⟨3335738,3635672⟩,
  ⟨3335694,3635632⟩,
  ⟨3335650,3635592⟩,
  ⟨3335605,3635553⟩,
  ⟨3335561,3635513⟩,
  ⟨3335517,3635474⟩
]

theorem screenA213700Block12992_13024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12992 screenA213700Boundary13024 screenA213700Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12992 screenA213700Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13024_13056 : List CellEndpoint := [
  ⟨3335472,3635434⟩,
  ⟨3335428,3635394⟩,
  ⟨3335384,3635355⟩,
  ⟨3335339,3635315⟩,
  ⟨3335295,3635276⟩,
  ⟨3335250,3635236⟩,
  ⟨3335206,3635197⟩,
  ⟨3335162,3635157⟩,
  ⟨3335117,3635117⟩,
  ⟨3335073,3635078⟩,
  ⟨3335029,3635038⟩,
  ⟨3334984,3634999⟩,
  ⟨3334940,3634959⟩,
  ⟨3334896,3634920⟩,
  ⟨3334851,3634880⟩,
  ⟨3334807,3634841⟩,
  ⟨3334763,3634801⟩,
  ⟨3334719,3634761⟩,
  ⟨3334674,3634722⟩,
  ⟨3334630,3634682⟩,
  ⟨3334586,3634643⟩,
  ⟨3334541,3634603⟩,
  ⟨3334497,3634564⟩,
  ⟨3334453,3634524⟩,
  ⟨3334408,3634485⟩,
  ⟨3334364,3634445⟩,
  ⟨3334320,3634406⟩,
  ⟨3334275,3634366⟩,
  ⟨3334231,3634327⟩,
  ⟨3334187,3634287⟩,
  ⟨3334143,3634248⟩,
  ⟨3334098,3634208⟩
]

theorem screenA213700Block13024_13056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13024 screenA213700Boundary13056 screenA213700Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13024 screenA213700Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13056_13088 : List CellEndpoint := [
  ⟨3334054,3634169⟩,
  ⟨3334010,3634129⟩,
  ⟨3333965,3634090⟩,
  ⟨3333921,3634050⟩,
  ⟨3333877,3634011⟩,
  ⟨3333833,3633971⟩,
  ⟨3333788,3633932⟩,
  ⟨3333744,3633892⟩,
  ⟨3333700,3633853⟩,
  ⟨3333656,3633813⟩,
  ⟨3333611,3633774⟩,
  ⟨3333567,3633734⟩,
  ⟨3333523,3633695⟩,
  ⟨3333479,3633655⟩,
  ⟨3333434,3633616⟩,
  ⟨3333390,3633576⟩,
  ⟨3333346,3633537⟩,
  ⟨3333302,3633498⟩,
  ⟨3333257,3633458⟩,
  ⟨3333213,3633419⟩,
  ⟨3333169,3633379⟩,
  ⟨3333125,3633340⟩,
  ⟨3333080,3633300⟩,
  ⟨3333036,3633261⟩,
  ⟨3332992,3633221⟩,
  ⟨3332948,3633182⟩,
  ⟨3332904,3633143⟩,
  ⟨3332859,3633103⟩,
  ⟨3332815,3633064⟩,
  ⟨3332771,3633024⟩,
  ⟨3332727,3632985⟩,
  ⟨3332683,3632945⟩
]

theorem screenA213700Block13056_13088 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13056 screenA213700Boundary13088 screenA213700Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13056 screenA213700Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13088_13120 : List CellEndpoint := [
  ⟨3332638,3632906⟩,
  ⟨3332594,3632867⟩,
  ⟨3332550,3632827⟩,
  ⟨3332506,3632788⟩,
  ⟨3332462,3632748⟩,
  ⟨3332417,3632709⟩,
  ⟨3332373,3632670⟩,
  ⟨3332329,3632630⟩,
  ⟨3332285,3632591⟩,
  ⟨3332241,3632551⟩,
  ⟨3332196,3632512⟩,
  ⟨3332152,3632473⟩,
  ⟨3332108,3632433⟩,
  ⟨3332064,3632394⟩,
  ⟨3332020,3632354⟩,
  ⟨3331976,3632315⟩,
  ⟨3331931,3632276⟩,
  ⟨3331887,3632236⟩,
  ⟨3331843,3632197⟩,
  ⟨3331799,3632158⟩,
  ⟨3331755,3632118⟩,
  ⟨3331711,3632079⟩,
  ⟨3331667,3632040⟩,
  ⟨3331622,3632000⟩,
  ⟨3331578,3631961⟩,
  ⟨3331534,3631921⟩,
  ⟨3331490,3631882⟩,
  ⟨3331446,3631843⟩,
  ⟨3331402,3631803⟩,
  ⟨3331358,3631764⟩,
  ⟨3331314,3631725⟩,
  ⟨3331269,3631685⟩
]

theorem screenA213700Block13088_13120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13088 screenA213700Boundary13120 screenA213700Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13088 screenA213700Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13120_13152 : List CellEndpoint := [
  ⟨3331225,3631646⟩,
  ⟨3331181,3631607⟩,
  ⟨3331137,3631567⟩,
  ⟨3331093,3631528⟩,
  ⟨3331049,3631489⟩,
  ⟨3331005,3631449⟩,
  ⟨3330961,3631410⟩,
  ⟨3330917,3631371⟩,
  ⟨3330873,3631331⟩,
  ⟨3330828,3631292⟩,
  ⟨3330784,3631253⟩,
  ⟨3330740,3631214⟩,
  ⟨3330696,3631174⟩,
  ⟨3330652,3631135⟩,
  ⟨3330608,3631096⟩,
  ⟨3330564,3631056⟩,
  ⟨3330520,3631017⟩,
  ⟨3330476,3630978⟩,
  ⟨3330432,3630939⟩,
  ⟨3330388,3630899⟩,
  ⟨3330344,3630860⟩,
  ⟨3330300,3630821⟩,
  ⟨3330255,3630781⟩,
  ⟨3330211,3630742⟩,
  ⟨3330167,3630703⟩,
  ⟨3330123,3630664⟩,
  ⟨3330079,3630624⟩,
  ⟨3330035,3630585⟩,
  ⟨3329991,3630546⟩,
  ⟨3329947,3630507⟩,
  ⟨3329903,3630467⟩,
  ⟨3329859,3630428⟩
]

theorem screenA213700Block13120_13152 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13120 screenA213700Boundary13152 screenA213700Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13120 screenA213700Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13152_13184 : List CellEndpoint := [
  ⟨3329815,3630389⟩,
  ⟨3329771,3630350⟩,
  ⟨3329727,3630310⟩,
  ⟨3329683,3630271⟩,
  ⟨3329639,3630232⟩,
  ⟨3329595,3630193⟩,
  ⟨3329551,3630153⟩,
  ⟨3329507,3630114⟩,
  ⟨3329463,3630075⟩,
  ⟨3329419,3630036⟩,
  ⟨3329375,3629996⟩,
  ⟨3329331,3629957⟩,
  ⟨3329287,3629918⟩,
  ⟨3329243,3629879⟩,
  ⟨3329199,3629840⟩,
  ⟨3329155,3629800⟩,
  ⟨3329111,3629761⟩,
  ⟨3329067,3629722⟩,
  ⟨3329023,3629683⟩,
  ⟨3328979,3629644⟩,
  ⟨3328935,3629604⟩,
  ⟨3328891,3629565⟩,
  ⟨3328847,3629526⟩,
  ⟨3328803,3629487⟩,
  ⟨3328759,3629448⟩,
  ⟨3328715,3629408⟩,
  ⟨3328671,3629369⟩,
  ⟨3328627,3629330⟩,
  ⟨3328583,3629291⟩,
  ⟨3328539,3629252⟩,
  ⟨3328495,3629213⟩,
  ⟨3328451,3629173⟩
]

theorem screenA213700Block13152_13184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13152 screenA213700Boundary13184 screenA213700Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13152 screenA213700Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13184_13216 : List CellEndpoint := [
  ⟨3328407,3629134⟩,
  ⟨3328364,3629095⟩,
  ⟨3328320,3629056⟩,
  ⟨3328276,3629017⟩,
  ⟨3328232,3628978⟩,
  ⟨3328188,3628938⟩,
  ⟨3328144,3628899⟩,
  ⟨3328100,3628860⟩,
  ⟨3328056,3628821⟩,
  ⟨3328012,3628782⟩,
  ⟨3327968,3628743⟩,
  ⟨3327924,3628704⟩,
  ⟨3327880,3628664⟩,
  ⟨3327836,3628625⟩,
  ⟨3327792,3628586⟩,
  ⟨3327748,3628547⟩,
  ⟨3327704,3628508⟩,
  ⟨3327661,3628469⟩,
  ⟨3327617,3628430⟩,
  ⟨3327573,3628391⟩,
  ⟨3327529,3628351⟩,
  ⟨3327485,3628312⟩,
  ⟨3327441,3628273⟩,
  ⟨3327397,3628234⟩,
  ⟨3327353,3628195⟩,
  ⟨3327309,3628156⟩,
  ⟨3327265,3628117⟩,
  ⟨3327222,3628078⟩,
  ⟨3327178,3628039⟩,
  ⟨3327134,3628000⟩,
  ⟨3327090,3627960⟩,
  ⟨3327046,3627921⟩
]

theorem screenA213700Block13184_13216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13184 screenA213700Boundary13216 screenA213700Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13184 screenA213700Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13216_13248 : List CellEndpoint := [
  ⟨3327002,3627882⟩,
  ⟨3326958,3627843⟩,
  ⟨3326914,3627804⟩,
  ⟨3326871,3627765⟩,
  ⟨3326827,3627726⟩,
  ⟨3326783,3627687⟩,
  ⟨3326739,3627648⟩,
  ⟨3326695,3627609⟩,
  ⟨3326651,3627570⟩,
  ⟨3326607,3627531⟩,
  ⟨3326564,3627492⟩,
  ⟨3326520,3627453⟩,
  ⟨3326476,3627413⟩,
  ⟨3326432,3627374⟩,
  ⟨3326388,3627335⟩,
  ⟨3326344,3627296⟩,
  ⟨3326301,3627257⟩,
  ⟨3326257,3627218⟩,
  ⟨3326213,3627179⟩,
  ⟨3326169,3627140⟩,
  ⟨3326125,3627101⟩,
  ⟨3326081,3627062⟩,
  ⟨3326038,3627023⟩,
  ⟨3325994,3626984⟩,
  ⟨3325950,3626945⟩,
  ⟨3325906,3626906⟩,
  ⟨3325862,3626867⟩,
  ⟨3325819,3626828⟩,
  ⟨3325775,3626789⟩,
  ⟨3325731,3626750⟩,
  ⟨3325687,3626711⟩,
  ⟨3325643,3626672⟩
]

theorem screenA213700Block13216_13248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13216 screenA213700Boundary13248 screenA213700Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13216 screenA213700Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13248_13280 : List CellEndpoint := [
  ⟨3325600,3626633⟩,
  ⟨3325556,3626594⟩,
  ⟨3325512,3626555⟩,
  ⟨3325468,3626516⟩,
  ⟨3325424,3626477⟩,
  ⟨3325381,3626438⟩,
  ⟨3325337,3626399⟩,
  ⟨3325293,3626360⟩,
  ⟨3325249,3626321⟩,
  ⟨3325206,3626282⟩,
  ⟨3325162,3626243⟩,
  ⟨3325118,3626204⟩,
  ⟨3325074,3626165⟩,
  ⟨3325030,3626126⟩,
  ⟨3324987,3626087⟩,
  ⟨3324943,3626048⟩,
  ⟨3324899,3626009⟩,
  ⟨3324855,3625970⟩,
  ⟨3324812,3625931⟩,
  ⟨3324768,3625892⟩,
  ⟨3324724,3625853⟩,
  ⟨3324680,3625815⟩,
  ⟨3324637,3625776⟩,
  ⟨3324593,3625737⟩,
  ⟨3324549,3625698⟩,
  ⟨3324506,3625659⟩,
  ⟨3324462,3625620⟩,
  ⟨3324418,3625581⟩,
  ⟨3324374,3625542⟩,
  ⟨3324331,3625503⟩,
  ⟨3324287,3625464⟩,
  ⟨3324243,3625425⟩
]

theorem screenA213700Block13248_13280 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13248 screenA213700Boundary13280 screenA213700Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13248 screenA213700Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13280_13312 : List CellEndpoint := [
  ⟨3324200,3625386⟩,
  ⟨3324156,3625347⟩,
  ⟨3324112,3625308⟩,
  ⟨3324068,3625270⟩,
  ⟨3324025,3625231⟩,
  ⟨3323981,3625192⟩,
  ⟨3323937,3625153⟩,
  ⟨3323894,3625114⟩,
  ⟨3323850,3625075⟩,
  ⟨3323806,3625036⟩,
  ⟨3323763,3624997⟩,
  ⟨3323719,3624958⟩,
  ⟨3323675,3624919⟩,
  ⟨3323632,3624881⟩,
  ⟨3323588,3624842⟩,
  ⟨3323544,3624803⟩,
  ⟨3323500,3624764⟩,
  ⟨3323457,3624725⟩,
  ⟨3323413,3624686⟩,
  ⟨3323369,3624647⟩,
  ⟨3323326,3624608⟩,
  ⟨3323282,3624570⟩,
  ⟨3323239,3624531⟩,
  ⟨3323195,3624492⟩,
  ⟨3323151,3624453⟩,
  ⟨3323108,3624414⟩,
  ⟨3323064,3624375⟩,
  ⟨3323020,3624336⟩,
  ⟨3322977,3624298⟩,
  ⟨3322933,3624259⟩,
  ⟨3322889,3624220⟩,
  ⟨3322846,3624181⟩
]

theorem screenA213700Block13280_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13280 screenA213700Boundary13312 screenA213700Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13280 screenA213700Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12800_12864 : List CellEndpoint := screenA213700Rows12800_12832++screenA213700Rows12832_12864
theorem screenA213700Block12800_12864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12800 screenA213700Boundary12864 screenA213700Rows12800_12864 :=
  screenA213700Block12800_12832.append screenA213700Block12832_12864

def screenA213700Rows12864_12928 : List CellEndpoint := screenA213700Rows12864_12896++screenA213700Rows12896_12928
theorem screenA213700Block12864_12928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12864 screenA213700Boundary12928 screenA213700Rows12864_12928 :=
  screenA213700Block12864_12896.append screenA213700Block12896_12928

def screenA213700Rows12800_12928 : List CellEndpoint := screenA213700Rows12800_12864++screenA213700Rows12864_12928
theorem screenA213700Block12800_12928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12800 screenA213700Boundary12928 screenA213700Rows12800_12928 :=
  screenA213700Block12800_12864.append screenA213700Block12864_12928

def screenA213700Rows12928_12992 : List CellEndpoint := screenA213700Rows12928_12960++screenA213700Rows12960_12992
theorem screenA213700Block12928_12992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12928 screenA213700Boundary12992 screenA213700Rows12928_12992 :=
  screenA213700Block12928_12960.append screenA213700Block12960_12992

def screenA213700Rows12992_13056 : List CellEndpoint := screenA213700Rows12992_13024++screenA213700Rows13024_13056
theorem screenA213700Block12992_13056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12992 screenA213700Boundary13056 screenA213700Rows12992_13056 :=
  screenA213700Block12992_13024.append screenA213700Block13024_13056

def screenA213700Rows12928_13056 : List CellEndpoint := screenA213700Rows12928_12992++screenA213700Rows12992_13056
theorem screenA213700Block12928_13056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12928 screenA213700Boundary13056 screenA213700Rows12928_13056 :=
  screenA213700Block12928_12992.append screenA213700Block12992_13056

def screenA213700Rows12800_13056 : List CellEndpoint := screenA213700Rows12800_12928++screenA213700Rows12928_13056
theorem screenA213700Block12800_13056 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12800 screenA213700Boundary13056 screenA213700Rows12800_13056 :=
  screenA213700Block12800_12928.append screenA213700Block12928_13056

def screenA213700Rows13056_13120 : List CellEndpoint := screenA213700Rows13056_13088++screenA213700Rows13088_13120
theorem screenA213700Block13056_13120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13056 screenA213700Boundary13120 screenA213700Rows13056_13120 :=
  screenA213700Block13056_13088.append screenA213700Block13088_13120

def screenA213700Rows13120_13184 : List CellEndpoint := screenA213700Rows13120_13152++screenA213700Rows13152_13184
theorem screenA213700Block13120_13184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13120 screenA213700Boundary13184 screenA213700Rows13120_13184 :=
  screenA213700Block13120_13152.append screenA213700Block13152_13184

def screenA213700Rows13056_13184 : List CellEndpoint := screenA213700Rows13056_13120++screenA213700Rows13120_13184
theorem screenA213700Block13056_13184 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13056 screenA213700Boundary13184 screenA213700Rows13056_13184 :=
  screenA213700Block13056_13120.append screenA213700Block13120_13184

def screenA213700Rows13184_13248 : List CellEndpoint := screenA213700Rows13184_13216++screenA213700Rows13216_13248
theorem screenA213700Block13184_13248 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13184 screenA213700Boundary13248 screenA213700Rows13184_13248 :=
  screenA213700Block13184_13216.append screenA213700Block13216_13248

def screenA213700Rows13248_13312 : List CellEndpoint := screenA213700Rows13248_13280++screenA213700Rows13280_13312
theorem screenA213700Block13248_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13248 screenA213700Boundary13312 screenA213700Rows13248_13312 :=
  screenA213700Block13248_13280.append screenA213700Block13280_13312

def screenA213700Rows13184_13312 : List CellEndpoint := screenA213700Rows13184_13248++screenA213700Rows13248_13312
theorem screenA213700Block13184_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13184 screenA213700Boundary13312 screenA213700Rows13184_13312 :=
  screenA213700Block13184_13248.append screenA213700Block13248_13312

def screenA213700Rows13056_13312 : List CellEndpoint := screenA213700Rows13056_13184++screenA213700Rows13184_13312
theorem screenA213700Block13056_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13056 screenA213700Boundary13312 screenA213700Rows13056_13312 :=
  screenA213700Block13056_13184.append screenA213700Block13184_13312

def screenA213700Rows12800_13312 : List CellEndpoint := screenA213700Rows12800_13056++screenA213700Rows13056_13312
theorem screenA213700Block12800_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12800 screenA213700Boundary13312 screenA213700Rows12800_13312 :=
  screenA213700Block12800_13056.append screenA213700Block13056_13312

end V8.RealModel.ScreenGrid
