import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows07168_07200 : List CellEndpoint := [
  ⟨3472786,3758063⟩,
  ⟨3472711,3757993⟩,
  ⟨3472636,3757923⟩,
  ⟨3472560,3757854⟩,
  ⟨3472485,3757784⟩,
  ⟨3472410,3757714⟩,
  ⟨3472334,3757644⟩,
  ⟨3472259,3757574⟩,
  ⟨3472184,3757505⟩,
  ⟨3472108,3757435⟩,
  ⟨3472033,3757365⟩,
  ⟨3471958,3757295⟩,
  ⟨3471882,3757226⟩,
  ⟨3471807,3757156⟩,
  ⟨3471732,3757086⟩,
  ⟨3471657,3757016⟩,
  ⟨3471581,3756947⟩,
  ⟨3471506,3756877⟩,
  ⟨3471431,3756807⟩,
  ⟨3471356,3756738⟩,
  ⟨3471281,3756668⟩,
  ⟨3471205,3756598⟩,
  ⟨3471130,3756529⟩,
  ⟨3471055,3756459⟩,
  ⟨3470980,3756389⟩,
  ⟨3470905,3756320⟩,
  ⟨3470830,3756250⟩,
  ⟨3470754,3756181⟩,
  ⟨3470679,3756111⟩,
  ⟨3470604,3756041⟩,
  ⟨3470529,3755972⟩,
  ⟨3470454,3755902⟩
]

theorem screenA109300Block07168_07200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary07200 screenA109300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7168 screenA109300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07200_07232 : List CellEndpoint := [
  ⟨3470379,3755833⟩,
  ⟨3470304,3755763⟩,
  ⟨3470229,3755694⟩,
  ⟨3470154,3755624⟩,
  ⟨3470078,3755555⟩,
  ⟨3470003,3755485⟩,
  ⟨3469928,3755416⟩,
  ⟨3469853,3755346⟩,
  ⟨3469778,3755277⟩,
  ⟨3469703,3755207⟩,
  ⟨3469628,3755138⟩,
  ⟨3469553,3755068⟩,
  ⟨3469478,3754999⟩,
  ⟨3469403,3754929⟩,
  ⟨3469328,3754860⟩,
  ⟨3469253,3754790⟩,
  ⟨3469178,3754721⟩,
  ⟨3469103,3754651⟩,
  ⟨3469029,3754582⟩,
  ⟨3468954,3754513⟩,
  ⟨3468879,3754443⟩,
  ⟨3468804,3754374⟩,
  ⟨3468729,3754304⟩,
  ⟨3468654,3754235⟩,
  ⟨3468579,3754166⟩,
  ⟨3468504,3754096⟩,
  ⟨3468429,3754027⟩,
  ⟨3468354,3753958⟩,
  ⟨3468280,3753888⟩,
  ⟨3468205,3753819⟩,
  ⟨3468130,3753750⟩,
  ⟨3468055,3753680⟩
]

theorem screenA109300Block07200_07232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07200 screenA109300Boundary07232 screenA109300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7200 screenA109300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07232_07264 : List CellEndpoint := [
  ⟨3467980,3753611⟩,
  ⟨3467905,3753542⟩,
  ⟨3467831,3753473⟩,
  ⟨3467756,3753403⟩,
  ⟨3467681,3753334⟩,
  ⟨3467606,3753265⟩,
  ⟨3467532,3753196⟩,
  ⟨3467457,3753126⟩,
  ⟨3467382,3753057⟩,
  ⟨3467307,3752988⟩,
  ⟨3467233,3752919⟩,
  ⟨3467158,3752850⟩,
  ⟨3467083,3752780⟩,
  ⟨3467008,3752711⟩,
  ⟨3466934,3752642⟩,
  ⟨3466859,3752573⟩,
  ⟨3466784,3752504⟩,
  ⟨3466710,3752435⟩,
  ⟨3466635,3752365⟩,
  ⟨3466560,3752296⟩,
  ⟨3466486,3752227⟩,
  ⟨3466411,3752158⟩,
  ⟨3466336,3752089⟩,
  ⟨3466262,3752020⟩,
  ⟨3466187,3751951⟩,
  ⟨3466113,3751882⟩,
  ⟨3466038,3751813⟩,
  ⟨3465963,3751743⟩,
  ⟨3465889,3751674⟩,
  ⟨3465814,3751605⟩,
  ⟨3465740,3751536⟩,
  ⟨3465665,3751467⟩
]

theorem screenA109300Block07232_07264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07232 screenA109300Boundary07264 screenA109300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7232 screenA109300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07264_07296 : List CellEndpoint := [
  ⟨3465591,3751398⟩,
  ⟨3465516,3751329⟩,
  ⟨3465442,3751260⟩,
  ⟨3465367,3751191⟩,
  ⟨3465292,3751122⟩,
  ⟨3465218,3751053⟩,
  ⟨3465143,3750984⟩,
  ⟨3465069,3750915⟩,
  ⟨3464995,3750846⟩,
  ⟨3464920,3750777⟩,
  ⟨3464846,3750709⟩,
  ⟨3464771,3750640⟩,
  ⟨3464697,3750571⟩,
  ⟨3464622,3750502⟩,
  ⟨3464548,3750433⟩,
  ⟨3464473,3750364⟩,
  ⟨3464399,3750295⟩,
  ⟨3464325,3750226⟩,
  ⟨3464250,3750157⟩,
  ⟨3464176,3750088⟩,
  ⟨3464101,3750020⟩,
  ⟨3464027,3749951⟩,
  ⟨3463953,3749882⟩,
  ⟨3463878,3749813⟩,
  ⟨3463804,3749744⟩,
  ⟨3463730,3749675⟩,
  ⟨3463655,3749607⟩,
  ⟨3463581,3749538⟩,
  ⟨3463507,3749469⟩,
  ⟨3463432,3749400⟩,
  ⟨3463358,3749331⟩,
  ⟨3463284,3749263⟩
]

theorem screenA109300Block07264_07296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07264 screenA109300Boundary07296 screenA109300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7264 screenA109300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07296_07328 : List CellEndpoint := [
  ⟨3463209,3749194⟩,
  ⟨3463135,3749125⟩,
  ⟨3463061,3749056⟩,
  ⟨3462987,3748988⟩,
  ⟨3462912,3748919⟩,
  ⟨3462838,3748850⟩,
  ⟨3462764,3748782⟩,
  ⟨3462690,3748713⟩,
  ⟨3462616,3748644⟩,
  ⟨3462541,3748575⟩,
  ⟨3462467,3748507⟩,
  ⟨3462393,3748438⟩,
  ⟨3462319,3748369⟩,
  ⟨3462245,3748301⟩,
  ⟨3462171,3748232⟩,
  ⟨3462096,3748164⟩,
  ⟨3462022,3748095⟩,
  ⟨3461948,3748026⟩,
  ⟨3461874,3747958⟩,
  ⟨3461800,3747889⟩,
  ⟨3461726,3747821⟩,
  ⟨3461652,3747752⟩,
  ⟨3461578,3747683⟩,
  ⟨3461503,3747615⟩,
  ⟨3461429,3747546⟩,
  ⟨3461355,3747478⟩,
  ⟨3461281,3747409⟩,
  ⟨3461207,3747341⟩,
  ⟨3461133,3747272⟩,
  ⟨3461059,3747204⟩,
  ⟨3460985,3747135⟩,
  ⟨3460911,3747067⟩
]

theorem screenA109300Block07296_07328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07296 screenA109300Boundary07328 screenA109300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7296 screenA109300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07328_07360 : List CellEndpoint := [
  ⟨3460837,3746998⟩,
  ⟨3460763,3746930⟩,
  ⟨3460689,3746861⟩,
  ⟨3460615,3746793⟩,
  ⟨3460541,3746724⟩,
  ⟨3460467,3746656⟩,
  ⟨3460393,3746587⟩,
  ⟨3460319,3746519⟩,
  ⟨3460245,3746450⟩,
  ⟨3460171,3746382⟩,
  ⟨3460098,3746314⟩,
  ⟨3460024,3746245⟩,
  ⟨3459950,3746177⟩,
  ⟨3459876,3746108⟩,
  ⟨3459802,3746040⟩,
  ⟨3459728,3745972⟩,
  ⟨3459654,3745903⟩,
  ⟨3459580,3745835⟩,
  ⟨3459506,3745767⟩,
  ⟨3459433,3745698⟩,
  ⟨3459359,3745630⟩,
  ⟨3459285,3745562⟩,
  ⟨3459211,3745493⟩,
  ⟨3459137,3745425⟩,
  ⟨3459064,3745357⟩,
  ⟨3458990,3745288⟩,
  ⟨3458916,3745220⟩,
  ⟨3458842,3745152⟩,
  ⟨3458768,3745084⟩,
  ⟨3458695,3745015⟩,
  ⟨3458621,3744947⟩,
  ⟨3458547,3744879⟩
]

theorem screenA109300Block07328_07360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07328 screenA109300Boundary07360 screenA109300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7328 screenA109300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07360_07392 : List CellEndpoint := [
  ⟨3458473,3744811⟩,
  ⟨3458400,3744742⟩,
  ⟨3458326,3744674⟩,
  ⟨3458252,3744606⟩,
  ⟨3458179,3744538⟩,
  ⟨3458105,3744470⟩,
  ⟨3458031,3744401⟩,
  ⟨3457957,3744333⟩,
  ⟨3457884,3744265⟩,
  ⟨3457810,3744197⟩,
  ⟨3457736,3744129⟩,
  ⟨3457663,3744061⟩,
  ⟨3457589,3743993⟩,
  ⟨3457515,3743924⟩,
  ⟨3457442,3743856⟩,
  ⟨3457368,3743788⟩,
  ⟨3457295,3743720⟩,
  ⟨3457221,3743652⟩,
  ⟨3457147,3743584⟩,
  ⟨3457074,3743516⟩,
  ⟨3457000,3743448⟩,
  ⟨3456927,3743380⟩,
  ⟨3456853,3743312⟩,
  ⟨3456780,3743244⟩,
  ⟨3456706,3743176⟩,
  ⟨3456633,3743108⟩,
  ⟨3456559,3743040⟩,
  ⟨3456485,3742972⟩,
  ⟨3456412,3742904⟩,
  ⟨3456338,3742836⟩,
  ⟨3456265,3742768⟩,
  ⟨3456191,3742700⟩
]

theorem screenA109300Block07360_07392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07360 screenA109300Boundary07392 screenA109300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7360 screenA109300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07392_07424 : List CellEndpoint := [
  ⟨3456118,3742632⟩,
  ⟨3456045,3742564⟩,
  ⟨3455971,3742496⟩,
  ⟨3455898,3742428⟩,
  ⟨3455824,3742360⟩,
  ⟨3455751,3742292⟩,
  ⟨3455677,3742224⟩,
  ⟨3455604,3742156⟩,
  ⟨3455530,3742088⟩,
  ⟨3455457,3742020⟩,
  ⟨3455384,3741952⟩,
  ⟨3455310,3741884⟩,
  ⟨3455237,3741817⟩,
  ⟨3455164,3741749⟩,
  ⟨3455090,3741681⟩,
  ⟨3455017,3741613⟩,
  ⟨3454943,3741545⟩,
  ⟨3454870,3741477⟩,
  ⟨3454797,3741410⟩,
  ⟨3454724,3741342⟩,
  ⟨3454650,3741274⟩,
  ⟨3454577,3741206⟩,
  ⟨3454504,3741138⟩,
  ⟨3454430,3741071⟩,
  ⟨3454357,3741003⟩,
  ⟨3454284,3740935⟩,
  ⟨3454211,3740867⟩,
  ⟨3454137,3740799⟩,
  ⟨3454064,3740732⟩,
  ⟨3453991,3740664⟩,
  ⟨3453918,3740596⟩,
  ⟨3453844,3740529⟩
]

theorem screenA109300Block07392_07424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07392 screenA109300Boundary07424 screenA109300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7392 screenA109300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07424_07456 : List CellEndpoint := [
  ⟨3453771,3740461⟩,
  ⟨3453698,3740393⟩,
  ⟨3453625,3740325⟩,
  ⟨3453552,3740258⟩,
  ⟨3453478,3740190⟩,
  ⟨3453405,3740122⟩,
  ⟨3453332,3740055⟩,
  ⟨3453259,3739987⟩,
  ⟨3453186,3739919⟩,
  ⟨3453113,3739852⟩,
  ⟨3453040,3739784⟩,
  ⟨3452966,3739717⟩,
  ⟨3452893,3739649⟩,
  ⟨3452820,3739581⟩,
  ⟨3452747,3739514⟩,
  ⟨3452674,3739446⟩,
  ⟨3452601,3739379⟩,
  ⟨3452528,3739311⟩,
  ⟨3452455,3739243⟩,
  ⟨3452382,3739176⟩,
  ⟨3452309,3739108⟩,
  ⟨3452236,3739041⟩,
  ⟨3452163,3738973⟩,
  ⟨3452090,3738906⟩,
  ⟨3452017,3738838⟩,
  ⟨3451944,3738771⟩,
  ⟨3451871,3738703⟩,
  ⟨3451798,3738636⟩,
  ⟨3451725,3738568⟩,
  ⟨3451652,3738501⟩,
  ⟨3451579,3738433⟩,
  ⟨3451506,3738366⟩
]

theorem screenA109300Block07424_07456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07424 screenA109300Boundary07456 screenA109300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7424 screenA109300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07456_07488 : List CellEndpoint := [
  ⟨3451433,3738298⟩,
  ⟨3451360,3738231⟩,
  ⟨3451287,3738163⟩,
  ⟨3451214,3738096⟩,
  ⟨3451141,3738029⟩,
  ⟨3451068,3737961⟩,
  ⟨3450995,3737894⟩,
  ⟨3450922,3737826⟩,
  ⟨3450849,3737759⟩,
  ⟨3450776,3737692⟩,
  ⟨3450704,3737624⟩,
  ⟨3450631,3737557⟩,
  ⟨3450558,3737489⟩,
  ⟨3450485,3737422⟩,
  ⟨3450412,3737355⟩,
  ⟨3450339,3737287⟩,
  ⟨3450266,3737220⟩,
  ⟨3450194,3737153⟩,
  ⟨3450121,3737085⟩,
  ⟨3450048,3737018⟩,
  ⟨3449975,3736951⟩,
  ⟨3449902,3736884⟩,
  ⟨3449830,3736816⟩,
  ⟨3449757,3736749⟩,
  ⟨3449684,3736682⟩,
  ⟨3449611,3736614⟩,
  ⟨3449539,3736547⟩,
  ⟨3449466,3736480⟩,
  ⟨3449393,3736413⟩,
  ⟨3449320,3736346⟩,
  ⟨3449248,3736278⟩,
  ⟨3449175,3736211⟩
]

theorem screenA109300Block07456_07488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07456 screenA109300Boundary07488 screenA109300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7456 screenA109300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07488_07520 : List CellEndpoint := [
  ⟨3449102,3736144⟩,
  ⟨3449030,3736077⟩,
  ⟨3448957,3736010⟩,
  ⟨3448884,3735942⟩,
  ⟨3448812,3735875⟩,
  ⟨3448739,3735808⟩,
  ⟨3448666,3735741⟩,
  ⟨3448594,3735674⟩,
  ⟨3448521,3735607⟩,
  ⟨3448448,3735539⟩,
  ⟨3448376,3735472⟩,
  ⟨3448303,3735405⟩,
  ⟨3448231,3735338⟩,
  ⟨3448158,3735271⟩,
  ⟨3448085,3735204⟩,
  ⟨3448013,3735137⟩,
  ⟨3447940,3735070⟩,
  ⟨3447868,3735003⟩,
  ⟨3447795,3734936⟩,
  ⟨3447723,3734869⟩,
  ⟨3447650,3734802⟩,
  ⟨3447578,3734734⟩,
  ⟨3447505,3734667⟩,
  ⟨3447433,3734600⟩,
  ⟨3447360,3734533⟩,
  ⟨3447288,3734466⟩,
  ⟨3447215,3734399⟩,
  ⟨3447143,3734332⟩,
  ⟨3447070,3734265⟩,
  ⟨3446998,3734198⟩,
  ⟨3446925,3734131⟩,
  ⟨3446853,3734065⟩
]

theorem screenA109300Block07488_07520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07488 screenA109300Boundary07520 screenA109300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7488 screenA109300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07520_07552 : List CellEndpoint := [
  ⟨3446780,3733998⟩,
  ⟨3446708,3733931⟩,
  ⟨3446635,3733864⟩,
  ⟨3446563,3733797⟩,
  ⟨3446491,3733730⟩,
  ⟨3446418,3733663⟩,
  ⟨3446346,3733596⟩,
  ⟨3446273,3733529⟩,
  ⟨3446201,3733462⟩,
  ⟨3446129,3733395⟩,
  ⟨3446056,3733329⟩,
  ⟨3445984,3733262⟩,
  ⟨3445912,3733195⟩,
  ⟨3445839,3733128⟩,
  ⟨3445767,3733061⟩,
  ⟨3445695,3732994⟩,
  ⟨3445622,3732927⟩,
  ⟨3445550,3732861⟩,
  ⟨3445478,3732794⟩,
  ⟨3445406,3732727⟩,
  ⟨3445333,3732660⟩,
  ⟨3445261,3732593⟩,
  ⟨3445189,3732527⟩,
  ⟨3445116,3732460⟩,
  ⟨3445044,3732393⟩,
  ⟨3444972,3732326⟩,
  ⟨3444900,3732260⟩,
  ⟨3444828,3732193⟩,
  ⟨3444755,3732126⟩,
  ⟨3444683,3732059⟩,
  ⟨3444611,3731993⟩,
  ⟨3444539,3731926⟩
]

theorem screenA109300Block07520_07552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07520 screenA109300Boundary07552 screenA109300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7520 screenA109300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07552_07584 : List CellEndpoint := [
  ⟨3444466,3731859⟩,
  ⟨3444394,3731793⟩,
  ⟨3444322,3731726⟩,
  ⟨3444250,3731659⟩,
  ⟨3444178,3731593⟩,
  ⟨3444106,3731526⟩,
  ⟨3444033,3731459⟩,
  ⟨3443961,3731393⟩,
  ⟨3443889,3731326⟩,
  ⟨3443817,3731259⟩,
  ⟨3443745,3731193⟩,
  ⟨3443673,3731126⟩,
  ⟨3443601,3731059⟩,
  ⟨3443529,3730993⟩,
  ⟨3443457,3730926⟩,
  ⟨3443384,3730860⟩,
  ⟨3443312,3730793⟩,
  ⟨3443240,3730727⟩,
  ⟨3443168,3730660⟩,
  ⟨3443096,3730593⟩,
  ⟨3443024,3730527⟩,
  ⟨3442952,3730460⟩,
  ⟨3442880,3730394⟩,
  ⟨3442808,3730327⟩,
  ⟨3442736,3730261⟩,
  ⟨3442664,3730194⟩,
  ⟨3442592,3730128⟩,
  ⟨3442520,3730061⟩,
  ⟨3442448,3729995⟩,
  ⟨3442376,3729928⟩,
  ⟨3442304,3729862⟩,
  ⟨3442232,3729795⟩
]

theorem screenA109300Block07552_07584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07552 screenA109300Boundary07584 screenA109300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7552 screenA109300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07584_07616 : List CellEndpoint := [
  ⟨3442160,3729729⟩,
  ⟨3442089,3729663⟩,
  ⟨3442017,3729596⟩,
  ⟨3441945,3729530⟩,
  ⟨3441873,3729463⟩,
  ⟨3441801,3729397⟩,
  ⟨3441729,3729330⟩,
  ⟨3441657,3729264⟩,
  ⟨3441585,3729198⟩,
  ⟨3441513,3729131⟩,
  ⟨3441442,3729065⟩,
  ⟨3441370,3728998⟩,
  ⟨3441298,3728932⟩,
  ⟨3441226,3728866⟩,
  ⟨3441154,3728799⟩,
  ⟨3441082,3728733⟩,
  ⟨3441011,3728667⟩,
  ⟨3440939,3728600⟩,
  ⟨3440867,3728534⟩,
  ⟨3440795,3728468⟩,
  ⟨3440723,3728402⟩,
  ⟨3440652,3728335⟩,
  ⟨3440580,3728269⟩,
  ⟨3440508,3728203⟩,
  ⟨3440436,3728136⟩,
  ⟨3440365,3728070⟩,
  ⟨3440293,3728004⟩,
  ⟨3440221,3727938⟩,
  ⟨3440150,3727871⟩,
  ⟨3440078,3727805⟩,
  ⟨3440006,3727739⟩,
  ⟨3439934,3727673⟩
]

theorem screenA109300Block07584_07616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07584 screenA109300Boundary07616 screenA109300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7584 screenA109300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07616_07648 : List CellEndpoint := [
  ⟨3439863,3727607⟩,
  ⟨3439791,3727540⟩,
  ⟨3439719,3727474⟩,
  ⟨3439648,3727408⟩,
  ⟨3439576,3727342⟩,
  ⟨3439504,3727276⟩,
  ⟨3439433,3727209⟩,
  ⟨3439361,3727143⟩,
  ⟨3439290,3727077⟩,
  ⟨3439218,3727011⟩,
  ⟨3439146,3726945⟩,
  ⟨3439075,3726879⟩,
  ⟨3439003,3726813⟩,
  ⟨3438932,3726747⟩,
  ⟨3438860,3726680⟩,
  ⟨3438788,3726614⟩,
  ⟨3438717,3726548⟩,
  ⟨3438645,3726482⟩,
  ⟨3438574,3726416⟩,
  ⟨3438502,3726350⟩,
  ⟨3438431,3726284⟩,
  ⟨3438359,3726218⟩,
  ⟨3438288,3726152⟩,
  ⟨3438216,3726086⟩,
  ⟨3438145,3726020⟩,
  ⟨3438073,3725954⟩,
  ⟨3438002,3725888⟩,
  ⟨3437930,3725822⟩,
  ⟨3437859,3725756⟩,
  ⟨3437787,3725690⟩,
  ⟨3437716,3725624⟩,
  ⟨3437644,3725558⟩
]

theorem screenA109300Block07616_07648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07616 screenA109300Boundary07648 screenA109300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7616 screenA109300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07648_07680 : List CellEndpoint := [
  ⟨3437573,3725492⟩,
  ⟨3437501,3725426⟩,
  ⟨3437430,3725360⟩,
  ⟨3437359,3725294⟩,
  ⟨3437287,3725228⟩,
  ⟨3437216,3725162⟩,
  ⟨3437144,3725096⟩,
  ⟨3437073,3725030⟩,
  ⟨3437002,3724964⟩,
  ⟨3436930,3724899⟩,
  ⟨3436859,3724833⟩,
  ⟨3436787,3724767⟩,
  ⟨3436716,3724701⟩,
  ⟨3436645,3724635⟩,
  ⟨3436573,3724569⟩,
  ⟨3436502,3724503⟩,
  ⟨3436431,3724438⟩,
  ⟨3436359,3724372⟩,
  ⟨3436288,3724306⟩,
  ⟨3436217,3724240⟩,
  ⟨3436146,3724174⟩,
  ⟨3436074,3724108⟩,
  ⟨3436003,3724043⟩,
  ⟨3435932,3723977⟩,
  ⟨3435860,3723911⟩,
  ⟨3435789,3723845⟩,
  ⟨3435718,3723779⟩,
  ⟨3435647,3723714⟩,
  ⟨3435575,3723648⟩,
  ⟨3435504,3723582⟩,
  ⟨3435433,3723516⟩,
  ⟨3435362,3723451⟩
]

theorem screenA109300Block07648_07680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07648 screenA109300Boundary07680 screenA109300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 7648 screenA109300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows07168_07232 : List CellEndpoint := screenA109300Rows07168_07200++screenA109300Rows07200_07232
theorem screenA109300Block07168_07232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary07232 screenA109300Rows07168_07232 :=
  screenA109300Block07168_07200.append screenA109300Block07200_07232

def screenA109300Rows07232_07296 : List CellEndpoint := screenA109300Rows07232_07264++screenA109300Rows07264_07296
theorem screenA109300Block07232_07296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07232 screenA109300Boundary07296 screenA109300Rows07232_07296 :=
  screenA109300Block07232_07264.append screenA109300Block07264_07296

def screenA109300Rows07168_07296 : List CellEndpoint := screenA109300Rows07168_07232++screenA109300Rows07232_07296
theorem screenA109300Block07168_07296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary07296 screenA109300Rows07168_07296 :=
  screenA109300Block07168_07232.append screenA109300Block07232_07296

def screenA109300Rows07296_07360 : List CellEndpoint := screenA109300Rows07296_07328++screenA109300Rows07328_07360
theorem screenA109300Block07296_07360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07296 screenA109300Boundary07360 screenA109300Rows07296_07360 :=
  screenA109300Block07296_07328.append screenA109300Block07328_07360

def screenA109300Rows07360_07424 : List CellEndpoint := screenA109300Rows07360_07392++screenA109300Rows07392_07424
theorem screenA109300Block07360_07424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07360 screenA109300Boundary07424 screenA109300Rows07360_07424 :=
  screenA109300Block07360_07392.append screenA109300Block07392_07424

def screenA109300Rows07296_07424 : List CellEndpoint := screenA109300Rows07296_07360++screenA109300Rows07360_07424
theorem screenA109300Block07296_07424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07296 screenA109300Boundary07424 screenA109300Rows07296_07424 :=
  screenA109300Block07296_07360.append screenA109300Block07360_07424

def screenA109300Rows07168_07424 : List CellEndpoint := screenA109300Rows07168_07296++screenA109300Rows07296_07424
theorem screenA109300Block07168_07424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary07424 screenA109300Rows07168_07424 :=
  screenA109300Block07168_07296.append screenA109300Block07296_07424

def screenA109300Rows07424_07488 : List CellEndpoint := screenA109300Rows07424_07456++screenA109300Rows07456_07488
theorem screenA109300Block07424_07488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07424 screenA109300Boundary07488 screenA109300Rows07424_07488 :=
  screenA109300Block07424_07456.append screenA109300Block07456_07488

def screenA109300Rows07488_07552 : List CellEndpoint := screenA109300Rows07488_07520++screenA109300Rows07520_07552
theorem screenA109300Block07488_07552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07488 screenA109300Boundary07552 screenA109300Rows07488_07552 :=
  screenA109300Block07488_07520.append screenA109300Block07520_07552

def screenA109300Rows07424_07552 : List CellEndpoint := screenA109300Rows07424_07488++screenA109300Rows07488_07552
theorem screenA109300Block07424_07552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07424 screenA109300Boundary07552 screenA109300Rows07424_07552 :=
  screenA109300Block07424_07488.append screenA109300Block07488_07552

def screenA109300Rows07552_07616 : List CellEndpoint := screenA109300Rows07552_07584++screenA109300Rows07584_07616
theorem screenA109300Block07552_07616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07552 screenA109300Boundary07616 screenA109300Rows07552_07616 :=
  screenA109300Block07552_07584.append screenA109300Block07584_07616

def screenA109300Rows07616_07680 : List CellEndpoint := screenA109300Rows07616_07648++screenA109300Rows07648_07680
theorem screenA109300Block07616_07680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07616 screenA109300Boundary07680 screenA109300Rows07616_07680 :=
  screenA109300Block07616_07648.append screenA109300Block07648_07680

def screenA109300Rows07552_07680 : List CellEndpoint := screenA109300Rows07552_07616++screenA109300Rows07616_07680
theorem screenA109300Block07552_07680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07552 screenA109300Boundary07680 screenA109300Rows07552_07680 :=
  screenA109300Block07552_07616.append screenA109300Block07616_07680

def screenA109300Rows07424_07680 : List CellEndpoint := screenA109300Rows07424_07552++screenA109300Rows07552_07680
theorem screenA109300Block07424_07680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07424 screenA109300Boundary07680 screenA109300Rows07424_07680 :=
  screenA109300Block07424_07552.append screenA109300Block07552_07680

def screenA109300Rows07168_07680 : List CellEndpoint := screenA109300Rows07168_07424++screenA109300Rows07424_07680
theorem screenA109300Block07168_07680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary07680 screenA109300Rows07168_07680 :=
  screenA109300Block07168_07424.append screenA109300Block07424_07680

end V8.RealModel.ScreenGrid
