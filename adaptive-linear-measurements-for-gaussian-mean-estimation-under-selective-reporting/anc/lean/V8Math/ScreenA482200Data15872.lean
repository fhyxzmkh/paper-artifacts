import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows15872_15904 : List CellEndpoint := [
  ⟨3459419,3753515⟩,
  ⟨3459383,3753483⟩,
  ⟨3459347,3753452⟩,
  ⟨3459312,3753420⟩,
  ⟨3459276,3753389⟩,
  ⟨3459240,3753357⟩,
  ⟨3459205,3753326⟩,
  ⟨3459169,3753294⟩,
  ⟨3459133,3753262⟩,
  ⟨3459098,3753231⟩,
  ⟨3459062,3753199⟩,
  ⟨3459026,3753168⟩,
  ⟨3458991,3753136⟩,
  ⟨3458955,3753105⟩,
  ⟨3458919,3753073⟩,
  ⟨3458884,3753042⟩,
  ⟨3458848,3753010⟩,
  ⟨3458812,3752978⟩,
  ⟨3458777,3752947⟩,
  ⟨3458741,3752915⟩,
  ⟨3458705,3752884⟩,
  ⟨3458670,3752852⟩,
  ⟨3458634,3752821⟩,
  ⟨3458599,3752789⟩,
  ⟨3458563,3752758⟩,
  ⟨3458527,3752726⟩,
  ⟨3458492,3752695⟩,
  ⟨3458456,3752663⟩,
  ⟨3458420,3752632⟩,
  ⟨3458385,3752600⟩,
  ⟨3458349,3752569⟩,
  ⟨3458314,3752537⟩
]

theorem screenA482200Block15872_15904 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15872 screenA482200Boundary15904 screenA482200Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15872 screenA482200Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15904_15936 : List CellEndpoint := [
  ⟨3458278,3752506⟩,
  ⟨3458242,3752474⟩,
  ⟨3458207,3752442⟩,
  ⟨3458171,3752411⟩,
  ⟨3458135,3752379⟩,
  ⟨3458100,3752348⟩,
  ⟨3458064,3752316⟩,
  ⟨3458029,3752285⟩,
  ⟨3457993,3752253⟩,
  ⟨3457957,3752222⟩,
  ⟨3457922,3752190⟩,
  ⟨3457886,3752159⟩,
  ⟨3457851,3752127⟩,
  ⟨3457815,3752096⟩,
  ⟨3457779,3752064⟩,
  ⟨3457744,3752033⟩,
  ⟨3457708,3752001⟩,
  ⟨3457673,3751970⟩,
  ⟨3457637,3751939⟩,
  ⟨3457601,3751907⟩,
  ⟨3457566,3751876⟩,
  ⟨3457530,3751844⟩,
  ⟨3457495,3751813⟩,
  ⟨3457459,3751781⟩,
  ⟨3457424,3751750⟩,
  ⟨3457388,3751718⟩,
  ⟨3457352,3751687⟩,
  ⟨3457317,3751655⟩,
  ⟨3457281,3751624⟩,
  ⟨3457246,3751592⟩,
  ⟨3457210,3751561⟩,
  ⟨3457175,3751529⟩
]

theorem screenA482200Block15904_15936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15904 screenA482200Boundary15936 screenA482200Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15904 screenA482200Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15936_15968 : List CellEndpoint := [
  ⟨3457139,3751498⟩,
  ⟨3457103,3751466⟩,
  ⟨3457068,3751435⟩,
  ⟨3457032,3751404⟩,
  ⟨3456997,3751372⟩,
  ⟨3456961,3751341⟩,
  ⟨3456926,3751309⟩,
  ⟨3456890,3751278⟩,
  ⟨3456854,3751246⟩,
  ⟨3456819,3751215⟩,
  ⟨3456783,3751183⟩,
  ⟨3456748,3751152⟩,
  ⟨3456712,3751121⟩,
  ⟨3456677,3751089⟩,
  ⟨3456641,3751058⟩,
  ⟨3456606,3751026⟩,
  ⟨3456570,3750995⟩,
  ⟨3456535,3750963⟩,
  ⟨3456499,3750932⟩,
  ⟨3456464,3750900⟩,
  ⟨3456428,3750869⟩,
  ⟨3456393,3750838⟩,
  ⟨3456357,3750806⟩,
  ⟨3456321,3750775⟩,
  ⟨3456286,3750743⟩,
  ⟨3456250,3750712⟩,
  ⟨3456215,3750681⟩,
  ⟨3456179,3750649⟩,
  ⟨3456144,3750618⟩,
  ⟨3456108,3750586⟩,
  ⟨3456073,3750555⟩,
  ⟨3456037,3750523⟩
]

theorem screenA482200Block15936_15968 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15936 screenA482200Boundary15968 screenA482200Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15936 screenA482200Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15968_16000 : List CellEndpoint := [
  ⟨3456002,3750492⟩,
  ⟨3455966,3750461⟩,
  ⟨3455931,3750429⟩,
  ⟨3455895,3750398⟩,
  ⟨3455860,3750366⟩,
  ⟨3455824,3750335⟩,
  ⟨3455789,3750304⟩,
  ⟨3455753,3750272⟩,
  ⟨3455718,3750241⟩,
  ⟨3455682,3750210⟩,
  ⟨3455647,3750178⟩,
  ⟨3455611,3750147⟩,
  ⟨3455576,3750115⟩,
  ⟨3455540,3750084⟩,
  ⟨3455505,3750053⟩,
  ⟨3455469,3750021⟩,
  ⟨3455434,3749990⟩,
  ⟨3455398,3749958⟩,
  ⟨3455363,3749927⟩,
  ⟨3455327,3749896⟩,
  ⟨3455292,3749864⟩,
  ⟨3455256,3749833⟩,
  ⟨3455221,3749802⟩,
  ⟨3455185,3749770⟩,
  ⟨3455150,3749739⟩,
  ⟨3455114,3749708⟩,
  ⟨3455079,3749676⟩,
  ⟨3455044,3749645⟩,
  ⟨3455008,3749613⟩,
  ⟨3454973,3749582⟩,
  ⟨3454937,3749551⟩,
  ⟨3454902,3749519⟩
]

theorem screenA482200Block15968_16000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15968 screenA482200Boundary16000 screenA482200Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15968 screenA482200Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16000_16032 : List CellEndpoint := [
  ⟨3454866,3749488⟩,
  ⟨3454831,3749457⟩,
  ⟨3454795,3749425⟩,
  ⟨3454760,3749394⟩,
  ⟨3454724,3749363⟩,
  ⟨3454689,3749331⟩,
  ⟨3454653,3749300⟩,
  ⟨3454618,3749269⟩,
  ⟨3454583,3749237⟩,
  ⟨3454547,3749206⟩,
  ⟨3454512,3749175⟩,
  ⟨3454476,3749143⟩,
  ⟨3454441,3749112⟩,
  ⟨3454405,3749081⟩,
  ⟨3454370,3749049⟩,
  ⟨3454335,3749018⟩,
  ⟨3454299,3748987⟩,
  ⟨3454264,3748955⟩,
  ⟨3454228,3748924⟩,
  ⟨3454193,3748893⟩,
  ⟨3454157,3748861⟩,
  ⟨3454122,3748830⟩,
  ⟨3454087,3748799⟩,
  ⟨3454051,3748767⟩,
  ⟨3454016,3748736⟩,
  ⟨3453980,3748705⟩,
  ⟨3453945,3748674⟩,
  ⟨3453909,3748642⟩,
  ⟨3453874,3748611⟩,
  ⟨3453839,3748580⟩,
  ⟨3453803,3748548⟩,
  ⟨3453768,3748517⟩
]

theorem screenA482200Block16000_16032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16000 screenA482200Boundary16032 screenA482200Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16000 screenA482200Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16032_16064 : List CellEndpoint := [
  ⟨3453732,3748486⟩,
  ⟨3453697,3748454⟩,
  ⟨3453662,3748423⟩,
  ⟨3453626,3748392⟩,
  ⟨3453591,3748361⟩,
  ⟨3453555,3748329⟩,
  ⟨3453520,3748298⟩,
  ⟨3453485,3748267⟩,
  ⟨3453449,3748235⟩,
  ⟨3453414,3748204⟩,
  ⟨3453378,3748173⟩,
  ⟨3453343,3748142⟩,
  ⟨3453308,3748110⟩,
  ⟨3453272,3748079⟩,
  ⟨3453237,3748048⟩,
  ⟨3453202,3748017⟩,
  ⟨3453166,3747985⟩,
  ⟨3453131,3747954⟩,
  ⟨3453095,3747923⟩,
  ⟨3453060,3747891⟩,
  ⟨3453025,3747860⟩,
  ⟨3452989,3747829⟩,
  ⟨3452954,3747798⟩,
  ⟨3452919,3747766⟩,
  ⟨3452883,3747735⟩,
  ⟨3452848,3747704⟩,
  ⟨3452813,3747673⟩,
  ⟨3452777,3747641⟩,
  ⟨3452742,3747610⟩,
  ⟨3452706,3747579⟩,
  ⟨3452671,3747548⟩,
  ⟨3452636,3747516⟩
]

theorem screenA482200Block16032_16064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16032 screenA482200Boundary16064 screenA482200Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16032 screenA482200Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16064_16096 : List CellEndpoint := [
  ⟨3452600,3747485⟩,
  ⟨3452565,3747454⟩,
  ⟨3452530,3747423⟩,
  ⟨3452494,3747392⟩,
  ⟨3452459,3747360⟩,
  ⟨3452424,3747329⟩,
  ⟨3452388,3747298⟩,
  ⟨3452353,3747267⟩,
  ⟨3452318,3747235⟩,
  ⟨3452282,3747204⟩,
  ⟨3452247,3747173⟩,
  ⟨3452212,3747142⟩,
  ⟨3452176,3747110⟩,
  ⟨3452141,3747079⟩,
  ⟨3452106,3747048⟩,
  ⟨3452070,3747017⟩,
  ⟨3452035,3746986⟩,
  ⟨3452000,3746954⟩,
  ⟨3451964,3746923⟩,
  ⟨3451929,3746892⟩,
  ⟨3451894,3746861⟩,
  ⟨3451858,3746830⟩,
  ⟨3451823,3746798⟩,
  ⟨3451788,3746767⟩,
  ⟨3451753,3746736⟩,
  ⟨3451717,3746705⟩,
  ⟨3451682,3746674⟩,
  ⟨3451647,3746642⟩,
  ⟨3451611,3746611⟩,
  ⟨3451576,3746580⟩,
  ⟨3451541,3746549⟩,
  ⟨3451505,3746518⟩
]

theorem screenA482200Block16064_16096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16064 screenA482200Boundary16096 screenA482200Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16064 screenA482200Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16096_16128 : List CellEndpoint := [
  ⟨3451470,3746486⟩,
  ⟨3451435,3746455⟩,
  ⟨3451400,3746424⟩,
  ⟨3451364,3746393⟩,
  ⟨3451329,3746362⟩,
  ⟨3451294,3746331⟩,
  ⟨3451258,3746299⟩,
  ⟨3451223,3746268⟩,
  ⟨3451188,3746237⟩,
  ⟨3451153,3746206⟩,
  ⟨3451117,3746175⟩,
  ⟨3451082,3746144⟩,
  ⟨3451047,3746112⟩,
  ⟨3451011,3746081⟩,
  ⟨3450976,3746050⟩,
  ⟨3450941,3746019⟩,
  ⟨3450906,3745988⟩,
  ⟨3450870,3745957⟩,
  ⟨3450835,3745925⟩,
  ⟨3450800,3745894⟩,
  ⟨3450765,3745863⟩,
  ⟨3450729,3745832⟩,
  ⟨3450694,3745801⟩,
  ⟨3450659,3745770⟩,
  ⟨3450624,3745739⟩,
  ⟨3450588,3745707⟩,
  ⟨3450553,3745676⟩,
  ⟨3450518,3745645⟩,
  ⟨3450483,3745614⟩,
  ⟨3450447,3745583⟩,
  ⟨3450412,3745552⟩,
  ⟨3450377,3745521⟩
]

theorem screenA482200Block16096_16128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16096 screenA482200Boundary16128 screenA482200Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16096 screenA482200Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16128_16160 : List CellEndpoint := [
  ⟨3450342,3745489⟩,
  ⟨3450306,3745458⟩,
  ⟨3450271,3745427⟩,
  ⟨3450236,3745396⟩,
  ⟨3450201,3745365⟩,
  ⟨3450165,3745334⟩,
  ⟨3450130,3745303⟩,
  ⟨3450095,3745272⟩,
  ⟨3450060,3745240⟩,
  ⟨3450024,3745209⟩,
  ⟨3449989,3745178⟩,
  ⟨3449954,3745147⟩,
  ⟨3449919,3745116⟩,
  ⟨3449884,3745085⟩,
  ⟨3449848,3745054⟩,
  ⟨3449813,3745023⟩,
  ⟨3449778,3744992⟩,
  ⟨3449743,3744960⟩,
  ⟨3449707,3744929⟩,
  ⟨3449672,3744898⟩,
  ⟨3449637,3744867⟩,
  ⟨3449602,3744836⟩,
  ⟨3449567,3744805⟩,
  ⟨3449531,3744774⟩,
  ⟨3449496,3744743⟩,
  ⟨3449461,3744712⟩,
  ⟨3449426,3744681⟩,
  ⟨3449391,3744650⟩,
  ⟨3449355,3744618⟩,
  ⟨3449320,3744587⟩,
  ⟨3449285,3744556⟩,
  ⟨3449250,3744525⟩
]

theorem screenA482200Block16128_16160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16128 screenA482200Boundary16160 screenA482200Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16128 screenA482200Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16160_16192 : List CellEndpoint := [
  ⟨3449215,3744494⟩,
  ⟨3449179,3744463⟩,
  ⟨3449144,3744432⟩,
  ⟨3449109,3744401⟩,
  ⟨3449074,3744370⟩,
  ⟨3449039,3744339⟩,
  ⟨3449003,3744308⟩,
  ⟨3448968,3744277⟩,
  ⟨3448933,3744246⟩,
  ⟨3448898,3744215⟩,
  ⟨3448863,3744183⟩,
  ⟨3448828,3744152⟩,
  ⟨3448792,3744121⟩,
  ⟨3448757,3744090⟩,
  ⟨3448722,3744059⟩,
  ⟨3448687,3744028⟩,
  ⟨3448652,3743997⟩,
  ⟨3448617,3743966⟩,
  ⟨3448581,3743935⟩,
  ⟨3448546,3743904⟩,
  ⟨3448511,3743873⟩,
  ⟨3448476,3743842⟩,
  ⟨3448441,3743811⟩,
  ⟨3448406,3743780⟩,
  ⟨3448370,3743749⟩,
  ⟨3448335,3743718⟩,
  ⟨3448300,3743687⟩,
  ⟨3448265,3743656⟩,
  ⟨3448230,3743625⟩,
  ⟨3448195,3743594⟩,
  ⟨3448160,3743563⟩,
  ⟨3448125,3743532⟩
]

theorem screenA482200Block16160_16192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16160 screenA482200Boundary16192 screenA482200Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16160 screenA482200Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16192_16224 : List CellEndpoint := [
  ⟨3448089,3743501⟩,
  ⟨3448054,3743470⟩,
  ⟨3448019,3743439⟩,
  ⟨3447984,3743408⟩,
  ⟨3447949,3743377⟩,
  ⟨3447914,3743346⟩,
  ⟨3447879,3743314⟩,
  ⟨3447843,3743283⟩,
  ⟨3447808,3743252⟩,
  ⟨3447773,3743221⟩,
  ⟨3447738,3743190⟩,
  ⟨3447703,3743159⟩,
  ⟨3447668,3743128⟩,
  ⟨3447633,3743097⟩,
  ⟨3447598,3743066⟩,
  ⟨3447563,3743035⟩,
  ⟨3447527,3743004⟩,
  ⟨3447492,3742973⟩,
  ⟨3447457,3742942⟩,
  ⟨3447422,3742911⟩,
  ⟨3447387,3742881⟩,
  ⟨3447352,3742850⟩,
  ⟨3447317,3742819⟩,
  ⟨3447282,3742788⟩,
  ⟨3447247,3742757⟩,
  ⟨3447212,3742726⟩,
  ⟨3447176,3742695⟩,
  ⟨3447141,3742664⟩,
  ⟨3447106,3742633⟩,
  ⟨3447071,3742602⟩,
  ⟨3447036,3742571⟩,
  ⟨3447001,3742540⟩
]

theorem screenA482200Block16192_16224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16192 screenA482200Boundary16224 screenA482200Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16192 screenA482200Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16224_16256 : List CellEndpoint := [
  ⟨3446966,3742509⟩,
  ⟨3446931,3742478⟩,
  ⟨3446896,3742447⟩,
  ⟨3446861,3742416⟩,
  ⟨3446826,3742385⟩,
  ⟨3446791,3742354⟩,
  ⟨3446755,3742323⟩,
  ⟨3446720,3742292⟩,
  ⟨3446685,3742261⟩,
  ⟨3446650,3742230⟩,
  ⟨3446615,3742199⟩,
  ⟨3446580,3742168⟩,
  ⟨3446545,3742137⟩,
  ⟨3446510,3742106⟩,
  ⟨3446475,3742075⟩,
  ⟨3446440,3742044⟩,
  ⟨3446405,3742014⟩,
  ⟨3446370,3741983⟩,
  ⟨3446335,3741952⟩,
  ⟨3446300,3741921⟩,
  ⟨3446265,3741890⟩,
  ⟨3446230,3741859⟩,
  ⟨3446195,3741828⟩,
  ⟨3446160,3741797⟩,
  ⟨3446125,3741766⟩,
  ⟨3446089,3741735⟩,
  ⟨3446054,3741704⟩,
  ⟨3446019,3741673⟩,
  ⟨3445984,3741642⟩,
  ⟨3445949,3741611⟩,
  ⟨3445914,3741581⟩,
  ⟨3445879,3741550⟩
]

theorem screenA482200Block16224_16256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16224 screenA482200Boundary16256 screenA482200Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16224 screenA482200Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16256_16288 : List CellEndpoint := [
  ⟨3445844,3741519⟩,
  ⟨3445809,3741488⟩,
  ⟨3445774,3741457⟩,
  ⟨3445739,3741426⟩,
  ⟨3445704,3741395⟩,
  ⟨3445669,3741364⟩,
  ⟨3445634,3741333⟩,
  ⟨3445599,3741302⟩,
  ⟨3445564,3741271⟩,
  ⟨3445529,3741241⟩,
  ⟨3445494,3741210⟩,
  ⟨3445459,3741179⟩,
  ⟨3445424,3741148⟩,
  ⟨3445389,3741117⟩,
  ⟨3445354,3741086⟩,
  ⟨3445319,3741055⟩,
  ⟨3445284,3741024⟩,
  ⟨3445249,3740993⟩,
  ⟨3445214,3740962⟩,
  ⟨3445179,3740932⟩,
  ⟨3445144,3740901⟩,
  ⟨3445109,3740870⟩,
  ⟨3445074,3740839⟩,
  ⟨3445039,3740808⟩,
  ⟨3445004,3740777⟩,
  ⟨3444969,3740746⟩,
  ⟨3444934,3740715⟩,
  ⟨3444899,3740685⟩,
  ⟨3444864,3740654⟩,
  ⟨3444829,3740623⟩,
  ⟨3444794,3740592⟩,
  ⟨3444759,3740561⟩
]

theorem screenA482200Block16256_16288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16256 screenA482200Boundary16288 screenA482200Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16256 screenA482200Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16288_16320 : List CellEndpoint := [
  ⟨3444724,3740530⟩,
  ⟨3444689,3740499⟩,
  ⟨3444654,3740469⟩,
  ⟨3444619,3740438⟩,
  ⟨3444584,3740407⟩,
  ⟨3444549,3740376⟩,
  ⟨3444514,3740345⟩,
  ⟨3444479,3740314⟩,
  ⟨3444444,3740283⟩,
  ⟨3444409,3740253⟩,
  ⟨3444374,3740222⟩,
  ⟨3444339,3740191⟩,
  ⟨3444305,3740160⟩,
  ⟨3444270,3740129⟩,
  ⟨3444235,3740098⟩,
  ⟨3444200,3740068⟩,
  ⟨3444165,3740037⟩,
  ⟨3444130,3740006⟩,
  ⟨3444095,3739975⟩,
  ⟨3444060,3739944⟩,
  ⟨3444025,3739913⟩,
  ⟨3443990,3739883⟩,
  ⟨3443955,3739852⟩,
  ⟨3443920,3739821⟩,
  ⟨3443885,3739790⟩,
  ⟨3443850,3739759⟩,
  ⟨3443815,3739728⟩,
  ⟨3443780,3739698⟩,
  ⟨3443745,3739667⟩,
  ⟨3443710,3739636⟩,
  ⟨3443675,3739605⟩,
  ⟨3443641,3739574⟩
]

theorem screenA482200Block16288_16320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16288 screenA482200Boundary16320 screenA482200Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16288 screenA482200Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16320_16352 : List CellEndpoint := [
  ⟨3443606,3739544⟩,
  ⟨3443571,3739513⟩,
  ⟨3443536,3739482⟩,
  ⟨3443501,3739451⟩,
  ⟨3443466,3739420⟩,
  ⟨3443431,3739390⟩,
  ⟨3443396,3739359⟩,
  ⟨3443361,3739328⟩,
  ⟨3443326,3739297⟩,
  ⟨3443291,3739266⟩,
  ⟨3443256,3739236⟩,
  ⟨3443222,3739205⟩,
  ⟨3443187,3739174⟩,
  ⟨3443152,3739143⟩,
  ⟨3443117,3739112⟩,
  ⟨3443082,3739082⟩,
  ⟨3443047,3739051⟩,
  ⟨3443012,3739020⟩,
  ⟨3442977,3738989⟩,
  ⟨3442942,3738959⟩,
  ⟨3442907,3738928⟩,
  ⟨3442873,3738897⟩,
  ⟨3442838,3738866⟩,
  ⟨3442803,3738835⟩,
  ⟨3442768,3738805⟩,
  ⟨3442733,3738774⟩,
  ⟨3442698,3738743⟩,
  ⟨3442663,3738712⟩,
  ⟨3442628,3738682⟩,
  ⟨3442593,3738651⟩,
  ⟨3442559,3738620⟩,
  ⟨3442524,3738589⟩
]

theorem screenA482200Block16320_16352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16320 screenA482200Boundary16352 screenA482200Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16320 screenA482200Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows16352_16384 : List CellEndpoint := [
  ⟨3442489,3738559⟩,
  ⟨3442454,3738528⟩,
  ⟨3442419,3738497⟩,
  ⟨3442384,3738466⟩,
  ⟨3442349,3738436⟩,
  ⟨3442314,3738405⟩,
  ⟨3442280,3738374⟩,
  ⟨3442245,3738343⟩,
  ⟨3442210,3738313⟩,
  ⟨3442175,3738282⟩,
  ⟨3442140,3738251⟩,
  ⟨3442105,3738220⟩,
  ⟨3442070,3738190⟩,
  ⟨3442036,3738159⟩,
  ⟨3442001,3738128⟩,
  ⟨3441966,3738097⟩,
  ⟨3441931,3738067⟩,
  ⟨3441896,3738036⟩,
  ⟨3441861,3738005⟩,
  ⟨3441827,3737975⟩,
  ⟨3441792,3737944⟩,
  ⟨3441757,3737913⟩,
  ⟨3441722,3737882⟩,
  ⟨3441687,3737852⟩,
  ⟨3441652,3737821⟩,
  ⟨3441618,3737790⟩,
  ⟨3441583,3737760⟩,
  ⟨3441548,3737729⟩,
  ⟨3441513,3737698⟩,
  ⟨3441478,3737667⟩,
  ⟨3441443,3737637⟩,
  ⟨3441409,3737606⟩
]

theorem screenA482200Block16352_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16352 screenA482200Boundary16384 screenA482200Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 16352 screenA482200Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15872_15936 : List CellEndpoint := screenA482200Rows15872_15904++screenA482200Rows15904_15936
theorem screenA482200Block15872_15936 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15872 screenA482200Boundary15936 screenA482200Rows15872_15936 :=
  screenA482200Block15872_15904.append screenA482200Block15904_15936

def screenA482200Rows15936_16000 : List CellEndpoint := screenA482200Rows15936_15968++screenA482200Rows15968_16000
theorem screenA482200Block15936_16000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15936 screenA482200Boundary16000 screenA482200Rows15936_16000 :=
  screenA482200Block15936_15968.append screenA482200Block15968_16000

def screenA482200Rows15872_16000 : List CellEndpoint := screenA482200Rows15872_15936++screenA482200Rows15936_16000
theorem screenA482200Block15872_16000 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15872 screenA482200Boundary16000 screenA482200Rows15872_16000 :=
  screenA482200Block15872_15936.append screenA482200Block15936_16000

def screenA482200Rows16000_16064 : List CellEndpoint := screenA482200Rows16000_16032++screenA482200Rows16032_16064
theorem screenA482200Block16000_16064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16000 screenA482200Boundary16064 screenA482200Rows16000_16064 :=
  screenA482200Block16000_16032.append screenA482200Block16032_16064

def screenA482200Rows16064_16128 : List CellEndpoint := screenA482200Rows16064_16096++screenA482200Rows16096_16128
theorem screenA482200Block16064_16128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16064 screenA482200Boundary16128 screenA482200Rows16064_16128 :=
  screenA482200Block16064_16096.append screenA482200Block16096_16128

def screenA482200Rows16000_16128 : List CellEndpoint := screenA482200Rows16000_16064++screenA482200Rows16064_16128
theorem screenA482200Block16000_16128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16000 screenA482200Boundary16128 screenA482200Rows16000_16128 :=
  screenA482200Block16000_16064.append screenA482200Block16064_16128

def screenA482200Rows15872_16128 : List CellEndpoint := screenA482200Rows15872_16000++screenA482200Rows16000_16128
theorem screenA482200Block15872_16128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15872 screenA482200Boundary16128 screenA482200Rows15872_16128 :=
  screenA482200Block15872_16000.append screenA482200Block16000_16128

def screenA482200Rows16128_16192 : List CellEndpoint := screenA482200Rows16128_16160++screenA482200Rows16160_16192
theorem screenA482200Block16128_16192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16128 screenA482200Boundary16192 screenA482200Rows16128_16192 :=
  screenA482200Block16128_16160.append screenA482200Block16160_16192

def screenA482200Rows16192_16256 : List CellEndpoint := screenA482200Rows16192_16224++screenA482200Rows16224_16256
theorem screenA482200Block16192_16256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16192 screenA482200Boundary16256 screenA482200Rows16192_16256 :=
  screenA482200Block16192_16224.append screenA482200Block16224_16256

def screenA482200Rows16128_16256 : List CellEndpoint := screenA482200Rows16128_16192++screenA482200Rows16192_16256
theorem screenA482200Block16128_16256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16128 screenA482200Boundary16256 screenA482200Rows16128_16256 :=
  screenA482200Block16128_16192.append screenA482200Block16192_16256

def screenA482200Rows16256_16320 : List CellEndpoint := screenA482200Rows16256_16288++screenA482200Rows16288_16320
theorem screenA482200Block16256_16320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16256 screenA482200Boundary16320 screenA482200Rows16256_16320 :=
  screenA482200Block16256_16288.append screenA482200Block16288_16320

def screenA482200Rows16320_16384 : List CellEndpoint := screenA482200Rows16320_16352++screenA482200Rows16352_16384
theorem screenA482200Block16320_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16320 screenA482200Boundary16384 screenA482200Rows16320_16384 :=
  screenA482200Block16320_16352.append screenA482200Block16352_16384

def screenA482200Rows16256_16384 : List CellEndpoint := screenA482200Rows16256_16320++screenA482200Rows16320_16384
theorem screenA482200Block16256_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16256 screenA482200Boundary16384 screenA482200Rows16256_16384 :=
  screenA482200Block16256_16320.append screenA482200Block16320_16384

def screenA482200Rows16128_16384 : List CellEndpoint := screenA482200Rows16128_16256++screenA482200Rows16256_16384
theorem screenA482200Block16128_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary16128 screenA482200Boundary16384 screenA482200Rows16128_16384 :=
  screenA482200Block16128_16256.append screenA482200Block16256_16384

def screenA482200Rows15872_16384 : List CellEndpoint := screenA482200Rows15872_16128++screenA482200Rows16128_16384
theorem screenA482200Block15872_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15872 screenA482200Boundary16384 screenA482200Rows15872_16384 :=
  screenA482200Block15872_16128.append screenA482200Block16128_16384

end V8.RealModel.ScreenGrid
