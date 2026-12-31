import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows15872_15904 : List CellEndpoint := [
  ⟨3428583,3726314⟩,
  ⟨3428547,3726282⟩,
  ⟨3428511,3726250⟩,
  ⟨3428474,3726219⟩,
  ⟨3428438,3726187⟩,
  ⟨3428402,3726155⟩,
  ⟨3428366,3726123⟩,
  ⟨3428330,3726092⟩,
  ⟨3428294,3726060⟩,
  ⟨3428258,3726028⟩,
  ⟨3428222,3725996⟩,
  ⟨3428185,3725964⟩,
  ⟨3428149,3725933⟩,
  ⟨3428113,3725901⟩,
  ⟨3428077,3725869⟩,
  ⟨3428041,3725837⟩,
  ⟨3428005,3725806⟩,
  ⟨3427969,3725774⟩,
  ⟨3427933,3725742⟩,
  ⟨3427897,3725710⟩,
  ⟨3427860,3725679⟩,
  ⟨3427824,3725647⟩,
  ⟨3427788,3725615⟩,
  ⟨3427752,3725583⟩,
  ⟨3427716,3725552⟩,
  ⟨3427680,3725520⟩,
  ⟨3427644,3725488⟩,
  ⟨3427608,3725457⟩,
  ⟨3427572,3725425⟩,
  ⟨3427536,3725393⟩,
  ⟨3427500,3725361⟩,
  ⟨3427463,3725330⟩
]

theorem screenA433200Block15872_15904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15872 screenA433200Boundary15904 screenA433200Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15872 screenA433200Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15904_15936 : List CellEndpoint := [
  ⟨3427427,3725298⟩,
  ⟨3427391,3725266⟩,
  ⟨3427355,3725234⟩,
  ⟨3427319,3725203⟩,
  ⟨3427283,3725171⟩,
  ⟨3427247,3725139⟩,
  ⟨3427211,3725108⟩,
  ⟨3427175,3725076⟩,
  ⟨3427139,3725044⟩,
  ⟨3427103,3725013⟩,
  ⟨3427067,3724981⟩,
  ⟨3427031,3724949⟩,
  ⟨3426995,3724917⟩,
  ⟨3426958,3724886⟩,
  ⟨3426922,3724854⟩,
  ⟨3426886,3724822⟩,
  ⟨3426850,3724791⟩,
  ⟨3426814,3724759⟩,
  ⟨3426778,3724727⟩,
  ⟨3426742,3724696⟩,
  ⟨3426706,3724664⟩,
  ⟨3426670,3724632⟩,
  ⟨3426634,3724601⟩,
  ⟨3426598,3724569⟩,
  ⟨3426562,3724537⟩,
  ⟨3426526,3724505⟩,
  ⟨3426490,3724474⟩,
  ⟨3426454,3724442⟩,
  ⟨3426418,3724410⟩,
  ⟨3426382,3724379⟩,
  ⟨3426346,3724347⟩,
  ⟨3426310,3724315⟩
]

theorem screenA433200Block15904_15936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15904 screenA433200Boundary15936 screenA433200Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15904 screenA433200Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15936_15968 : List CellEndpoint := [
  ⟨3426274,3724284⟩,
  ⟨3426238,3724252⟩,
  ⟨3426202,3724220⟩,
  ⟨3426166,3724189⟩,
  ⟨3426130,3724157⟩,
  ⟨3426094,3724125⟩,
  ⟨3426058,3724094⟩,
  ⟨3426022,3724062⟩,
  ⟨3425986,3724031⟩,
  ⟨3425950,3723999⟩,
  ⟨3425914,3723967⟩,
  ⟨3425877,3723936⟩,
  ⟨3425841,3723904⟩,
  ⟨3425805,3723872⟩,
  ⟨3425769,3723841⟩,
  ⟨3425733,3723809⟩,
  ⟨3425697,3723777⟩,
  ⟨3425661,3723746⟩,
  ⟨3425625,3723714⟩,
  ⟨3425590,3723682⟩,
  ⟨3425554,3723651⟩,
  ⟨3425518,3723619⟩,
  ⟨3425482,3723588⟩,
  ⟨3425446,3723556⟩,
  ⟨3425410,3723524⟩,
  ⟨3425374,3723493⟩,
  ⟨3425338,3723461⟩,
  ⟨3425302,3723429⟩,
  ⟨3425266,3723398⟩,
  ⟨3425230,3723366⟩,
  ⟨3425194,3723335⟩,
  ⟨3425158,3723303⟩
]

theorem screenA433200Block15936_15968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15936 screenA433200Boundary15968 screenA433200Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15936 screenA433200Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15968_16000 : List CellEndpoint := [
  ⟨3425122,3723271⟩,
  ⟨3425086,3723240⟩,
  ⟨3425050,3723208⟩,
  ⟨3425014,3723177⟩,
  ⟨3424978,3723145⟩,
  ⟨3424942,3723113⟩,
  ⟨3424906,3723082⟩,
  ⟨3424870,3723050⟩,
  ⟨3424834,3723019⟩,
  ⟨3424798,3722987⟩,
  ⟨3424762,3722955⟩,
  ⟨3424726,3722924⟩,
  ⟨3424690,3722892⟩,
  ⟨3424654,3722861⟩,
  ⟨3424618,3722829⟩,
  ⟨3424582,3722797⟩,
  ⟨3424546,3722766⟩,
  ⟨3424511,3722734⟩,
  ⟨3424475,3722703⟩,
  ⟨3424439,3722671⟩,
  ⟨3424403,3722640⟩,
  ⟨3424367,3722608⟩,
  ⟨3424331,3722576⟩,
  ⟨3424295,3722545⟩,
  ⟨3424259,3722513⟩,
  ⟨3424223,3722482⟩,
  ⟨3424187,3722450⟩,
  ⟨3424151,3722419⟩,
  ⟨3424115,3722387⟩,
  ⟨3424079,3722355⟩,
  ⟨3424044,3722324⟩,
  ⟨3424008,3722292⟩
]

theorem screenA433200Block15968_16000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15968 screenA433200Boundary16000 screenA433200Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15968 screenA433200Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16000_16032 : List CellEndpoint := [
  ⟨3423972,3722261⟩,
  ⟨3423936,3722229⟩,
  ⟨3423900,3722198⟩,
  ⟨3423864,3722166⟩,
  ⟨3423828,3722135⟩,
  ⟨3423792,3722103⟩,
  ⟨3423756,3722072⟩,
  ⟨3423720,3722040⟩,
  ⟨3423684,3722008⟩,
  ⟨3423649,3721977⟩,
  ⟨3423613,3721945⟩,
  ⟨3423577,3721914⟩,
  ⟨3423541,3721882⟩,
  ⟨3423505,3721851⟩,
  ⟨3423469,3721819⟩,
  ⟨3423433,3721788⟩,
  ⟨3423397,3721756⟩,
  ⟨3423361,3721725⟩,
  ⟨3423326,3721693⟩,
  ⟨3423290,3721662⟩,
  ⟨3423254,3721630⟩,
  ⟨3423218,3721599⟩,
  ⟨3423182,3721567⟩,
  ⟨3423146,3721536⟩,
  ⟨3423110,3721504⟩,
  ⟨3423074,3721473⟩,
  ⟨3423039,3721441⟩,
  ⟨3423003,3721409⟩,
  ⟨3422967,3721378⟩,
  ⟨3422931,3721346⟩,
  ⟨3422895,3721315⟩,
  ⟨3422859,3721283⟩
]

theorem screenA433200Block16000_16032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16000 screenA433200Boundary16032 screenA433200Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16000 screenA433200Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16032_16064 : List CellEndpoint := [
  ⟨3422823,3721252⟩,
  ⟨3422788,3721220⟩,
  ⟨3422752,3721189⟩,
  ⟨3422716,3721157⟩,
  ⟨3422680,3721126⟩,
  ⟨3422644,3721095⟩,
  ⟨3422608,3721063⟩,
  ⟨3422572,3721032⟩,
  ⟨3422537,3721000⟩,
  ⟨3422501,3720969⟩,
  ⟨3422465,3720937⟩,
  ⟨3422429,3720906⟩,
  ⟨3422393,3720874⟩,
  ⟨3422357,3720843⟩,
  ⟨3422321,3720811⟩,
  ⟨3422286,3720780⟩,
  ⟨3422250,3720748⟩,
  ⟨3422214,3720717⟩,
  ⟨3422178,3720685⟩,
  ⟨3422142,3720654⟩,
  ⟨3422106,3720622⟩,
  ⟨3422071,3720591⟩,
  ⟨3422035,3720559⟩,
  ⟨3421999,3720528⟩,
  ⟨3421963,3720497⟩,
  ⟨3421927,3720465⟩,
  ⟨3421891,3720434⟩,
  ⟨3421856,3720402⟩,
  ⟨3421820,3720371⟩,
  ⟨3421784,3720339⟩,
  ⟨3421748,3720308⟩,
  ⟨3421712,3720276⟩
]

theorem screenA433200Block16032_16064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16032 screenA433200Boundary16064 screenA433200Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16032 screenA433200Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16064_16096 : List CellEndpoint := [
  ⟨3421677,3720245⟩,
  ⟨3421641,3720213⟩,
  ⟨3421605,3720182⟩,
  ⟨3421569,3720151⟩,
  ⟨3421533,3720119⟩,
  ⟨3421498,3720088⟩,
  ⟨3421462,3720056⟩,
  ⟨3421426,3720025⟩,
  ⟨3421390,3719993⟩,
  ⟨3421354,3719962⟩,
  ⟨3421319,3719931⟩,
  ⟨3421283,3719899⟩,
  ⟨3421247,3719868⟩,
  ⟨3421211,3719836⟩,
  ⟨3421175,3719805⟩,
  ⟨3421140,3719773⟩,
  ⟨3421104,3719742⟩,
  ⟨3421068,3719711⟩,
  ⟨3421032,3719679⟩,
  ⟨3420997,3719648⟩,
  ⟨3420961,3719616⟩,
  ⟨3420925,3719585⟩,
  ⟨3420889,3719554⟩,
  ⟨3420853,3719522⟩,
  ⟨3420818,3719491⟩,
  ⟨3420782,3719459⟩,
  ⟨3420746,3719428⟩,
  ⟨3420710,3719397⟩,
  ⟨3420675,3719365⟩,
  ⟨3420639,3719334⟩,
  ⟨3420603,3719302⟩,
  ⟨3420567,3719271⟩
]

theorem screenA433200Block16064_16096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16064 screenA433200Boundary16096 screenA433200Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16064 screenA433200Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16096_16128 : List CellEndpoint := [
  ⟨3420532,3719240⟩,
  ⟨3420496,3719208⟩,
  ⟨3420460,3719177⟩,
  ⟨3420424,3719145⟩,
  ⟨3420389,3719114⟩,
  ⟨3420353,3719083⟩,
  ⟨3420317,3719051⟩,
  ⟨3420281,3719020⟩,
  ⟨3420246,3718989⟩,
  ⟨3420210,3718957⟩,
  ⟨3420174,3718926⟩,
  ⟨3420138,3718894⟩,
  ⟨3420103,3718863⟩,
  ⟨3420067,3718832⟩,
  ⟨3420031,3718800⟩,
  ⟨3419995,3718769⟩,
  ⟨3419960,3718738⟩,
  ⟨3419924,3718706⟩,
  ⟨3419888,3718675⟩,
  ⟨3419853,3718644⟩,
  ⟨3419817,3718612⟩,
  ⟨3419781,3718581⟩,
  ⟨3419745,3718550⟩,
  ⟨3419710,3718518⟩,
  ⟨3419674,3718487⟩,
  ⟨3419638,3718455⟩,
  ⟨3419603,3718424⟩,
  ⟨3419567,3718393⟩,
  ⟨3419531,3718361⟩,
  ⟨3419495,3718330⟩,
  ⟨3419460,3718299⟩,
  ⟨3419424,3718267⟩
]

theorem screenA433200Block16096_16128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16096 screenA433200Boundary16128 screenA433200Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16096 screenA433200Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16128_16160 : List CellEndpoint := [
  ⟨3419388,3718236⟩,
  ⟨3419353,3718205⟩,
  ⟨3419317,3718173⟩,
  ⟨3419281,3718142⟩,
  ⟨3419246,3718111⟩,
  ⟨3419210,3718079⟩,
  ⟨3419174,3718048⟩,
  ⟨3419139,3718017⟩,
  ⟨3419103,3717986⟩,
  ⟨3419067,3717954⟩,
  ⟨3419031,3717923⟩,
  ⟨3418996,3717892⟩,
  ⟨3418960,3717860⟩,
  ⟨3418924,3717829⟩,
  ⟨3418889,3717798⟩,
  ⟨3418853,3717766⟩,
  ⟨3418817,3717735⟩,
  ⟨3418782,3717704⟩,
  ⟨3418746,3717672⟩,
  ⟨3418710,3717641⟩,
  ⟨3418675,3717610⟩,
  ⟨3418639,3717578⟩,
  ⟨3418603,3717547⟩,
  ⟨3418568,3717516⟩,
  ⟨3418532,3717485⟩,
  ⟨3418496,3717453⟩,
  ⟨3418461,3717422⟩,
  ⟨3418425,3717391⟩,
  ⟨3418390,3717359⟩,
  ⟨3418354,3717328⟩,
  ⟨3418318,3717297⟩,
  ⟨3418283,3717266⟩
]

theorem screenA433200Block16128_16160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16128 screenA433200Boundary16160 screenA433200Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16128 screenA433200Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16160_16192 : List CellEndpoint := [
  ⟨3418247,3717234⟩,
  ⟨3418211,3717203⟩,
  ⟨3418176,3717172⟩,
  ⟨3418140,3717141⟩,
  ⟨3418104,3717109⟩,
  ⟨3418069,3717078⟩,
  ⟨3418033,3717047⟩,
  ⟨3417998,3717015⟩,
  ⟨3417962,3716984⟩,
  ⟨3417926,3716953⟩,
  ⟨3417891,3716922⟩,
  ⟨3417855,3716890⟩,
  ⟨3417819,3716859⟩,
  ⟨3417784,3716828⟩,
  ⟨3417748,3716797⟩,
  ⟨3417713,3716765⟩,
  ⟨3417677,3716734⟩,
  ⟨3417641,3716703⟩,
  ⟨3417606,3716672⟩,
  ⟨3417570,3716640⟩,
  ⟨3417534,3716609⟩,
  ⟨3417499,3716578⟩,
  ⟨3417463,3716547⟩,
  ⟨3417428,3716515⟩,
  ⟨3417392,3716484⟩,
  ⟨3417356,3716453⟩,
  ⟨3417321,3716422⟩,
  ⟨3417285,3716390⟩,
  ⟨3417250,3716359⟩,
  ⟨3417214,3716328⟩,
  ⟨3417178,3716297⟩,
  ⟨3417143,3716266⟩
]

theorem screenA433200Block16160_16192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16160 screenA433200Boundary16192 screenA433200Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16160 screenA433200Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16192_16224 : List CellEndpoint := [
  ⟨3417107,3716234⟩,
  ⟨3417072,3716203⟩,
  ⟨3417036,3716172⟩,
  ⟨3417000,3716141⟩,
  ⟨3416965,3716109⟩,
  ⟨3416929,3716078⟩,
  ⟨3416894,3716047⟩,
  ⟨3416858,3716016⟩,
  ⟨3416823,3715985⟩,
  ⟨3416787,3715953⟩,
  ⟨3416751,3715922⟩,
  ⟨3416716,3715891⟩,
  ⟨3416680,3715860⟩,
  ⟨3416645,3715829⟩,
  ⟨3416609,3715797⟩,
  ⟨3416574,3715766⟩,
  ⟨3416538,3715735⟩,
  ⟨3416502,3715704⟩,
  ⟨3416467,3715673⟩,
  ⟨3416431,3715641⟩,
  ⟨3416396,3715610⟩,
  ⟨3416360,3715579⟩,
  ⟨3416325,3715548⟩,
  ⟨3416289,3715517⟩,
  ⟨3416254,3715485⟩,
  ⟨3416218,3715454⟩,
  ⟨3416182,3715423⟩,
  ⟨3416147,3715392⟩,
  ⟨3416111,3715361⟩,
  ⟨3416076,3715330⟩,
  ⟨3416040,3715298⟩,
  ⟨3416005,3715267⟩
]

theorem screenA433200Block16192_16224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16192 screenA433200Boundary16224 screenA433200Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16192 screenA433200Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16224_16256 : List CellEndpoint := [
  ⟨3415969,3715236⟩,
  ⟨3415934,3715205⟩,
  ⟨3415898,3715174⟩,
  ⟨3415863,3715142⟩,
  ⟨3415827,3715111⟩,
  ⟨3415791,3715080⟩,
  ⟨3415756,3715049⟩,
  ⟨3415720,3715018⟩,
  ⟨3415685,3714987⟩,
  ⟨3415649,3714956⟩,
  ⟨3415614,3714924⟩,
  ⟨3415578,3714893⟩,
  ⟨3415543,3714862⟩,
  ⟨3415507,3714831⟩,
  ⟨3415472,3714800⟩,
  ⟨3415436,3714769⟩,
  ⟨3415401,3714737⟩,
  ⟨3415365,3714706⟩,
  ⟨3415330,3714675⟩,
  ⟨3415294,3714644⟩,
  ⟨3415259,3714613⟩,
  ⟨3415223,3714582⟩,
  ⟨3415188,3714551⟩,
  ⟨3415152,3714520⟩,
  ⟨3415117,3714488⟩,
  ⟨3415081,3714457⟩,
  ⟨3415046,3714426⟩,
  ⟨3415010,3714395⟩,
  ⟨3414975,3714364⟩,
  ⟨3414939,3714333⟩,
  ⟨3414904,3714302⟩,
  ⟨3414868,3714271⟩
]

theorem screenA433200Block16224_16256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16224 screenA433200Boundary16256 screenA433200Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16224 screenA433200Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16256_16288 : List CellEndpoint := [
  ⟨3414833,3714239⟩,
  ⟨3414797,3714208⟩,
  ⟨3414762,3714177⟩,
  ⟨3414726,3714146⟩,
  ⟨3414691,3714115⟩,
  ⟨3414655,3714084⟩,
  ⟨3414620,3714053⟩,
  ⟨3414584,3714022⟩,
  ⟨3414549,3713991⟩,
  ⟨3414513,3713959⟩,
  ⟨3414478,3713928⟩,
  ⟨3414442,3713897⟩,
  ⟨3414407,3713866⟩,
  ⟨3414372,3713835⟩,
  ⟨3414336,3713804⟩,
  ⟨3414301,3713773⟩,
  ⟨3414265,3713742⟩,
  ⟨3414230,3713711⟩,
  ⟨3414194,3713680⟩,
  ⟨3414159,3713649⟩,
  ⟨3414123,3713617⟩,
  ⟨3414088,3713586⟩,
  ⟨3414052,3713555⟩,
  ⟨3414017,3713524⟩,
  ⟨3413982,3713493⟩,
  ⟨3413946,3713462⟩,
  ⟨3413911,3713431⟩,
  ⟨3413875,3713400⟩,
  ⟨3413840,3713369⟩,
  ⟨3413804,3713338⟩,
  ⟨3413769,3713307⟩,
  ⟨3413733,3713276⟩
]

theorem screenA433200Block16256_16288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16256 screenA433200Boundary16288 screenA433200Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16256 screenA433200Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16288_16320 : List CellEndpoint := [
  ⟨3413698,3713245⟩,
  ⟨3413663,3713213⟩,
  ⟨3413627,3713182⟩,
  ⟨3413592,3713151⟩,
  ⟨3413556,3713120⟩,
  ⟨3413521,3713089⟩,
  ⟨3413485,3713058⟩,
  ⟨3413450,3713027⟩,
  ⟨3413415,3712996⟩,
  ⟨3413379,3712965⟩,
  ⟨3413344,3712934⟩,
  ⟨3413308,3712903⟩,
  ⟨3413273,3712872⟩,
  ⟨3413238,3712841⟩,
  ⟨3413202,3712810⟩,
  ⟨3413167,3712779⟩,
  ⟨3413131,3712748⟩,
  ⟨3413096,3712717⟩,
  ⟨3413061,3712686⟩,
  ⟨3413025,3712655⟩,
  ⟨3412990,3712624⟩,
  ⟨3412954,3712593⟩,
  ⟨3412919,3712562⟩,
  ⟨3412884,3712531⟩,
  ⟨3412848,3712500⟩,
  ⟨3412813,3712469⟩,
  ⟨3412777,3712437⟩,
  ⟨3412742,3712406⟩,
  ⟨3412707,3712375⟩,
  ⟨3412671,3712344⟩,
  ⟨3412636,3712313⟩,
  ⟨3412600,3712282⟩
]

theorem screenA433200Block16288_16320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16288 screenA433200Boundary16320 screenA433200Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16288 screenA433200Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16320_16352 : List CellEndpoint := [
  ⟨3412565,3712251⟩,
  ⟨3412530,3712220⟩,
  ⟨3412494,3712189⟩,
  ⟨3412459,3712158⟩,
  ⟨3412424,3712127⟩,
  ⟨3412388,3712096⟩,
  ⟨3412353,3712065⟩,
  ⟨3412317,3712034⟩,
  ⟨3412282,3712003⟩,
  ⟨3412247,3711972⟩,
  ⟨3412211,3711941⟩,
  ⟨3412176,3711910⟩,
  ⟨3412141,3711879⟩,
  ⟨3412105,3711848⟩,
  ⟨3412070,3711817⟩,
  ⟨3412035,3711786⟩,
  ⟨3411999,3711755⟩,
  ⟨3411964,3711725⟩,
  ⟨3411929,3711694⟩,
  ⟨3411893,3711663⟩,
  ⟨3411858,3711632⟩,
  ⟨3411822,3711601⟩,
  ⟨3411787,3711570⟩,
  ⟨3411752,3711539⟩,
  ⟨3411716,3711508⟩,
  ⟨3411681,3711477⟩,
  ⟨3411646,3711446⟩,
  ⟨3411610,3711415⟩,
  ⟨3411575,3711384⟩,
  ⟨3411540,3711353⟩,
  ⟨3411504,3711322⟩,
  ⟨3411469,3711291⟩
]

theorem screenA433200Block16320_16352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16320 screenA433200Boundary16352 screenA433200Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16320 screenA433200Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows16352_16384 : List CellEndpoint := [
  ⟨3411434,3711260⟩,
  ⟨3411398,3711229⟩,
  ⟨3411363,3711198⟩,
  ⟨3411328,3711167⟩,
  ⟨3411292,3711136⟩,
  ⟨3411257,3711105⟩,
  ⟨3411222,3711074⟩,
  ⟨3411187,3711043⟩,
  ⟨3411151,3711012⟩,
  ⟨3411116,3710981⟩,
  ⟨3411081,3710951⟩,
  ⟨3411045,3710920⟩,
  ⟨3411010,3710889⟩,
  ⟨3410975,3710858⟩,
  ⟨3410939,3710827⟩,
  ⟨3410904,3710796⟩,
  ⟨3410869,3710765⟩,
  ⟨3410833,3710734⟩,
  ⟨3410798,3710703⟩,
  ⟨3410763,3710672⟩,
  ⟨3410728,3710641⟩,
  ⟨3410692,3710610⟩,
  ⟨3410657,3710579⟩,
  ⟨3410622,3710548⟩,
  ⟨3410586,3710518⟩,
  ⟨3410551,3710487⟩,
  ⟨3410516,3710456⟩,
  ⟨3410481,3710425⟩,
  ⟨3410445,3710394⟩,
  ⟨3410410,3710363⟩,
  ⟨3410375,3710332⟩,
  ⟨3410339,3710301⟩
]

theorem screenA433200Block16352_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16352 screenA433200Boundary16384 screenA433200Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 16352 screenA433200Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15872_15936 : List CellEndpoint := screenA433200Rows15872_15904++screenA433200Rows15904_15936
theorem screenA433200Block15872_15936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15872 screenA433200Boundary15936 screenA433200Rows15872_15936 :=
  screenA433200Block15872_15904.append screenA433200Block15904_15936

def screenA433200Rows15936_16000 : List CellEndpoint := screenA433200Rows15936_15968++screenA433200Rows15968_16000
theorem screenA433200Block15936_16000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15936 screenA433200Boundary16000 screenA433200Rows15936_16000 :=
  screenA433200Block15936_15968.append screenA433200Block15968_16000

def screenA433200Rows15872_16000 : List CellEndpoint := screenA433200Rows15872_15936++screenA433200Rows15936_16000
theorem screenA433200Block15872_16000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15872 screenA433200Boundary16000 screenA433200Rows15872_16000 :=
  screenA433200Block15872_15936.append screenA433200Block15936_16000

def screenA433200Rows16000_16064 : List CellEndpoint := screenA433200Rows16000_16032++screenA433200Rows16032_16064
theorem screenA433200Block16000_16064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16000 screenA433200Boundary16064 screenA433200Rows16000_16064 :=
  screenA433200Block16000_16032.append screenA433200Block16032_16064

def screenA433200Rows16064_16128 : List CellEndpoint := screenA433200Rows16064_16096++screenA433200Rows16096_16128
theorem screenA433200Block16064_16128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16064 screenA433200Boundary16128 screenA433200Rows16064_16128 :=
  screenA433200Block16064_16096.append screenA433200Block16096_16128

def screenA433200Rows16000_16128 : List CellEndpoint := screenA433200Rows16000_16064++screenA433200Rows16064_16128
theorem screenA433200Block16000_16128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16000 screenA433200Boundary16128 screenA433200Rows16000_16128 :=
  screenA433200Block16000_16064.append screenA433200Block16064_16128

def screenA433200Rows15872_16128 : List CellEndpoint := screenA433200Rows15872_16000++screenA433200Rows16000_16128
theorem screenA433200Block15872_16128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15872 screenA433200Boundary16128 screenA433200Rows15872_16128 :=
  screenA433200Block15872_16000.append screenA433200Block16000_16128

def screenA433200Rows16128_16192 : List CellEndpoint := screenA433200Rows16128_16160++screenA433200Rows16160_16192
theorem screenA433200Block16128_16192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16128 screenA433200Boundary16192 screenA433200Rows16128_16192 :=
  screenA433200Block16128_16160.append screenA433200Block16160_16192

def screenA433200Rows16192_16256 : List CellEndpoint := screenA433200Rows16192_16224++screenA433200Rows16224_16256
theorem screenA433200Block16192_16256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16192 screenA433200Boundary16256 screenA433200Rows16192_16256 :=
  screenA433200Block16192_16224.append screenA433200Block16224_16256

def screenA433200Rows16128_16256 : List CellEndpoint := screenA433200Rows16128_16192++screenA433200Rows16192_16256
theorem screenA433200Block16128_16256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16128 screenA433200Boundary16256 screenA433200Rows16128_16256 :=
  screenA433200Block16128_16192.append screenA433200Block16192_16256

def screenA433200Rows16256_16320 : List CellEndpoint := screenA433200Rows16256_16288++screenA433200Rows16288_16320
theorem screenA433200Block16256_16320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16256 screenA433200Boundary16320 screenA433200Rows16256_16320 :=
  screenA433200Block16256_16288.append screenA433200Block16288_16320

def screenA433200Rows16320_16384 : List CellEndpoint := screenA433200Rows16320_16352++screenA433200Rows16352_16384
theorem screenA433200Block16320_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16320 screenA433200Boundary16384 screenA433200Rows16320_16384 :=
  screenA433200Block16320_16352.append screenA433200Block16352_16384

def screenA433200Rows16256_16384 : List CellEndpoint := screenA433200Rows16256_16320++screenA433200Rows16320_16384
theorem screenA433200Block16256_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16256 screenA433200Boundary16384 screenA433200Rows16256_16384 :=
  screenA433200Block16256_16320.append screenA433200Block16320_16384

def screenA433200Rows16128_16384 : List CellEndpoint := screenA433200Rows16128_16256++screenA433200Rows16256_16384
theorem screenA433200Block16128_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary16128 screenA433200Boundary16384 screenA433200Rows16128_16384 :=
  screenA433200Block16128_16256.append screenA433200Block16256_16384

def screenA433200Rows15872_16384 : List CellEndpoint := screenA433200Rows15872_16128++screenA433200Rows16128_16384
theorem screenA433200Block15872_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15872 screenA433200Boundary16384 screenA433200Rows15872_16384 :=
  screenA433200Block15872_16128.append screenA433200Block16128_16384

end V8.RealModel.ScreenGrid
