import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows15360_15392 : List CellEndpoint := [
  ⟨3511072,3801597⟩,
  ⟨3511036,3801565⟩,
  ⟨3511000,3801533⟩,
  ⟨3510963,3801500⟩,
  ⟨3510927,3801468⟩,
  ⟨3510891,3801436⟩,
  ⟨3510854,3801404⟩,
  ⟨3510818,3801371⟩,
  ⟨3510782,3801339⟩,
  ⟨3510745,3801307⟩,
  ⟨3510709,3801275⟩,
  ⟨3510673,3801243⟩,
  ⟨3510636,3801210⟩,
  ⟨3510600,3801178⟩,
  ⟨3510563,3801146⟩,
  ⟨3510527,3801114⟩,
  ⟨3510491,3801081⟩,
  ⟨3510454,3801049⟩,
  ⟨3510418,3801017⟩,
  ⟨3510382,3800985⟩,
  ⟨3510345,3800952⟩,
  ⟨3510309,3800920⟩,
  ⟨3510273,3800888⟩,
  ⟨3510236,3800856⟩,
  ⟨3510200,3800824⟩,
  ⟨3510164,3800791⟩,
  ⟨3510127,3800759⟩,
  ⟨3510091,3800727⟩,
  ⟨3510055,3800695⟩,
  ⟨3510019,3800663⟩,
  ⟨3509982,3800630⟩,
  ⟨3509946,3800598⟩
]

theorem screenB541500Block15360_15392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary15392 screenB541500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15360 screenB541500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15392_15424 : List CellEndpoint := [
  ⟨3509910,3800566⟩,
  ⟨3509873,3800534⟩,
  ⟨3509837,3800502⟩,
  ⟨3509801,3800469⟩,
  ⟨3509764,3800437⟩,
  ⟨3509728,3800405⟩,
  ⟨3509692,3800373⟩,
  ⟨3509655,3800341⟩,
  ⟨3509619,3800308⟩,
  ⟨3509583,3800276⟩,
  ⟨3509547,3800244⟩,
  ⟨3509510,3800212⟩,
  ⟨3509474,3800180⟩,
  ⟨3509438,3800148⟩,
  ⟨3509401,3800115⟩,
  ⟨3509365,3800083⟩,
  ⟨3509329,3800051⟩,
  ⟨3509293,3800019⟩,
  ⟨3509256,3799987⟩,
  ⟨3509220,3799955⟩,
  ⟨3509184,3799922⟩,
  ⟨3509147,3799890⟩,
  ⟨3509111,3799858⟩,
  ⟨3509075,3799826⟩,
  ⟨3509039,3799794⟩,
  ⟨3509002,3799762⟩,
  ⟨3508966,3799730⟩,
  ⟨3508930,3799697⟩,
  ⟨3508894,3799665⟩,
  ⟨3508857,3799633⟩,
  ⟨3508821,3799601⟩,
  ⟨3508785,3799569⟩
]

theorem screenB541500Block15392_15424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15392 screenB541500Boundary15424 screenB541500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15392 screenB541500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15424_15456 : List CellEndpoint := [
  ⟨3508749,3799537⟩,
  ⟨3508712,3799505⟩,
  ⟨3508676,3799472⟩,
  ⟨3508640,3799440⟩,
  ⟨3508604,3799408⟩,
  ⟨3508567,3799376⟩,
  ⟨3508531,3799344⟩,
  ⟨3508495,3799312⟩,
  ⟨3508459,3799280⟩,
  ⟨3508422,3799248⟩,
  ⟨3508386,3799215⟩,
  ⟨3508350,3799183⟩,
  ⟨3508314,3799151⟩,
  ⟨3508277,3799119⟩,
  ⟨3508241,3799087⟩,
  ⟨3508205,3799055⟩,
  ⟨3508169,3799023⟩,
  ⟨3508133,3798991⟩,
  ⟨3508096,3798959⟩,
  ⟨3508060,3798926⟩,
  ⟨3508024,3798894⟩,
  ⟨3507988,3798862⟩,
  ⟨3507951,3798830⟩,
  ⟨3507915,3798798⟩,
  ⟨3507879,3798766⟩,
  ⟨3507843,3798734⟩,
  ⟨3507807,3798702⟩,
  ⟨3507770,3798670⟩,
  ⟨3507734,3798638⟩,
  ⟨3507698,3798605⟩,
  ⟨3507662,3798573⟩,
  ⟨3507626,3798541⟩
]

theorem screenB541500Block15424_15456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15424 screenB541500Boundary15456 screenB541500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15424 screenB541500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15456_15488 : List CellEndpoint := [
  ⟨3507589,3798509⟩,
  ⟨3507553,3798477⟩,
  ⟨3507517,3798445⟩,
  ⟨3507481,3798413⟩,
  ⟨3507445,3798381⟩,
  ⟨3507409,3798349⟩,
  ⟨3507372,3798317⟩,
  ⟨3507336,3798285⟩,
  ⟨3507300,3798253⟩,
  ⟨3507264,3798221⟩,
  ⟨3507228,3798189⟩,
  ⟨3507192,3798156⟩,
  ⟨3507155,3798124⟩,
  ⟨3507119,3798092⟩,
  ⟨3507083,3798060⟩,
  ⟨3507047,3798028⟩,
  ⟨3507011,3797996⟩,
  ⟨3506975,3797964⟩,
  ⟨3506938,3797932⟩,
  ⟨3506902,3797900⟩,
  ⟨3506866,3797868⟩,
  ⟨3506830,3797836⟩,
  ⟨3506794,3797804⟩,
  ⟨3506758,3797772⟩,
  ⟨3506721,3797740⟩,
  ⟨3506685,3797708⟩,
  ⟨3506649,3797676⟩,
  ⟨3506613,3797644⟩,
  ⟨3506577,3797612⟩,
  ⟨3506541,3797580⟩,
  ⟨3506505,3797548⟩,
  ⟨3506469,3797516⟩
]

theorem screenB541500Block15456_15488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15456 screenB541500Boundary15488 screenB541500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15456 screenB541500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15488_15520 : List CellEndpoint := [
  ⟨3506432,3797484⟩,
  ⟨3506396,3797452⟩,
  ⟨3506360,3797420⟩,
  ⟨3506324,3797388⟩,
  ⟨3506288,3797356⟩,
  ⟨3506252,3797324⟩,
  ⟨3506216,3797292⟩,
  ⟨3506180,3797260⟩,
  ⟨3506143,3797228⟩,
  ⟨3506107,3797196⟩,
  ⟨3506071,3797164⟩,
  ⟨3506035,3797132⟩,
  ⟨3505999,3797100⟩,
  ⟨3505963,3797068⟩,
  ⟨3505927,3797036⟩,
  ⟨3505891,3797004⟩,
  ⟨3505854,3796972⟩,
  ⟨3505818,3796940⟩,
  ⟨3505782,3796908⟩,
  ⟨3505746,3796876⟩,
  ⟨3505710,3796844⟩,
  ⟨3505674,3796812⟩,
  ⟨3505638,3796780⟩,
  ⟨3505602,3796748⟩,
  ⟨3505566,3796716⟩,
  ⟨3505530,3796684⟩,
  ⟨3505493,3796652⟩,
  ⟨3505457,3796620⟩,
  ⟨3505421,3796588⟩,
  ⟨3505385,3796556⟩,
  ⟨3505349,3796524⟩,
  ⟨3505313,3796492⟩
]

theorem screenB541500Block15488_15520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15488 screenB541500Boundary15520 screenB541500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15488 screenB541500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15520_15552 : List CellEndpoint := [
  ⟨3505277,3796460⟩,
  ⟨3505241,3796428⟩,
  ⟨3505205,3796396⟩,
  ⟨3505169,3796364⟩,
  ⟨3505133,3796332⟩,
  ⟨3505097,3796300⟩,
  ⟨3505061,3796268⟩,
  ⟨3505024,3796236⟩,
  ⟨3504988,3796204⟩,
  ⟨3504952,3796172⟩,
  ⟨3504916,3796140⟩,
  ⟨3504880,3796109⟩,
  ⟨3504844,3796077⟩,
  ⟨3504808,3796045⟩,
  ⟨3504772,3796013⟩,
  ⟨3504736,3795981⟩,
  ⟨3504700,3795949⟩,
  ⟨3504664,3795917⟩,
  ⟨3504628,3795885⟩,
  ⟨3504592,3795853⟩,
  ⟨3504556,3795821⟩,
  ⟨3504520,3795789⟩,
  ⟨3504484,3795757⟩,
  ⟨3504448,3795725⟩,
  ⟨3504412,3795693⟩,
  ⟨3504376,3795662⟩,
  ⟨3504340,3795630⟩,
  ⟨3504304,3795598⟩,
  ⟨3504267,3795566⟩,
  ⟨3504231,3795534⟩,
  ⟨3504195,3795502⟩,
  ⟨3504159,3795470⟩
]

theorem screenB541500Block15520_15552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15520 screenB541500Boundary15552 screenB541500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15520 screenB541500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15552_15584 : List CellEndpoint := [
  ⟨3504123,3795438⟩,
  ⟨3504087,3795406⟩,
  ⟨3504051,3795374⟩,
  ⟨3504015,3795342⟩,
  ⟨3503979,3795311⟩,
  ⟨3503943,3795279⟩,
  ⟨3503907,3795247⟩,
  ⟨3503871,3795215⟩,
  ⟨3503835,3795183⟩,
  ⟨3503799,3795151⟩,
  ⟨3503763,3795119⟩,
  ⟨3503727,3795087⟩,
  ⟨3503691,3795055⟩,
  ⟨3503655,3795024⟩,
  ⟨3503619,3794992⟩,
  ⟨3503583,3794960⟩,
  ⟨3503547,3794928⟩,
  ⟨3503511,3794896⟩,
  ⟨3503475,3794864⟩,
  ⟨3503439,3794832⟩,
  ⟨3503403,3794800⟩,
  ⟨3503367,3794769⟩,
  ⟨3503331,3794737⟩,
  ⟨3503295,3794705⟩,
  ⟨3503259,3794673⟩,
  ⟨3503223,3794641⟩,
  ⟨3503188,3794609⟩,
  ⟨3503152,3794577⟩,
  ⟨3503116,3794546⟩,
  ⟨3503080,3794514⟩,
  ⟨3503044,3794482⟩,
  ⟨3503008,3794450⟩
]

theorem screenB541500Block15552_15584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15552 screenB541500Boundary15584 screenB541500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15552 screenB541500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15584_15616 : List CellEndpoint := [
  ⟨3502972,3794418⟩,
  ⟨3502936,3794386⟩,
  ⟨3502900,3794355⟩,
  ⟨3502864,3794323⟩,
  ⟨3502828,3794291⟩,
  ⟨3502792,3794259⟩,
  ⟨3502756,3794227⟩,
  ⟨3502720,3794195⟩,
  ⟨3502684,3794163⟩,
  ⟨3502648,3794132⟩,
  ⟨3502612,3794100⟩,
  ⟨3502576,3794068⟩,
  ⟨3502540,3794036⟩,
  ⟨3502504,3794004⟩,
  ⟨3502468,3793973⟩,
  ⟨3502432,3793941⟩,
  ⟨3502397,3793909⟩,
  ⟨3502361,3793877⟩,
  ⟨3502325,3793845⟩,
  ⟨3502289,3793813⟩,
  ⟨3502253,3793782⟩,
  ⟨3502217,3793750⟩,
  ⟨3502181,3793718⟩,
  ⟨3502145,3793686⟩,
  ⟨3502109,3793654⟩,
  ⟨3502073,3793623⟩,
  ⟨3502037,3793591⟩,
  ⟨3502001,3793559⟩,
  ⟨3501965,3793527⟩,
  ⟨3501930,3793495⟩,
  ⟨3501894,3793464⟩,
  ⟨3501858,3793432⟩
]

theorem screenB541500Block15584_15616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15584 screenB541500Boundary15616 screenB541500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15584 screenB541500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15616_15648 : List CellEndpoint := [
  ⟨3501822,3793400⟩,
  ⟨3501786,3793368⟩,
  ⟨3501750,3793336⟩,
  ⟨3501714,3793305⟩,
  ⟨3501678,3793273⟩,
  ⟨3501642,3793241⟩,
  ⟨3501606,3793209⟩,
  ⟨3501571,3793178⟩,
  ⟨3501535,3793146⟩,
  ⟨3501499,3793114⟩,
  ⟨3501463,3793082⟩,
  ⟨3501427,3793051⟩,
  ⟨3501391,3793019⟩,
  ⟨3501355,3792987⟩,
  ⟨3501319,3792955⟩,
  ⟨3501283,3792923⟩,
  ⟨3501248,3792892⟩,
  ⟨3501212,3792860⟩,
  ⟨3501176,3792828⟩,
  ⟨3501140,3792796⟩,
  ⟨3501104,3792765⟩,
  ⟨3501068,3792733⟩,
  ⟨3501032,3792701⟩,
  ⟨3500997,3792669⟩,
  ⟨3500961,3792638⟩,
  ⟨3500925,3792606⟩,
  ⟨3500889,3792574⟩,
  ⟨3500853,3792542⟩,
  ⟨3500817,3792511⟩,
  ⟨3500781,3792479⟩,
  ⟨3500746,3792447⟩,
  ⟨3500710,3792416⟩
]

theorem screenB541500Block15616_15648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15616 screenB541500Boundary15648 screenB541500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15616 screenB541500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15648_15680 : List CellEndpoint := [
  ⟨3500674,3792384⟩,
  ⟨3500638,3792352⟩,
  ⟨3500602,3792320⟩,
  ⟨3500566,3792289⟩,
  ⟨3500530,3792257⟩,
  ⟨3500495,3792225⟩,
  ⟨3500459,3792193⟩,
  ⟨3500423,3792162⟩,
  ⟨3500387,3792130⟩,
  ⟨3500351,3792098⟩,
  ⟨3500315,3792067⟩,
  ⟨3500280,3792035⟩,
  ⟨3500244,3792003⟩,
  ⟨3500208,3791971⟩,
  ⟨3500172,3791940⟩,
  ⟨3500136,3791908⟩,
  ⟨3500100,3791876⟩,
  ⟨3500065,3791845⟩,
  ⟨3500029,3791813⟩,
  ⟨3499993,3791781⟩,
  ⟨3499957,3791750⟩,
  ⟨3499921,3791718⟩,
  ⟨3499886,3791686⟩,
  ⟨3499850,3791654⟩,
  ⟨3499814,3791623⟩,
  ⟨3499778,3791591⟩,
  ⟨3499742,3791559⟩,
  ⟨3499706,3791528⟩,
  ⟨3499671,3791496⟩,
  ⟨3499635,3791464⟩,
  ⟨3499599,3791433⟩,
  ⟨3499563,3791401⟩
]

theorem screenB541500Block15648_15680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15648 screenB541500Boundary15680 screenB541500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15648 screenB541500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15680_15712 : List CellEndpoint := [
  ⟨3499527,3791369⟩,
  ⟨3499492,3791338⟩,
  ⟨3499456,3791306⟩,
  ⟨3499420,3791274⟩,
  ⟨3499384,3791243⟩,
  ⟨3499349,3791211⟩,
  ⟨3499313,3791179⟩,
  ⟨3499277,3791148⟩,
  ⟨3499241,3791116⟩,
  ⟨3499205,3791084⟩,
  ⟨3499170,3791053⟩,
  ⟨3499134,3791021⟩,
  ⟨3499098,3790989⟩,
  ⟨3499062,3790958⟩,
  ⟨3499027,3790926⟩,
  ⟨3498991,3790894⟩,
  ⟨3498955,3790863⟩,
  ⟨3498919,3790831⟩,
  ⟨3498883,3790800⟩,
  ⟨3498848,3790768⟩,
  ⟨3498812,3790736⟩,
  ⟨3498776,3790705⟩,
  ⟨3498740,3790673⟩,
  ⟨3498705,3790641⟩,
  ⟨3498669,3790610⟩,
  ⟨3498633,3790578⟩,
  ⟨3498597,3790546⟩,
  ⟨3498562,3790515⟩,
  ⟨3498526,3790483⟩,
  ⟨3498490,3790452⟩,
  ⟨3498454,3790420⟩,
  ⟨3498419,3790388⟩
]

theorem screenB541500Block15680_15712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15680 screenB541500Boundary15712 screenB541500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15680 screenB541500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15712_15744 : List CellEndpoint := [
  ⟨3498383,3790357⟩,
  ⟨3498347,3790325⟩,
  ⟨3498311,3790293⟩,
  ⟨3498276,3790262⟩,
  ⟨3498240,3790230⟩,
  ⟨3498204,3790199⟩,
  ⟨3498169,3790167⟩,
  ⟨3498133,3790135⟩,
  ⟨3498097,3790104⟩,
  ⟨3498061,3790072⟩,
  ⟨3498026,3790041⟩,
  ⟨3497990,3790009⟩,
  ⟨3497954,3789977⟩,
  ⟨3497919,3789946⟩,
  ⟨3497883,3789914⟩,
  ⟨3497847,3789883⟩,
  ⟨3497811,3789851⟩,
  ⟨3497776,3789819⟩,
  ⟨3497740,3789788⟩,
  ⟨3497704,3789756⟩,
  ⟨3497669,3789725⟩,
  ⟨3497633,3789693⟩,
  ⟨3497597,3789662⟩,
  ⟨3497561,3789630⟩,
  ⟨3497526,3789598⟩,
  ⟨3497490,3789567⟩,
  ⟨3497454,3789535⟩,
  ⟨3497419,3789504⟩,
  ⟨3497383,3789472⟩,
  ⟨3497347,3789441⟩,
  ⟨3497312,3789409⟩,
  ⟨3497276,3789377⟩
]

theorem screenB541500Block15712_15744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15712 screenB541500Boundary15744 screenB541500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15712 screenB541500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15744_15776 : List CellEndpoint := [
  ⟨3497240,3789346⟩,
  ⟨3497205,3789314⟩,
  ⟨3497169,3789283⟩,
  ⟨3497133,3789251⟩,
  ⟨3497098,3789220⟩,
  ⟨3497062,3789188⟩,
  ⟨3497026,3789157⟩,
  ⟨3496991,3789125⟩,
  ⟨3496955,3789093⟩,
  ⟨3496919,3789062⟩,
  ⟨3496884,3789030⟩,
  ⟨3496848,3788999⟩,
  ⟨3496812,3788967⟩,
  ⟨3496777,3788936⟩,
  ⟨3496741,3788904⟩,
  ⟨3496705,3788873⟩,
  ⟨3496670,3788841⟩,
  ⟨3496634,3788810⟩,
  ⟨3496598,3788778⟩,
  ⟨3496563,3788747⟩,
  ⟨3496527,3788715⟩,
  ⟨3496491,3788684⟩,
  ⟨3496456,3788652⟩,
  ⟨3496420,3788620⟩,
  ⟨3496385,3788589⟩,
  ⟨3496349,3788557⟩,
  ⟨3496313,3788526⟩,
  ⟨3496278,3788494⟩,
  ⟨3496242,3788463⟩,
  ⟨3496206,3788431⟩,
  ⟨3496171,3788400⟩,
  ⟨3496135,3788368⟩
]

theorem screenB541500Block15744_15776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15744 screenB541500Boundary15776 screenB541500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15744 screenB541500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15776_15808 : List CellEndpoint := [
  ⟨3496100,3788337⟩,
  ⟨3496064,3788305⟩,
  ⟨3496028,3788274⟩,
  ⟨3495993,3788242⟩,
  ⟨3495957,3788211⟩,
  ⟨3495921,3788179⟩,
  ⟨3495886,3788148⟩,
  ⟨3495850,3788116⟩,
  ⟨3495815,3788085⟩,
  ⟨3495779,3788053⟩,
  ⟨3495743,3788022⟩,
  ⟨3495708,3787990⟩,
  ⟨3495672,3787959⟩,
  ⟨3495637,3787928⟩,
  ⟨3495601,3787896⟩,
  ⟨3495565,3787865⟩,
  ⟨3495530,3787833⟩,
  ⟨3495494,3787802⟩,
  ⟨3495459,3787770⟩,
  ⟨3495423,3787739⟩,
  ⟨3495387,3787707⟩,
  ⟨3495352,3787676⟩,
  ⟨3495316,3787644⟩,
  ⟨3495281,3787613⟩,
  ⟨3495245,3787581⟩,
  ⟨3495210,3787550⟩,
  ⟨3495174,3787518⟩,
  ⟨3495138,3787487⟩,
  ⟨3495103,3787456⟩,
  ⟨3495067,3787424⟩,
  ⟨3495032,3787393⟩,
  ⟨3494996,3787361⟩
]

theorem screenB541500Block15776_15808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15776 screenB541500Boundary15808 screenB541500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15776 screenB541500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15808_15840 : List CellEndpoint := [
  ⟨3494960,3787330⟩,
  ⟨3494925,3787298⟩,
  ⟨3494889,3787267⟩,
  ⟨3494854,3787235⟩,
  ⟨3494818,3787204⟩,
  ⟨3494783,3787173⟩,
  ⟨3494747,3787141⟩,
  ⟨3494712,3787110⟩,
  ⟨3494676,3787078⟩,
  ⟨3494640,3787047⟩,
  ⟨3494605,3787015⟩,
  ⟨3494569,3786984⟩,
  ⟨3494534,3786952⟩,
  ⟨3494498,3786921⟩,
  ⟨3494463,3786890⟩,
  ⟨3494427,3786858⟩,
  ⟨3494392,3786827⟩,
  ⟨3494356,3786795⟩,
  ⟨3494320,3786764⟩,
  ⟨3494285,3786733⟩,
  ⟨3494249,3786701⟩,
  ⟨3494214,3786670⟩,
  ⟨3494178,3786638⟩,
  ⟨3494143,3786607⟩,
  ⟨3494107,3786576⟩,
  ⟨3494072,3786544⟩,
  ⟨3494036,3786513⟩,
  ⟨3494001,3786481⟩,
  ⟨3493965,3786450⟩,
  ⟨3493930,3786419⟩,
  ⟨3493894,3786387⟩,
  ⟨3493859,3786356⟩
]

theorem screenB541500Block15808_15840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15808 screenB541500Boundary15840 screenB541500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15808 screenB541500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15840_15872 : List CellEndpoint := [
  ⟨3493823,3786324⟩,
  ⟨3493788,3786293⟩,
  ⟨3493752,3786262⟩,
  ⟨3493717,3786230⟩,
  ⟨3493681,3786199⟩,
  ⟨3493645,3786167⟩,
  ⟨3493610,3786136⟩,
  ⟨3493574,3786105⟩,
  ⟨3493539,3786073⟩,
  ⟨3493503,3786042⟩,
  ⟨3493468,3786011⟩,
  ⟨3493432,3785979⟩,
  ⟨3493397,3785948⟩,
  ⟨3493361,3785916⟩,
  ⟨3493326,3785885⟩,
  ⟨3493291,3785854⟩,
  ⟨3493255,3785822⟩,
  ⟨3493220,3785791⟩,
  ⟨3493184,3785760⟩,
  ⟨3493149,3785728⟩,
  ⟨3493113,3785697⟩,
  ⟨3493078,3785666⟩,
  ⟨3493042,3785634⟩,
  ⟨3493007,3785603⟩,
  ⟨3492971,3785571⟩,
  ⟨3492936,3785540⟩,
  ⟨3492900,3785509⟩,
  ⟨3492865,3785477⟩,
  ⟨3492829,3785446⟩,
  ⟨3492794,3785415⟩,
  ⟨3492758,3785383⟩,
  ⟨3492723,3785352⟩
]

theorem screenB541500Block15840_15872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15840 screenB541500Boundary15872 screenB541500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15840 screenB541500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15872_15904 : List CellEndpoint := [
  ⟨3492687,3785321⟩,
  ⟨3492652,3785289⟩,
  ⟨3492617,3785258⟩,
  ⟨3492581,3785227⟩,
  ⟨3492546,3785195⟩,
  ⟨3492510,3785164⟩,
  ⟨3492475,3785133⟩,
  ⟨3492439,3785101⟩,
  ⟨3492404,3785070⟩,
  ⟨3492368,3785039⟩,
  ⟨3492333,3785007⟩,
  ⟨3492297,3784976⟩,
  ⟨3492262,3784945⟩,
  ⟨3492227,3784914⟩,
  ⟨3492191,3784882⟩,
  ⟨3492156,3784851⟩,
  ⟨3492120,3784820⟩,
  ⟨3492085,3784788⟩,
  ⟨3492049,3784757⟩,
  ⟨3492014,3784726⟩,
  ⟨3491979,3784694⟩,
  ⟨3491943,3784663⟩,
  ⟨3491908,3784632⟩,
  ⟨3491872,3784600⟩,
  ⟨3491837,3784569⟩,
  ⟨3491801,3784538⟩,
  ⟨3491766,3784507⟩,
  ⟨3491731,3784475⟩,
  ⟨3491695,3784444⟩,
  ⟨3491660,3784413⟩,
  ⟨3491624,3784381⟩,
  ⟨3491589,3784350⟩
]

theorem screenB541500Block15872_15904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15872 screenB541500Boundary15904 screenB541500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15872 screenB541500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15904_15936 : List CellEndpoint := [
  ⟨3491554,3784319⟩,
  ⟨3491518,3784288⟩,
  ⟨3491483,3784256⟩,
  ⟨3491447,3784225⟩,
  ⟨3491412,3784194⟩,
  ⟨3491377,3784163⟩,
  ⟨3491341,3784131⟩,
  ⟨3491306,3784100⟩,
  ⟨3491270,3784069⟩,
  ⟨3491235,3784037⟩,
  ⟨3491200,3784006⟩,
  ⟨3491164,3783975⟩,
  ⟨3491129,3783944⟩,
  ⟨3491094,3783912⟩,
  ⟨3491058,3783881⟩,
  ⟨3491023,3783850⟩,
  ⟨3490987,3783819⟩,
  ⟨3490952,3783787⟩,
  ⟨3490917,3783756⟩,
  ⟨3490881,3783725⟩,
  ⟨3490846,3783694⟩,
  ⟨3490811,3783662⟩,
  ⟨3490775,3783631⟩,
  ⟨3490740,3783600⟩,
  ⟨3490704,3783569⟩,
  ⟨3490669,3783537⟩,
  ⟨3490634,3783506⟩,
  ⟨3490598,3783475⟩,
  ⟨3490563,3783444⟩,
  ⟨3490528,3783413⟩,
  ⟨3490492,3783381⟩,
  ⟨3490457,3783350⟩
]

theorem screenB541500Block15904_15936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15904 screenB541500Boundary15936 screenB541500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15904 screenB541500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15936_15968 : List CellEndpoint := [
  ⟨3490422,3783319⟩,
  ⟨3490386,3783288⟩,
  ⟨3490351,3783256⟩,
  ⟨3490316,3783225⟩,
  ⟨3490280,3783194⟩,
  ⟨3490245,3783163⟩,
  ⟨3490210,3783132⟩,
  ⟨3490174,3783100⟩,
  ⟨3490139,3783069⟩,
  ⟨3490104,3783038⟩,
  ⟨3490068,3783007⟩,
  ⟨3490033,3782976⟩,
  ⟨3489998,3782944⟩,
  ⟨3489962,3782913⟩,
  ⟨3489927,3782882⟩,
  ⟨3489892,3782851⟩,
  ⟨3489856,3782820⟩,
  ⟨3489821,3782788⟩,
  ⟨3489786,3782757⟩,
  ⟨3489750,3782726⟩,
  ⟨3489715,3782695⟩,
  ⟨3489680,3782664⟩,
  ⟨3489644,3782632⟩,
  ⟨3489609,3782601⟩,
  ⟨3489574,3782570⟩,
  ⟨3489538,3782539⟩,
  ⟨3489503,3782508⟩,
  ⟨3489468,3782476⟩,
  ⟨3489433,3782445⟩,
  ⟨3489397,3782414⟩,
  ⟨3489362,3782383⟩,
  ⟨3489327,3782352⟩
]

theorem screenB541500Block15936_15968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15936 screenB541500Boundary15968 screenB541500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15936 screenB541500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15968_16000 : List CellEndpoint := [
  ⟨3489291,3782321⟩,
  ⟨3489256,3782289⟩,
  ⟨3489221,3782258⟩,
  ⟨3489186,3782227⟩,
  ⟨3489150,3782196⟩,
  ⟨3489115,3782165⟩,
  ⟨3489080,3782134⟩,
  ⟨3489044,3782102⟩,
  ⟨3489009,3782071⟩,
  ⟨3488974,3782040⟩,
  ⟨3488939,3782009⟩,
  ⟨3488903,3781978⟩,
  ⟨3488868,3781947⟩,
  ⟨3488833,3781916⟩,
  ⟨3488797,3781884⟩,
  ⟨3488762,3781853⟩,
  ⟨3488727,3781822⟩,
  ⟨3488692,3781791⟩,
  ⟨3488656,3781760⟩,
  ⟨3488621,3781729⟩,
  ⟨3488586,3781698⟩,
  ⟨3488551,3781666⟩,
  ⟨3488515,3781635⟩,
  ⟨3488480,3781604⟩,
  ⟨3488445,3781573⟩,
  ⟨3488410,3781542⟩,
  ⟨3488374,3781511⟩,
  ⟨3488339,3781480⟩,
  ⟨3488304,3781449⟩,
  ⟨3488269,3781417⟩,
  ⟨3488233,3781386⟩,
  ⟨3488198,3781355⟩
]

theorem screenB541500Block15968_16000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15968 screenB541500Boundary16000 screenB541500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 15968 screenB541500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16000_16032 : List CellEndpoint := [
  ⟨3488163,3781324⟩,
  ⟨3488128,3781293⟩,
  ⟨3488092,3781262⟩,
  ⟨3488057,3781231⟩,
  ⟨3488022,3781200⟩,
  ⟨3487987,3781169⟩,
  ⟨3487951,3781137⟩,
  ⟨3487916,3781106⟩,
  ⟨3487881,3781075⟩,
  ⟨3487846,3781044⟩,
  ⟨3487811,3781013⟩,
  ⟨3487775,3780982⟩,
  ⟨3487740,3780951⟩,
  ⟨3487705,3780920⟩,
  ⟨3487670,3780889⟩,
  ⟨3487634,3780858⟩,
  ⟨3487599,3780827⟩,
  ⟨3487564,3780795⟩,
  ⟨3487529,3780764⟩,
  ⟨3487494,3780733⟩,
  ⟨3487458,3780702⟩,
  ⟨3487423,3780671⟩,
  ⟨3487388,3780640⟩,
  ⟨3487353,3780609⟩,
  ⟨3487318,3780578⟩,
  ⟨3487282,3780547⟩,
  ⟨3487247,3780516⟩,
  ⟨3487212,3780485⟩,
  ⟨3487177,3780454⟩,
  ⟨3487142,3780423⟩,
  ⟨3487106,3780391⟩,
  ⟨3487071,3780360⟩
]

theorem screenB541500Block16000_16032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16000 screenB541500Boundary16032 screenB541500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16000 screenB541500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16032_16064 : List CellEndpoint := [
  ⟨3487036,3780329⟩,
  ⟨3487001,3780298⟩,
  ⟨3486966,3780267⟩,
  ⟨3486930,3780236⟩,
  ⟨3486895,3780205⟩,
  ⟨3486860,3780174⟩,
  ⟨3486825,3780143⟩,
  ⟨3486790,3780112⟩,
  ⟨3486755,3780081⟩,
  ⟨3486719,3780050⟩,
  ⟨3486684,3780019⟩,
  ⟨3486649,3779988⟩,
  ⟨3486614,3779957⟩,
  ⟨3486579,3779926⟩,
  ⟨3486543,3779895⟩,
  ⟨3486508,3779864⟩,
  ⟨3486473,3779833⟩,
  ⟨3486438,3779802⟩,
  ⟨3486403,3779771⟩,
  ⟨3486368,3779740⟩,
  ⟨3486333,3779709⟩,
  ⟨3486297,3779677⟩,
  ⟨3486262,3779646⟩,
  ⟨3486227,3779615⟩,
  ⟨3486192,3779584⟩,
  ⟨3486157,3779553⟩,
  ⟨3486122,3779522⟩,
  ⟨3486086,3779491⟩,
  ⟨3486051,3779460⟩,
  ⟨3486016,3779429⟩,
  ⟨3485981,3779398⟩,
  ⟨3485946,3779367⟩
]

theorem screenB541500Block16032_16064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16032 screenB541500Boundary16064 screenB541500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16032 screenB541500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16064_16096 : List CellEndpoint := [
  ⟨3485911,3779336⟩,
  ⟨3485876,3779305⟩,
  ⟨3485841,3779274⟩,
  ⟨3485805,3779243⟩,
  ⟨3485770,3779212⟩,
  ⟨3485735,3779181⟩,
  ⟨3485700,3779150⟩,
  ⟨3485665,3779119⟩,
  ⟨3485630,3779088⟩,
  ⟨3485595,3779057⟩,
  ⟨3485560,3779026⟩,
  ⟨3485524,3778995⟩,
  ⟨3485489,3778964⟩,
  ⟨3485454,3778933⟩,
  ⟨3485419,3778902⟩,
  ⟨3485384,3778871⟩,
  ⟨3485349,3778841⟩,
  ⟨3485314,3778810⟩,
  ⟨3485279,3778779⟩,
  ⟨3485244,3778748⟩,
  ⟨3485208,3778717⟩,
  ⟨3485173,3778686⟩,
  ⟨3485138,3778655⟩,
  ⟨3485103,3778624⟩,
  ⟨3485068,3778593⟩,
  ⟨3485033,3778562⟩,
  ⟨3484998,3778531⟩,
  ⟨3484963,3778500⟩,
  ⟨3484928,3778469⟩,
  ⟨3484893,3778438⟩,
  ⟨3484858,3778407⟩,
  ⟨3484823,3778376⟩
]

theorem screenB541500Block16064_16096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16064 screenB541500Boundary16096 screenB541500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16064 screenB541500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16096_16128 : List CellEndpoint := [
  ⟨3484787,3778345⟩,
  ⟨3484752,3778314⟩,
  ⟨3484717,3778283⟩,
  ⟨3484682,3778252⟩,
  ⟨3484647,3778221⟩,
  ⟨3484612,3778190⟩,
  ⟨3484577,3778159⟩,
  ⟨3484542,3778128⟩,
  ⟨3484507,3778098⟩,
  ⟨3484472,3778067⟩,
  ⟨3484437,3778036⟩,
  ⟨3484402,3778005⟩,
  ⟨3484367,3777974⟩,
  ⟨3484332,3777943⟩,
  ⟨3484297,3777912⟩,
  ⟨3484261,3777881⟩,
  ⟨3484226,3777850⟩,
  ⟨3484191,3777819⟩,
  ⟨3484156,3777788⟩,
  ⟨3484121,3777757⟩,
  ⟨3484086,3777726⟩,
  ⟨3484051,3777696⟩,
  ⟨3484016,3777665⟩,
  ⟨3483981,3777634⟩,
  ⟨3483946,3777603⟩,
  ⟨3483911,3777572⟩,
  ⟨3483876,3777541⟩,
  ⟨3483841,3777510⟩,
  ⟨3483806,3777479⟩,
  ⟨3483771,3777448⟩,
  ⟨3483736,3777417⟩,
  ⟨3483701,3777386⟩
]

theorem screenB541500Block16096_16128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16096 screenB541500Boundary16128 screenB541500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16096 screenB541500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16128_16160 : List CellEndpoint := [
  ⟨3483666,3777356⟩,
  ⟨3483631,3777325⟩,
  ⟨3483596,3777294⟩,
  ⟨3483561,3777263⟩,
  ⟨3483526,3777232⟩,
  ⟨3483491,3777201⟩,
  ⟨3483456,3777170⟩,
  ⟨3483421,3777139⟩,
  ⟨3483386,3777108⟩,
  ⟨3483351,3777078⟩,
  ⟨3483316,3777047⟩,
  ⟨3483281,3777016⟩,
  ⟨3483246,3776985⟩,
  ⟨3483211,3776954⟩,
  ⟨3483176,3776923⟩,
  ⟨3483141,3776892⟩,
  ⟨3483106,3776861⟩,
  ⟨3483071,3776831⟩,
  ⟨3483036,3776800⟩,
  ⟨3483001,3776769⟩,
  ⟨3482966,3776738⟩,
  ⟨3482931,3776707⟩,
  ⟨3482896,3776676⟩,
  ⟨3482861,3776645⟩,
  ⟨3482826,3776615⟩,
  ⟨3482791,3776584⟩,
  ⟨3482756,3776553⟩,
  ⟨3482721,3776522⟩,
  ⟨3482686,3776491⟩,
  ⟨3482651,3776460⟩,
  ⟨3482616,3776429⟩,
  ⟨3482581,3776399⟩
]

theorem screenB541500Block16128_16160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16128 screenB541500Boundary16160 screenB541500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16128 screenB541500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16160_16192 : List CellEndpoint := [
  ⟨3482546,3776368⟩,
  ⟨3482511,3776337⟩,
  ⟨3482476,3776306⟩,
  ⟨3482441,3776275⟩,
  ⟨3482406,3776244⟩,
  ⟨3482371,3776214⟩,
  ⟨3482336,3776183⟩,
  ⟨3482301,3776152⟩,
  ⟨3482266,3776121⟩,
  ⟨3482231,3776090⟩,
  ⟨3482196,3776059⟩,
  ⟨3482161,3776029⟩,
  ⟨3482126,3775998⟩,
  ⟨3482091,3775967⟩,
  ⟨3482056,3775936⟩,
  ⟨3482021,3775905⟩,
  ⟨3481987,3775875⟩,
  ⟨3481952,3775844⟩,
  ⟨3481917,3775813⟩,
  ⟨3481882,3775782⟩,
  ⟨3481847,3775751⟩,
  ⟨3481812,3775721⟩,
  ⟨3481777,3775690⟩,
  ⟨3481742,3775659⟩,
  ⟨3481707,3775628⟩,
  ⟨3481672,3775597⟩,
  ⟨3481637,3775566⟩,
  ⟨3481602,3775536⟩,
  ⟨3481567,3775505⟩,
  ⟨3481532,3775474⟩,
  ⟨3481497,3775443⟩,
  ⟨3481463,3775413⟩
]

theorem screenB541500Block16160_16192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16160 screenB541500Boundary16192 screenB541500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16160 screenB541500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16192_16224 : List CellEndpoint := [
  ⟨3481428,3775382⟩,
  ⟨3481393,3775351⟩,
  ⟨3481358,3775320⟩,
  ⟨3481323,3775289⟩,
  ⟨3481288,3775259⟩,
  ⟨3481253,3775228⟩,
  ⟨3481218,3775197⟩,
  ⟨3481183,3775166⟩,
  ⟨3481148,3775135⟩,
  ⟨3481113,3775105⟩,
  ⟨3481078,3775074⟩,
  ⟨3481044,3775043⟩,
  ⟨3481009,3775012⟩,
  ⟨3480974,3774982⟩,
  ⟨3480939,3774951⟩,
  ⟨3480904,3774920⟩,
  ⟨3480869,3774889⟩,
  ⟨3480834,3774859⟩,
  ⟨3480799,3774828⟩,
  ⟨3480764,3774797⟩,
  ⟨3480730,3774766⟩,
  ⟨3480695,3774736⟩,
  ⟨3480660,3774705⟩,
  ⟨3480625,3774674⟩,
  ⟨3480590,3774643⟩,
  ⟨3480555,3774613⟩,
  ⟨3480520,3774582⟩,
  ⟨3480485,3774551⟩,
  ⟨3480451,3774520⟩,
  ⟨3480416,3774490⟩,
  ⟨3480381,3774459⟩,
  ⟨3480346,3774428⟩
]

theorem screenB541500Block16192_16224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16192 screenB541500Boundary16224 screenB541500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16192 screenB541500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16224_16256 : List CellEndpoint := [
  ⟨3480311,3774397⟩,
  ⟨3480276,3774367⟩,
  ⟨3480241,3774336⟩,
  ⟨3480206,3774305⟩,
  ⟨3480172,3774274⟩,
  ⟨3480137,3774244⟩,
  ⟨3480102,3774213⟩,
  ⟨3480067,3774182⟩,
  ⟨3480032,3774152⟩,
  ⟨3479997,3774121⟩,
  ⟨3479962,3774090⟩,
  ⟨3479928,3774059⟩,
  ⟨3479893,3774029⟩,
  ⟨3479858,3773998⟩,
  ⟨3479823,3773967⟩,
  ⟨3479788,3773937⟩,
  ⟨3479753,3773906⟩,
  ⟨3479719,3773875⟩,
  ⟨3479684,3773844⟩,
  ⟨3479649,3773814⟩,
  ⟨3479614,3773783⟩,
  ⟨3479579,3773752⟩,
  ⟨3479544,3773722⟩,
  ⟨3479510,3773691⟩,
  ⟨3479475,3773660⟩,
  ⟨3479440,3773630⟩,
  ⟨3479405,3773599⟩,
  ⟨3479370,3773568⟩,
  ⟨3479335,3773537⟩,
  ⟨3479301,3773507⟩,
  ⟨3479266,3773476⟩,
  ⟨3479231,3773445⟩
]

theorem screenB541500Block16224_16256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16224 screenB541500Boundary16256 screenB541500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16224 screenB541500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16256_16288 : List CellEndpoint := [
  ⟨3479196,3773415⟩,
  ⟨3479161,3773384⟩,
  ⟨3479127,3773353⟩,
  ⟨3479092,3773323⟩,
  ⟨3479057,3773292⟩,
  ⟨3479022,3773261⟩,
  ⟨3478987,3773231⟩,
  ⟨3478953,3773200⟩,
  ⟨3478918,3773169⟩,
  ⟨3478883,3773139⟩,
  ⟨3478848,3773108⟩,
  ⟨3478813,3773077⟩,
  ⟨3478779,3773047⟩,
  ⟨3478744,3773016⟩,
  ⟨3478709,3772985⟩,
  ⟨3478674,3772955⟩,
  ⟨3478639,3772924⟩,
  ⟨3478605,3772893⟩,
  ⟨3478570,3772863⟩,
  ⟨3478535,3772832⟩,
  ⟨3478500,3772801⟩,
  ⟨3478465,3772771⟩,
  ⟨3478431,3772740⟩,
  ⟨3478396,3772710⟩,
  ⟨3478361,3772679⟩,
  ⟨3478326,3772648⟩,
  ⟨3478292,3772618⟩,
  ⟨3478257,3772587⟩,
  ⟨3478222,3772556⟩,
  ⟨3478187,3772526⟩,
  ⟨3478153,3772495⟩,
  ⟨3478118,3772464⟩
]

theorem screenB541500Block16256_16288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16256 screenB541500Boundary16288 screenB541500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16256 screenB541500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16288_16320 : List CellEndpoint := [
  ⟨3478083,3772434⟩,
  ⟨3478048,3772403⟩,
  ⟨3478013,3772373⟩,
  ⟨3477979,3772342⟩,
  ⟨3477944,3772311⟩,
  ⟨3477909,3772281⟩,
  ⟨3477874,3772250⟩,
  ⟨3477840,3772219⟩,
  ⟨3477805,3772189⟩,
  ⟨3477770,3772158⟩,
  ⟨3477735,3772128⟩,
  ⟨3477701,3772097⟩,
  ⟨3477666,3772066⟩,
  ⟨3477631,3772036⟩,
  ⟨3477596,3772005⟩,
  ⟨3477562,3771975⟩,
  ⟨3477527,3771944⟩,
  ⟨3477492,3771913⟩,
  ⟨3477458,3771883⟩,
  ⟨3477423,3771852⟩,
  ⟨3477388,3771822⟩,
  ⟨3477353,3771791⟩,
  ⟨3477319,3771760⟩,
  ⟨3477284,3771730⟩,
  ⟨3477249,3771699⟩,
  ⟨3477214,3771669⟩,
  ⟨3477180,3771638⟩,
  ⟨3477145,3771607⟩,
  ⟨3477110,3771577⟩,
  ⟨3477076,3771546⟩,
  ⟨3477041,3771516⟩,
  ⟨3477006,3771485⟩
]

theorem screenB541500Block16288_16320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16288 screenB541500Boundary16320 screenB541500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16288 screenB541500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16320_16352 : List CellEndpoint := [
  ⟨3476971,3771455⟩,
  ⟨3476937,3771424⟩,
  ⟨3476902,3771393⟩,
  ⟨3476867,3771363⟩,
  ⟨3476833,3771332⟩,
  ⟨3476798,3771302⟩,
  ⟨3476763,3771271⟩,
  ⟨3476728,3771241⟩,
  ⟨3476694,3771210⟩,
  ⟨3476659,3771180⟩,
  ⟨3476624,3771149⟩,
  ⟨3476590,3771118⟩,
  ⟨3476555,3771088⟩,
  ⟨3476520,3771057⟩,
  ⟨3476486,3771027⟩,
  ⟨3476451,3770996⟩,
  ⟨3476416,3770966⟩,
  ⟨3476382,3770935⟩,
  ⟨3476347,3770905⟩,
  ⟨3476312,3770874⟩,
  ⟨3476278,3770843⟩,
  ⟨3476243,3770813⟩,
  ⟨3476208,3770782⟩,
  ⟨3476173,3770752⟩,
  ⟨3476139,3770721⟩,
  ⟨3476104,3770691⟩,
  ⟨3476069,3770660⟩,
  ⟨3476035,3770630⟩,
  ⟨3476000,3770599⟩,
  ⟨3475965,3770569⟩,
  ⟨3475931,3770538⟩,
  ⟨3475896,3770508⟩
]

theorem screenB541500Block16320_16352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16320 screenB541500Boundary16352 screenB541500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16320 screenB541500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows16352_16384 : List CellEndpoint := [
  ⟨3475862,3770477⟩,
  ⟨3475827,3770447⟩,
  ⟨3475792,3770416⟩,
  ⟨3475758,3770386⟩,
  ⟨3475723,3770355⟩,
  ⟨3475688,3770324⟩,
  ⟨3475654,3770294⟩,
  ⟨3475619,3770263⟩,
  ⟨3475584,3770233⟩,
  ⟨3475550,3770202⟩,
  ⟨3475515,3770172⟩,
  ⟨3475480,3770141⟩,
  ⟨3475446,3770111⟩,
  ⟨3475411,3770080⟩,
  ⟨3475376,3770050⟩,
  ⟨3475342,3770019⟩,
  ⟨3475307,3769989⟩,
  ⟨3475273,3769958⟩,
  ⟨3475238,3769928⟩,
  ⟨3475203,3769897⟩,
  ⟨3475169,3769867⟩,
  ⟨3475134,3769836⟩,
  ⟨3475099,3769806⟩,
  ⟨3475065,3769776⟩,
  ⟨3475030,3769745⟩,
  ⟨3474996,3769715⟩,
  ⟨3474961,3769684⟩,
  ⟨3474926,3769654⟩,
  ⟨3474892,3769623⟩,
  ⟨3474857,3769593⟩,
  ⟨3474823,3769562⟩,
  ⟨3474788,3769532⟩
]

theorem screenB541500Block16352_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16352 screenB541500Boundary16384 screenB541500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 16352 screenB541500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows15360_15424 : List CellEndpoint := screenB541500Rows15360_15392++screenB541500Rows15392_15424
theorem screenB541500Block15360_15424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary15424 screenB541500Rows15360_15424 :=
  screenB541500Block15360_15392.append screenB541500Block15392_15424

def screenB541500Rows15424_15488 : List CellEndpoint := screenB541500Rows15424_15456++screenB541500Rows15456_15488
theorem screenB541500Block15424_15488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15424 screenB541500Boundary15488 screenB541500Rows15424_15488 :=
  screenB541500Block15424_15456.append screenB541500Block15456_15488

def screenB541500Rows15360_15488 : List CellEndpoint := screenB541500Rows15360_15424++screenB541500Rows15424_15488
theorem screenB541500Block15360_15488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary15488 screenB541500Rows15360_15488 :=
  screenB541500Block15360_15424.append screenB541500Block15424_15488

def screenB541500Rows15488_15552 : List CellEndpoint := screenB541500Rows15488_15520++screenB541500Rows15520_15552
theorem screenB541500Block15488_15552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15488 screenB541500Boundary15552 screenB541500Rows15488_15552 :=
  screenB541500Block15488_15520.append screenB541500Block15520_15552

def screenB541500Rows15552_15616 : List CellEndpoint := screenB541500Rows15552_15584++screenB541500Rows15584_15616
theorem screenB541500Block15552_15616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15552 screenB541500Boundary15616 screenB541500Rows15552_15616 :=
  screenB541500Block15552_15584.append screenB541500Block15584_15616

def screenB541500Rows15488_15616 : List CellEndpoint := screenB541500Rows15488_15552++screenB541500Rows15552_15616
theorem screenB541500Block15488_15616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15488 screenB541500Boundary15616 screenB541500Rows15488_15616 :=
  screenB541500Block15488_15552.append screenB541500Block15552_15616

def screenB541500Rows15360_15616 : List CellEndpoint := screenB541500Rows15360_15488++screenB541500Rows15488_15616
theorem screenB541500Block15360_15616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary15616 screenB541500Rows15360_15616 :=
  screenB541500Block15360_15488.append screenB541500Block15488_15616

def screenB541500Rows15616_15680 : List CellEndpoint := screenB541500Rows15616_15648++screenB541500Rows15648_15680
theorem screenB541500Block15616_15680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15616 screenB541500Boundary15680 screenB541500Rows15616_15680 :=
  screenB541500Block15616_15648.append screenB541500Block15648_15680

def screenB541500Rows15680_15744 : List CellEndpoint := screenB541500Rows15680_15712++screenB541500Rows15712_15744
theorem screenB541500Block15680_15744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15680 screenB541500Boundary15744 screenB541500Rows15680_15744 :=
  screenB541500Block15680_15712.append screenB541500Block15712_15744

def screenB541500Rows15616_15744 : List CellEndpoint := screenB541500Rows15616_15680++screenB541500Rows15680_15744
theorem screenB541500Block15616_15744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15616 screenB541500Boundary15744 screenB541500Rows15616_15744 :=
  screenB541500Block15616_15680.append screenB541500Block15680_15744

def screenB541500Rows15744_15808 : List CellEndpoint := screenB541500Rows15744_15776++screenB541500Rows15776_15808
theorem screenB541500Block15744_15808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15744 screenB541500Boundary15808 screenB541500Rows15744_15808 :=
  screenB541500Block15744_15776.append screenB541500Block15776_15808

def screenB541500Rows15808_15872 : List CellEndpoint := screenB541500Rows15808_15840++screenB541500Rows15840_15872
theorem screenB541500Block15808_15872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15808 screenB541500Boundary15872 screenB541500Rows15808_15872 :=
  screenB541500Block15808_15840.append screenB541500Block15840_15872

def screenB541500Rows15744_15872 : List CellEndpoint := screenB541500Rows15744_15808++screenB541500Rows15808_15872
theorem screenB541500Block15744_15872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15744 screenB541500Boundary15872 screenB541500Rows15744_15872 :=
  screenB541500Block15744_15808.append screenB541500Block15808_15872

def screenB541500Rows15616_15872 : List CellEndpoint := screenB541500Rows15616_15744++screenB541500Rows15744_15872
theorem screenB541500Block15616_15872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15616 screenB541500Boundary15872 screenB541500Rows15616_15872 :=
  screenB541500Block15616_15744.append screenB541500Block15744_15872

def screenB541500Rows15360_15872 : List CellEndpoint := screenB541500Rows15360_15616++screenB541500Rows15616_15872
theorem screenB541500Block15360_15872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary15872 screenB541500Rows15360_15872 :=
  screenB541500Block15360_15616.append screenB541500Block15616_15872

def screenB541500Rows15872_15936 : List CellEndpoint := screenB541500Rows15872_15904++screenB541500Rows15904_15936
theorem screenB541500Block15872_15936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15872 screenB541500Boundary15936 screenB541500Rows15872_15936 :=
  screenB541500Block15872_15904.append screenB541500Block15904_15936

def screenB541500Rows15936_16000 : List CellEndpoint := screenB541500Rows15936_15968++screenB541500Rows15968_16000
theorem screenB541500Block15936_16000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15936 screenB541500Boundary16000 screenB541500Rows15936_16000 :=
  screenB541500Block15936_15968.append screenB541500Block15968_16000

def screenB541500Rows15872_16000 : List CellEndpoint := screenB541500Rows15872_15936++screenB541500Rows15936_16000
theorem screenB541500Block15872_16000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15872 screenB541500Boundary16000 screenB541500Rows15872_16000 :=
  screenB541500Block15872_15936.append screenB541500Block15936_16000

def screenB541500Rows16000_16064 : List CellEndpoint := screenB541500Rows16000_16032++screenB541500Rows16032_16064
theorem screenB541500Block16000_16064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16000 screenB541500Boundary16064 screenB541500Rows16000_16064 :=
  screenB541500Block16000_16032.append screenB541500Block16032_16064

def screenB541500Rows16064_16128 : List CellEndpoint := screenB541500Rows16064_16096++screenB541500Rows16096_16128
theorem screenB541500Block16064_16128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16064 screenB541500Boundary16128 screenB541500Rows16064_16128 :=
  screenB541500Block16064_16096.append screenB541500Block16096_16128

def screenB541500Rows16000_16128 : List CellEndpoint := screenB541500Rows16000_16064++screenB541500Rows16064_16128
theorem screenB541500Block16000_16128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16000 screenB541500Boundary16128 screenB541500Rows16000_16128 :=
  screenB541500Block16000_16064.append screenB541500Block16064_16128

def screenB541500Rows15872_16128 : List CellEndpoint := screenB541500Rows15872_16000++screenB541500Rows16000_16128
theorem screenB541500Block15872_16128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15872 screenB541500Boundary16128 screenB541500Rows15872_16128 :=
  screenB541500Block15872_16000.append screenB541500Block16000_16128

def screenB541500Rows16128_16192 : List CellEndpoint := screenB541500Rows16128_16160++screenB541500Rows16160_16192
theorem screenB541500Block16128_16192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16128 screenB541500Boundary16192 screenB541500Rows16128_16192 :=
  screenB541500Block16128_16160.append screenB541500Block16160_16192

def screenB541500Rows16192_16256 : List CellEndpoint := screenB541500Rows16192_16224++screenB541500Rows16224_16256
theorem screenB541500Block16192_16256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16192 screenB541500Boundary16256 screenB541500Rows16192_16256 :=
  screenB541500Block16192_16224.append screenB541500Block16224_16256

def screenB541500Rows16128_16256 : List CellEndpoint := screenB541500Rows16128_16192++screenB541500Rows16192_16256
theorem screenB541500Block16128_16256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16128 screenB541500Boundary16256 screenB541500Rows16128_16256 :=
  screenB541500Block16128_16192.append screenB541500Block16192_16256

def screenB541500Rows16256_16320 : List CellEndpoint := screenB541500Rows16256_16288++screenB541500Rows16288_16320
theorem screenB541500Block16256_16320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16256 screenB541500Boundary16320 screenB541500Rows16256_16320 :=
  screenB541500Block16256_16288.append screenB541500Block16288_16320

def screenB541500Rows16320_16384 : List CellEndpoint := screenB541500Rows16320_16352++screenB541500Rows16352_16384
theorem screenB541500Block16320_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16320 screenB541500Boundary16384 screenB541500Rows16320_16384 :=
  screenB541500Block16320_16352.append screenB541500Block16352_16384

def screenB541500Rows16256_16384 : List CellEndpoint := screenB541500Rows16256_16320++screenB541500Rows16320_16384
theorem screenB541500Block16256_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16256 screenB541500Boundary16384 screenB541500Rows16256_16384 :=
  screenB541500Block16256_16320.append screenB541500Block16320_16384

def screenB541500Rows16128_16384 : List CellEndpoint := screenB541500Rows16128_16256++screenB541500Rows16256_16384
theorem screenB541500Block16128_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary16128 screenB541500Boundary16384 screenB541500Rows16128_16384 :=
  screenB541500Block16128_16256.append screenB541500Block16256_16384

def screenB541500Rows15872_16384 : List CellEndpoint := screenB541500Rows15872_16128++screenB541500Rows16128_16384
theorem screenB541500Block15872_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15872 screenB541500Boundary16384 screenB541500Rows15872_16384 :=
  screenB541500Block15872_16128.append screenB541500Block16128_16384

def screenB541500Rows15360_16384 : List CellEndpoint := screenB541500Rows15360_15872++screenB541500Rows15872_16384
theorem screenB541500Block15360_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary15360 screenB541500Boundary16384 screenB541500Rows15360_16384 :=
  screenB541500Block15360_15872.append screenB541500Block15872_16384

end V8.RealModel.ScreenGrid
