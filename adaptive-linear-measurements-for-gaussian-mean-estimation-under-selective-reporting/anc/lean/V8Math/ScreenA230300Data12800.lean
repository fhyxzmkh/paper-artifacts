import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows12800_12832 : List CellEndpoint := [
  ⟨3367195,3663829⟩,
  ⟨3367151,3663789⟩,
  ⟨3367106,3663749⟩,
  ⟨3367061,3663709⟩,
  ⟨3367017,3663669⟩,
  ⟨3366972,3663629⟩,
  ⟨3366928,3663589⟩,
  ⟨3366883,3663549⟩,
  ⟨3366839,3663509⟩,
  ⟨3366794,3663469⟩,
  ⟨3366750,3663429⟩,
  ⟨3366705,3663389⟩,
  ⟨3366661,3663349⟩,
  ⟨3366616,3663309⟩,
  ⟨3366572,3663269⟩,
  ⟨3366527,3663229⟩,
  ⟨3366483,3663189⟩,
  ⟨3366438,3663150⟩,
  ⟨3366394,3663110⟩,
  ⟨3366349,3663070⟩,
  ⟨3366305,3663030⟩,
  ⟨3366260,3662990⟩,
  ⟨3366216,3662950⟩,
  ⟨3366171,3662910⟩,
  ⟨3366127,3662870⟩,
  ⟨3366082,3662830⟩,
  ⟨3366038,3662790⟩,
  ⟨3365993,3662750⟩,
  ⟨3365949,3662710⟩,
  ⟨3365904,3662670⟩,
  ⟨3365860,3662630⟩,
  ⟨3365815,3662590⟩
]

theorem screenA230300Block12800_12832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12800 screenA230300Boundary12832 screenA230300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12800 screenA230300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12832_12864 : List CellEndpoint := [
  ⟨3365771,3662551⟩,
  ⟨3365726,3662511⟩,
  ⟨3365682,3662471⟩,
  ⟨3365637,3662431⟩,
  ⟨3365593,3662391⟩,
  ⟨3365548,3662351⟩,
  ⟨3365504,3662311⟩,
  ⟨3365460,3662271⟩,
  ⟨3365415,3662231⟩,
  ⟨3365371,3662191⟩,
  ⟨3365326,3662152⟩,
  ⟨3365282,3662112⟩,
  ⟨3365237,3662072⟩,
  ⟨3365193,3662032⟩,
  ⟨3365149,3661992⟩,
  ⟨3365104,3661952⟩,
  ⟨3365060,3661912⟩,
  ⟨3365015,3661872⟩,
  ⟨3364971,3661833⟩,
  ⟨3364926,3661793⟩,
  ⟨3364882,3661753⟩,
  ⟨3364838,3661713⟩,
  ⟨3364793,3661673⟩,
  ⟨3364749,3661633⟩,
  ⟨3364704,3661593⟩,
  ⟨3364660,3661554⟩,
  ⟨3364616,3661514⟩,
  ⟨3364571,3661474⟩,
  ⟨3364527,3661434⟩,
  ⟨3364482,3661394⟩,
  ⟨3364438,3661354⟩,
  ⟨3364394,3661315⟩
]

theorem screenA230300Block12832_12864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12832 screenA230300Boundary12864 screenA230300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12832 screenA230300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12864_12896 : List CellEndpoint := [
  ⟨3364349,3661275⟩,
  ⟨3364305,3661235⟩,
  ⟨3364261,3661195⟩,
  ⟨3364216,3661155⟩,
  ⟨3364172,3661115⟩,
  ⟨3364127,3661076⟩,
  ⟨3364083,3661036⟩,
  ⟨3364039,3660996⟩,
  ⟨3363994,3660956⟩,
  ⟨3363950,3660916⟩,
  ⟨3363906,3660877⟩,
  ⟨3363861,3660837⟩,
  ⟨3363817,3660797⟩,
  ⟨3363773,3660757⟩,
  ⟨3363728,3660717⟩,
  ⟨3363684,3660678⟩,
  ⟨3363640,3660638⟩,
  ⟨3363595,3660598⟩,
  ⟨3363551,3660558⟩,
  ⟨3363507,3660518⟩,
  ⟨3363462,3660479⟩,
  ⟨3363418,3660439⟩,
  ⟨3363374,3660399⟩,
  ⟨3363329,3660359⟩,
  ⟨3363285,3660320⟩,
  ⟨3363241,3660280⟩,
  ⟨3363196,3660240⟩,
  ⟨3363152,3660200⟩,
  ⟨3363108,3660161⟩,
  ⟨3363063,3660121⟩,
  ⟨3363019,3660081⟩,
  ⟨3362975,3660041⟩
]

theorem screenA230300Block12864_12896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12864 screenA230300Boundary12896 screenA230300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12864 screenA230300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12896_12928 : List CellEndpoint := [
  ⟨3362931,3660002⟩,
  ⟨3362886,3659962⟩,
  ⟨3362842,3659922⟩,
  ⟨3362798,3659882⟩,
  ⟨3362753,3659843⟩,
  ⟨3362709,3659803⟩,
  ⟨3362665,3659763⟩,
  ⟨3362621,3659724⟩,
  ⟨3362576,3659684⟩,
  ⟨3362532,3659644⟩,
  ⟨3362488,3659604⟩,
  ⟨3362444,3659565⟩,
  ⟨3362399,3659525⟩,
  ⟨3362355,3659485⟩,
  ⟨3362311,3659446⟩,
  ⟨3362267,3659406⟩,
  ⟨3362222,3659366⟩,
  ⟨3362178,3659326⟩,
  ⟨3362134,3659287⟩,
  ⟨3362090,3659247⟩,
  ⟨3362045,3659207⟩,
  ⟨3362001,3659168⟩,
  ⟨3361957,3659128⟩,
  ⟨3361913,3659088⟩,
  ⟨3361868,3659049⟩,
  ⟨3361824,3659009⟩,
  ⟨3361780,3658969⟩,
  ⟨3361736,3658930⟩,
  ⟨3361692,3658890⟩,
  ⟨3361647,3658850⟩,
  ⟨3361603,3658811⟩,
  ⟨3361559,3658771⟩
]

theorem screenA230300Block12896_12928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12896 screenA230300Boundary12928 screenA230300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12896 screenA230300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12928_12960 : List CellEndpoint := [
  ⟨3361515,3658731⟩,
  ⟨3361471,3658692⟩,
  ⟨3361426,3658652⟩,
  ⟨3361382,3658612⟩,
  ⟨3361338,3658573⟩,
  ⟨3361294,3658533⟩,
  ⟨3361250,3658493⟩,
  ⟨3361205,3658454⟩,
  ⟨3361161,3658414⟩,
  ⟨3361117,3658375⟩,
  ⟨3361073,3658335⟩,
  ⟨3361029,3658295⟩,
  ⟨3360984,3658256⟩,
  ⟨3360940,3658216⟩,
  ⟨3360896,3658176⟩,
  ⟨3360852,3658137⟩,
  ⟨3360808,3658097⟩,
  ⟨3360763,3658058⟩,
  ⟨3360719,3658018⟩,
  ⟨3360675,3657978⟩,
  ⟨3360631,3657939⟩,
  ⟨3360587,3657899⟩,
  ⟨3360543,3657860⟩,
  ⟨3360498,3657820⟩,
  ⟨3360454,3657780⟩,
  ⟨3360410,3657741⟩,
  ⟨3360366,3657701⟩,
  ⟨3360322,3657662⟩,
  ⟨3360278,3657622⟩,
  ⟨3360234,3657583⟩,
  ⟨3360189,3657543⟩,
  ⟨3360145,3657503⟩
]

theorem screenA230300Block12928_12960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12928 screenA230300Boundary12960 screenA230300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12928 screenA230300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12960_12992 : List CellEndpoint := [
  ⟨3360101,3657464⟩,
  ⟨3360057,3657424⟩,
  ⟨3360013,3657385⟩,
  ⟨3359969,3657345⟩,
  ⟨3359925,3657306⟩,
  ⟨3359881,3657266⟩,
  ⟨3359836,3657226⟩,
  ⟨3359792,3657187⟩,
  ⟨3359748,3657147⟩,
  ⟨3359704,3657108⟩,
  ⟨3359660,3657068⟩,
  ⟨3359616,3657029⟩,
  ⟨3359572,3656989⟩,
  ⟨3359528,3656950⟩,
  ⟨3359484,3656910⟩,
  ⟨3359439,3656871⟩,
  ⟨3359395,3656831⟩,
  ⟨3359351,3656792⟩,
  ⟨3359307,3656752⟩,
  ⟨3359263,3656713⟩,
  ⟨3359219,3656673⟩,
  ⟨3359175,3656633⟩,
  ⟨3359131,3656594⟩,
  ⟨3359087,3656554⟩,
  ⟨3359043,3656515⟩,
  ⟨3358999,3656475⟩,
  ⟨3358955,3656436⟩,
  ⟨3358911,3656396⟩,
  ⟨3358867,3656357⟩,
  ⟨3358822,3656317⟩,
  ⟨3358778,3656278⟩,
  ⟨3358734,3656239⟩
]

theorem screenA230300Block12960_12992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12960 screenA230300Boundary12992 screenA230300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12960 screenA230300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12992_13024 : List CellEndpoint := [
  ⟨3358690,3656199⟩,
  ⟨3358646,3656160⟩,
  ⟨3358602,3656120⟩,
  ⟨3358558,3656081⟩,
  ⟨3358514,3656041⟩,
  ⟨3358470,3656002⟩,
  ⟨3358426,3655962⟩,
  ⟨3358382,3655923⟩,
  ⟨3358338,3655883⟩,
  ⟨3358294,3655844⟩,
  ⟨3358250,3655804⟩,
  ⟨3358206,3655765⟩,
  ⟨3358162,3655725⟩,
  ⟨3358118,3655686⟩,
  ⟨3358074,3655647⟩,
  ⟨3358030,3655607⟩,
  ⟨3357986,3655568⟩,
  ⟨3357942,3655528⟩,
  ⟨3357898,3655489⟩,
  ⟨3357854,3655449⟩,
  ⟨3357810,3655410⟩,
  ⟨3357766,3655370⟩,
  ⟨3357722,3655331⟩,
  ⟨3357678,3655292⟩,
  ⟨3357634,3655252⟩,
  ⟨3357590,3655213⟩,
  ⟨3357546,3655173⟩,
  ⟨3357502,3655134⟩,
  ⟨3357458,3655095⟩,
  ⟨3357414,3655055⟩,
  ⟨3357370,3655016⟩,
  ⟨3357326,3654976⟩
]

theorem screenA230300Block12992_13024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12992 screenA230300Boundary13024 screenA230300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12992 screenA230300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13024_13056 : List CellEndpoint := [
  ⟨3357282,3654937⟩,
  ⟨3357238,3654898⟩,
  ⟨3357194,3654858⟩,
  ⟨3357150,3654819⟩,
  ⟨3357106,3654779⟩,
  ⟨3357063,3654740⟩,
  ⟨3357019,3654701⟩,
  ⟨3356975,3654661⟩,
  ⟨3356931,3654622⟩,
  ⟨3356887,3654582⟩,
  ⟨3356843,3654543⟩,
  ⟨3356799,3654504⟩,
  ⟨3356755,3654464⟩,
  ⟨3356711,3654425⟩,
  ⟨3356667,3654386⟩,
  ⟨3356623,3654346⟩,
  ⟨3356579,3654307⟩,
  ⟨3356535,3654268⟩,
  ⟨3356492,3654228⟩,
  ⟨3356448,3654189⟩,
  ⟨3356404,3654150⟩,
  ⟨3356360,3654110⟩,
  ⟨3356316,3654071⟩,
  ⟨3356272,3654032⟩,
  ⟨3356228,3653992⟩,
  ⟨3356184,3653953⟩,
  ⟨3356140,3653914⟩,
  ⟨3356096,3653874⟩,
  ⟨3356053,3653835⟩,
  ⟨3356009,3653796⟩,
  ⟨3355965,3653756⟩,
  ⟨3355921,3653717⟩
]

theorem screenA230300Block13024_13056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13024 screenA230300Boundary13056 screenA230300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13024 screenA230300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13056_13088 : List CellEndpoint := [
  ⟨3355877,3653678⟩,
  ⟨3355833,3653638⟩,
  ⟨3355789,3653599⟩,
  ⟨3355745,3653560⟩,
  ⟨3355702,3653520⟩,
  ⟨3355658,3653481⟩,
  ⟨3355614,3653442⟩,
  ⟨3355570,3653402⟩,
  ⟨3355526,3653363⟩,
  ⟨3355482,3653324⟩,
  ⟨3355438,3653285⟩,
  ⟨3355394,3653245⟩,
  ⟨3355351,3653206⟩,
  ⟨3355307,3653167⟩,
  ⟨3355263,3653127⟩,
  ⟨3355219,3653088⟩,
  ⟨3355175,3653049⟩,
  ⟨3355131,3653010⟩,
  ⟨3355088,3652970⟩,
  ⟨3355044,3652931⟩,
  ⟨3355000,3652892⟩,
  ⟨3354956,3652853⟩,
  ⟨3354912,3652813⟩,
  ⟨3354868,3652774⟩,
  ⟨3354825,3652735⟩,
  ⟨3354781,3652696⟩,
  ⟨3354737,3652656⟩,
  ⟨3354693,3652617⟩,
  ⟨3354649,3652578⟩,
  ⟨3354606,3652539⟩,
  ⟨3354562,3652499⟩,
  ⟨3354518,3652460⟩
]

theorem screenA230300Block13056_13088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13056 screenA230300Boundary13088 screenA230300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13056 screenA230300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13088_13120 : List CellEndpoint := [
  ⟨3354474,3652421⟩,
  ⟨3354430,3652382⟩,
  ⟨3354387,3652342⟩,
  ⟨3354343,3652303⟩,
  ⟨3354299,3652264⟩,
  ⟨3354255,3652225⟩,
  ⟨3354211,3652186⟩,
  ⟨3354168,3652146⟩,
  ⟨3354124,3652107⟩,
  ⟨3354080,3652068⟩,
  ⟨3354036,3652029⟩,
  ⟨3353993,3651990⟩,
  ⟨3353949,3651950⟩,
  ⟨3353905,3651911⟩,
  ⟨3353861,3651872⟩,
  ⟨3353817,3651833⟩,
  ⟨3353774,3651794⟩,
  ⟨3353730,3651754⟩,
  ⟨3353686,3651715⟩,
  ⟨3353642,3651676⟩,
  ⟨3353599,3651637⟩,
  ⟨3353555,3651598⟩,
  ⟨3353511,3651559⟩,
  ⟨3353467,3651519⟩,
  ⟨3353424,3651480⟩,
  ⟨3353380,3651441⟩,
  ⟨3353336,3651402⟩,
  ⟨3353293,3651363⟩,
  ⟨3353249,3651324⟩,
  ⟨3353205,3651284⟩,
  ⟨3353161,3651245⟩,
  ⟨3353118,3651206⟩
]

theorem screenA230300Block13088_13120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13088 screenA230300Boundary13120 screenA230300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13088 screenA230300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13120_13152 : List CellEndpoint := [
  ⟨3353074,3651167⟩,
  ⟨3353030,3651128⟩,
  ⟨3352986,3651089⟩,
  ⟨3352943,3651050⟩,
  ⟨3352899,3651010⟩,
  ⟨3352855,3650971⟩,
  ⟨3352812,3650932⟩,
  ⟨3352768,3650893⟩,
  ⟨3352724,3650854⟩,
  ⟨3352681,3650815⟩,
  ⟨3352637,3650776⟩,
  ⟨3352593,3650736⟩,
  ⟨3352550,3650697⟩,
  ⟨3352506,3650658⟩,
  ⟨3352462,3650619⟩,
  ⟨3352418,3650580⟩,
  ⟨3352375,3650541⟩,
  ⟨3352331,3650502⟩,
  ⟨3352287,3650463⟩,
  ⟨3352244,3650424⟩,
  ⟨3352200,3650385⟩,
  ⟨3352156,3650345⟩,
  ⟨3352113,3650306⟩,
  ⟨3352069,3650267⟩,
  ⟨3352025,3650228⟩,
  ⟨3351982,3650189⟩,
  ⟨3351938,3650150⟩,
  ⟨3351895,3650111⟩,
  ⟨3351851,3650072⟩,
  ⟨3351807,3650033⟩,
  ⟨3351764,3649994⟩,
  ⟨3351720,3649955⟩
]

theorem screenA230300Block13120_13152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13120 screenA230300Boundary13152 screenA230300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13120 screenA230300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13152_13184 : List CellEndpoint := [
  ⟨3351676,3649916⟩,
  ⟨3351633,3649877⟩,
  ⟨3351589,3649838⟩,
  ⟨3351545,3649798⟩,
  ⟨3351502,3649759⟩,
  ⟨3351458,3649720⟩,
  ⟨3351415,3649681⟩,
  ⟨3351371,3649642⟩,
  ⟨3351327,3649603⟩,
  ⟨3351284,3649564⟩,
  ⟨3351240,3649525⟩,
  ⟨3351197,3649486⟩,
  ⟨3351153,3649447⟩,
  ⟨3351109,3649408⟩,
  ⟨3351066,3649369⟩,
  ⟨3351022,3649330⟩,
  ⟨3350979,3649291⟩,
  ⟨3350935,3649252⟩,
  ⟨3350891,3649213⟩,
  ⟨3350848,3649174⟩,
  ⟨3350804,3649135⟩,
  ⟨3350761,3649096⟩,
  ⟨3350717,3649057⟩,
  ⟨3350673,3649018⟩,
  ⟨3350630,3648979⟩,
  ⟨3350586,3648940⟩,
  ⟨3350543,3648901⟩,
  ⟨3350499,3648862⟩,
  ⟨3350456,3648823⟩,
  ⟨3350412,3648784⟩,
  ⟨3350369,3648745⟩,
  ⟨3350325,3648706⟩
]

theorem screenA230300Block13152_13184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13152 screenA230300Boundary13184 screenA230300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13152 screenA230300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13184_13216 : List CellEndpoint := [
  ⟨3350281,3648667⟩,
  ⟨3350238,3648628⟩,
  ⟨3350194,3648589⟩,
  ⟨3350151,3648550⟩,
  ⟨3350107,3648511⟩,
  ⟨3350064,3648472⟩,
  ⟨3350020,3648433⟩,
  ⟨3349977,3648394⟩,
  ⟨3349933,3648355⟩,
  ⟨3349889,3648316⟩,
  ⟨3349846,3648277⟩,
  ⟨3349802,3648238⟩,
  ⟨3349759,3648199⟩,
  ⟨3349715,3648160⟩,
  ⟨3349672,3648122⟩,
  ⟨3349628,3648083⟩,
  ⟨3349585,3648044⟩,
  ⟨3349541,3648005⟩,
  ⟨3349498,3647966⟩,
  ⟨3349454,3647927⟩,
  ⟨3349411,3647888⟩,
  ⟨3349367,3647849⟩,
  ⟨3349324,3647810⟩,
  ⟨3349280,3647771⟩,
  ⟨3349237,3647732⟩,
  ⟨3349193,3647693⟩,
  ⟨3349150,3647654⟩,
  ⟨3349106,3647616⟩,
  ⟨3349063,3647577⟩,
  ⟨3349019,3647538⟩,
  ⟨3348976,3647499⟩,
  ⟨3348932,3647460⟩
]

theorem screenA230300Block13184_13216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13184 screenA230300Boundary13216 screenA230300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13184 screenA230300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13216_13248 : List CellEndpoint := [
  ⟨3348889,3647421⟩,
  ⟨3348845,3647382⟩,
  ⟨3348802,3647343⟩,
  ⟨3348759,3647304⟩,
  ⟨3348715,3647265⟩,
  ⟨3348672,3647227⟩,
  ⟨3348628,3647188⟩,
  ⟨3348585,3647149⟩,
  ⟨3348541,3647110⟩,
  ⟨3348498,3647071⟩,
  ⟨3348454,3647032⟩,
  ⟨3348411,3646993⟩,
  ⟨3348367,3646954⟩,
  ⟨3348324,3646916⟩,
  ⟨3348281,3646877⟩,
  ⟨3348237,3646838⟩,
  ⟨3348194,3646799⟩,
  ⟨3348150,3646760⟩,
  ⟨3348107,3646721⟩,
  ⟨3348063,3646682⟩,
  ⟨3348020,3646644⟩,
  ⟨3347977,3646605⟩,
  ⟨3347933,3646566⟩,
  ⟨3347890,3646527⟩,
  ⟨3347846,3646488⟩,
  ⟨3347803,3646449⟩,
  ⟨3347760,3646411⟩,
  ⟨3347716,3646372⟩,
  ⟨3347673,3646333⟩,
  ⟨3347629,3646294⟩,
  ⟨3347586,3646255⟩,
  ⟨3347543,3646216⟩
]

theorem screenA230300Block13216_13248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13216 screenA230300Boundary13248 screenA230300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13216 screenA230300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13248_13280 : List CellEndpoint := [
  ⟨3347499,3646178⟩,
  ⟨3347456,3646139⟩,
  ⟨3347412,3646100⟩,
  ⟨3347369,3646061⟩,
  ⟨3347326,3646022⟩,
  ⟨3347282,3645984⟩,
  ⟨3347239,3645945⟩,
  ⟨3347195,3645906⟩,
  ⟨3347152,3645867⟩,
  ⟨3347109,3645828⟩,
  ⟨3347065,3645790⟩,
  ⟨3347022,3645751⟩,
  ⟨3346979,3645712⟩,
  ⟨3346935,3645673⟩,
  ⟨3346892,3645634⟩,
  ⟨3346848,3645596⟩,
  ⟨3346805,3645557⟩,
  ⟨3346762,3645518⟩,
  ⟨3346718,3645479⟩,
  ⟨3346675,3645441⟩,
  ⟨3346632,3645402⟩,
  ⟨3346588,3645363⟩,
  ⟨3346545,3645324⟩,
  ⟨3346502,3645286⟩,
  ⟨3346458,3645247⟩,
  ⟨3346415,3645208⟩,
  ⟨3346372,3645169⟩,
  ⟨3346328,3645131⟩,
  ⟨3346285,3645092⟩,
  ⟨3346242,3645053⟩,
  ⟨3346198,3645014⟩,
  ⟨3346155,3644976⟩
]

theorem screenA230300Block13248_13280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13248 screenA230300Boundary13280 screenA230300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13248 screenA230300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13280_13312 : List CellEndpoint := [
  ⟨3346112,3644937⟩,
  ⟨3346069,3644898⟩,
  ⟨3346025,3644859⟩,
  ⟨3345982,3644821⟩,
  ⟨3345939,3644782⟩,
  ⟨3345895,3644743⟩,
  ⟨3345852,3644705⟩,
  ⟨3345809,3644666⟩,
  ⟨3345765,3644627⟩,
  ⟨3345722,3644588⟩,
  ⟨3345679,3644550⟩,
  ⟨3345636,3644511⟩,
  ⟨3345592,3644472⟩,
  ⟨3345549,3644434⟩,
  ⟨3345506,3644395⟩,
  ⟨3345462,3644356⟩,
  ⟨3345419,3644318⟩,
  ⟨3345376,3644279⟩,
  ⟨3345333,3644240⟩,
  ⟨3345289,3644201⟩,
  ⟨3345246,3644163⟩,
  ⟨3345203,3644124⟩,
  ⟨3345160,3644085⟩,
  ⟨3345116,3644047⟩,
  ⟨3345073,3644008⟩,
  ⟨3345030,3643969⟩,
  ⟨3344987,3643931⟩,
  ⟨3344943,3643892⟩,
  ⟨3344900,3643853⟩,
  ⟨3344857,3643815⟩,
  ⟨3344814,3643776⟩,
  ⟨3344770,3643737⟩
]

theorem screenA230300Block13280_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13280 screenA230300Boundary13312 screenA230300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13280 screenA230300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12800_12864 : List CellEndpoint := screenA230300Rows12800_12832++screenA230300Rows12832_12864
theorem screenA230300Block12800_12864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12800 screenA230300Boundary12864 screenA230300Rows12800_12864 :=
  screenA230300Block12800_12832.append screenA230300Block12832_12864

def screenA230300Rows12864_12928 : List CellEndpoint := screenA230300Rows12864_12896++screenA230300Rows12896_12928
theorem screenA230300Block12864_12928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12864 screenA230300Boundary12928 screenA230300Rows12864_12928 :=
  screenA230300Block12864_12896.append screenA230300Block12896_12928

def screenA230300Rows12800_12928 : List CellEndpoint := screenA230300Rows12800_12864++screenA230300Rows12864_12928
theorem screenA230300Block12800_12928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12800 screenA230300Boundary12928 screenA230300Rows12800_12928 :=
  screenA230300Block12800_12864.append screenA230300Block12864_12928

def screenA230300Rows12928_12992 : List CellEndpoint := screenA230300Rows12928_12960++screenA230300Rows12960_12992
theorem screenA230300Block12928_12992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12928 screenA230300Boundary12992 screenA230300Rows12928_12992 :=
  screenA230300Block12928_12960.append screenA230300Block12960_12992

def screenA230300Rows12992_13056 : List CellEndpoint := screenA230300Rows12992_13024++screenA230300Rows13024_13056
theorem screenA230300Block12992_13056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12992 screenA230300Boundary13056 screenA230300Rows12992_13056 :=
  screenA230300Block12992_13024.append screenA230300Block13024_13056

def screenA230300Rows12928_13056 : List CellEndpoint := screenA230300Rows12928_12992++screenA230300Rows12992_13056
theorem screenA230300Block12928_13056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12928 screenA230300Boundary13056 screenA230300Rows12928_13056 :=
  screenA230300Block12928_12992.append screenA230300Block12992_13056

def screenA230300Rows12800_13056 : List CellEndpoint := screenA230300Rows12800_12928++screenA230300Rows12928_13056
theorem screenA230300Block12800_13056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12800 screenA230300Boundary13056 screenA230300Rows12800_13056 :=
  screenA230300Block12800_12928.append screenA230300Block12928_13056

def screenA230300Rows13056_13120 : List CellEndpoint := screenA230300Rows13056_13088++screenA230300Rows13088_13120
theorem screenA230300Block13056_13120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13056 screenA230300Boundary13120 screenA230300Rows13056_13120 :=
  screenA230300Block13056_13088.append screenA230300Block13088_13120

def screenA230300Rows13120_13184 : List CellEndpoint := screenA230300Rows13120_13152++screenA230300Rows13152_13184
theorem screenA230300Block13120_13184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13120 screenA230300Boundary13184 screenA230300Rows13120_13184 :=
  screenA230300Block13120_13152.append screenA230300Block13152_13184

def screenA230300Rows13056_13184 : List CellEndpoint := screenA230300Rows13056_13120++screenA230300Rows13120_13184
theorem screenA230300Block13056_13184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13056 screenA230300Boundary13184 screenA230300Rows13056_13184 :=
  screenA230300Block13056_13120.append screenA230300Block13120_13184

def screenA230300Rows13184_13248 : List CellEndpoint := screenA230300Rows13184_13216++screenA230300Rows13216_13248
theorem screenA230300Block13184_13248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13184 screenA230300Boundary13248 screenA230300Rows13184_13248 :=
  screenA230300Block13184_13216.append screenA230300Block13216_13248

def screenA230300Rows13248_13312 : List CellEndpoint := screenA230300Rows13248_13280++screenA230300Rows13280_13312
theorem screenA230300Block13248_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13248 screenA230300Boundary13312 screenA230300Rows13248_13312 :=
  screenA230300Block13248_13280.append screenA230300Block13280_13312

def screenA230300Rows13184_13312 : List CellEndpoint := screenA230300Rows13184_13248++screenA230300Rows13248_13312
theorem screenA230300Block13184_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13184 screenA230300Boundary13312 screenA230300Rows13184_13312 :=
  screenA230300Block13184_13248.append screenA230300Block13248_13312

def screenA230300Rows13056_13312 : List CellEndpoint := screenA230300Rows13056_13184++screenA230300Rows13184_13312
theorem screenA230300Block13056_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13056 screenA230300Boundary13312 screenA230300Rows13056_13312 :=
  screenA230300Block13056_13184.append screenA230300Block13184_13312

def screenA230300Rows12800_13312 : List CellEndpoint := screenA230300Rows12800_13056++screenA230300Rows13056_13312
theorem screenA230300Block12800_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12800 screenA230300Boundary13312 screenA230300Rows12800_13312 :=
  screenA230300Block12800_13056.append screenA230300Block13056_13312

end V8.RealModel.ScreenGrid
