import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows09728_09760 : List CellEndpoint := [
  ⟨3425395,3715569⟩,
  ⟨3425338,3715517⟩,
  ⟨3425281,3715465⟩,
  ⟨3425224,3715413⟩,
  ⟨3425167,3715361⟩,
  ⟨3425110,3715309⟩,
  ⟨3425053,3715257⟩,
  ⟨3424997,3715205⟩,
  ⟨3424940,3715153⟩,
  ⟨3424883,3715101⟩,
  ⟨3424826,3715049⟩,
  ⟨3424769,3714997⟩,
  ⟨3424712,3714945⟩,
  ⟨3424655,3714893⟩,
  ⟨3424598,3714841⟩,
  ⟨3424542,3714789⟩,
  ⟨3424485,3714737⟩,
  ⟨3424428,3714686⟩,
  ⟨3424371,3714634⟩,
  ⟨3424314,3714582⟩,
  ⟨3424257,3714530⟩,
  ⟨3424201,3714478⟩,
  ⟨3424144,3714426⟩,
  ⟨3424087,3714374⟩,
  ⟨3424030,3714322⟩,
  ⟨3423973,3714271⟩,
  ⟨3423917,3714219⟩,
  ⟨3423860,3714167⟩,
  ⟨3423803,3714115⟩,
  ⟨3423746,3714063⟩,
  ⟨3423689,3714011⟩,
  ⟨3423633,3713959⟩
]

theorem screenA165100Block09728_09760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09728 screenA165100Boundary09760 screenA165100Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9728 screenA165100Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09760_09792 : List CellEndpoint := [
  ⟨3423576,3713908⟩,
  ⟨3423519,3713856⟩,
  ⟨3423462,3713804⟩,
  ⟨3423406,3713752⟩,
  ⟨3423349,3713700⟩,
  ⟨3423292,3713649⟩,
  ⟨3423235,3713597⟩,
  ⟨3423179,3713545⟩,
  ⟨3423122,3713493⟩,
  ⟨3423065,3713441⟩,
  ⟨3423008,3713390⟩,
  ⟨3422952,3713338⟩,
  ⟨3422895,3713286⟩,
  ⟨3422838,3713234⟩,
  ⟨3422781,3713182⟩,
  ⟨3422725,3713131⟩,
  ⟨3422668,3713079⟩,
  ⟨3422611,3713027⟩,
  ⟨3422555,3712975⟩,
  ⟨3422498,3712924⟩,
  ⟨3422441,3712872⟩,
  ⟨3422385,3712820⟩,
  ⟨3422328,3712768⟩,
  ⟨3422271,3712717⟩,
  ⟨3422215,3712665⟩,
  ⟨3422158,3712613⟩,
  ⟨3422101,3712562⟩,
  ⟨3422045,3712510⟩,
  ⟨3421988,3712458⟩,
  ⟨3421931,3712406⟩,
  ⟨3421875,3712355⟩,
  ⟨3421818,3712303⟩
]

theorem screenA165100Block09760_09792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09760 screenA165100Boundary09792 screenA165100Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9760 screenA165100Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09792_09824 : List CellEndpoint := [
  ⟨3421761,3712251⟩,
  ⟨3421705,3712200⟩,
  ⟨3421648,3712148⟩,
  ⟨3421592,3712096⟩,
  ⟨3421535,3712045⟩,
  ⟨3421478,3711993⟩,
  ⟨3421422,3711941⟩,
  ⟨3421365,3711890⟩,
  ⟨3421309,3711838⟩,
  ⟨3421252,3711786⟩,
  ⟨3421195,3711735⟩,
  ⟨3421139,3711683⟩,
  ⟨3421082,3711632⟩,
  ⟨3421026,3711580⟩,
  ⟨3420969,3711528⟩,
  ⟨3420913,3711477⟩,
  ⟨3420856,3711425⟩,
  ⟨3420799,3711373⟩,
  ⟨3420743,3711322⟩,
  ⟨3420686,3711270⟩,
  ⟨3420630,3711219⟩,
  ⟨3420573,3711167⟩,
  ⟨3420517,3711116⟩,
  ⟨3420460,3711064⟩,
  ⟨3420404,3711012⟩,
  ⟨3420347,3710961⟩,
  ⟨3420291,3710909⟩,
  ⟨3420234,3710858⟩,
  ⟨3420178,3710806⟩,
  ⟨3420121,3710755⟩,
  ⟨3420065,3710703⟩,
  ⟨3420008,3710652⟩
]

theorem screenA165100Block09792_09824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09792 screenA165100Boundary09824 screenA165100Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9792 screenA165100Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09824_09856 : List CellEndpoint := [
  ⟨3419952,3710600⟩,
  ⟨3419895,3710548⟩,
  ⟨3419839,3710497⟩,
  ⟨3419782,3710445⟩,
  ⟨3419726,3710394⟩,
  ⟨3419669,3710342⟩,
  ⟨3419613,3710291⟩,
  ⟨3419557,3710239⟩,
  ⟨3419500,3710188⟩,
  ⟨3419444,3710136⟩,
  ⟨3419387,3710085⟩,
  ⟨3419331,3710033⟩,
  ⟨3419274,3709982⟩,
  ⟨3419218,3709930⟩,
  ⟨3419162,3709879⟩,
  ⟨3419105,3709827⟩,
  ⟨3419049,3709776⟩,
  ⟨3418992,3709725⟩,
  ⟨3418936,3709673⟩,
  ⟨3418880,3709622⟩,
  ⟨3418823,3709570⟩,
  ⟨3418767,3709519⟩,
  ⟨3418710,3709467⟩,
  ⟨3418654,3709416⟩,
  ⟨3418598,3709364⟩,
  ⟨3418541,3709313⟩,
  ⟨3418485,3709262⟩,
  ⟨3418429,3709210⟩,
  ⟨3418372,3709159⟩,
  ⟨3418316,3709107⟩,
  ⟨3418260,3709056⟩,
  ⟨3418203,3709005⟩
]

theorem screenA165100Block09824_09856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09824 screenA165100Boundary09856 screenA165100Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9824 screenA165100Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09856_09888 : List CellEndpoint := [
  ⟨3418147,3708953⟩,
  ⟨3418091,3708902⟩,
  ⟨3418034,3708850⟩,
  ⟨3417978,3708799⟩,
  ⟨3417922,3708748⟩,
  ⟨3417865,3708696⟩,
  ⟨3417809,3708645⟩,
  ⟨3417753,3708594⟩,
  ⟨3417696,3708542⟩,
  ⟨3417640,3708491⟩,
  ⟨3417584,3708440⟩,
  ⟨3417527,3708388⟩,
  ⟨3417471,3708337⟩,
  ⟨3417415,3708286⟩,
  ⟨3417359,3708234⟩,
  ⟨3417302,3708183⟩,
  ⟨3417246,3708132⟩,
  ⟨3417190,3708080⟩,
  ⟨3417134,3708029⟩,
  ⟨3417077,3707978⟩,
  ⟨3417021,3707926⟩,
  ⟨3416965,3707875⟩,
  ⟨3416909,3707824⟩,
  ⟨3416852,3707773⟩,
  ⟨3416796,3707721⟩,
  ⟨3416740,3707670⟩,
  ⟨3416684,3707619⟩,
  ⟨3416628,3707567⟩,
  ⟨3416571,3707516⟩,
  ⟨3416515,3707465⟩,
  ⟨3416459,3707414⟩,
  ⟨3416403,3707362⟩
]

theorem screenA165100Block09856_09888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09856 screenA165100Boundary09888 screenA165100Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9856 screenA165100Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09888_09920 : List CellEndpoint := [
  ⟨3416347,3707311⟩,
  ⟨3416290,3707260⟩,
  ⟨3416234,3707209⟩,
  ⟨3416178,3707158⟩,
  ⟨3416122,3707106⟩,
  ⟨3416066,3707055⟩,
  ⟨3416009,3707004⟩,
  ⟨3415953,3706953⟩,
  ⟨3415897,3706901⟩,
  ⟨3415841,3706850⟩,
  ⟨3415785,3706799⟩,
  ⟨3415729,3706748⟩,
  ⟨3415673,3706697⟩,
  ⟨3415616,3706645⟩,
  ⟨3415560,3706594⟩,
  ⟨3415504,3706543⟩,
  ⟨3415448,3706492⟩,
  ⟨3415392,3706441⟩,
  ⟨3415336,3706390⟩,
  ⟨3415280,3706338⟩,
  ⟨3415224,3706287⟩,
  ⟨3415168,3706236⟩,
  ⟨3415111,3706185⟩,
  ⟨3415055,3706134⟩,
  ⟨3414999,3706083⟩,
  ⟨3414943,3706032⟩,
  ⟨3414887,3705981⟩,
  ⟨3414831,3705929⟩,
  ⟨3414775,3705878⟩,
  ⟨3414719,3705827⟩,
  ⟨3414663,3705776⟩,
  ⟨3414607,3705725⟩
]

theorem screenA165100Block09888_09920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09888 screenA165100Boundary09920 screenA165100Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9888 screenA165100Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09920_09952 : List CellEndpoint := [
  ⟨3414551,3705674⟩,
  ⟨3414495,3705623⟩,
  ⟨3414439,3705572⟩,
  ⟨3414383,3705521⟩,
  ⟨3414327,3705470⟩,
  ⟨3414271,3705418⟩,
  ⟨3414215,3705367⟩,
  ⟨3414159,3705316⟩,
  ⟨3414103,3705265⟩,
  ⟨3414047,3705214⟩,
  ⟨3413991,3705163⟩,
  ⟨3413935,3705112⟩,
  ⟨3413879,3705061⟩,
  ⟨3413823,3705010⟩,
  ⟨3413767,3704959⟩,
  ⟨3413711,3704908⟩,
  ⟨3413655,3704857⟩,
  ⟨3413599,3704806⟩,
  ⟨3413543,3704755⟩,
  ⟨3413487,3704704⟩,
  ⟨3413431,3704653⟩,
  ⟨3413375,3704602⟩,
  ⟨3413319,3704551⟩,
  ⟨3413263,3704500⟩,
  ⟨3413207,3704449⟩,
  ⟨3413151,3704398⟩,
  ⟨3413095,3704347⟩,
  ⟨3413039,3704296⟩,
  ⟨3412983,3704245⟩,
  ⟨3412927,3704194⟩,
  ⟨3412871,3704143⟩,
  ⟨3412816,3704092⟩
]

theorem screenA165100Block09920_09952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09920 screenA165100Boundary09952 screenA165100Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9920 screenA165100Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09952_09984 : List CellEndpoint := [
  ⟨3412760,3704041⟩,
  ⟨3412704,3703990⟩,
  ⟨3412648,3703939⟩,
  ⟨3412592,3703888⟩,
  ⟨3412536,3703837⟩,
  ⟨3412480,3703786⟩,
  ⟨3412424,3703736⟩,
  ⟨3412368,3703685⟩,
  ⟨3412313,3703634⟩,
  ⟨3412257,3703583⟩,
  ⟨3412201,3703532⟩,
  ⟨3412145,3703481⟩,
  ⟨3412089,3703430⟩,
  ⟨3412033,3703379⟩,
  ⟨3411977,3703328⟩,
  ⟨3411922,3703277⟩,
  ⟨3411866,3703226⟩,
  ⟨3411810,3703176⟩,
  ⟨3411754,3703125⟩,
  ⟨3411698,3703074⟩,
  ⟨3411643,3703023⟩,
  ⟨3411587,3702972⟩,
  ⟨3411531,3702921⟩,
  ⟨3411475,3702870⟩,
  ⟨3411419,3702820⟩,
  ⟨3411364,3702769⟩,
  ⟨3411308,3702718⟩,
  ⟨3411252,3702667⟩,
  ⟨3411196,3702616⟩,
  ⟨3411140,3702565⟩,
  ⟨3411085,3702515⟩,
  ⟨3411029,3702464⟩
]

theorem screenA165100Block09952_09984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09952 screenA165100Boundary09984 screenA165100Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9952 screenA165100Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09984_10016 : List CellEndpoint := [
  ⟨3410973,3702413⟩,
  ⟨3410917,3702362⟩,
  ⟨3410862,3702311⟩,
  ⟨3410806,3702261⟩,
  ⟨3410750,3702210⟩,
  ⟨3410694,3702159⟩,
  ⟨3410639,3702108⟩,
  ⟨3410583,3702057⟩,
  ⟨3410527,3702007⟩,
  ⟨3410471,3701956⟩,
  ⟨3410416,3701905⟩,
  ⟨3410360,3701854⟩,
  ⟨3410304,3701804⟩,
  ⟨3410249,3701753⟩,
  ⟨3410193,3701702⟩,
  ⟨3410137,3701651⟩,
  ⟨3410081,3701601⟩,
  ⟨3410026,3701550⟩,
  ⟨3409970,3701499⟩,
  ⟨3409914,3701448⟩,
  ⟨3409859,3701398⟩,
  ⟨3409803,3701347⟩,
  ⟨3409747,3701296⟩,
  ⟨3409692,3701246⟩,
  ⟨3409636,3701195⟩,
  ⟨3409580,3701144⟩,
  ⟨3409525,3701094⟩,
  ⟨3409469,3701043⟩,
  ⟨3409413,3700992⟩,
  ⟨3409358,3700941⟩,
  ⟨3409302,3700891⟩,
  ⟨3409247,3700840⟩
]

theorem screenA165100Block09984_10016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09984 screenA165100Boundary10016 screenA165100Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9984 screenA165100Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10016_10048 : List CellEndpoint := [
  ⟨3409191,3700789⟩,
  ⟨3409135,3700739⟩,
  ⟨3409080,3700688⟩,
  ⟨3409024,3700637⟩,
  ⟨3408968,3700587⟩,
  ⟨3408913,3700536⟩,
  ⟨3408857,3700486⟩,
  ⟨3408802,3700435⟩,
  ⟨3408746,3700384⟩,
  ⟨3408691,3700334⟩,
  ⟨3408635,3700283⟩,
  ⟨3408579,3700232⟩,
  ⟨3408524,3700182⟩,
  ⟨3408468,3700131⟩,
  ⟨3408413,3700081⟩,
  ⟨3408357,3700030⟩,
  ⟨3408302,3699979⟩,
  ⟨3408246,3699929⟩,
  ⟨3408190,3699878⟩,
  ⟨3408135,3699828⟩,
  ⟨3408079,3699777⟩,
  ⟨3408024,3699726⟩,
  ⟨3407968,3699676⟩,
  ⟨3407913,3699625⟩,
  ⟨3407857,3699575⟩,
  ⟨3407802,3699524⟩,
  ⟨3407746,3699474⟩,
  ⟨3407691,3699423⟩,
  ⟨3407635,3699373⟩,
  ⟨3407580,3699322⟩,
  ⟨3407524,3699271⟩,
  ⟨3407469,3699221⟩
]

theorem screenA165100Block10016_10048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10016 screenA165100Boundary10048 screenA165100Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10016 screenA165100Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10048_10080 : List CellEndpoint := [
  ⟨3407413,3699170⟩,
  ⟨3407358,3699120⟩,
  ⟨3407302,3699069⟩,
  ⟨3407247,3699019⟩,
  ⟨3407191,3698968⟩,
  ⟨3407136,3698918⟩,
  ⟨3407081,3698867⟩,
  ⟨3407025,3698817⟩,
  ⟨3406970,3698766⟩,
  ⟨3406914,3698716⟩,
  ⟨3406859,3698665⟩,
  ⟨3406803,3698615⟩,
  ⟨3406748,3698564⟩,
  ⟨3406693,3698514⟩,
  ⟨3406637,3698464⟩,
  ⟨3406582,3698413⟩,
  ⟨3406526,3698363⟩,
  ⟨3406471,3698312⟩,
  ⟨3406416,3698262⟩,
  ⟨3406360,3698211⟩,
  ⟨3406305,3698161⟩,
  ⟨3406249,3698110⟩,
  ⟨3406194,3698060⟩,
  ⟨3406139,3698010⟩,
  ⟨3406083,3697959⟩,
  ⟨3406028,3697909⟩,
  ⟨3405972,3697858⟩,
  ⟨3405917,3697808⟩,
  ⟨3405862,3697758⟩,
  ⟨3405806,3697707⟩,
  ⟨3405751,3697657⟩,
  ⟨3405696,3697606⟩
]

theorem screenA165100Block10048_10080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10048 screenA165100Boundary10080 screenA165100Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10048 screenA165100Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10080_10112 : List CellEndpoint := [
  ⟨3405640,3697556⟩,
  ⟨3405585,3697506⟩,
  ⟨3405530,3697455⟩,
  ⟨3405474,3697405⟩,
  ⟨3405419,3697354⟩,
  ⟨3405364,3697304⟩,
  ⟨3405308,3697254⟩,
  ⟨3405253,3697203⟩,
  ⟨3405198,3697153⟩,
  ⟨3405142,3697103⟩,
  ⟨3405087,3697052⟩,
  ⟨3405032,3697002⟩,
  ⟨3404977,3696952⟩,
  ⟨3404921,3696901⟩,
  ⟨3404866,3696851⟩,
  ⟨3404811,3696801⟩,
  ⟨3404755,3696750⟩,
  ⟨3404700,3696700⟩,
  ⟨3404645,3696650⟩,
  ⟨3404590,3696599⟩,
  ⟨3404534,3696549⟩,
  ⟨3404479,3696499⟩,
  ⟨3404424,3696449⟩,
  ⟨3404369,3696398⟩,
  ⟨3404313,3696348⟩,
  ⟨3404258,3696298⟩,
  ⟨3404203,3696247⟩,
  ⟨3404148,3696197⟩,
  ⟨3404093,3696147⟩,
  ⟨3404037,3696097⟩,
  ⟨3403982,3696046⟩,
  ⟨3403927,3695996⟩
]

theorem screenA165100Block10080_10112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10080 screenA165100Boundary10112 screenA165100Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10080 screenA165100Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10112_10144 : List CellEndpoint := [
  ⟨3403872,3695946⟩,
  ⟨3403816,3695896⟩,
  ⟨3403761,3695845⟩,
  ⟨3403706,3695795⟩,
  ⟨3403651,3695745⟩,
  ⟨3403596,3695695⟩,
  ⟨3403540,3695645⟩,
  ⟨3403485,3695594⟩,
  ⟨3403430,3695544⟩,
  ⟨3403375,3695494⟩,
  ⟨3403320,3695444⟩,
  ⟨3403265,3695394⟩,
  ⟨3403209,3695343⟩,
  ⟨3403154,3695293⟩,
  ⟨3403099,3695243⟩,
  ⟨3403044,3695193⟩,
  ⟨3402989,3695143⟩,
  ⟨3402934,3695092⟩,
  ⟨3402879,3695042⟩,
  ⟨3402823,3694992⟩,
  ⟨3402768,3694942⟩,
  ⟨3402713,3694892⟩,
  ⟨3402658,3694842⟩,
  ⟨3402603,3694792⟩,
  ⟨3402548,3694741⟩,
  ⟨3402493,3694691⟩,
  ⟨3402438,3694641⟩,
  ⟨3402383,3694591⟩,
  ⟨3402328,3694541⟩,
  ⟨3402272,3694491⟩,
  ⟨3402217,3694441⟩,
  ⟨3402162,3694391⟩
]

theorem screenA165100Block10112_10144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10112 screenA165100Boundary10144 screenA165100Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10112 screenA165100Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10144_10176 : List CellEndpoint := [
  ⟨3402107,3694340⟩,
  ⟨3402052,3694290⟩,
  ⟨3401997,3694240⟩,
  ⟨3401942,3694190⟩,
  ⟨3401887,3694140⟩,
  ⟨3401832,3694090⟩,
  ⟨3401777,3694040⟩,
  ⟨3401722,3693990⟩,
  ⟨3401667,3693940⟩,
  ⟨3401612,3693890⟩,
  ⟨3401557,3693840⟩,
  ⟨3401502,3693790⟩,
  ⟨3401447,3693740⟩,
  ⟨3401392,3693689⟩,
  ⟨3401337,3693639⟩,
  ⟨3401282,3693589⟩,
  ⟨3401227,3693539⟩,
  ⟨3401172,3693489⟩,
  ⟨3401117,3693439⟩,
  ⟨3401062,3693389⟩,
  ⟨3401007,3693339⟩,
  ⟨3400952,3693289⟩,
  ⟨3400897,3693239⟩,
  ⟨3400842,3693189⟩,
  ⟨3400787,3693139⟩,
  ⟨3400732,3693089⟩,
  ⟨3400677,3693039⟩,
  ⟨3400622,3692989⟩,
  ⟨3400567,3692939⟩,
  ⟨3400512,3692889⟩,
  ⟨3400457,3692839⟩,
  ⟨3400402,3692789⟩
]

theorem screenA165100Block10144_10176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10144 screenA165100Boundary10176 screenA165100Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10144 screenA165100Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10176_10208 : List CellEndpoint := [
  ⟨3400347,3692739⟩,
  ⟨3400292,3692689⟩,
  ⟨3400238,3692639⟩,
  ⟨3400183,3692589⟩,
  ⟨3400128,3692540⟩,
  ⟨3400073,3692490⟩,
  ⟨3400018,3692440⟩,
  ⟨3399963,3692390⟩,
  ⟨3399908,3692340⟩,
  ⟨3399853,3692290⟩,
  ⟨3399798,3692240⟩,
  ⟨3399743,3692190⟩,
  ⟨3399689,3692140⟩,
  ⟨3399634,3692090⟩,
  ⟨3399579,3692040⟩,
  ⟨3399524,3691990⟩,
  ⟨3399469,3691940⟩,
  ⟨3399414,3691891⟩,
  ⟨3399359,3691841⟩,
  ⟨3399305,3691791⟩,
  ⟨3399250,3691741⟩,
  ⟨3399195,3691691⟩,
  ⟨3399140,3691641⟩,
  ⟨3399085,3691591⟩,
  ⟨3399030,3691541⟩,
  ⟨3398976,3691492⟩,
  ⟨3398921,3691442⟩,
  ⟨3398866,3691392⟩,
  ⟨3398811,3691342⟩,
  ⟨3398756,3691292⟩,
  ⟨3398702,3691242⟩,
  ⟨3398647,3691193⟩
]

theorem screenA165100Block10176_10208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10176 screenA165100Boundary10208 screenA165100Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10176 screenA165100Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows10208_10240 : List CellEndpoint := [
  ⟨3398592,3691143⟩,
  ⟨3398537,3691093⟩,
  ⟨3398482,3691043⟩,
  ⟨3398428,3690993⟩,
  ⟨3398373,3690943⟩,
  ⟨3398318,3690894⟩,
  ⟨3398263,3690844⟩,
  ⟨3398209,3690794⟩,
  ⟨3398154,3690744⟩,
  ⟨3398099,3690694⟩,
  ⟨3398044,3690645⟩,
  ⟨3397990,3690595⟩,
  ⟨3397935,3690545⟩,
  ⟨3397880,3690495⟩,
  ⟨3397825,3690446⟩,
  ⟨3397771,3690396⟩,
  ⟨3397716,3690346⟩,
  ⟨3397661,3690296⟩,
  ⟨3397606,3690246⟩,
  ⟨3397552,3690197⟩,
  ⟨3397497,3690147⟩,
  ⟨3397442,3690097⟩,
  ⟨3397388,3690048⟩,
  ⟨3397333,3689998⟩,
  ⟨3397278,3689948⟩,
  ⟨3397223,3689898⟩,
  ⟨3397169,3689849⟩,
  ⟨3397114,3689799⟩,
  ⟨3397059,3689749⟩,
  ⟨3397005,3689699⟩,
  ⟨3396950,3689650⟩,
  ⟨3396895,3689600⟩
]

theorem screenA165100Block10208_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10208 screenA165100Boundary10240 screenA165100Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 10208 screenA165100Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09728_09792 : List CellEndpoint := screenA165100Rows09728_09760++screenA165100Rows09760_09792
theorem screenA165100Block09728_09792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09728 screenA165100Boundary09792 screenA165100Rows09728_09792 :=
  screenA165100Block09728_09760.append screenA165100Block09760_09792

def screenA165100Rows09792_09856 : List CellEndpoint := screenA165100Rows09792_09824++screenA165100Rows09824_09856
theorem screenA165100Block09792_09856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09792 screenA165100Boundary09856 screenA165100Rows09792_09856 :=
  screenA165100Block09792_09824.append screenA165100Block09824_09856

def screenA165100Rows09728_09856 : List CellEndpoint := screenA165100Rows09728_09792++screenA165100Rows09792_09856
theorem screenA165100Block09728_09856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09728 screenA165100Boundary09856 screenA165100Rows09728_09856 :=
  screenA165100Block09728_09792.append screenA165100Block09792_09856

def screenA165100Rows09856_09920 : List CellEndpoint := screenA165100Rows09856_09888++screenA165100Rows09888_09920
theorem screenA165100Block09856_09920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09856 screenA165100Boundary09920 screenA165100Rows09856_09920 :=
  screenA165100Block09856_09888.append screenA165100Block09888_09920

def screenA165100Rows09920_09984 : List CellEndpoint := screenA165100Rows09920_09952++screenA165100Rows09952_09984
theorem screenA165100Block09920_09984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09920 screenA165100Boundary09984 screenA165100Rows09920_09984 :=
  screenA165100Block09920_09952.append screenA165100Block09952_09984

def screenA165100Rows09856_09984 : List CellEndpoint := screenA165100Rows09856_09920++screenA165100Rows09920_09984
theorem screenA165100Block09856_09984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09856 screenA165100Boundary09984 screenA165100Rows09856_09984 :=
  screenA165100Block09856_09920.append screenA165100Block09920_09984

def screenA165100Rows09728_09984 : List CellEndpoint := screenA165100Rows09728_09856++screenA165100Rows09856_09984
theorem screenA165100Block09728_09984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09728 screenA165100Boundary09984 screenA165100Rows09728_09984 :=
  screenA165100Block09728_09856.append screenA165100Block09856_09984

def screenA165100Rows09984_10048 : List CellEndpoint := screenA165100Rows09984_10016++screenA165100Rows10016_10048
theorem screenA165100Block09984_10048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09984 screenA165100Boundary10048 screenA165100Rows09984_10048 :=
  screenA165100Block09984_10016.append screenA165100Block10016_10048

def screenA165100Rows10048_10112 : List CellEndpoint := screenA165100Rows10048_10080++screenA165100Rows10080_10112
theorem screenA165100Block10048_10112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10048 screenA165100Boundary10112 screenA165100Rows10048_10112 :=
  screenA165100Block10048_10080.append screenA165100Block10080_10112

def screenA165100Rows09984_10112 : List CellEndpoint := screenA165100Rows09984_10048++screenA165100Rows10048_10112
theorem screenA165100Block09984_10112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09984 screenA165100Boundary10112 screenA165100Rows09984_10112 :=
  screenA165100Block09984_10048.append screenA165100Block10048_10112

def screenA165100Rows10112_10176 : List CellEndpoint := screenA165100Rows10112_10144++screenA165100Rows10144_10176
theorem screenA165100Block10112_10176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10112 screenA165100Boundary10176 screenA165100Rows10112_10176 :=
  screenA165100Block10112_10144.append screenA165100Block10144_10176

def screenA165100Rows10176_10240 : List CellEndpoint := screenA165100Rows10176_10208++screenA165100Rows10208_10240
theorem screenA165100Block10176_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10176 screenA165100Boundary10240 screenA165100Rows10176_10240 :=
  screenA165100Block10176_10208.append screenA165100Block10208_10240

def screenA165100Rows10112_10240 : List CellEndpoint := screenA165100Rows10112_10176++screenA165100Rows10176_10240
theorem screenA165100Block10112_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10112 screenA165100Boundary10240 screenA165100Rows10112_10240 :=
  screenA165100Block10112_10176.append screenA165100Block10176_10240

def screenA165100Rows09984_10240 : List CellEndpoint := screenA165100Rows09984_10112++screenA165100Rows10112_10240
theorem screenA165100Block09984_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09984 screenA165100Boundary10240 screenA165100Rows09984_10240 :=
  screenA165100Block09984_10112.append screenA165100Block10112_10240

def screenA165100Rows09728_10240 : List CellEndpoint := screenA165100Rows09728_09984++screenA165100Rows09984_10240
theorem screenA165100Block09728_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09728 screenA165100Boundary10240 screenA165100Rows09728_10240 :=
  screenA165100Block09728_09984.append screenA165100Block09984_10240

end V8.RealModel.ScreenGrid
