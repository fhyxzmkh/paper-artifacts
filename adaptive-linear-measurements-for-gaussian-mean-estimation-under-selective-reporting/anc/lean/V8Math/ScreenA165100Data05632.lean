import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows05632_05664 : List CellEndpoint := [
  ⟨3713955,3983328⟩,
  ⟨3713865,3983244⟩,
  ⟨3713775,3983159⟩,
  ⟨3713685,3983075⟩,
  ⟨3713596,3982991⟩,
  ⟨3713506,3982907⟩,
  ⟨3713416,3982822⟩,
  ⟨3713326,3982738⟩,
  ⟨3713236,3982654⟩,
  ⟨3713146,3982569⟩,
  ⟨3713056,3982485⟩,
  ⟨3712967,3982401⟩,
  ⟨3712877,3982317⟩,
  ⟨3712787,3982233⟩,
  ⟨3712697,3982148⟩,
  ⟨3712608,3982064⟩,
  ⟨3712518,3981980⟩,
  ⟨3712428,3981896⟩,
  ⟨3712338,3981812⟩,
  ⟨3712249,3981728⟩,
  ⟨3712159,3981644⟩,
  ⟨3712069,3981560⟩,
  ⟨3711980,3981476⟩,
  ⟨3711890,3981391⟩,
  ⟨3711801,3981307⟩,
  ⟨3711711,3981223⟩,
  ⟨3711621,3981139⟩,
  ⟨3711532,3981055⟩,
  ⟨3711442,3980971⟩,
  ⟨3711353,3980887⟩,
  ⟨3711263,3980803⟩,
  ⟨3711174,3980720⟩
]

theorem screenA165100Block05632_05664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05632 screenA165100Boundary05664 screenA165100Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5632 screenA165100Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05664_05696 : List CellEndpoint := [
  ⟨3711084,3980636⟩,
  ⟨3710995,3980552⟩,
  ⟨3710905,3980468⟩,
  ⟨3710816,3980384⟩,
  ⟨3710726,3980300⟩,
  ⟨3710637,3980216⟩,
  ⟨3710547,3980132⟩,
  ⟨3710458,3980048⟩,
  ⟨3710369,3979965⟩,
  ⟨3710279,3979881⟩,
  ⟨3710190,3979797⟩,
  ⟨3710100,3979713⟩,
  ⟨3710011,3979629⟩,
  ⟨3709922,3979546⟩,
  ⟨3709832,3979462⟩,
  ⟨3709743,3979378⟩,
  ⟨3709654,3979294⟩,
  ⟨3709565,3979211⟩,
  ⟨3709475,3979127⟩,
  ⟨3709386,3979043⟩,
  ⟨3709297,3978960⟩,
  ⟨3709208,3978876⟩,
  ⟨3709118,3978792⟩,
  ⟨3709029,3978709⟩,
  ⟨3708940,3978625⟩,
  ⟨3708851,3978541⟩,
  ⟨3708762,3978458⟩,
  ⟨3708673,3978374⟩,
  ⟨3708583,3978291⟩,
  ⟨3708494,3978207⟩,
  ⟨3708405,3978124⟩,
  ⟨3708316,3978040⟩
]

theorem screenA165100Block05664_05696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05664 screenA165100Boundary05696 screenA165100Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5664 screenA165100Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05696_05728 : List CellEndpoint := [
  ⟨3708227,3977957⟩,
  ⟨3708138,3977873⟩,
  ⟨3708049,3977790⟩,
  ⟨3707960,3977706⟩,
  ⟨3707871,3977623⟩,
  ⟨3707782,3977539⟩,
  ⟨3707693,3977456⟩,
  ⟨3707604,3977372⟩,
  ⟨3707515,3977289⟩,
  ⟨3707426,3977205⟩,
  ⟨3707337,3977122⟩,
  ⟨3707248,3977039⟩,
  ⟨3707159,3976955⟩,
  ⟨3707070,3976872⟩,
  ⟨3706981,3976789⟩,
  ⟨3706893,3976705⟩,
  ⟨3706804,3976622⟩,
  ⟨3706715,3976539⟩,
  ⟨3706626,3976455⟩,
  ⟨3706537,3976372⟩,
  ⟨3706448,3976289⟩,
  ⟨3706360,3976206⟩,
  ⟨3706271,3976123⟩,
  ⟨3706182,3976039⟩,
  ⟨3706093,3975956⟩,
  ⟨3706005,3975873⟩,
  ⟨3705916,3975790⟩,
  ⟨3705827,3975707⟩,
  ⟨3705739,3975623⟩,
  ⟨3705650,3975540⟩,
  ⟨3705561,3975457⟩,
  ⟨3705473,3975374⟩
]

theorem screenA165100Block05696_05728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05696 screenA165100Boundary05728 screenA165100Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5696 screenA165100Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05728_05760 : List CellEndpoint := [
  ⟨3705384,3975291⟩,
  ⟨3705295,3975208⟩,
  ⟨3705207,3975125⟩,
  ⟨3705118,3975042⟩,
  ⟨3705029,3974959⟩,
  ⟨3704941,3974876⟩,
  ⟨3704852,3974793⟩,
  ⟨3704764,3974710⟩,
  ⟨3704675,3974627⟩,
  ⟨3704587,3974544⟩,
  ⟨3704498,3974461⟩,
  ⟨3704410,3974378⟩,
  ⟨3704321,3974295⟩,
  ⟨3704233,3974212⟩,
  ⟨3704144,3974129⟩,
  ⟨3704056,3974046⟩,
  ⟨3703968,3973963⟩,
  ⟨3703879,3973880⟩,
  ⟨3703791,3973797⟩,
  ⟨3703702,3973714⟩,
  ⟨3703614,3973632⟩,
  ⟨3703526,3973549⟩,
  ⟨3703437,3973466⟩,
  ⟨3703349,3973383⟩,
  ⟨3703261,3973300⟩,
  ⟨3703172,3973218⟩,
  ⟨3703084,3973135⟩,
  ⟨3702996,3973052⟩,
  ⟨3702907,3972969⟩,
  ⟨3702819,3972887⟩,
  ⟨3702731,3972804⟩,
  ⟨3702643,3972721⟩
]

theorem screenA165100Block05728_05760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05728 screenA165100Boundary05760 screenA165100Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5728 screenA165100Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05760_05792 : List CellEndpoint := [
  ⟨3702555,3972639⟩,
  ⟨3702466,3972556⟩,
  ⟨3702378,3972473⟩,
  ⟨3702290,3972391⟩,
  ⟨3702202,3972308⟩,
  ⟨3702114,3972225⟩,
  ⟨3702026,3972143⟩,
  ⟨3701937,3972060⟩,
  ⟨3701849,3971978⟩,
  ⟨3701761,3971895⟩,
  ⟨3701673,3971812⟩,
  ⟨3701585,3971730⟩,
  ⟨3701497,3971647⟩,
  ⟨3701409,3971565⟩,
  ⟨3701321,3971482⟩,
  ⟨3701233,3971400⟩,
  ⟨3701145,3971317⟩,
  ⟨3701057,3971235⟩,
  ⟨3700969,3971152⟩,
  ⟨3700881,3971070⟩,
  ⟨3700793,3970987⟩,
  ⟨3700705,3970905⟩,
  ⟨3700617,3970823⟩,
  ⟨3700529,3970740⟩,
  ⟨3700441,3970658⟩,
  ⟨3700354,3970576⟩,
  ⟨3700266,3970493⟩,
  ⟨3700178,3970411⟩,
  ⟨3700090,3970328⟩,
  ⟨3700002,3970246⟩,
  ⟨3699914,3970164⟩,
  ⟨3699827,3970082⟩
]

theorem screenA165100Block05760_05792 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05760 screenA165100Boundary05792 screenA165100Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5760 screenA165100Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05792_05824 : List CellEndpoint := [
  ⟨3699739,3969999⟩,
  ⟨3699651,3969917⟩,
  ⟨3699563,3969835⟩,
  ⟨3699476,3969753⟩,
  ⟨3699388,3969670⟩,
  ⟨3699300,3969588⟩,
  ⟨3699212,3969506⟩,
  ⟨3699125,3969424⟩,
  ⟨3699037,3969341⟩,
  ⟨3698949,3969259⟩,
  ⟨3698862,3969177⟩,
  ⟨3698774,3969095⟩,
  ⟨3698686,3969013⟩,
  ⟨3698599,3968931⟩,
  ⟨3698511,3968849⟩,
  ⟨3698424,3968767⟩,
  ⟨3698336,3968685⟩,
  ⟨3698248,3968602⟩,
  ⟨3698161,3968520⟩,
  ⟨3698073,3968438⟩,
  ⟨3697986,3968356⟩,
  ⟨3697898,3968274⟩,
  ⟨3697811,3968192⟩,
  ⟨3697723,3968110⟩,
  ⟨3697636,3968028⟩,
  ⟨3697548,3967946⟩,
  ⟨3697461,3967864⟩,
  ⟨3697373,3967782⟩,
  ⟨3697286,3967701⟩,
  ⟨3697199,3967619⟩,
  ⟨3697111,3967537⟩,
  ⟨3697024,3967455⟩
]

theorem screenA165100Block05792_05824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05792 screenA165100Boundary05824 screenA165100Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5792 screenA165100Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05824_05856 : List CellEndpoint := [
  ⟨3696936,3967373⟩,
  ⟨3696849,3967291⟩,
  ⟨3696762,3967209⟩,
  ⟨3696674,3967127⟩,
  ⟨3696587,3967046⟩,
  ⟨3696500,3966964⟩,
  ⟨3696412,3966882⟩,
  ⟨3696325,3966800⟩,
  ⟨3696238,3966718⟩,
  ⟨3696151,3966637⟩,
  ⟨3696063,3966555⟩,
  ⟨3695976,3966473⟩,
  ⟨3695889,3966391⟩,
  ⟨3695802,3966310⟩,
  ⟨3695715,3966228⟩,
  ⟨3695627,3966146⟩,
  ⟨3695540,3966065⟩,
  ⟨3695453,3965983⟩,
  ⟨3695366,3965901⟩,
  ⟨3695279,3965820⟩,
  ⟨3695192,3965738⟩,
  ⟨3695105,3965656⟩,
  ⟨3695018,3965575⟩,
  ⟨3694931,3965493⟩,
  ⟨3694843,3965412⟩,
  ⟨3694756,3965330⟩,
  ⟨3694669,3965249⟩,
  ⟨3694582,3965167⟩,
  ⟨3694495,3965086⟩,
  ⟨3694408,3965004⟩,
  ⟨3694321,3964922⟩,
  ⟨3694234,3964841⟩
]

theorem screenA165100Block05824_05856 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05824 screenA165100Boundary05856 screenA165100Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5824 screenA165100Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05856_05888 : List CellEndpoint := [
  ⟨3694147,3964760⟩,
  ⟨3694061,3964678⟩,
  ⟨3693974,3964597⟩,
  ⟨3693887,3964515⟩,
  ⟨3693800,3964434⟩,
  ⟨3693713,3964352⟩,
  ⟨3693626,3964271⟩,
  ⟨3693539,3964190⟩,
  ⟨3693452,3964108⟩,
  ⟨3693365,3964027⟩,
  ⟨3693279,3963945⟩,
  ⟨3693192,3963864⟩,
  ⟨3693105,3963783⟩,
  ⟨3693018,3963701⟩,
  ⟨3692931,3963620⟩,
  ⟨3692845,3963539⟩,
  ⟨3692758,3963458⟩,
  ⟨3692671,3963376⟩,
  ⟨3692584,3963295⟩,
  ⟨3692498,3963214⟩,
  ⟨3692411,3963133⟩,
  ⟨3692324,3963051⟩,
  ⟨3692238,3962970⟩,
  ⟨3692151,3962889⟩,
  ⟨3692064,3962808⟩,
  ⟨3691978,3962727⟩,
  ⟨3691891,3962645⟩,
  ⟨3691805,3962564⟩,
  ⟨3691718,3962483⟩,
  ⟨3691631,3962402⟩,
  ⟨3691545,3962321⟩,
  ⟨3691458,3962240⟩
]

theorem screenA165100Block05856_05888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05856 screenA165100Boundary05888 screenA165100Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5856 screenA165100Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05888_05920 : List CellEndpoint := [
  ⟨3691372,3962159⟩,
  ⟨3691285,3962078⟩,
  ⟨3691199,3961997⟩,
  ⟨3691112,3961916⟩,
  ⟨3691026,3961835⟩,
  ⟨3690939,3961754⟩,
  ⟨3690853,3961673⟩,
  ⟨3690766,3961592⟩,
  ⟨3690680,3961511⟩,
  ⟨3690593,3961430⟩,
  ⟨3690507,3961349⟩,
  ⟨3690420,3961268⟩,
  ⟨3690334,3961187⟩,
  ⟨3690248,3961106⟩,
  ⟨3690161,3961025⟩,
  ⟨3690075,3960944⟩,
  ⟨3689989,3960863⟩,
  ⟨3689902,3960782⟩,
  ⟨3689816,3960701⟩,
  ⟨3689730,3960621⟩,
  ⟨3689643,3960540⟩,
  ⟨3689557,3960459⟩,
  ⟨3689471,3960378⟩,
  ⟨3689385,3960297⟩,
  ⟨3689298,3960216⟩,
  ⟨3689212,3960136⟩,
  ⟨3689126,3960055⟩,
  ⟨3689040,3959974⟩,
  ⟨3688953,3959893⟩,
  ⟨3688867,3959813⟩,
  ⟨3688781,3959732⟩,
  ⟨3688695,3959651⟩
]

theorem screenA165100Block05888_05920 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05888 screenA165100Boundary05920 screenA165100Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5888 screenA165100Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05920_05952 : List CellEndpoint := [
  ⟨3688609,3959571⟩,
  ⟨3688523,3959490⟩,
  ⟨3688437,3959409⟩,
  ⟨3688350,3959329⟩,
  ⟨3688264,3959248⟩,
  ⟨3688178,3959167⟩,
  ⟨3688092,3959087⟩,
  ⟨3688006,3959006⟩,
  ⟨3687920,3958925⟩,
  ⟨3687834,3958845⟩,
  ⟨3687748,3958764⟩,
  ⟨3687662,3958684⟩,
  ⟨3687576,3958603⟩,
  ⟨3687490,3958523⟩,
  ⟨3687404,3958442⟩,
  ⟨3687318,3958362⟩,
  ⟨3687232,3958281⟩,
  ⟨3687146,3958201⟩,
  ⟨3687060,3958120⟩,
  ⟨3686974,3958040⟩,
  ⟨3686889,3957959⟩,
  ⟨3686803,3957879⟩,
  ⟨3686717,3957798⟩,
  ⟨3686631,3957718⟩,
  ⟨3686545,3957638⟩,
  ⟨3686459,3957557⟩,
  ⟨3686374,3957477⟩,
  ⟨3686288,3957396⟩,
  ⟨3686202,3957316⟩,
  ⟨3686116,3957236⟩,
  ⟨3686030,3957155⟩,
  ⟨3685945,3957075⟩
]

theorem screenA165100Block05920_05952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05920 screenA165100Boundary05952 screenA165100Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5920 screenA165100Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05952_05984 : List CellEndpoint := [
  ⟨3685859,3956995⟩,
  ⟨3685773,3956915⟩,
  ⟨3685687,3956834⟩,
  ⟨3685602,3956754⟩,
  ⟨3685516,3956674⟩,
  ⟨3685430,3956593⟩,
  ⟨3685345,3956513⟩,
  ⟨3685259,3956433⟩,
  ⟨3685173,3956353⟩,
  ⟨3685088,3956273⟩,
  ⟨3685002,3956192⟩,
  ⟨3684917,3956112⟩,
  ⟨3684831,3956032⟩,
  ⟨3684745,3955952⟩,
  ⟨3684660,3955872⟩,
  ⟨3684574,3955792⟩,
  ⟨3684489,3955712⟩,
  ⟨3684403,3955631⟩,
  ⟨3684318,3955551⟩,
  ⟨3684232,3955471⟩,
  ⟨3684147,3955391⟩,
  ⟨3684061,3955311⟩,
  ⟨3683976,3955231⟩,
  ⟨3683890,3955151⟩,
  ⟨3683805,3955071⟩,
  ⟨3683719,3954991⟩,
  ⟨3683634,3954911⟩,
  ⟨3683549,3954831⟩,
  ⟨3683463,3954751⟩,
  ⟨3683378,3954671⟩,
  ⟨3683292,3954591⟩,
  ⟨3683207,3954511⟩
]

theorem screenA165100Block05952_05984 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05952 screenA165100Boundary05984 screenA165100Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5952 screenA165100Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05984_06016 : List CellEndpoint := [
  ⟨3683122,3954431⟩,
  ⟨3683036,3954351⟩,
  ⟨3682951,3954272⟩,
  ⟨3682866,3954192⟩,
  ⟨3682781,3954112⟩,
  ⟨3682695,3954032⟩,
  ⟨3682610,3953952⟩,
  ⟨3682525,3953872⟩,
  ⟨3682439,3953792⟩,
  ⟨3682354,3953713⟩,
  ⟨3682269,3953633⟩,
  ⟨3682184,3953553⟩,
  ⟨3682099,3953473⟩,
  ⟨3682013,3953393⟩,
  ⟨3681928,3953314⟩,
  ⟨3681843,3953234⟩,
  ⟨3681758,3953154⟩,
  ⟨3681673,3953075⟩,
  ⟨3681588,3952995⟩,
  ⟨3681503,3952915⟩,
  ⟨3681417,3952835⟩,
  ⟨3681332,3952756⟩,
  ⟨3681247,3952676⟩,
  ⟨3681162,3952596⟩,
  ⟨3681077,3952517⟩,
  ⟨3680992,3952437⟩,
  ⟨3680907,3952358⟩,
  ⟨3680822,3952278⟩,
  ⟨3680737,3952198⟩,
  ⟨3680652,3952119⟩,
  ⟨3680567,3952039⟩,
  ⟨3680482,3951960⟩
]

theorem screenA165100Block05984_06016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05984 screenA165100Boundary06016 screenA165100Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5984 screenA165100Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06016_06048 : List CellEndpoint := [
  ⟨3680397,3951880⟩,
  ⟨3680312,3951801⟩,
  ⟨3680227,3951721⟩,
  ⟨3680142,3951642⟩,
  ⟨3680058,3951562⟩,
  ⟨3679973,3951483⟩,
  ⟨3679888,3951403⟩,
  ⟨3679803,3951324⟩,
  ⟨3679718,3951244⟩,
  ⟨3679633,3951165⟩,
  ⟨3679548,3951085⟩,
  ⟨3679464,3951006⟩,
  ⟨3679379,3950927⟩,
  ⟨3679294,3950847⟩,
  ⟨3679209,3950768⟩,
  ⟨3679124,3950688⟩,
  ⟨3679040,3950609⟩,
  ⟨3678955,3950530⟩,
  ⟨3678870,3950450⟩,
  ⟨3678785,3950371⟩,
  ⟨3678701,3950292⟩,
  ⟨3678616,3950212⟩,
  ⟨3678531,3950133⟩,
  ⟨3678447,3950054⟩,
  ⟨3678362,3949975⟩,
  ⟨3678277,3949895⟩,
  ⟨3678193,3949816⟩,
  ⟨3678108,3949737⟩,
  ⟨3678023,3949658⟩,
  ⟨3677939,3949578⟩,
  ⟨3677854,3949499⟩,
  ⟨3677770,3949420⟩
]

theorem screenA165100Block06016_06048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06016 screenA165100Boundary06048 screenA165100Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6016 screenA165100Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06048_06080 : List CellEndpoint := [
  ⟨3677685,3949341⟩,
  ⟨3677601,3949262⟩,
  ⟨3677516,3949183⟩,
  ⟨3677432,3949104⟩,
  ⟨3677347,3949024⟩,
  ⟨3677262,3948945⟩,
  ⟨3677178,3948866⟩,
  ⟨3677094,3948787⟩,
  ⟨3677009,3948708⟩,
  ⟨3676925,3948629⟩,
  ⟨3676840,3948550⟩,
  ⟨3676756,3948471⟩,
  ⟨3676671,3948392⟩,
  ⟨3676587,3948313⟩,
  ⟨3676503,3948234⟩,
  ⟨3676418,3948155⟩,
  ⟨3676334,3948076⟩,
  ⟨3676249,3947997⟩,
  ⟨3676165,3947918⟩,
  ⟨3676081,3947839⟩,
  ⟨3675996,3947760⟩,
  ⟨3675912,3947681⟩,
  ⟨3675828,3947602⟩,
  ⟨3675744,3947523⟩,
  ⟨3675659,3947444⟩,
  ⟨3675575,3947366⟩,
  ⟨3675491,3947287⟩,
  ⟨3675407,3947208⟩,
  ⟨3675322,3947129⟩,
  ⟨3675238,3947050⟩,
  ⟨3675154,3946971⟩,
  ⟨3675070,3946893⟩
]

theorem screenA165100Block06048_06080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06048 screenA165100Boundary06080 screenA165100Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6048 screenA165100Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06080_06112 : List CellEndpoint := [
  ⟨3674985,3946814⟩,
  ⟨3674901,3946735⟩,
  ⟨3674817,3946656⟩,
  ⟨3674733,3946577⟩,
  ⟨3674649,3946499⟩,
  ⟨3674565,3946420⟩,
  ⟨3674481,3946341⟩,
  ⟨3674397,3946262⟩,
  ⟨3674312,3946184⟩,
  ⟨3674228,3946105⟩,
  ⟨3674144,3946026⟩,
  ⟨3674060,3945948⟩,
  ⟨3673976,3945869⟩,
  ⟨3673892,3945790⟩,
  ⟨3673808,3945712⟩,
  ⟨3673724,3945633⟩,
  ⟨3673640,3945555⟩,
  ⟨3673556,3945476⟩,
  ⟨3673472,3945397⟩,
  ⟨3673388,3945319⟩,
  ⟨3673304,3945240⟩,
  ⟨3673220,3945162⟩,
  ⟨3673137,3945083⟩,
  ⟨3673053,3945005⟩,
  ⟨3672969,3944926⟩,
  ⟨3672885,3944848⟩,
  ⟨3672801,3944769⟩,
  ⟨3672717,3944691⟩,
  ⟨3672633,3944612⟩,
  ⟨3672549,3944534⟩,
  ⟨3672466,3944455⟩,
  ⟨3672382,3944377⟩
]

theorem screenA165100Block06080_06112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06080 screenA165100Boundary06112 screenA165100Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6080 screenA165100Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06112_06144 : List CellEndpoint := [
  ⟨3672298,3944298⟩,
  ⟨3672214,3944220⟩,
  ⟨3672130,3944141⟩,
  ⟨3672047,3944063⟩,
  ⟨3671963,3943985⟩,
  ⟨3671879,3943906⟩,
  ⟨3671795,3943828⟩,
  ⟨3671712,3943750⟩,
  ⟨3671628,3943671⟩,
  ⟨3671544,3943593⟩,
  ⟨3671461,3943515⟩,
  ⟨3671377,3943436⟩,
  ⟨3671293,3943358⟩,
  ⟨3671210,3943280⟩,
  ⟨3671126,3943201⟩,
  ⟨3671042,3943123⟩,
  ⟨3670959,3943045⟩,
  ⟨3670875,3942967⟩,
  ⟨3670792,3942889⟩,
  ⟨3670708,3942810⟩,
  ⟨3670624,3942732⟩,
  ⟨3670541,3942654⟩,
  ⟨3670457,3942576⟩,
  ⟨3670374,3942498⟩,
  ⟨3670290,3942419⟩,
  ⟨3670207,3942341⟩,
  ⟨3670123,3942263⟩,
  ⟨3670040,3942185⟩,
  ⟨3669956,3942107⟩,
  ⟨3669873,3942029⟩,
  ⟨3669790,3941951⟩,
  ⟨3669706,3941873⟩
]

theorem screenA165100Block06112_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06112 screenA165100Boundary06144 screenA165100Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6112 screenA165100Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05632_05696 : List CellEndpoint := screenA165100Rows05632_05664++screenA165100Rows05664_05696
theorem screenA165100Block05632_05696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05632 screenA165100Boundary05696 screenA165100Rows05632_05696 :=
  screenA165100Block05632_05664.append screenA165100Block05664_05696

def screenA165100Rows05696_05760 : List CellEndpoint := screenA165100Rows05696_05728++screenA165100Rows05728_05760
theorem screenA165100Block05696_05760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05696 screenA165100Boundary05760 screenA165100Rows05696_05760 :=
  screenA165100Block05696_05728.append screenA165100Block05728_05760

def screenA165100Rows05632_05760 : List CellEndpoint := screenA165100Rows05632_05696++screenA165100Rows05696_05760
theorem screenA165100Block05632_05760 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05632 screenA165100Boundary05760 screenA165100Rows05632_05760 :=
  screenA165100Block05632_05696.append screenA165100Block05696_05760

def screenA165100Rows05760_05824 : List CellEndpoint := screenA165100Rows05760_05792++screenA165100Rows05792_05824
theorem screenA165100Block05760_05824 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05760 screenA165100Boundary05824 screenA165100Rows05760_05824 :=
  screenA165100Block05760_05792.append screenA165100Block05792_05824

def screenA165100Rows05824_05888 : List CellEndpoint := screenA165100Rows05824_05856++screenA165100Rows05856_05888
theorem screenA165100Block05824_05888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05824 screenA165100Boundary05888 screenA165100Rows05824_05888 :=
  screenA165100Block05824_05856.append screenA165100Block05856_05888

def screenA165100Rows05760_05888 : List CellEndpoint := screenA165100Rows05760_05824++screenA165100Rows05824_05888
theorem screenA165100Block05760_05888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05760 screenA165100Boundary05888 screenA165100Rows05760_05888 :=
  screenA165100Block05760_05824.append screenA165100Block05824_05888

def screenA165100Rows05632_05888 : List CellEndpoint := screenA165100Rows05632_05760++screenA165100Rows05760_05888
theorem screenA165100Block05632_05888 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05632 screenA165100Boundary05888 screenA165100Rows05632_05888 :=
  screenA165100Block05632_05760.append screenA165100Block05760_05888

def screenA165100Rows05888_05952 : List CellEndpoint := screenA165100Rows05888_05920++screenA165100Rows05920_05952
theorem screenA165100Block05888_05952 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05888 screenA165100Boundary05952 screenA165100Rows05888_05952 :=
  screenA165100Block05888_05920.append screenA165100Block05920_05952

def screenA165100Rows05952_06016 : List CellEndpoint := screenA165100Rows05952_05984++screenA165100Rows05984_06016
theorem screenA165100Block05952_06016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05952 screenA165100Boundary06016 screenA165100Rows05952_06016 :=
  screenA165100Block05952_05984.append screenA165100Block05984_06016

def screenA165100Rows05888_06016 : List CellEndpoint := screenA165100Rows05888_05952++screenA165100Rows05952_06016
theorem screenA165100Block05888_06016 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05888 screenA165100Boundary06016 screenA165100Rows05888_06016 :=
  screenA165100Block05888_05952.append screenA165100Block05952_06016

def screenA165100Rows06016_06080 : List CellEndpoint := screenA165100Rows06016_06048++screenA165100Rows06048_06080
theorem screenA165100Block06016_06080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06016 screenA165100Boundary06080 screenA165100Rows06016_06080 :=
  screenA165100Block06016_06048.append screenA165100Block06048_06080

def screenA165100Rows06080_06144 : List CellEndpoint := screenA165100Rows06080_06112++screenA165100Rows06112_06144
theorem screenA165100Block06080_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06080 screenA165100Boundary06144 screenA165100Rows06080_06144 :=
  screenA165100Block06080_06112.append screenA165100Block06112_06144

def screenA165100Rows06016_06144 : List CellEndpoint := screenA165100Rows06016_06080++screenA165100Rows06080_06144
theorem screenA165100Block06016_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06016 screenA165100Boundary06144 screenA165100Rows06016_06144 :=
  screenA165100Block06016_06080.append screenA165100Block06080_06144

def screenA165100Rows05888_06144 : List CellEndpoint := screenA165100Rows05888_06016++screenA165100Rows06016_06144
theorem screenA165100Block05888_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05888 screenA165100Boundary06144 screenA165100Rows05888_06144 :=
  screenA165100Block05888_06016.append screenA165100Block06016_06144

def screenA165100Rows05632_06144 : List CellEndpoint := screenA165100Rows05632_05888++screenA165100Rows05888_06144
theorem screenA165100Block05632_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05632 screenA165100Boundary06144 screenA165100Rows05632_06144 :=
  screenA165100Block05632_05888.append screenA165100Block05888_06144

end V8.RealModel.ScreenGrid
