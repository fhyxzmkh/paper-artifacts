import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows06656_06688 : List CellEndpoint := [
  ⟨3716822,3986034⟩,
  ⟨3716746,3985962⟩,
  ⟨3716670,3985891⟩,
  ⟨3716594,3985820⟩,
  ⟨3716518,3985749⟩,
  ⟨3716442,3985677⟩,
  ⟨3716366,3985606⟩,
  ⟨3716290,3985535⟩,
  ⟨3716214,3985463⟩,
  ⟨3716138,3985392⟩,
  ⟨3716062,3985321⟩,
  ⟨3715986,3985250⟩,
  ⟨3715910,3985178⟩,
  ⟨3715834,3985107⟩,
  ⟨3715758,3985036⟩,
  ⟨3715682,3984965⟩,
  ⟨3715606,3984894⟩,
  ⟨3715530,3984822⟩,
  ⟨3715454,3984751⟩,
  ⟨3715378,3984680⟩,
  ⟨3715302,3984609⟩,
  ⟨3715226,3984538⟩,
  ⟨3715150,3984467⟩,
  ⟨3715075,3984396⟩,
  ⟨3714999,3984325⟩,
  ⟨3714923,3984253⟩,
  ⟨3714847,3984182⟩,
  ⟨3714771,3984111⟩,
  ⟨3714695,3984040⟩,
  ⟨3714619,3983969⟩,
  ⟨3714544,3983898⟩,
  ⟨3714468,3983827⟩
]

theorem screenA230300Block06656_06688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06656 screenA230300Boundary06688 screenA230300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6656 screenA230300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06688_06720 : List CellEndpoint := [
  ⟨3714392,3983756⟩,
  ⟨3714316,3983685⟩,
  ⟨3714241,3983614⟩,
  ⟨3714165,3983543⟩,
  ⟨3714089,3983472⟩,
  ⟨3714013,3983401⟩,
  ⟨3713938,3983330⟩,
  ⟨3713862,3983259⟩,
  ⟨3713786,3983188⟩,
  ⟨3713711,3983117⟩,
  ⟨3713635,3983046⟩,
  ⟨3713559,3982975⟩,
  ⟨3713483,3982904⟩,
  ⟨3713408,3982833⟩,
  ⟨3713332,3982762⟩,
  ⟨3713257,3982692⟩,
  ⟨3713181,3982621⟩,
  ⟨3713105,3982550⟩,
  ⟨3713030,3982479⟩,
  ⟨3712954,3982408⟩,
  ⟨3712879,3982337⟩,
  ⟨3712803,3982266⟩,
  ⟨3712727,3982196⟩,
  ⟨3712652,3982125⟩,
  ⟨3712576,3982054⟩,
  ⟨3712501,3981983⟩,
  ⟨3712425,3981912⟩,
  ⟨3712350,3981842⟩,
  ⟨3712274,3981771⟩,
  ⟨3712199,3981700⟩,
  ⟨3712123,3981629⟩,
  ⟨3712048,3981559⟩
]

theorem screenA230300Block06688_06720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06688 screenA230300Boundary06720 screenA230300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6688 screenA230300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06720_06752 : List CellEndpoint := [
  ⟨3711972,3981488⟩,
  ⟨3711897,3981417⟩,
  ⟨3711821,3981346⟩,
  ⟨3711746,3981276⟩,
  ⟨3711671,3981205⟩,
  ⟨3711595,3981134⟩,
  ⟨3711520,3981064⟩,
  ⟨3711444,3980993⟩,
  ⟨3711369,3980922⟩,
  ⟨3711293,3980852⟩,
  ⟨3711218,3980781⟩,
  ⟨3711143,3980710⟩,
  ⟨3711067,3980640⟩,
  ⟨3710992,3980569⟩,
  ⟨3710917,3980499⟩,
  ⟨3710841,3980428⟩,
  ⟨3710766,3980357⟩,
  ⟨3710691,3980287⟩,
  ⟨3710615,3980216⟩,
  ⟨3710540,3980146⟩,
  ⟨3710465,3980075⟩,
  ⟨3710390,3980005⟩,
  ⟨3710314,3979934⟩,
  ⟨3710239,3979864⟩,
  ⟨3710164,3979793⟩,
  ⟨3710089,3979723⟩,
  ⟨3710013,3979652⟩,
  ⟨3709938,3979582⟩,
  ⟨3709863,3979511⟩,
  ⟨3709788,3979441⟩,
  ⟨3709713,3979370⟩,
  ⟨3709638,3979300⟩
]

theorem screenA230300Block06720_06752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06720 screenA230300Boundary06752 screenA230300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6720 screenA230300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06752_06784 : List CellEndpoint := [
  ⟨3709562,3979229⟩,
  ⟨3709487,3979159⟩,
  ⟨3709412,3979089⟩,
  ⟨3709337,3979018⟩,
  ⟨3709262,3978948⟩,
  ⟨3709187,3978877⟩,
  ⟨3709112,3978807⟩,
  ⟨3709037,3978737⟩,
  ⟨3708961,3978666⟩,
  ⟨3708886,3978596⟩,
  ⟨3708811,3978526⟩,
  ⟨3708736,3978455⟩,
  ⟨3708661,3978385⟩,
  ⟨3708586,3978315⟩,
  ⟨3708511,3978244⟩,
  ⟨3708436,3978174⟩,
  ⟨3708361,3978104⟩,
  ⟨3708286,3978033⟩,
  ⟨3708211,3977963⟩,
  ⟨3708136,3977893⟩,
  ⟨3708061,3977823⟩,
  ⟨3707986,3977752⟩,
  ⟨3707911,3977682⟩,
  ⟨3707836,3977612⟩,
  ⟨3707761,3977542⟩,
  ⟨3707686,3977472⟩,
  ⟨3707612,3977401⟩,
  ⟨3707537,3977331⟩,
  ⟨3707462,3977261⟩,
  ⟨3707387,3977191⟩,
  ⟨3707312,3977121⟩,
  ⟨3707237,3977051⟩
]

theorem screenA230300Block06752_06784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06752 screenA230300Boundary06784 screenA230300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6752 screenA230300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06784_06816 : List CellEndpoint := [
  ⟨3707162,3976980⟩,
  ⟨3707087,3976910⟩,
  ⟨3707013,3976840⟩,
  ⟨3706938,3976770⟩,
  ⟨3706863,3976700⟩,
  ⟨3706788,3976630⟩,
  ⟨3706713,3976560⟩,
  ⟨3706639,3976490⟩,
  ⟨3706564,3976420⟩,
  ⟨3706489,3976350⟩,
  ⟨3706414,3976280⟩,
  ⟨3706339,3976210⟩,
  ⟨3706265,3976139⟩,
  ⟨3706190,3976069⟩,
  ⟨3706115,3975999⟩,
  ⟨3706041,3975929⟩,
  ⟨3705966,3975859⟩,
  ⟨3705891,3975790⟩,
  ⟨3705816,3975720⟩,
  ⟨3705742,3975650⟩,
  ⟨3705667,3975580⟩,
  ⟨3705593,3975510⟩,
  ⟨3705518,3975440⟩,
  ⟨3705443,3975370⟩,
  ⟨3705369,3975300⟩,
  ⟨3705294,3975230⟩,
  ⟨3705219,3975160⟩,
  ⟨3705145,3975090⟩,
  ⟨3705070,3975020⟩,
  ⟨3704996,3974950⟩,
  ⟨3704921,3974881⟩,
  ⟨3704846,3974811⟩
]

theorem screenA230300Block06784_06816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06784 screenA230300Boundary06816 screenA230300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6784 screenA230300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06816_06848 : List CellEndpoint := [
  ⟨3704772,3974741⟩,
  ⟨3704697,3974671⟩,
  ⟨3704623,3974601⟩,
  ⟨3704548,3974531⟩,
  ⟨3704474,3974462⟩,
  ⟨3704399,3974392⟩,
  ⟨3704325,3974322⟩,
  ⟨3704250,3974252⟩,
  ⟨3704176,3974182⟩,
  ⟨3704101,3974113⟩,
  ⟨3704027,3974043⟩,
  ⟨3703953,3973973⟩,
  ⟨3703878,3973904⟩,
  ⟨3703804,3973834⟩,
  ⟨3703729,3973764⟩,
  ⟨3703655,3973694⟩,
  ⟨3703580,3973625⟩,
  ⟨3703506,3973555⟩,
  ⟨3703432,3973485⟩,
  ⟨3703357,3973416⟩,
  ⟨3703283,3973346⟩,
  ⟨3703209,3973276⟩,
  ⟨3703134,3973207⟩,
  ⟨3703060,3973137⟩,
  ⟨3702986,3973067⟩,
  ⟨3702911,3972998⟩,
  ⟨3702837,3972928⟩,
  ⟨3702763,3972859⟩,
  ⟨3702688,3972789⟩,
  ⟨3702614,3972719⟩,
  ⟨3702540,3972650⟩,
  ⟨3702466,3972580⟩
]

theorem screenA230300Block06816_06848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06816 screenA230300Boundary06848 screenA230300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6816 screenA230300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06848_06880 : List CellEndpoint := [
  ⟨3702391,3972511⟩,
  ⟨3702317,3972441⟩,
  ⟨3702243,3972372⟩,
  ⟨3702169,3972302⟩,
  ⟨3702094,3972233⟩,
  ⟨3702020,3972163⟩,
  ⟨3701946,3972094⟩,
  ⟨3701872,3972024⟩,
  ⟨3701798,3971955⟩,
  ⟨3701724,3971885⟩,
  ⟨3701649,3971816⟩,
  ⟨3701575,3971746⟩,
  ⟨3701501,3971677⟩,
  ⟨3701427,3971607⟩,
  ⟨3701353,3971538⟩,
  ⟨3701279,3971469⟩,
  ⟨3701205,3971399⟩,
  ⟨3701131,3971330⟩,
  ⟨3701057,3971260⟩,
  ⟨3700982,3971191⟩,
  ⟨3700908,3971122⟩,
  ⟨3700834,3971052⟩,
  ⟨3700760,3970983⟩,
  ⟨3700686,3970914⟩,
  ⟨3700612,3970844⟩,
  ⟨3700538,3970775⟩,
  ⟨3700464,3970706⟩,
  ⟨3700390,3970636⟩,
  ⟨3700316,3970567⟩,
  ⟨3700242,3970498⟩,
  ⟨3700168,3970428⟩,
  ⟨3700094,3970359⟩
]

theorem screenA230300Block06848_06880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06848 screenA230300Boundary06880 screenA230300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6848 screenA230300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06880_06912 : List CellEndpoint := [
  ⟨3700020,3970290⟩,
  ⟨3699946,3970221⟩,
  ⟨3699872,3970151⟩,
  ⟨3699799,3970082⟩,
  ⟨3699725,3970013⟩,
  ⟨3699651,3969944⟩,
  ⟨3699577,3969874⟩,
  ⟨3699503,3969805⟩,
  ⟨3699429,3969736⟩,
  ⟨3699355,3969667⟩,
  ⟨3699281,3969598⟩,
  ⟨3699207,3969529⟩,
  ⟨3699134,3969459⟩,
  ⟨3699060,3969390⟩,
  ⟨3698986,3969321⟩,
  ⟨3698912,3969252⟩,
  ⟨3698838,3969183⟩,
  ⟨3698765,3969114⟩,
  ⟨3698691,3969045⟩,
  ⟨3698617,3968976⟩,
  ⟨3698543,3968906⟩,
  ⟨3698469,3968837⟩,
  ⟨3698396,3968768⟩,
  ⟨3698322,3968699⟩,
  ⟨3698248,3968630⟩,
  ⟨3698174,3968561⟩,
  ⟨3698101,3968492⟩,
  ⟨3698027,3968423⟩,
  ⟨3697953,3968354⟩,
  ⟨3697880,3968285⟩,
  ⟨3697806,3968216⟩,
  ⟨3697732,3968147⟩
]

theorem screenA230300Block06880_06912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06880 screenA230300Boundary06912 screenA230300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6880 screenA230300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06912_06944 : List CellEndpoint := [
  ⟨3697659,3968078⟩,
  ⟨3697585,3968009⟩,
  ⟨3697511,3967940⟩,
  ⟨3697438,3967871⟩,
  ⟨3697364,3967802⟩,
  ⟨3697291,3967733⟩,
  ⟨3697217,3967665⟩,
  ⟨3697143,3967596⟩,
  ⟨3697070,3967527⟩,
  ⟨3696996,3967458⟩,
  ⟨3696923,3967389⟩,
  ⟨3696849,3967320⟩,
  ⟨3696776,3967251⟩,
  ⟨3696702,3967182⟩,
  ⟨3696628,3967113⟩,
  ⟨3696555,3967045⟩,
  ⟨3696481,3966976⟩,
  ⟨3696408,3966907⟩,
  ⟨3696334,3966838⟩,
  ⟨3696261,3966769⟩,
  ⟨3696187,3966701⟩,
  ⟨3696114,3966632⟩,
  ⟨3696041,3966563⟩,
  ⟨3695967,3966494⟩,
  ⟨3695894,3966425⟩,
  ⟨3695820,3966357⟩,
  ⟨3695747,3966288⟩,
  ⟨3695673,3966219⟩,
  ⟨3695600,3966150⟩,
  ⟨3695527,3966082⟩,
  ⟨3695453,3966013⟩,
  ⟨3695380,3965944⟩
]

theorem screenA230300Block06912_06944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06912 screenA230300Boundary06944 screenA230300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6912 screenA230300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06944_06976 : List CellEndpoint := [
  ⟨3695307,3965876⟩,
  ⟨3695233,3965807⟩,
  ⟨3695160,3965738⟩,
  ⟨3695087,3965670⟩,
  ⟨3695013,3965601⟩,
  ⟨3694940,3965532⟩,
  ⟨3694867,3965464⟩,
  ⟨3694793,3965395⟩,
  ⟨3694720,3965326⟩,
  ⟨3694647,3965258⟩,
  ⟨3694573,3965189⟩,
  ⟨3694500,3965121⟩,
  ⟨3694427,3965052⟩,
  ⟨3694354,3964983⟩,
  ⟨3694280,3964915⟩,
  ⟨3694207,3964846⟩,
  ⟨3694134,3964778⟩,
  ⟨3694061,3964709⟩,
  ⟨3693988,3964641⟩,
  ⟨3693914,3964572⟩,
  ⟨3693841,3964504⟩,
  ⟨3693768,3964435⟩,
  ⟨3693695,3964367⟩,
  ⟨3693622,3964298⟩,
  ⟨3693549,3964230⟩,
  ⟨3693476,3964161⟩,
  ⟨3693402,3964093⟩,
  ⟨3693329,3964024⟩,
  ⟨3693256,3963956⟩,
  ⟨3693183,3963887⟩,
  ⟨3693110,3963819⟩,
  ⟨3693037,3963750⟩
]

theorem screenA230300Block06944_06976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06944 screenA230300Boundary06976 screenA230300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6944 screenA230300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06976_07008 : List CellEndpoint := [
  ⟨3692964,3963682⟩,
  ⟨3692891,3963614⟩,
  ⟨3692818,3963545⟩,
  ⟨3692745,3963477⟩,
  ⟨3692672,3963409⟩,
  ⟨3692599,3963340⟩,
  ⟨3692526,3963272⟩,
  ⟨3692453,3963203⟩,
  ⟨3692380,3963135⟩,
  ⟨3692307,3963067⟩,
  ⟨3692234,3962998⟩,
  ⟨3692161,3962930⟩,
  ⟨3692088,3962862⟩,
  ⟨3692015,3962794⟩,
  ⟨3691942,3962725⟩,
  ⟨3691869,3962657⟩,
  ⟨3691796,3962589⟩,
  ⟨3691723,3962520⟩,
  ⟨3691650,3962452⟩,
  ⟨3691577,3962384⟩,
  ⟨3691504,3962316⟩,
  ⟨3691431,3962247⟩,
  ⟨3691358,3962179⟩,
  ⟨3691286,3962111⟩,
  ⟨3691213,3962043⟩,
  ⟨3691140,3961975⟩,
  ⟨3691067,3961906⟩,
  ⟨3690994,3961838⟩,
  ⟨3690921,3961770⟩,
  ⟨3690849,3961702⟩,
  ⟨3690776,3961634⟩,
  ⟨3690703,3961566⟩
]

theorem screenA230300Block06976_07008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06976 screenA230300Boundary07008 screenA230300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 6976 screenA230300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07008_07040 : List CellEndpoint := [
  ⟨3690630,3961497⟩,
  ⟨3690557,3961429⟩,
  ⟨3690485,3961361⟩,
  ⟨3690412,3961293⟩,
  ⟨3690339,3961225⟩,
  ⟨3690266,3961157⟩,
  ⟨3690194,3961089⟩,
  ⟨3690121,3961021⟩,
  ⟨3690048,3960953⟩,
  ⟨3689975,3960885⟩,
  ⟨3689903,3960817⟩,
  ⟨3689830,3960749⟩,
  ⟨3689757,3960681⟩,
  ⟨3689685,3960613⟩,
  ⟨3689612,3960545⟩,
  ⟨3689539,3960477⟩,
  ⟨3689467,3960409⟩,
  ⟨3689394,3960341⟩,
  ⟨3689321,3960273⟩,
  ⟨3689249,3960205⟩,
  ⟨3689176,3960137⟩,
  ⟨3689104,3960069⟩,
  ⟨3689031,3960001⟩,
  ⟨3688958,3959933⟩,
  ⟨3688886,3959865⟩,
  ⟨3688813,3959797⟩,
  ⟨3688741,3959729⟩,
  ⟨3688668,3959661⟩,
  ⟨3688596,3959593⟩,
  ⟨3688523,3959525⟩,
  ⟨3688451,3959457⟩,
  ⟨3688378,3959390⟩
]

theorem screenA230300Block07008_07040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07008 screenA230300Boundary07040 screenA230300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7008 screenA230300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07040_07072 : List CellEndpoint := [
  ⟨3688306,3959322⟩,
  ⟨3688233,3959254⟩,
  ⟨3688161,3959186⟩,
  ⟨3688088,3959118⟩,
  ⟨3688016,3959050⟩,
  ⟨3687943,3958983⟩,
  ⟨3687871,3958915⟩,
  ⟨3687798,3958847⟩,
  ⟨3687726,3958779⟩,
  ⟨3687654,3958711⟩,
  ⟨3687581,3958644⟩,
  ⟨3687509,3958576⟩,
  ⟨3687436,3958508⟩,
  ⟨3687364,3958440⟩,
  ⟨3687292,3958373⟩,
  ⟨3687219,3958305⟩,
  ⟨3687147,3958237⟩,
  ⟨3687075,3958169⟩,
  ⟨3687002,3958102⟩,
  ⟨3686930,3958034⟩,
  ⟨3686858,3957966⟩,
  ⟨3686785,3957899⟩,
  ⟨3686713,3957831⟩,
  ⟨3686641,3957763⟩,
  ⟨3686568,3957696⟩,
  ⟨3686496,3957628⟩,
  ⟨3686424,3957560⟩,
  ⟨3686352,3957493⟩,
  ⟨3686279,3957425⟩,
  ⟨3686207,3957358⟩,
  ⟨3686135,3957290⟩,
  ⟨3686063,3957222⟩
]

theorem screenA230300Block07040_07072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07040 screenA230300Boundary07072 screenA230300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7040 screenA230300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07072_07104 : List CellEndpoint := [
  ⟨3685990,3957155⟩,
  ⟨3685918,3957087⟩,
  ⟨3685846,3957020⟩,
  ⟨3685774,3956952⟩,
  ⟨3685702,3956885⟩,
  ⟨3685629,3956817⟩,
  ⟨3685557,3956750⟩,
  ⟨3685485,3956682⟩,
  ⟨3685413,3956614⟩,
  ⟨3685341,3956547⟩,
  ⟨3685269,3956479⟩,
  ⟨3685197,3956412⟩,
  ⟨3685124,3956344⟩,
  ⟨3685052,3956277⟩,
  ⟨3684980,3956210⟩,
  ⟨3684908,3956142⟩,
  ⟨3684836,3956075⟩,
  ⟨3684764,3956007⟩,
  ⟨3684692,3955940⟩,
  ⟨3684620,3955872⟩,
  ⟨3684548,3955805⟩,
  ⟨3684476,3955738⟩,
  ⟨3684404,3955670⟩,
  ⟨3684332,3955603⟩,
  ⟨3684260,3955535⟩,
  ⟨3684188,3955468⟩,
  ⟨3684116,3955401⟩,
  ⟨3684044,3955333⟩,
  ⟨3683972,3955266⟩,
  ⟨3683900,3955199⟩,
  ⟨3683828,3955131⟩,
  ⟨3683756,3955064⟩
]

theorem screenA230300Block07072_07104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07072 screenA230300Boundary07104 screenA230300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7072 screenA230300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07104_07136 : List CellEndpoint := [
  ⟨3683684,3954997⟩,
  ⟨3683612,3954929⟩,
  ⟨3683540,3954862⟩,
  ⟨3683468,3954795⟩,
  ⟨3683396,3954727⟩,
  ⟨3683324,3954660⟩,
  ⟨3683252,3954593⟩,
  ⟨3683181,3954526⟩,
  ⟨3683109,3954458⟩,
  ⟨3683037,3954391⟩,
  ⟨3682965,3954324⟩,
  ⟨3682893,3954257⟩,
  ⟨3682821,3954190⟩,
  ⟨3682749,3954122⟩,
  ⟨3682678,3954055⟩,
  ⟨3682606,3953988⟩,
  ⟨3682534,3953921⟩,
  ⟨3682462,3953854⟩,
  ⟨3682390,3953786⟩,
  ⟨3682319,3953719⟩,
  ⟨3682247,3953652⟩,
  ⟨3682175,3953585⟩,
  ⟨3682103,3953518⟩,
  ⟨3682032,3953451⟩,
  ⟨3681960,3953384⟩,
  ⟨3681888,3953317⟩,
  ⟨3681817,3953249⟩,
  ⟨3681745,3953182⟩,
  ⟨3681673,3953115⟩,
  ⟨3681601,3953048⟩,
  ⟨3681530,3952981⟩,
  ⟨3681458,3952914⟩
]

theorem screenA230300Block07104_07136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07104 screenA230300Boundary07136 screenA230300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7104 screenA230300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07136_07168 : List CellEndpoint := [
  ⟨3681386,3952847⟩,
  ⟨3681315,3952780⟩,
  ⟨3681243,3952713⟩,
  ⟨3681171,3952646⟩,
  ⟨3681100,3952579⟩,
  ⟨3681028,3952512⟩,
  ⟨3680957,3952445⟩,
  ⟨3680885,3952378⟩,
  ⟨3680813,3952311⟩,
  ⟨3680742,3952244⟩,
  ⟨3680670,3952177⟩,
  ⟨3680599,3952110⟩,
  ⟨3680527,3952043⟩,
  ⟨3680456,3951976⟩,
  ⟨3680384,3951909⟩,
  ⟨3680313,3951842⟩,
  ⟨3680241,3951776⟩,
  ⟨3680169,3951709⟩,
  ⟨3680098,3951642⟩,
  ⟨3680026,3951575⟩,
  ⟨3679955,3951508⟩,
  ⟨3679884,3951441⟩,
  ⟨3679812,3951374⟩,
  ⟨3679741,3951307⟩,
  ⟨3679669,3951241⟩,
  ⟨3679598,3951174⟩,
  ⟨3679526,3951107⟩,
  ⟨3679455,3951040⟩,
  ⟨3679383,3950973⟩,
  ⟨3679312,3950906⟩,
  ⟨3679241,3950840⟩,
  ⟨3679169,3950773⟩
]

theorem screenA230300Block07136_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07136 screenA230300Boundary07168 screenA230300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7136 screenA230300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows06656_06720 : List CellEndpoint := screenA230300Rows06656_06688++screenA230300Rows06688_06720
theorem screenA230300Block06656_06720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06656 screenA230300Boundary06720 screenA230300Rows06656_06720 :=
  screenA230300Block06656_06688.append screenA230300Block06688_06720

def screenA230300Rows06720_06784 : List CellEndpoint := screenA230300Rows06720_06752++screenA230300Rows06752_06784
theorem screenA230300Block06720_06784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06720 screenA230300Boundary06784 screenA230300Rows06720_06784 :=
  screenA230300Block06720_06752.append screenA230300Block06752_06784

def screenA230300Rows06656_06784 : List CellEndpoint := screenA230300Rows06656_06720++screenA230300Rows06720_06784
theorem screenA230300Block06656_06784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06656 screenA230300Boundary06784 screenA230300Rows06656_06784 :=
  screenA230300Block06656_06720.append screenA230300Block06720_06784

def screenA230300Rows06784_06848 : List CellEndpoint := screenA230300Rows06784_06816++screenA230300Rows06816_06848
theorem screenA230300Block06784_06848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06784 screenA230300Boundary06848 screenA230300Rows06784_06848 :=
  screenA230300Block06784_06816.append screenA230300Block06816_06848

def screenA230300Rows06848_06912 : List CellEndpoint := screenA230300Rows06848_06880++screenA230300Rows06880_06912
theorem screenA230300Block06848_06912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06848 screenA230300Boundary06912 screenA230300Rows06848_06912 :=
  screenA230300Block06848_06880.append screenA230300Block06880_06912

def screenA230300Rows06784_06912 : List CellEndpoint := screenA230300Rows06784_06848++screenA230300Rows06848_06912
theorem screenA230300Block06784_06912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06784 screenA230300Boundary06912 screenA230300Rows06784_06912 :=
  screenA230300Block06784_06848.append screenA230300Block06848_06912

def screenA230300Rows06656_06912 : List CellEndpoint := screenA230300Rows06656_06784++screenA230300Rows06784_06912
theorem screenA230300Block06656_06912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06656 screenA230300Boundary06912 screenA230300Rows06656_06912 :=
  screenA230300Block06656_06784.append screenA230300Block06784_06912

def screenA230300Rows06912_06976 : List CellEndpoint := screenA230300Rows06912_06944++screenA230300Rows06944_06976
theorem screenA230300Block06912_06976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06912 screenA230300Boundary06976 screenA230300Rows06912_06976 :=
  screenA230300Block06912_06944.append screenA230300Block06944_06976

def screenA230300Rows06976_07040 : List CellEndpoint := screenA230300Rows06976_07008++screenA230300Rows07008_07040
theorem screenA230300Block06976_07040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06976 screenA230300Boundary07040 screenA230300Rows06976_07040 :=
  screenA230300Block06976_07008.append screenA230300Block07008_07040

def screenA230300Rows06912_07040 : List CellEndpoint := screenA230300Rows06912_06976++screenA230300Rows06976_07040
theorem screenA230300Block06912_07040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06912 screenA230300Boundary07040 screenA230300Rows06912_07040 :=
  screenA230300Block06912_06976.append screenA230300Block06976_07040

def screenA230300Rows07040_07104 : List CellEndpoint := screenA230300Rows07040_07072++screenA230300Rows07072_07104
theorem screenA230300Block07040_07104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07040 screenA230300Boundary07104 screenA230300Rows07040_07104 :=
  screenA230300Block07040_07072.append screenA230300Block07072_07104

def screenA230300Rows07104_07168 : List CellEndpoint := screenA230300Rows07104_07136++screenA230300Rows07136_07168
theorem screenA230300Block07104_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07104 screenA230300Boundary07168 screenA230300Rows07104_07168 :=
  screenA230300Block07104_07136.append screenA230300Block07136_07168

def screenA230300Rows07040_07168 : List CellEndpoint := screenA230300Rows07040_07104++screenA230300Rows07104_07168
theorem screenA230300Block07040_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07040 screenA230300Boundary07168 screenA230300Rows07040_07168 :=
  screenA230300Block07040_07104.append screenA230300Block07104_07168

def screenA230300Rows06912_07168 : List CellEndpoint := screenA230300Rows06912_07040++screenA230300Rows07040_07168
theorem screenA230300Block06912_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06912 screenA230300Boundary07168 screenA230300Rows06912_07168 :=
  screenA230300Block06912_07040.append screenA230300Block07040_07168

def screenA230300Rows06656_07168 : List CellEndpoint := screenA230300Rows06656_06912++screenA230300Rows06912_07168
theorem screenA230300Block06656_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06656 screenA230300Boundary07168 screenA230300Rows06656_07168 :=
  screenA230300Block06656_06912.append screenA230300Block06912_07168

end V8.RealModel.ScreenGrid
