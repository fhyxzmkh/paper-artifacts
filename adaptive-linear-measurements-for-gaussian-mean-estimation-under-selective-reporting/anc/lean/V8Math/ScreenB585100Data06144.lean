import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows06144_06176 : List CellEndpoint := [
  ⟨3998104,4251084⟩,
  ⟨3998027,4251012⟩,
  ⟨3997950,4250939⟩,
  ⟨3997873,4250866⟩,
  ⟨3997796,4250793⟩,
  ⟨3997719,4250720⟩,
  ⟨3997642,4250647⟩,
  ⟨3997565,4250574⟩,
  ⟨3997488,4250502⟩,
  ⟨3997411,4250429⟩,
  ⟨3997334,4250356⟩,
  ⟨3997257,4250283⟩,
  ⟨3997180,4250210⟩,
  ⟨3997103,4250138⟩,
  ⟨3997026,4250065⟩,
  ⟨3996949,4249992⟩,
  ⟨3996872,4249919⟩,
  ⟨3996795,4249847⟩,
  ⟨3996718,4249774⟩,
  ⟨3996641,4249701⟩,
  ⟨3996564,4249629⟩,
  ⟨3996487,4249556⟩,
  ⟨3996411,4249483⟩,
  ⟨3996334,4249411⟩,
  ⟨3996257,4249338⟩,
  ⟨3996180,4249265⟩,
  ⟨3996103,4249193⟩,
  ⟨3996026,4249120⟩,
  ⟨3995950,4249047⟩,
  ⟨3995873,4248975⟩,
  ⟨3995796,4248902⟩,
  ⟨3995719,4248830⟩
]

theorem screenB585100Block06144_06176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary06176 screenB585100Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6144 screenB585100Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06176_06208 : List CellEndpoint := [
  ⟨3995643,4248757⟩,
  ⟨3995566,4248685⟩,
  ⟨3995489,4248612⟩,
  ⟨3995412,4248540⟩,
  ⟨3995336,4248467⟩,
  ⟨3995259,4248395⟩,
  ⟨3995182,4248322⟩,
  ⟨3995106,4248250⟩,
  ⟨3995029,4248177⟩,
  ⟨3994952,4248105⟩,
  ⟨3994876,4248032⟩,
  ⟨3994799,4247960⟩,
  ⟨3994722,4247887⟩,
  ⟨3994646,4247815⟩,
  ⟨3994569,4247742⟩,
  ⟨3994493,4247670⟩,
  ⟨3994416,4247598⟩,
  ⟨3994339,4247525⟩,
  ⟨3994263,4247453⟩,
  ⟨3994186,4247381⟩,
  ⟨3994110,4247308⟩,
  ⟨3994033,4247236⟩,
  ⟨3993957,4247164⟩,
  ⟨3993880,4247091⟩,
  ⟨3993804,4247019⟩,
  ⟨3993727,4246947⟩,
  ⟨3993651,4246874⟩,
  ⟨3993574,4246802⟩,
  ⟨3993498,4246730⟩,
  ⟨3993421,4246658⟩,
  ⟨3993345,4246585⟩,
  ⟨3993269,4246513⟩
]

theorem screenB585100Block06176_06208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06176 screenB585100Boundary06208 screenB585100Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6176 screenB585100Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06208_06240 : List CellEndpoint := [
  ⟨3993192,4246441⟩,
  ⟨3993116,4246369⟩,
  ⟨3993039,4246296⟩,
  ⟨3992963,4246224⟩,
  ⟨3992887,4246152⟩,
  ⟨3992810,4246080⟩,
  ⟨3992734,4246008⟩,
  ⟨3992658,4245936⟩,
  ⟨3992581,4245863⟩,
  ⟨3992505,4245791⟩,
  ⟨3992429,4245719⟩,
  ⟨3992352,4245647⟩,
  ⟨3992276,4245575⟩,
  ⟨3992200,4245503⟩,
  ⟨3992124,4245431⟩,
  ⟨3992047,4245359⟩,
  ⟨3991971,4245287⟩,
  ⟨3991895,4245215⟩,
  ⟨3991819,4245143⟩,
  ⟨3991743,4245071⟩,
  ⟨3991666,4244999⟩,
  ⟨3991590,4244927⟩,
  ⟨3991514,4244855⟩,
  ⟨3991438,4244783⟩,
  ⟨3991362,4244711⟩,
  ⟨3991286,4244639⟩,
  ⟨3991210,4244567⟩,
  ⟨3991133,4244495⟩,
  ⟨3991057,4244423⟩,
  ⟨3990981,4244351⟩,
  ⟨3990905,4244279⟩,
  ⟨3990829,4244207⟩
]

theorem screenB585100Block06208_06240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06208 screenB585100Boundary06240 screenB585100Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6208 screenB585100Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06240_06272 : List CellEndpoint := [
  ⟨3990753,4244135⟩,
  ⟨3990677,4244063⟩,
  ⟨3990601,4243992⟩,
  ⟨3990525,4243920⟩,
  ⟨3990449,4243848⟩,
  ⟨3990373,4243776⟩,
  ⟨3990297,4243704⟩,
  ⟨3990221,4243632⟩,
  ⟨3990145,4243561⟩,
  ⟨3990069,4243489⟩,
  ⟨3989993,4243417⟩,
  ⟨3989917,4243345⟩,
  ⟨3989841,4243273⟩,
  ⟨3989765,4243202⟩,
  ⟨3989689,4243130⟩,
  ⟨3989613,4243058⟩,
  ⟨3989538,4242986⟩,
  ⟨3989462,4242915⟩,
  ⟨3989386,4242843⟩,
  ⟨3989310,4242771⟩,
  ⟨3989234,4242700⟩,
  ⟨3989158,4242628⟩,
  ⟨3989082,4242556⟩,
  ⟨3989007,4242485⟩,
  ⟨3988931,4242413⟩,
  ⟨3988855,4242341⟩,
  ⟨3988779,4242270⟩,
  ⟨3988704,4242198⟩,
  ⟨3988628,4242127⟩,
  ⟨3988552,4242055⟩,
  ⟨3988476,4241983⟩,
  ⟨3988401,4241912⟩
]

theorem screenB585100Block06240_06272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06240 screenB585100Boundary06272 screenB585100Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6240 screenB585100Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06272_06304 : List CellEndpoint := [
  ⟨3988325,4241840⟩,
  ⟨3988249,4241769⟩,
  ⟨3988173,4241697⟩,
  ⟨3988098,4241626⟩,
  ⟨3988022,4241554⟩,
  ⟨3987946,4241483⟩,
  ⟨3987871,4241411⟩,
  ⟨3987795,4241340⟩,
  ⟨3987720,4241268⟩,
  ⟨3987644,4241197⟩,
  ⟨3987568,4241125⟩,
  ⟨3987493,4241054⟩,
  ⟨3987417,4240982⟩,
  ⟨3987342,4240911⟩,
  ⟨3987266,4240840⟩,
  ⟨3987190,4240768⟩,
  ⟨3987115,4240697⟩,
  ⟨3987039,4240625⟩,
  ⟨3986964,4240554⟩,
  ⟨3986888,4240483⟩,
  ⟨3986813,4240411⟩,
  ⟨3986737,4240340⟩,
  ⟨3986662,4240269⟩,
  ⟨3986586,4240197⟩,
  ⟨3986511,4240126⟩,
  ⟨3986436,4240055⟩,
  ⟨3986360,4239983⟩,
  ⟨3986285,4239912⟩,
  ⟨3986209,4239841⟩,
  ⟨3986134,4239770⟩,
  ⟨3986058,4239698⟩,
  ⟨3985983,4239627⟩
]

theorem screenB585100Block06272_06304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06272 screenB585100Boundary06304 screenB585100Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6272 screenB585100Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06304_06336 : List CellEndpoint := [
  ⟨3985908,4239556⟩,
  ⟨3985832,4239485⟩,
  ⟨3985757,4239414⟩,
  ⟨3985682,4239342⟩,
  ⟨3985606,4239271⟩,
  ⟨3985531,4239200⟩,
  ⟨3985456,4239129⟩,
  ⟨3985380,4239058⟩,
  ⟨3985305,4238987⟩,
  ⟨3985230,4238915⟩,
  ⟨3985155,4238844⟩,
  ⟨3985079,4238773⟩,
  ⟨3985004,4238702⟩,
  ⟨3984929,4238631⟩,
  ⟨3984854,4238560⟩,
  ⟨3984778,4238489⟩,
  ⟨3984703,4238418⟩,
  ⟨3984628,4238347⟩,
  ⟨3984553,4238276⟩,
  ⟨3984478,4238205⟩,
  ⟨3984403,4238134⟩,
  ⟨3984327,4238063⟩,
  ⟨3984252,4237992⟩,
  ⟨3984177,4237921⟩,
  ⟨3984102,4237850⟩,
  ⟨3984027,4237779⟩,
  ⟨3983952,4237708⟩,
  ⟨3983877,4237637⟩,
  ⟨3983802,4237566⟩,
  ⟨3983727,4237495⟩,
  ⟨3983651,4237424⟩,
  ⟨3983576,4237353⟩
]

theorem screenB585100Block06304_06336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06304 screenB585100Boundary06336 screenB585100Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6304 screenB585100Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06336_06368 : List CellEndpoint := [
  ⟨3983501,4237282⟩,
  ⟨3983426,4237211⟩,
  ⟨3983351,4237140⟩,
  ⟨3983276,4237069⟩,
  ⟨3983201,4236999⟩,
  ⟨3983126,4236928⟩,
  ⟨3983051,4236857⟩,
  ⟨3982976,4236786⟩,
  ⟨3982902,4236715⟩,
  ⟨3982827,4236644⟩,
  ⟨3982752,4236574⟩,
  ⟨3982677,4236503⟩,
  ⟨3982602,4236432⟩,
  ⟨3982527,4236361⟩,
  ⟨3982452,4236290⟩,
  ⟨3982377,4236220⟩,
  ⟨3982302,4236149⟩,
  ⟨3982227,4236078⟩,
  ⟨3982153,4236008⟩,
  ⟨3982078,4235937⟩,
  ⟨3982003,4235866⟩,
  ⟨3981928,4235795⟩,
  ⟨3981853,4235725⟩,
  ⟨3981779,4235654⟩,
  ⟨3981704,4235583⟩,
  ⟨3981629,4235513⟩,
  ⟨3981554,4235442⟩,
  ⟨3981479,4235371⟩,
  ⟨3981405,4235301⟩,
  ⟨3981330,4235230⟩,
  ⟨3981255,4235160⟩,
  ⟨3981181,4235089⟩
]

theorem screenB585100Block06336_06368 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06336 screenB585100Boundary06368 screenB585100Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6336 screenB585100Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06368_06400 : List CellEndpoint := [
  ⟨3981106,4235018⟩,
  ⟨3981031,4234948⟩,
  ⟨3980956,4234877⟩,
  ⟨3980882,4234807⟩,
  ⟨3980807,4234736⟩,
  ⟨3980732,4234666⟩,
  ⟨3980658,4234595⟩,
  ⟨3980583,4234525⟩,
  ⟨3980509,4234454⟩,
  ⟨3980434,4234384⟩,
  ⟨3980359,4234313⟩,
  ⟨3980285,4234243⟩,
  ⟨3980210,4234172⟩,
  ⟨3980136,4234102⟩,
  ⟨3980061,4234031⟩,
  ⟨3979987,4233961⟩,
  ⟨3979912,4233891⟩,
  ⟨3979837,4233820⟩,
  ⟨3979763,4233750⟩,
  ⟨3979688,4233679⟩,
  ⟨3979614,4233609⟩,
  ⟨3979539,4233539⟩,
  ⟨3979465,4233468⟩,
  ⟨3979391,4233398⟩,
  ⟨3979316,4233328⟩,
  ⟨3979242,4233257⟩,
  ⟨3979167,4233187⟩,
  ⟨3979093,4233117⟩,
  ⟨3979018,4233046⟩,
  ⟨3978944,4232976⟩,
  ⟨3978870,4232906⟩,
  ⟨3978795,4232835⟩
]

theorem screenB585100Block06368_06400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06368 screenB585100Boundary06400 screenB585100Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6368 screenB585100Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06400_06432 : List CellEndpoint := [
  ⟨3978721,4232765⟩,
  ⟨3978646,4232695⟩,
  ⟨3978572,4232625⟩,
  ⟨3978498,4232554⟩,
  ⟨3978423,4232484⟩,
  ⟨3978349,4232414⟩,
  ⟨3978275,4232344⟩,
  ⟨3978201,4232274⟩,
  ⟨3978126,4232203⟩,
  ⟨3978052,4232133⟩,
  ⟨3977978,4232063⟩,
  ⟨3977903,4231993⟩,
  ⟨3977829,4231923⟩,
  ⟨3977755,4231853⟩,
  ⟨3977681,4231783⟩,
  ⟨3977607,4231712⟩,
  ⟨3977532,4231642⟩,
  ⟨3977458,4231572⟩,
  ⟨3977384,4231502⟩,
  ⟨3977310,4231432⟩,
  ⟨3977236,4231362⟩,
  ⟨3977161,4231292⟩,
  ⟨3977087,4231222⟩,
  ⟨3977013,4231152⟩,
  ⟨3976939,4231082⟩,
  ⟨3976865,4231012⟩,
  ⟨3976791,4230942⟩,
  ⟨3976717,4230872⟩,
  ⟨3976643,4230802⟩,
  ⟨3976569,4230732⟩,
  ⟨3976495,4230662⟩,
  ⟨3976420,4230592⟩
]

theorem screenB585100Block06400_06432 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06400 screenB585100Boundary06432 screenB585100Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6400 screenB585100Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06432_06464 : List CellEndpoint := [
  ⟨3976346,4230522⟩,
  ⟨3976272,4230452⟩,
  ⟨3976198,4230382⟩,
  ⟨3976124,4230312⟩,
  ⟨3976050,4230242⟩,
  ⟨3975976,4230172⟩,
  ⟨3975902,4230103⟩,
  ⟨3975828,4230033⟩,
  ⟨3975754,4229963⟩,
  ⟨3975681,4229893⟩,
  ⟨3975607,4229823⟩,
  ⟨3975533,4229753⟩,
  ⟨3975459,4229683⟩,
  ⟨3975385,4229614⟩,
  ⟨3975311,4229544⟩,
  ⟨3975237,4229474⟩,
  ⟨3975163,4229404⟩,
  ⟨3975089,4229334⟩,
  ⟨3975015,4229265⟩,
  ⟨3974942,4229195⟩,
  ⟨3974868,4229125⟩,
  ⟨3974794,4229055⟩,
  ⟨3974720,4228986⟩,
  ⟨3974646,4228916⟩,
  ⟨3974572,4228846⟩,
  ⟨3974499,4228777⟩,
  ⟨3974425,4228707⟩,
  ⟨3974351,4228637⟩,
  ⟨3974277,4228568⟩,
  ⟨3974204,4228498⟩,
  ⟨3974130,4228428⟩,
  ⟨3974056,4228359⟩
]

theorem screenB585100Block06432_06464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06432 screenB585100Boundary06464 screenB585100Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6432 screenB585100Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06464_06496 : List CellEndpoint := [
  ⟨3973982,4228289⟩,
  ⟨3973909,4228219⟩,
  ⟨3973835,4228150⟩,
  ⟨3973761,4228080⟩,
  ⟨3973688,4228010⟩,
  ⟨3973614,4227941⟩,
  ⟨3973540,4227871⟩,
  ⟨3973467,4227802⟩,
  ⟨3973393,4227732⟩,
  ⟨3973319,4227663⟩,
  ⟨3973246,4227593⟩,
  ⟨3973172,4227524⟩,
  ⟨3973099,4227454⟩,
  ⟨3973025,4227385⟩,
  ⟨3972951,4227315⟩,
  ⟨3972878,4227246⟩,
  ⟨3972804,4227176⟩,
  ⟨3972731,4227107⟩,
  ⟨3972657,4227037⟩,
  ⟨3972584,4226968⟩,
  ⟨3972510,4226898⟩,
  ⟨3972437,4226829⟩,
  ⟨3972363,4226759⟩,
  ⟨3972290,4226690⟩,
  ⟨3972216,4226621⟩,
  ⟨3972143,4226551⟩,
  ⟨3972069,4226482⟩,
  ⟨3971996,4226413⟩,
  ⟨3971922,4226343⟩,
  ⟨3971849,4226274⟩,
  ⟨3971776,4226204⟩,
  ⟨3971702,4226135⟩
]

theorem screenB585100Block06464_06496 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06464 screenB585100Boundary06496 screenB585100Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6464 screenB585100Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06496_06528 : List CellEndpoint := [
  ⟨3971629,4226066⟩,
  ⟨3971555,4225996⟩,
  ⟨3971482,4225927⟩,
  ⟨3971409,4225858⟩,
  ⟨3971335,4225789⟩,
  ⟨3971262,4225719⟩,
  ⟨3971189,4225650⟩,
  ⟨3971115,4225581⟩,
  ⟨3971042,4225512⟩,
  ⟨3970969,4225442⟩,
  ⟨3970895,4225373⟩,
  ⟨3970822,4225304⟩,
  ⟨3970749,4225235⟩,
  ⟨3970675,4225165⟩,
  ⟨3970602,4225096⟩,
  ⟨3970529,4225027⟩,
  ⟨3970456,4224958⟩,
  ⟨3970383,4224889⟩,
  ⟨3970309,4224820⟩,
  ⟨3970236,4224750⟩,
  ⟨3970163,4224681⟩,
  ⟨3970090,4224612⟩,
  ⟨3970017,4224543⟩,
  ⟨3969943,4224474⟩,
  ⟨3969870,4224405⟩,
  ⟨3969797,4224336⟩,
  ⟨3969724,4224267⟩,
  ⟨3969651,4224198⟩,
  ⟨3969578,4224129⟩,
  ⟨3969505,4224060⟩,
  ⟨3969431,4223991⟩,
  ⟨3969358,4223922⟩
]

theorem screenB585100Block06496_06528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06496 screenB585100Boundary06528 screenB585100Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6496 screenB585100Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06528_06560 : List CellEndpoint := [
  ⟨3969285,4223853⟩,
  ⟨3969212,4223784⟩,
  ⟨3969139,4223715⟩,
  ⟨3969066,4223646⟩,
  ⟨3968993,4223577⟩,
  ⟨3968920,4223508⟩,
  ⟨3968847,4223439⟩,
  ⟨3968774,4223370⟩,
  ⟨3968701,4223301⟩,
  ⟨3968628,4223232⟩,
  ⟨3968555,4223163⟩,
  ⟨3968482,4223094⟩,
  ⟨3968409,4223025⟩,
  ⟨3968336,4222956⟩,
  ⟨3968263,4222887⟩,
  ⟨3968190,4222818⟩,
  ⟨3968117,4222750⟩,
  ⟨3968044,4222681⟩,
  ⟨3967972,4222612⟩,
  ⟨3967899,4222543⟩,
  ⟨3967826,4222474⟩,
  ⟨3967753,4222405⟩,
  ⟨3967680,4222337⟩,
  ⟨3967607,4222268⟩,
  ⟨3967534,4222199⟩,
  ⟨3967462,4222130⟩,
  ⟨3967389,4222061⟩,
  ⟨3967316,4221993⟩,
  ⟨3967243,4221924⟩,
  ⟨3967170,4221855⟩,
  ⟨3967098,4221786⟩,
  ⟨3967025,4221718⟩
]

theorem screenB585100Block06528_06560 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06528 screenB585100Boundary06560 screenB585100Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6528 screenB585100Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06560_06592 : List CellEndpoint := [
  ⟨3966952,4221649⟩,
  ⟨3966879,4221580⟩,
  ⟨3966807,4221512⟩,
  ⟨3966734,4221443⟩,
  ⟨3966661,4221374⟩,
  ⟨3966588,4221306⟩,
  ⟨3966516,4221237⟩,
  ⟨3966443,4221168⟩,
  ⟨3966370,4221100⟩,
  ⟨3966298,4221031⟩,
  ⟨3966225,4220962⟩,
  ⟨3966152,4220894⟩,
  ⟨3966080,4220825⟩,
  ⟨3966007,4220757⟩,
  ⟨3965934,4220688⟩,
  ⟨3965862,4220619⟩,
  ⟨3965789,4220551⟩,
  ⟨3965716,4220482⟩,
  ⟨3965644,4220414⟩,
  ⟨3965571,4220345⟩,
  ⟨3965499,4220277⟩,
  ⟨3965426,4220208⟩,
  ⟨3965354,4220140⟩,
  ⟨3965281,4220071⟩,
  ⟨3965209,4220003⟩,
  ⟨3965136,4219934⟩,
  ⟨3965064,4219866⟩,
  ⟨3964991,4219797⟩,
  ⟨3964919,4219729⟩,
  ⟨3964846,4219660⟩,
  ⟨3964774,4219592⟩,
  ⟨3964701,4219524⟩
]

theorem screenB585100Block06560_06592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06560 screenB585100Boundary06592 screenB585100Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6560 screenB585100Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06592_06624 : List CellEndpoint := [
  ⟨3964629,4219455⟩,
  ⟨3964556,4219387⟩,
  ⟨3964484,4219318⟩,
  ⟨3964411,4219250⟩,
  ⟨3964339,4219182⟩,
  ⟨3964267,4219113⟩,
  ⟨3964194,4219045⟩,
  ⟨3964122,4218977⟩,
  ⟨3964049,4218908⟩,
  ⟨3963977,4218840⟩,
  ⟨3963905,4218772⟩,
  ⟨3963832,4218703⟩,
  ⟨3963760,4218635⟩,
  ⟨3963688,4218567⟩,
  ⟨3963615,4218498⟩,
  ⟨3963543,4218430⟩,
  ⟨3963471,4218362⟩,
  ⟨3963398,4218294⟩,
  ⟨3963326,4218225⟩,
  ⟨3963254,4218157⟩,
  ⟨3963182,4218089⟩,
  ⟨3963109,4218021⟩,
  ⟨3963037,4217953⟩,
  ⟨3962965,4217884⟩,
  ⟨3962893,4217816⟩,
  ⟨3962820,4217748⟩,
  ⟨3962748,4217680⟩,
  ⟨3962676,4217612⟩,
  ⟨3962604,4217543⟩,
  ⟨3962532,4217475⟩,
  ⟨3962460,4217407⟩,
  ⟨3962387,4217339⟩
]

theorem screenB585100Block06592_06624 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06592 screenB585100Boundary06624 screenB585100Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6592 screenB585100Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06624_06656 : List CellEndpoint := [
  ⟨3962315,4217271⟩,
  ⟨3962243,4217203⟩,
  ⟨3962171,4217135⟩,
  ⟨3962099,4217067⟩,
  ⟨3962027,4216999⟩,
  ⟨3961955,4216931⟩,
  ⟨3961883,4216863⟩,
  ⟨3961811,4216794⟩,
  ⟨3961738,4216726⟩,
  ⟨3961666,4216658⟩,
  ⟨3961594,4216590⟩,
  ⟨3961522,4216522⟩,
  ⟨3961450,4216454⟩,
  ⟨3961378,4216386⟩,
  ⟨3961306,4216318⟩,
  ⟨3961234,4216250⟩,
  ⟨3961162,4216182⟩,
  ⟨3961090,4216114⟩,
  ⟨3961018,4216047⟩,
  ⟨3960946,4215979⟩,
  ⟨3960874,4215911⟩,
  ⟨3960803,4215843⟩,
  ⟨3960731,4215775⟩,
  ⟨3960659,4215707⟩,
  ⟨3960587,4215639⟩,
  ⟨3960515,4215571⟩,
  ⟨3960443,4215503⟩,
  ⟨3960371,4215435⟩,
  ⟨3960299,4215368⟩,
  ⟨3960227,4215300⟩,
  ⟨3960155,4215232⟩,
  ⟨3960084,4215164⟩
]

theorem screenB585100Block06624_06656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06624 screenB585100Boundary06656 screenB585100Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6624 screenB585100Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06656_06688 : List CellEndpoint := [
  ⟨3960012,4215096⟩,
  ⟨3959940,4215028⟩,
  ⟨3959868,4214961⟩,
  ⟨3959796,4214893⟩,
  ⟨3959725,4214825⟩,
  ⟨3959653,4214757⟩,
  ⟨3959581,4214690⟩,
  ⟨3959509,4214622⟩,
  ⟨3959437,4214554⟩,
  ⟨3959366,4214486⟩,
  ⟨3959294,4214419⟩,
  ⟨3959222,4214351⟩,
  ⟨3959151,4214283⟩,
  ⟨3959079,4214215⟩,
  ⟨3959007,4214148⟩,
  ⟨3958935,4214080⟩,
  ⟨3958864,4214012⟩,
  ⟨3958792,4213945⟩,
  ⟨3958720,4213877⟩,
  ⟨3958649,4213809⟩,
  ⟨3958577,4213742⟩,
  ⟨3958505,4213674⟩,
  ⟨3958434,4213607⟩,
  ⟨3958362,4213539⟩,
  ⟨3958291,4213471⟩,
  ⟨3958219,4213404⟩,
  ⟨3958147,4213336⟩,
  ⟨3958076,4213269⟩,
  ⟨3958004,4213201⟩,
  ⟨3957933,4213134⟩,
  ⟨3957861,4213066⟩,
  ⟨3957790,4212998⟩
]

theorem screenB585100Block06656_06688 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06656 screenB585100Boundary06688 screenB585100Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6656 screenB585100Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06688_06720 : List CellEndpoint := [
  ⟨3957718,4212931⟩,
  ⟨3957646,4212863⟩,
  ⟨3957575,4212796⟩,
  ⟨3957503,4212728⟩,
  ⟨3957432,4212661⟩,
  ⟨3957360,4212593⟩,
  ⟨3957289,4212526⟩,
  ⟨3957217,4212459⟩,
  ⟨3957146,4212391⟩,
  ⟨3957075,4212324⟩,
  ⟨3957003,4212256⟩,
  ⟨3956932,4212189⟩,
  ⟨3956860,4212121⟩,
  ⟨3956789,4212054⟩,
  ⟨3956717,4211987⟩,
  ⟨3956646,4211919⟩,
  ⟨3956575,4211852⟩,
  ⟨3956503,4211784⟩,
  ⟨3956432,4211717⟩,
  ⟨3956361,4211650⟩,
  ⟨3956289,4211582⟩,
  ⟨3956218,4211515⟩,
  ⟨3956147,4211448⟩,
  ⟨3956075,4211380⟩,
  ⟨3956004,4211313⟩,
  ⟨3955933,4211246⟩,
  ⟨3955861,4211179⟩,
  ⟨3955790,4211111⟩,
  ⟨3955719,4211044⟩,
  ⟨3955648,4210977⟩,
  ⟨3955576,4210909⟩,
  ⟨3955505,4210842⟩
]

theorem screenB585100Block06688_06720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06688 screenB585100Boundary06720 screenB585100Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6688 screenB585100Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06720_06752 : List CellEndpoint := [
  ⟨3955434,4210775⟩,
  ⟨3955363,4210708⟩,
  ⟨3955291,4210641⟩,
  ⟨3955220,4210573⟩,
  ⟨3955149,4210506⟩,
  ⟨3955078,4210439⟩,
  ⟨3955007,4210372⟩,
  ⟨3954935,4210305⟩,
  ⟨3954864,4210237⟩,
  ⟨3954793,4210170⟩,
  ⟨3954722,4210103⟩,
  ⟨3954651,4210036⟩,
  ⟨3954580,4209969⟩,
  ⟨3954509,4209902⟩,
  ⟨3954437,4209835⟩,
  ⟨3954366,4209768⟩,
  ⟨3954295,4209700⟩,
  ⟨3954224,4209633⟩,
  ⟨3954153,4209566⟩,
  ⟨3954082,4209499⟩,
  ⟨3954011,4209432⟩,
  ⟨3953940,4209365⟩,
  ⟨3953869,4209298⟩,
  ⟨3953798,4209231⟩,
  ⟨3953727,4209164⟩,
  ⟨3953656,4209097⟩,
  ⟨3953585,4209030⟩,
  ⟨3953514,4208963⟩,
  ⟨3953443,4208896⟩,
  ⟨3953372,4208829⟩,
  ⟨3953301,4208762⟩,
  ⟨3953230,4208695⟩
]

theorem screenB585100Block06720_06752 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06720 screenB585100Boundary06752 screenB585100Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6720 screenB585100Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06752_06784 : List CellEndpoint := [
  ⟨3953159,4208628⟩,
  ⟨3953088,4208561⟩,
  ⟨3953017,4208494⟩,
  ⟨3952947,4208427⟩,
  ⟨3952876,4208361⟩,
  ⟨3952805,4208294⟩,
  ⟨3952734,4208227⟩,
  ⟨3952663,4208160⟩,
  ⟨3952592,4208093⟩,
  ⟨3952521,4208026⟩,
  ⟨3952450,4207959⟩,
  ⟨3952380,4207892⟩,
  ⟨3952309,4207826⟩,
  ⟨3952238,4207759⟩,
  ⟨3952167,4207692⟩,
  ⟨3952096,4207625⟩,
  ⟨3952026,4207558⟩,
  ⟨3951955,4207492⟩,
  ⟨3951884,4207425⟩,
  ⟨3951813,4207358⟩,
  ⟨3951742,4207291⟩,
  ⟨3951672,4207224⟩,
  ⟨3951601,4207158⟩,
  ⟨3951530,4207091⟩,
  ⟨3951460,4207024⟩,
  ⟨3951389,4206958⟩,
  ⟨3951318,4206891⟩,
  ⟨3951248,4206824⟩,
  ⟨3951177,4206757⟩,
  ⟨3951106,4206691⟩,
  ⟨3951036,4206624⟩,
  ⟨3950965,4206557⟩
]

theorem screenB585100Block06752_06784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06752 screenB585100Boundary06784 screenB585100Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6752 screenB585100Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06784_06816 : List CellEndpoint := [
  ⟨3950894,4206491⟩,
  ⟨3950824,4206424⟩,
  ⟨3950753,4206357⟩,
  ⟨3950682,4206291⟩,
  ⟨3950612,4206224⟩,
  ⟨3950541,4206158⟩,
  ⟨3950471,4206091⟩,
  ⟨3950400,4206024⟩,
  ⟨3950329,4205958⟩,
  ⟨3950259,4205891⟩,
  ⟨3950188,4205825⟩,
  ⟨3950118,4205758⟩,
  ⟨3950047,4205691⟩,
  ⟨3949977,4205625⟩,
  ⟨3949906,4205558⟩,
  ⟨3949836,4205492⟩,
  ⟨3949765,4205425⟩,
  ⟨3949695,4205359⟩,
  ⟨3949624,4205292⟩,
  ⟨3949554,4205226⟩,
  ⟨3949483,4205159⟩,
  ⟨3949413,4205093⟩,
  ⟨3949342,4205026⟩,
  ⟨3949272,4204960⟩,
  ⟨3949201,4204893⟩,
  ⟨3949131,4204827⟩,
  ⟨3949061,4204761⟩,
  ⟨3948990,4204694⟩,
  ⟨3948920,4204628⟩,
  ⟨3948849,4204561⟩,
  ⟨3948779,4204495⟩,
  ⟨3948709,4204429⟩
]

theorem screenB585100Block06784_06816 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06784 screenB585100Boundary06816 screenB585100Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6784 screenB585100Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06816_06848 : List CellEndpoint := [
  ⟨3948638,4204362⟩,
  ⟨3948568,4204296⟩,
  ⟨3948498,4204229⟩,
  ⟨3948427,4204163⟩,
  ⟨3948357,4204097⟩,
  ⟨3948287,4204030⟩,
  ⟨3948216,4203964⟩,
  ⟨3948146,4203898⟩,
  ⟨3948076,4203831⟩,
  ⟨3948006,4203765⟩,
  ⟨3947935,4203699⟩,
  ⟨3947865,4203633⟩,
  ⟨3947795,4203566⟩,
  ⟨3947725,4203500⟩,
  ⟨3947654,4203434⟩,
  ⟨3947584,4203368⟩,
  ⟨3947514,4203301⟩,
  ⟨3947444,4203235⟩,
  ⟨3947374,4203169⟩,
  ⟨3947303,4203103⟩,
  ⟨3947233,4203036⟩,
  ⟨3947163,4202970⟩,
  ⟨3947093,4202904⟩,
  ⟨3947023,4202838⟩,
  ⟨3946953,4202772⟩,
  ⟨3946883,4202706⟩,
  ⟨3946812,4202639⟩,
  ⟨3946742,4202573⟩,
  ⟨3946672,4202507⟩,
  ⟨3946602,4202441⟩,
  ⟨3946532,4202375⟩,
  ⟨3946462,4202309⟩
]

theorem screenB585100Block06816_06848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06816 screenB585100Boundary06848 screenB585100Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6816 screenB585100Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06848_06880 : List CellEndpoint := [
  ⟨3946392,4202243⟩,
  ⟨3946322,4202177⟩,
  ⟨3946252,4202111⟩,
  ⟨3946182,4202044⟩,
  ⟨3946112,4201978⟩,
  ⟨3946042,4201912⟩,
  ⟨3945972,4201846⟩,
  ⟨3945902,4201780⟩,
  ⟨3945832,4201714⟩,
  ⟨3945762,4201648⟩,
  ⟨3945692,4201582⟩,
  ⟨3945622,4201516⟩,
  ⟨3945552,4201450⟩,
  ⟨3945482,4201384⟩,
  ⟨3945412,4201318⟩,
  ⟨3945342,4201252⟩,
  ⟨3945272,4201186⟩,
  ⟨3945202,4201120⟩,
  ⟨3945132,4201054⟩,
  ⟨3945063,4200988⟩,
  ⟨3944993,4200923⟩,
  ⟨3944923,4200857⟩,
  ⟨3944853,4200791⟩,
  ⟨3944783,4200725⟩,
  ⟨3944713,4200659⟩,
  ⟨3944643,4200593⟩,
  ⟨3944574,4200527⟩,
  ⟨3944504,4200461⟩,
  ⟨3944434,4200395⟩,
  ⟨3944364,4200330⟩,
  ⟨3944294,4200264⟩,
  ⟨3944225,4200198⟩
]

theorem screenB585100Block06848_06880 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06848 screenB585100Boundary06880 screenB585100Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6848 screenB585100Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06880_06912 : List CellEndpoint := [
  ⟨3944155,4200132⟩,
  ⟨3944085,4200066⟩,
  ⟨3944015,4200001⟩,
  ⟨3943946,4199935⟩,
  ⟨3943876,4199869⟩,
  ⟨3943806,4199803⟩,
  ⟨3943736,4199737⟩,
  ⟨3943667,4199672⟩,
  ⟨3943597,4199606⟩,
  ⟨3943527,4199540⟩,
  ⟨3943458,4199474⟩,
  ⟨3943388,4199409⟩,
  ⟨3943318,4199343⟩,
  ⟨3943249,4199277⟩,
  ⟨3943179,4199212⟩,
  ⟨3943109,4199146⟩,
  ⟨3943040,4199080⟩,
  ⟨3942970,4199014⟩,
  ⟨3942900,4198949⟩,
  ⟨3942831,4198883⟩,
  ⟨3942761,4198817⟩,
  ⟨3942692,4198752⟩,
  ⟨3942622,4198686⟩,
  ⟨3942552,4198621⟩,
  ⟨3942483,4198555⟩,
  ⟨3942413,4198489⟩,
  ⟨3942344,4198424⟩,
  ⟨3942274,4198358⟩,
  ⟨3942205,4198293⟩,
  ⟨3942135,4198227⟩,
  ⟨3942066,4198161⟩,
  ⟨3941996,4198096⟩
]

theorem screenB585100Block06880_06912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06880 screenB585100Boundary06912 screenB585100Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6880 screenB585100Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06912_06944 : List CellEndpoint := [
  ⟨3941927,4198030⟩,
  ⟨3941857,4197965⟩,
  ⟨3941788,4197899⟩,
  ⟨3941718,4197834⟩,
  ⟨3941649,4197768⟩,
  ⟨3941579,4197703⟩,
  ⟨3941510,4197637⟩,
  ⟨3941440,4197572⟩,
  ⟨3941371,4197506⟩,
  ⟨3941302,4197441⟩,
  ⟨3941232,4197375⟩,
  ⟨3941163,4197310⟩,
  ⟨3941093,4197244⟩,
  ⟨3941024,4197179⟩,
  ⟨3940955,4197114⟩,
  ⟨3940885,4197048⟩,
  ⟨3940816,4196983⟩,
  ⟨3940747,4196917⟩,
  ⟨3940677,4196852⟩,
  ⟨3940608,4196787⟩,
  ⟨3940539,4196721⟩,
  ⟨3940469,4196656⟩,
  ⟨3940400,4196591⟩,
  ⟨3940331,4196525⟩,
  ⟨3940261,4196460⟩,
  ⟨3940192,4196394⟩,
  ⟨3940123,4196329⟩,
  ⟨3940054,4196264⟩,
  ⟨3939984,4196199⟩,
  ⟨3939915,4196133⟩,
  ⟨3939846,4196068⟩,
  ⟨3939777,4196003⟩
]

theorem screenB585100Block06912_06944 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06912 screenB585100Boundary06944 screenB585100Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6912 screenB585100Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06944_06976 : List CellEndpoint := [
  ⟨3939708,4195937⟩,
  ⟨3939638,4195872⟩,
  ⟨3939569,4195807⟩,
  ⟨3939500,4195742⟩,
  ⟨3939431,4195676⟩,
  ⟨3939362,4195611⟩,
  ⟨3939292,4195546⟩,
  ⟨3939223,4195481⟩,
  ⟨3939154,4195415⟩,
  ⟨3939085,4195350⟩,
  ⟨3939016,4195285⟩,
  ⟨3938947,4195220⟩,
  ⟨3938878,4195155⟩,
  ⟨3938809,4195090⟩,
  ⟨3938740,4195024⟩,
  ⟨3938670,4194959⟩,
  ⟨3938601,4194894⟩,
  ⟨3938532,4194829⟩,
  ⟨3938463,4194764⟩,
  ⟨3938394,4194699⟩,
  ⟨3938325,4194634⟩,
  ⟨3938256,4194569⟩,
  ⟨3938187,4194503⟩,
  ⟨3938118,4194438⟩,
  ⟨3938049,4194373⟩,
  ⟨3937980,4194308⟩,
  ⟨3937911,4194243⟩,
  ⟨3937842,4194178⟩,
  ⟨3937773,4194113⟩,
  ⟨3937704,4194048⟩,
  ⟨3937635,4193983⟩,
  ⟨3937566,4193918⟩
]

theorem screenB585100Block06944_06976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06944 screenB585100Boundary06976 screenB585100Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6944 screenB585100Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06976_07008 : List CellEndpoint := [
  ⟨3937497,4193853⟩,
  ⟨3937429,4193788⟩,
  ⟨3937360,4193723⟩,
  ⟨3937291,4193658⟩,
  ⟨3937222,4193593⟩,
  ⟨3937153,4193528⟩,
  ⟨3937084,4193463⟩,
  ⟨3937015,4193398⟩,
  ⟨3936946,4193333⟩,
  ⟨3936877,4193268⟩,
  ⟨3936809,4193203⟩,
  ⟨3936740,4193139⟩,
  ⟨3936671,4193074⟩,
  ⟨3936602,4193009⟩,
  ⟨3936533,4192944⟩,
  ⟨3936465,4192879⟩,
  ⟨3936396,4192814⟩,
  ⟨3936327,4192749⟩,
  ⟨3936258,4192684⟩,
  ⟨3936189,4192620⟩,
  ⟨3936121,4192555⟩,
  ⟨3936052,4192490⟩,
  ⟨3935983,4192425⟩,
  ⟨3935914,4192360⟩,
  ⟨3935846,4192295⟩,
  ⟨3935777,4192231⟩,
  ⟨3935708,4192166⟩,
  ⟨3935640,4192101⟩,
  ⟨3935571,4192036⟩,
  ⟨3935502,4191972⟩,
  ⟨3935434,4191907⟩,
  ⟨3935365,4191842⟩
]

theorem screenB585100Block06976_07008 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06976 screenB585100Boundary07008 screenB585100Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 6976 screenB585100Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07008_07040 : List CellEndpoint := [
  ⟨3935296,4191777⟩,
  ⟨3935228,4191713⟩,
  ⟨3935159,4191648⟩,
  ⟨3935090,4191583⟩,
  ⟨3935022,4191519⟩,
  ⟨3934953,4191454⟩,
  ⟨3934885,4191389⟩,
  ⟨3934816,4191324⟩,
  ⟨3934747,4191260⟩,
  ⟨3934679,4191195⟩,
  ⟨3934610,4191130⟩,
  ⟨3934542,4191066⟩,
  ⟨3934473,4191001⟩,
  ⟨3934405,4190937⟩,
  ⟨3934336,4190872⟩,
  ⟨3934268,4190807⟩,
  ⟨3934199,4190743⟩,
  ⟨3934130,4190678⟩,
  ⟨3934062,4190614⟩,
  ⟨3933993,4190549⟩,
  ⟨3933925,4190484⟩,
  ⟨3933857,4190420⟩,
  ⟨3933788,4190355⟩,
  ⟨3933720,4190291⟩,
  ⟨3933651,4190226⟩,
  ⟨3933583,4190162⟩,
  ⟨3933514,4190097⟩,
  ⟨3933446,4190033⟩,
  ⟨3933377,4189968⟩,
  ⟨3933309,4189904⟩,
  ⟨3933241,4189839⟩,
  ⟨3933172,4189775⟩
]

theorem screenB585100Block07008_07040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07008 screenB585100Boundary07040 screenB585100Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7008 screenB585100Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07040_07072 : List CellEndpoint := [
  ⟨3933104,4189710⟩,
  ⟨3933035,4189646⟩,
  ⟨3932967,4189581⟩,
  ⟨3932899,4189517⟩,
  ⟨3932830,4189452⟩,
  ⟨3932762,4189388⟩,
  ⟨3932694,4189324⟩,
  ⟨3932625,4189259⟩,
  ⟨3932557,4189195⟩,
  ⟨3932489,4189130⟩,
  ⟨3932420,4189066⟩,
  ⟨3932352,4189002⟩,
  ⟨3932284,4188937⟩,
  ⟨3932216,4188873⟩,
  ⟨3932147,4188808⟩,
  ⟨3932079,4188744⟩,
  ⟨3932011,4188680⟩,
  ⟨3931943,4188615⟩,
  ⟨3931874,4188551⟩,
  ⟨3931806,4188487⟩,
  ⟨3931738,4188422⟩,
  ⟨3931670,4188358⟩,
  ⟨3931602,4188294⟩,
  ⟨3931533,4188230⟩,
  ⟨3931465,4188165⟩,
  ⟨3931397,4188101⟩,
  ⟨3931329,4188037⟩,
  ⟨3931261,4187973⟩,
  ⟨3931193,4187908⟩,
  ⟨3931124,4187844⟩,
  ⟨3931056,4187780⟩,
  ⟨3930988,4187716⟩
]

theorem screenB585100Block07040_07072 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07040 screenB585100Boundary07072 screenB585100Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7040 screenB585100Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07072_07104 : List CellEndpoint := [
  ⟨3930920,4187651⟩,
  ⟨3930852,4187587⟩,
  ⟨3930784,4187523⟩,
  ⟨3930716,4187459⟩,
  ⟨3930648,4187395⟩,
  ⟨3930580,4187331⟩,
  ⟨3930512,4187266⟩,
  ⟨3930444,4187202⟩,
  ⟨3930375,4187138⟩,
  ⟨3930307,4187074⟩,
  ⟨3930239,4187010⟩,
  ⟨3930171,4186946⟩,
  ⟨3930103,4186882⟩,
  ⟨3930035,4186818⟩,
  ⟨3929967,4186753⟩,
  ⟨3929899,4186689⟩,
  ⟨3929831,4186625⟩,
  ⟨3929763,4186561⟩,
  ⟨3929696,4186497⟩,
  ⟨3929628,4186433⟩,
  ⟨3929560,4186369⟩,
  ⟨3929492,4186305⟩,
  ⟨3929424,4186241⟩,
  ⟨3929356,4186177⟩,
  ⟨3929288,4186113⟩,
  ⟨3929220,4186049⟩,
  ⟨3929152,4185985⟩,
  ⟨3929084,4185921⟩,
  ⟨3929016,4185857⟩,
  ⟨3928949,4185793⟩,
  ⟨3928881,4185729⟩,
  ⟨3928813,4185665⟩
]

theorem screenB585100Block07072_07104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07072 screenB585100Boundary07104 screenB585100Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7072 screenB585100Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07104_07136 : List CellEndpoint := [
  ⟨3928745,4185601⟩,
  ⟨3928677,4185537⟩,
  ⟨3928609,4185473⟩,
  ⟨3928542,4185409⟩,
  ⟨3928474,4185345⟩,
  ⟨3928406,4185282⟩,
  ⟨3928338,4185218⟩,
  ⟨3928270,4185154⟩,
  ⟨3928203,4185090⟩,
  ⟨3928135,4185026⟩,
  ⟨3928067,4184962⟩,
  ⟨3927999,4184898⟩,
  ⟨3927932,4184834⟩,
  ⟨3927864,4184771⟩,
  ⟨3927796,4184707⟩,
  ⟨3927728,4184643⟩,
  ⟨3927661,4184579⟩,
  ⟨3927593,4184515⟩,
  ⟨3927525,4184451⟩,
  ⟨3927458,4184388⟩,
  ⟨3927390,4184324⟩,
  ⟨3927322,4184260⟩,
  ⟨3927255,4184196⟩,
  ⟨3927187,4184133⟩,
  ⟨3927119,4184069⟩,
  ⟨3927052,4184005⟩,
  ⟨3926984,4183941⟩,
  ⟨3926917,4183878⟩,
  ⟨3926849,4183814⟩,
  ⟨3926781,4183750⟩,
  ⟨3926714,4183686⟩,
  ⟨3926646,4183623⟩
]

theorem screenB585100Block07104_07136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07104 screenB585100Boundary07136 screenB585100Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7104 screenB585100Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07136_07168 : List CellEndpoint := [
  ⟨3926579,4183559⟩,
  ⟨3926511,4183495⟩,
  ⟨3926443,4183432⟩,
  ⟨3926376,4183368⟩,
  ⟨3926308,4183304⟩,
  ⟨3926241,4183241⟩,
  ⟨3926173,4183177⟩,
  ⟨3926106,4183113⟩,
  ⟨3926038,4183050⟩,
  ⟨3925971,4182986⟩,
  ⟨3925903,4182923⟩,
  ⟨3925836,4182859⟩,
  ⟨3925768,4182795⟩,
  ⟨3925701,4182732⟩,
  ⟨3925633,4182668⟩,
  ⟨3925566,4182605⟩,
  ⟨3925498,4182541⟩,
  ⟨3925431,4182478⟩,
  ⟨3925364,4182414⟩,
  ⟨3925296,4182351⟩,
  ⟨3925229,4182287⟩,
  ⟨3925161,4182223⟩,
  ⟨3925094,4182160⟩,
  ⟨3925027,4182096⟩,
  ⟨3924959,4182033⟩,
  ⟨3924892,4181969⟩,
  ⟨3924824,4181906⟩,
  ⟨3924757,4181843⟩,
  ⟨3924690,4181779⟩,
  ⟨3924622,4181716⟩,
  ⟨3924555,4181652⟩,
  ⟨3924488,4181589⟩
]

theorem screenB585100Block07136_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07136 screenB585100Boundary07168 screenB585100Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7136 screenB585100Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows06144_06208 : List CellEndpoint := screenB585100Rows06144_06176++screenB585100Rows06176_06208
theorem screenB585100Block06144_06208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary06208 screenB585100Rows06144_06208 :=
  screenB585100Block06144_06176.append screenB585100Block06176_06208

def screenB585100Rows06208_06272 : List CellEndpoint := screenB585100Rows06208_06240++screenB585100Rows06240_06272
theorem screenB585100Block06208_06272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06208 screenB585100Boundary06272 screenB585100Rows06208_06272 :=
  screenB585100Block06208_06240.append screenB585100Block06240_06272

def screenB585100Rows06144_06272 : List CellEndpoint := screenB585100Rows06144_06208++screenB585100Rows06208_06272
theorem screenB585100Block06144_06272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary06272 screenB585100Rows06144_06272 :=
  screenB585100Block06144_06208.append screenB585100Block06208_06272

def screenB585100Rows06272_06336 : List CellEndpoint := screenB585100Rows06272_06304++screenB585100Rows06304_06336
theorem screenB585100Block06272_06336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06272 screenB585100Boundary06336 screenB585100Rows06272_06336 :=
  screenB585100Block06272_06304.append screenB585100Block06304_06336

def screenB585100Rows06336_06400 : List CellEndpoint := screenB585100Rows06336_06368++screenB585100Rows06368_06400
theorem screenB585100Block06336_06400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06336 screenB585100Boundary06400 screenB585100Rows06336_06400 :=
  screenB585100Block06336_06368.append screenB585100Block06368_06400

def screenB585100Rows06272_06400 : List CellEndpoint := screenB585100Rows06272_06336++screenB585100Rows06336_06400
theorem screenB585100Block06272_06400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06272 screenB585100Boundary06400 screenB585100Rows06272_06400 :=
  screenB585100Block06272_06336.append screenB585100Block06336_06400

def screenB585100Rows06144_06400 : List CellEndpoint := screenB585100Rows06144_06272++screenB585100Rows06272_06400
theorem screenB585100Block06144_06400 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary06400 screenB585100Rows06144_06400 :=
  screenB585100Block06144_06272.append screenB585100Block06272_06400

def screenB585100Rows06400_06464 : List CellEndpoint := screenB585100Rows06400_06432++screenB585100Rows06432_06464
theorem screenB585100Block06400_06464 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06400 screenB585100Boundary06464 screenB585100Rows06400_06464 :=
  screenB585100Block06400_06432.append screenB585100Block06432_06464

def screenB585100Rows06464_06528 : List CellEndpoint := screenB585100Rows06464_06496++screenB585100Rows06496_06528
theorem screenB585100Block06464_06528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06464 screenB585100Boundary06528 screenB585100Rows06464_06528 :=
  screenB585100Block06464_06496.append screenB585100Block06496_06528

def screenB585100Rows06400_06528 : List CellEndpoint := screenB585100Rows06400_06464++screenB585100Rows06464_06528
theorem screenB585100Block06400_06528 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06400 screenB585100Boundary06528 screenB585100Rows06400_06528 :=
  screenB585100Block06400_06464.append screenB585100Block06464_06528

def screenB585100Rows06528_06592 : List CellEndpoint := screenB585100Rows06528_06560++screenB585100Rows06560_06592
theorem screenB585100Block06528_06592 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06528 screenB585100Boundary06592 screenB585100Rows06528_06592 :=
  screenB585100Block06528_06560.append screenB585100Block06560_06592

def screenB585100Rows06592_06656 : List CellEndpoint := screenB585100Rows06592_06624++screenB585100Rows06624_06656
theorem screenB585100Block06592_06656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06592 screenB585100Boundary06656 screenB585100Rows06592_06656 :=
  screenB585100Block06592_06624.append screenB585100Block06624_06656

def screenB585100Rows06528_06656 : List CellEndpoint := screenB585100Rows06528_06592++screenB585100Rows06592_06656
theorem screenB585100Block06528_06656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06528 screenB585100Boundary06656 screenB585100Rows06528_06656 :=
  screenB585100Block06528_06592.append screenB585100Block06592_06656

def screenB585100Rows06400_06656 : List CellEndpoint := screenB585100Rows06400_06528++screenB585100Rows06528_06656
theorem screenB585100Block06400_06656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06400 screenB585100Boundary06656 screenB585100Rows06400_06656 :=
  screenB585100Block06400_06528.append screenB585100Block06528_06656

def screenB585100Rows06144_06656 : List CellEndpoint := screenB585100Rows06144_06400++screenB585100Rows06400_06656
theorem screenB585100Block06144_06656 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary06656 screenB585100Rows06144_06656 :=
  screenB585100Block06144_06400.append screenB585100Block06400_06656

def screenB585100Rows06656_06720 : List CellEndpoint := screenB585100Rows06656_06688++screenB585100Rows06688_06720
theorem screenB585100Block06656_06720 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06656 screenB585100Boundary06720 screenB585100Rows06656_06720 :=
  screenB585100Block06656_06688.append screenB585100Block06688_06720

def screenB585100Rows06720_06784 : List CellEndpoint := screenB585100Rows06720_06752++screenB585100Rows06752_06784
theorem screenB585100Block06720_06784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06720 screenB585100Boundary06784 screenB585100Rows06720_06784 :=
  screenB585100Block06720_06752.append screenB585100Block06752_06784

def screenB585100Rows06656_06784 : List CellEndpoint := screenB585100Rows06656_06720++screenB585100Rows06720_06784
theorem screenB585100Block06656_06784 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06656 screenB585100Boundary06784 screenB585100Rows06656_06784 :=
  screenB585100Block06656_06720.append screenB585100Block06720_06784

def screenB585100Rows06784_06848 : List CellEndpoint := screenB585100Rows06784_06816++screenB585100Rows06816_06848
theorem screenB585100Block06784_06848 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06784 screenB585100Boundary06848 screenB585100Rows06784_06848 :=
  screenB585100Block06784_06816.append screenB585100Block06816_06848

def screenB585100Rows06848_06912 : List CellEndpoint := screenB585100Rows06848_06880++screenB585100Rows06880_06912
theorem screenB585100Block06848_06912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06848 screenB585100Boundary06912 screenB585100Rows06848_06912 :=
  screenB585100Block06848_06880.append screenB585100Block06880_06912

def screenB585100Rows06784_06912 : List CellEndpoint := screenB585100Rows06784_06848++screenB585100Rows06848_06912
theorem screenB585100Block06784_06912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06784 screenB585100Boundary06912 screenB585100Rows06784_06912 :=
  screenB585100Block06784_06848.append screenB585100Block06848_06912

def screenB585100Rows06656_06912 : List CellEndpoint := screenB585100Rows06656_06784++screenB585100Rows06784_06912
theorem screenB585100Block06656_06912 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06656 screenB585100Boundary06912 screenB585100Rows06656_06912 :=
  screenB585100Block06656_06784.append screenB585100Block06784_06912

def screenB585100Rows06912_06976 : List CellEndpoint := screenB585100Rows06912_06944++screenB585100Rows06944_06976
theorem screenB585100Block06912_06976 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06912 screenB585100Boundary06976 screenB585100Rows06912_06976 :=
  screenB585100Block06912_06944.append screenB585100Block06944_06976

def screenB585100Rows06976_07040 : List CellEndpoint := screenB585100Rows06976_07008++screenB585100Rows07008_07040
theorem screenB585100Block06976_07040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06976 screenB585100Boundary07040 screenB585100Rows06976_07040 :=
  screenB585100Block06976_07008.append screenB585100Block07008_07040

def screenB585100Rows06912_07040 : List CellEndpoint := screenB585100Rows06912_06976++screenB585100Rows06976_07040
theorem screenB585100Block06912_07040 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06912 screenB585100Boundary07040 screenB585100Rows06912_07040 :=
  screenB585100Block06912_06976.append screenB585100Block06976_07040

def screenB585100Rows07040_07104 : List CellEndpoint := screenB585100Rows07040_07072++screenB585100Rows07072_07104
theorem screenB585100Block07040_07104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07040 screenB585100Boundary07104 screenB585100Rows07040_07104 :=
  screenB585100Block07040_07072.append screenB585100Block07072_07104

def screenB585100Rows07104_07168 : List CellEndpoint := screenB585100Rows07104_07136++screenB585100Rows07136_07168
theorem screenB585100Block07104_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07104 screenB585100Boundary07168 screenB585100Rows07104_07168 :=
  screenB585100Block07104_07136.append screenB585100Block07136_07168

def screenB585100Rows07040_07168 : List CellEndpoint := screenB585100Rows07040_07104++screenB585100Rows07104_07168
theorem screenB585100Block07040_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07040 screenB585100Boundary07168 screenB585100Rows07040_07168 :=
  screenB585100Block07040_07104.append screenB585100Block07104_07168

def screenB585100Rows06912_07168 : List CellEndpoint := screenB585100Rows06912_07040++screenB585100Rows07040_07168
theorem screenB585100Block06912_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06912 screenB585100Boundary07168 screenB585100Rows06912_07168 :=
  screenB585100Block06912_07040.append screenB585100Block07040_07168

def screenB585100Rows06656_07168 : List CellEndpoint := screenB585100Rows06656_06912++screenB585100Rows06912_07168
theorem screenB585100Block06656_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06656 screenB585100Boundary07168 screenB585100Rows06656_07168 :=
  screenB585100Block06656_06912.append screenB585100Block06912_07168

def screenB585100Rows06144_07168 : List CellEndpoint := screenB585100Rows06144_06656++screenB585100Rows06656_07168
theorem screenB585100Block06144_07168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary07168 screenB585100Rows06144_07168 :=
  screenB585100Block06144_06656.append screenB585100Block06656_07168

end V8.RealModel.ScreenGrid
