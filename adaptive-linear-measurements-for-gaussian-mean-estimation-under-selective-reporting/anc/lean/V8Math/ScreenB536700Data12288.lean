import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows12288_12320 : List CellEndpoint := [
  ⟨3630276,3908558⟩,
  ⟨3630233,3908518⟩,
  ⟨3630189,3908479⟩,
  ⟨3630146,3908440⟩,
  ⟨3630103,3908400⟩,
  ⟨3630059,3908361⟩,
  ⟨3630016,3908322⟩,
  ⟨3629973,3908282⟩,
  ⟨3629929,3908243⟩,
  ⟨3629886,3908204⟩,
  ⟨3629843,3908165⟩,
  ⟨3629799,3908125⟩,
  ⟨3629756,3908086⟩,
  ⟨3629713,3908047⟩,
  ⟨3629670,3908007⟩,
  ⟨3629626,3907968⟩,
  ⟨3629583,3907929⟩,
  ⟨3629540,3907889⟩,
  ⟨3629496,3907850⟩,
  ⟨3629453,3907811⟩,
  ⟨3629410,3907772⟩,
  ⟨3629366,3907732⟩,
  ⟨3629323,3907693⟩,
  ⟨3629280,3907654⟩,
  ⟨3629237,3907615⟩,
  ⟨3629193,3907575⟩,
  ⟨3629150,3907536⟩,
  ⟨3629107,3907497⟩,
  ⟨3629064,3907458⟩,
  ⟨3629020,3907418⟩,
  ⟨3628977,3907379⟩,
  ⟨3628934,3907340⟩
]

theorem screenB536700Block12288_12320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary12320 screenB536700Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12288 screenB536700Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12320_12352 : List CellEndpoint := [
  ⟨3628891,3907301⟩,
  ⟨3628847,3907261⟩,
  ⟨3628804,3907222⟩,
  ⟨3628761,3907183⟩,
  ⟨3628718,3907144⟩,
  ⟨3628674,3907104⟩,
  ⟨3628631,3907065⟩,
  ⟨3628588,3907026⟩,
  ⟨3628545,3906987⟩,
  ⟨3628501,3906948⟩,
  ⟨3628458,3906908⟩,
  ⟨3628415,3906869⟩,
  ⟨3628372,3906830⟩,
  ⟨3628329,3906791⟩,
  ⟨3628285,3906752⟩,
  ⟨3628242,3906712⟩,
  ⟨3628199,3906673⟩,
  ⟨3628156,3906634⟩,
  ⟨3628112,3906595⟩,
  ⟨3628069,3906556⟩,
  ⟨3628026,3906516⟩,
  ⟨3627983,3906477⟩,
  ⟨3627940,3906438⟩,
  ⟨3627897,3906399⟩,
  ⟨3627853,3906360⟩,
  ⟨3627810,3906321⟩,
  ⟨3627767,3906281⟩,
  ⟨3627724,3906242⟩,
  ⟨3627681,3906203⟩,
  ⟨3627637,3906164⟩,
  ⟨3627594,3906125⟩,
  ⟨3627551,3906086⟩
]

theorem screenB536700Block12320_12352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12320 screenB536700Boundary12352 screenB536700Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12320 screenB536700Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12352_12384 : List CellEndpoint := [
  ⟨3627508,3906046⟩,
  ⟨3627465,3906007⟩,
  ⟨3627422,3905968⟩,
  ⟨3627379,3905929⟩,
  ⟨3627335,3905890⟩,
  ⟨3627292,3905851⟩,
  ⟨3627249,3905812⟩,
  ⟨3627206,3905773⟩,
  ⟨3627163,3905733⟩,
  ⟨3627120,3905694⟩,
  ⟨3627077,3905655⟩,
  ⟨3627033,3905616⟩,
  ⟨3626990,3905577⟩,
  ⟨3626947,3905538⟩,
  ⟨3626904,3905499⟩,
  ⟨3626861,3905460⟩,
  ⟨3626818,3905420⟩,
  ⟨3626775,3905381⟩,
  ⟨3626732,3905342⟩,
  ⟨3626688,3905303⟩,
  ⟨3626645,3905264⟩,
  ⟨3626602,3905225⟩,
  ⟨3626559,3905186⟩,
  ⟨3626516,3905147⟩,
  ⟨3626473,3905108⟩,
  ⟨3626430,3905069⟩,
  ⟨3626387,3905030⟩,
  ⟨3626344,3904991⟩,
  ⟨3626301,3904951⟩,
  ⟨3626258,3904912⟩,
  ⟨3626214,3904873⟩,
  ⟨3626171,3904834⟩
]

theorem screenB536700Block12352_12384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12352 screenB536700Boundary12384 screenB536700Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12352 screenB536700Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12384_12416 : List CellEndpoint := [
  ⟨3626128,3904795⟩,
  ⟨3626085,3904756⟩,
  ⟨3626042,3904717⟩,
  ⟨3625999,3904678⟩,
  ⟨3625956,3904639⟩,
  ⟨3625913,3904600⟩,
  ⟨3625870,3904561⟩,
  ⟨3625827,3904522⟩,
  ⟨3625784,3904483⟩,
  ⟨3625741,3904444⟩,
  ⟨3625698,3904405⟩,
  ⟨3625655,3904366⟩,
  ⟨3625612,3904327⟩,
  ⟨3625569,3904288⟩,
  ⟨3625526,3904249⟩,
  ⟨3625483,3904210⟩,
  ⟨3625440,3904171⟩,
  ⟨3625397,3904132⟩,
  ⟨3625353,3904093⟩,
  ⟨3625310,3904054⟩,
  ⟨3625267,3904015⟩,
  ⟨3625224,3903976⟩,
  ⟨3625181,3903937⟩,
  ⟨3625138,3903898⟩,
  ⟨3625095,3903859⟩,
  ⟨3625052,3903820⟩,
  ⟨3625009,3903781⟩,
  ⟨3624966,3903742⟩,
  ⟨3624923,3903703⟩,
  ⟨3624880,3903664⟩,
  ⟨3624837,3903625⟩,
  ⟨3624794,3903586⟩
]

theorem screenB536700Block12384_12416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12384 screenB536700Boundary12416 screenB536700Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12384 screenB536700Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12416_12448 : List CellEndpoint := [
  ⟨3624751,3903547⟩,
  ⟨3624708,3903508⟩,
  ⟨3624665,3903469⟩,
  ⟨3624623,3903430⟩,
  ⟨3624580,3903391⟩,
  ⟨3624537,3903352⟩,
  ⟨3624494,3903313⟩,
  ⟨3624451,3903274⟩,
  ⟨3624408,3903235⟩,
  ⟨3624365,3903196⟩,
  ⟨3624322,3903157⟩,
  ⟨3624279,3903118⟩,
  ⟨3624236,3903079⟩,
  ⟨3624193,3903040⟩,
  ⟨3624150,3903002⟩,
  ⟨3624107,3902963⟩,
  ⟨3624064,3902924⟩,
  ⟨3624021,3902885⟩,
  ⟨3623978,3902846⟩,
  ⟨3623935,3902807⟩,
  ⟨3623892,3902768⟩,
  ⟨3623849,3902729⟩,
  ⟨3623806,3902690⟩,
  ⟨3623764,3902651⟩,
  ⟨3623721,3902612⟩,
  ⟨3623678,3902573⟩,
  ⟨3623635,3902535⟩,
  ⟨3623592,3902496⟩,
  ⟨3623549,3902457⟩,
  ⟨3623506,3902418⟩,
  ⟨3623463,3902379⟩,
  ⟨3623420,3902340⟩
]

theorem screenB536700Block12416_12448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12416 screenB536700Boundary12448 screenB536700Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12416 screenB536700Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12448_12480 : List CellEndpoint := [
  ⟨3623377,3902301⟩,
  ⟨3623334,3902262⟩,
  ⟨3623292,3902224⟩,
  ⟨3623249,3902185⟩,
  ⟨3623206,3902146⟩,
  ⟨3623163,3902107⟩,
  ⟨3623120,3902068⟩,
  ⟨3623077,3902029⟩,
  ⟨3623034,3901990⟩,
  ⟨3622991,3901951⟩,
  ⟨3622948,3901913⟩,
  ⟨3622906,3901874⟩,
  ⟨3622863,3901835⟩,
  ⟨3622820,3901796⟩,
  ⟨3622777,3901757⟩,
  ⟨3622734,3901718⟩,
  ⟨3622691,3901680⟩,
  ⟨3622648,3901641⟩,
  ⟨3622606,3901602⟩,
  ⟨3622563,3901563⟩,
  ⟨3622520,3901524⟩,
  ⟨3622477,3901485⟩,
  ⟨3622434,3901447⟩,
  ⟨3622391,3901408⟩,
  ⟨3622349,3901369⟩,
  ⟨3622306,3901330⟩,
  ⟨3622263,3901291⟩,
  ⟨3622220,3901253⟩,
  ⟨3622177,3901214⟩,
  ⟨3622134,3901175⟩,
  ⟨3622092,3901136⟩,
  ⟨3622049,3901097⟩
]

theorem screenB536700Block12448_12480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12448 screenB536700Boundary12480 screenB536700Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12448 screenB536700Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12480_12512 : List CellEndpoint := [
  ⟨3622006,3901059⟩,
  ⟨3621963,3901020⟩,
  ⟨3621920,3900981⟩,
  ⟨3621878,3900942⟩,
  ⟨3621835,3900903⟩,
  ⟨3621792,3900865⟩,
  ⟨3621749,3900826⟩,
  ⟨3621706,3900787⟩,
  ⟨3621664,3900748⟩,
  ⟨3621621,3900710⟩,
  ⟨3621578,3900671⟩,
  ⟨3621535,3900632⟩,
  ⟨3621492,3900593⟩,
  ⟨3621450,3900555⟩,
  ⟨3621407,3900516⟩,
  ⟨3621364,3900477⟩,
  ⟨3621321,3900438⟩,
  ⟨3621279,3900400⟩,
  ⟨3621236,3900361⟩,
  ⟨3621193,3900322⟩,
  ⟨3621150,3900283⟩,
  ⟨3621108,3900245⟩,
  ⟨3621065,3900206⟩,
  ⟨3621022,3900167⟩,
  ⟨3620979,3900128⟩,
  ⟨3620937,3900090⟩,
  ⟨3620894,3900051⟩,
  ⟨3620851,3900012⟩,
  ⟨3620808,3899974⟩,
  ⟨3620766,3899935⟩,
  ⟨3620723,3899896⟩,
  ⟨3620680,3899857⟩
]

theorem screenB536700Block12480_12512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12480 screenB536700Boundary12512 screenB536700Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12480 screenB536700Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12512_12544 : List CellEndpoint := [
  ⟨3620637,3899819⟩,
  ⟨3620595,3899780⟩,
  ⟨3620552,3899741⟩,
  ⟨3620509,3899703⟩,
  ⟨3620467,3899664⟩,
  ⟨3620424,3899625⟩,
  ⟨3620381,3899587⟩,
  ⟨3620338,3899548⟩,
  ⟨3620296,3899509⟩,
  ⟨3620253,3899470⟩,
  ⟨3620210,3899432⟩,
  ⟨3620168,3899393⟩,
  ⟨3620125,3899354⟩,
  ⟨3620082,3899316⟩,
  ⟨3620040,3899277⟩,
  ⟨3619997,3899238⟩,
  ⟨3619954,3899200⟩,
  ⟨3619911,3899161⟩,
  ⟨3619869,3899122⟩,
  ⟨3619826,3899084⟩,
  ⟨3619783,3899045⟩,
  ⟨3619741,3899007⟩,
  ⟨3619698,3898968⟩,
  ⟨3619655,3898929⟩,
  ⟨3619613,3898891⟩,
  ⟨3619570,3898852⟩,
  ⟨3619527,3898813⟩,
  ⟨3619485,3898775⟩,
  ⟨3619442,3898736⟩,
  ⟨3619400,3898697⟩,
  ⟨3619357,3898659⟩,
  ⟨3619314,3898620⟩
]

theorem screenB536700Block12512_12544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12512 screenB536700Boundary12544 screenB536700Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12512 screenB536700Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12544_12576 : List CellEndpoint := [
  ⟨3619272,3898582⟩,
  ⟨3619229,3898543⟩,
  ⟨3619186,3898504⟩,
  ⟨3619144,3898466⟩,
  ⟨3619101,3898427⟩,
  ⟨3619058,3898389⟩,
  ⟨3619016,3898350⟩,
  ⟨3618973,3898311⟩,
  ⟨3618931,3898273⟩,
  ⟨3618888,3898234⟩,
  ⟨3618845,3898196⟩,
  ⟨3618803,3898157⟩,
  ⟨3618760,3898118⟩,
  ⟨3618718,3898080⟩,
  ⟨3618675,3898041⟩,
  ⟨3618632,3898003⟩,
  ⟨3618590,3897964⟩,
  ⟨3618547,3897926⟩,
  ⟨3618505,3897887⟩,
  ⟨3618462,3897848⟩,
  ⟨3618419,3897810⟩,
  ⟨3618377,3897771⟩,
  ⟨3618334,3897733⟩,
  ⟨3618292,3897694⟩,
  ⟨3618249,3897656⟩,
  ⟨3618207,3897617⟩,
  ⟨3618164,3897579⟩,
  ⟨3618121,3897540⟩,
  ⟨3618079,3897501⟩,
  ⟨3618036,3897463⟩,
  ⟨3617994,3897424⟩,
  ⟨3617951,3897386⟩
]

theorem screenB536700Block12544_12576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12544 screenB536700Boundary12576 screenB536700Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12544 screenB536700Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12576_12608 : List CellEndpoint := [
  ⟨3617909,3897347⟩,
  ⟨3617866,3897309⟩,
  ⟨3617824,3897270⟩,
  ⟨3617781,3897232⟩,
  ⟨3617739,3897193⟩,
  ⟨3617696,3897155⟩,
  ⟨3617653,3897116⟩,
  ⟨3617611,3897078⟩,
  ⟨3617568,3897039⟩,
  ⟨3617526,3897001⟩,
  ⟨3617483,3896962⟩,
  ⟨3617441,3896924⟩,
  ⟨3617398,3896885⟩,
  ⟨3617356,3896847⟩,
  ⟨3617313,3896808⟩,
  ⟨3617271,3896770⟩,
  ⟨3617228,3896731⟩,
  ⟨3617186,3896693⟩,
  ⟨3617143,3896654⟩,
  ⟨3617101,3896616⟩,
  ⟨3617058,3896577⟩,
  ⟨3617016,3896539⟩,
  ⟨3616973,3896500⟩,
  ⟨3616931,3896462⟩,
  ⟨3616888,3896424⟩,
  ⟨3616846,3896385⟩,
  ⟨3616803,3896347⟩,
  ⟨3616761,3896308⟩,
  ⟨3616718,3896270⟩,
  ⟨3616676,3896231⟩,
  ⟨3616633,3896193⟩,
  ⟨3616591,3896154⟩
]

theorem screenB536700Block12576_12608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12576 screenB536700Boundary12608 screenB536700Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12576 screenB536700Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12608_12640 : List CellEndpoint := [
  ⟨3616548,3896116⟩,
  ⟨3616506,3896077⟩,
  ⟨3616463,3896039⟩,
  ⟨3616421,3896001⟩,
  ⟨3616378,3895962⟩,
  ⟨3616336,3895924⟩,
  ⟨3616294,3895885⟩,
  ⟨3616251,3895847⟩,
  ⟨3616209,3895808⟩,
  ⟨3616166,3895770⟩,
  ⟨3616124,3895732⟩,
  ⟨3616081,3895693⟩,
  ⟨3616039,3895655⟩,
  ⟨3615996,3895616⟩,
  ⟨3615954,3895578⟩,
  ⟨3615912,3895540⟩,
  ⟨3615869,3895501⟩,
  ⟨3615827,3895463⟩,
  ⟨3615784,3895424⟩,
  ⟨3615742,3895386⟩,
  ⟨3615699,3895348⟩,
  ⟨3615657,3895309⟩,
  ⟨3615615,3895271⟩,
  ⟨3615572,3895232⟩,
  ⟨3615530,3895194⟩,
  ⟨3615487,3895156⟩,
  ⟨3615445,3895117⟩,
  ⟨3615403,3895079⟩,
  ⟨3615360,3895041⟩,
  ⟨3615318,3895002⟩,
  ⟨3615275,3894964⟩,
  ⟨3615233,3894926⟩
]

theorem screenB536700Block12608_12640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12608 screenB536700Boundary12640 screenB536700Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12608 screenB536700Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12640_12672 : List CellEndpoint := [
  ⟨3615191,3894887⟩,
  ⟨3615148,3894849⟩,
  ⟨3615106,3894810⟩,
  ⟨3615063,3894772⟩,
  ⟨3615021,3894734⟩,
  ⟨3614979,3894695⟩,
  ⟨3614936,3894657⟩,
  ⟨3614894,3894619⟩,
  ⟨3614852,3894580⟩,
  ⟨3614809,3894542⟩,
  ⟨3614767,3894504⟩,
  ⟨3614725,3894465⟩,
  ⟨3614682,3894427⟩,
  ⟨3614640,3894389⟩,
  ⟨3614597,3894351⟩,
  ⟨3614555,3894312⟩,
  ⟨3614513,3894274⟩,
  ⟨3614470,3894236⟩,
  ⟨3614428,3894197⟩,
  ⟨3614386,3894159⟩,
  ⟨3614343,3894121⟩,
  ⟨3614301,3894082⟩,
  ⟨3614259,3894044⟩,
  ⟨3614216,3894006⟩,
  ⟨3614174,3893967⟩,
  ⟨3614132,3893929⟩,
  ⟨3614090,3893891⟩,
  ⟨3614047,3893853⟩,
  ⟨3614005,3893814⟩,
  ⟨3613963,3893776⟩,
  ⟨3613920,3893738⟩,
  ⟨3613878,3893700⟩
]

theorem screenB536700Block12640_12672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12640 screenB536700Boundary12672 screenB536700Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12640 screenB536700Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12672_12704 : List CellEndpoint := [
  ⟨3613836,3893661⟩,
  ⟨3613793,3893623⟩,
  ⟨3613751,3893585⟩,
  ⟨3613709,3893546⟩,
  ⟨3613667,3893508⟩,
  ⟨3613624,3893470⟩,
  ⟨3613582,3893432⟩,
  ⟨3613540,3893393⟩,
  ⟨3613497,3893355⟩,
  ⟨3613455,3893317⟩,
  ⟨3613413,3893279⟩,
  ⟨3613371,3893240⟩,
  ⟨3613328,3893202⟩,
  ⟨3613286,3893164⟩,
  ⟨3613244,3893126⟩,
  ⟨3613202,3893088⟩,
  ⟨3613159,3893049⟩,
  ⟨3613117,3893011⟩,
  ⟨3613075,3892973⟩,
  ⟨3613033,3892935⟩,
  ⟨3612990,3892896⟩,
  ⟨3612948,3892858⟩,
  ⟨3612906,3892820⟩,
  ⟨3612864,3892782⟩,
  ⟨3612821,3892744⟩,
  ⟨3612779,3892705⟩,
  ⟨3612737,3892667⟩,
  ⟨3612695,3892629⟩,
  ⟨3612652,3892591⟩,
  ⟨3612610,3892553⟩,
  ⟨3612568,3892514⟩,
  ⟨3612526,3892476⟩
]

theorem screenB536700Block12672_12704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12672 screenB536700Boundary12704 screenB536700Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12672 screenB536700Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12704_12736 : List CellEndpoint := [
  ⟨3612484,3892438⟩,
  ⟨3612441,3892400⟩,
  ⟨3612399,3892362⟩,
  ⟨3612357,3892324⟩,
  ⟨3612315,3892285⟩,
  ⟨3612273,3892247⟩,
  ⟨3612230,3892209⟩,
  ⟨3612188,3892171⟩,
  ⟨3612146,3892133⟩,
  ⟨3612104,3892095⟩,
  ⟨3612062,3892056⟩,
  ⟨3612020,3892018⟩,
  ⟨3611977,3891980⟩,
  ⟨3611935,3891942⟩,
  ⟨3611893,3891904⟩,
  ⟨3611851,3891866⟩,
  ⟨3611809,3891827⟩,
  ⟨3611767,3891789⟩,
  ⟨3611724,3891751⟩,
  ⟨3611682,3891713⟩,
  ⟨3611640,3891675⟩,
  ⟨3611598,3891637⟩,
  ⟨3611556,3891599⟩,
  ⟨3611514,3891561⟩,
  ⟨3611471,3891522⟩,
  ⟨3611429,3891484⟩,
  ⟨3611387,3891446⟩,
  ⟨3611345,3891408⟩,
  ⟨3611303,3891370⟩,
  ⟨3611261,3891332⟩,
  ⟨3611219,3891294⟩,
  ⟨3611176,3891256⟩
]

theorem screenB536700Block12704_12736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12704 screenB536700Boundary12736 screenB536700Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12704 screenB536700Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12736_12768 : List CellEndpoint := [
  ⟨3611134,3891218⟩,
  ⟨3611092,3891180⟩,
  ⟨3611050,3891141⟩,
  ⟨3611008,3891103⟩,
  ⟨3610966,3891065⟩,
  ⟨3610924,3891027⟩,
  ⟨3610881,3890989⟩,
  ⟨3610839,3890951⟩,
  ⟨3610797,3890913⟩,
  ⟨3610755,3890875⟩,
  ⟨3610713,3890837⟩,
  ⟨3610671,3890799⟩,
  ⟨3610629,3890761⟩,
  ⟨3610587,3890723⟩,
  ⟨3610545,3890685⟩,
  ⟨3610502,3890646⟩,
  ⟨3610460,3890608⟩,
  ⟨3610418,3890570⟩,
  ⟨3610376,3890532⟩,
  ⟨3610334,3890494⟩,
  ⟨3610292,3890456⟩,
  ⟨3610250,3890418⟩,
  ⟨3610208,3890380⟩,
  ⟨3610166,3890342⟩,
  ⟨3610124,3890304⟩,
  ⟨3610082,3890266⟩,
  ⟨3610040,3890228⟩,
  ⟨3609997,3890190⟩,
  ⟨3609955,3890152⟩,
  ⟨3609913,3890114⟩,
  ⟨3609871,3890076⟩,
  ⟨3609829,3890038⟩
]

theorem screenB536700Block12736_12768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12736 screenB536700Boundary12768 screenB536700Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12736 screenB536700Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12768_12800 : List CellEndpoint := [
  ⟨3609787,3890000⟩,
  ⟨3609745,3889962⟩,
  ⟨3609703,3889924⟩,
  ⟨3609661,3889886⟩,
  ⟨3609619,3889848⟩,
  ⟨3609577,3889810⟩,
  ⟨3609535,3889772⟩,
  ⟨3609493,3889734⟩,
  ⟨3609451,3889696⟩,
  ⟨3609409,3889658⟩,
  ⟨3609367,3889620⟩,
  ⟨3609325,3889582⟩,
  ⟨3609283,3889544⟩,
  ⟨3609241,3889506⟩,
  ⟨3609199,3889468⟩,
  ⟨3609157,3889430⟩,
  ⟨3609115,3889392⟩,
  ⟨3609073,3889354⟩,
  ⟨3609031,3889316⟩,
  ⟨3608989,3889278⟩,
  ⟨3608947,3889240⟩,
  ⟨3608905,3889202⟩,
  ⟨3608863,3889164⟩,
  ⟨3608821,3889126⟩,
  ⟨3608779,3889088⟩,
  ⟨3608737,3889050⟩,
  ⟨3608695,3889012⟩,
  ⟨3608653,3888975⟩,
  ⟨3608611,3888937⟩,
  ⟨3608569,3888899⟩,
  ⟨3608527,3888861⟩,
  ⟨3608485,3888823⟩
]

theorem screenB536700Block12768_12800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12768 screenB536700Boundary12800 screenB536700Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12768 screenB536700Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12800_12832 : List CellEndpoint := [
  ⟨3608443,3888785⟩,
  ⟨3608401,3888747⟩,
  ⟨3608359,3888709⟩,
  ⟨3608317,3888671⟩,
  ⟨3608275,3888633⟩,
  ⟨3608233,3888595⟩,
  ⟨3608191,3888557⟩,
  ⟨3608149,3888519⟩,
  ⟨3608107,3888482⟩,
  ⟨3608065,3888444⟩,
  ⟨3608023,3888406⟩,
  ⟨3607981,3888368⟩,
  ⟨3607940,3888330⟩,
  ⟨3607898,3888292⟩,
  ⟨3607856,3888254⟩,
  ⟨3607814,3888216⟩,
  ⟨3607772,3888178⟩,
  ⟨3607730,3888140⟩,
  ⟨3607688,3888103⟩,
  ⟨3607646,3888065⟩,
  ⟨3607604,3888027⟩,
  ⟨3607562,3887989⟩,
  ⟨3607520,3887951⟩,
  ⟨3607478,3887913⟩,
  ⟨3607437,3887875⟩,
  ⟨3607395,3887837⟩,
  ⟨3607353,3887800⟩,
  ⟨3607311,3887762⟩,
  ⟨3607269,3887724⟩,
  ⟨3607227,3887686⟩,
  ⟨3607185,3887648⟩,
  ⟨3607143,3887610⟩
]

theorem screenB536700Block12800_12832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12800 screenB536700Boundary12832 screenB536700Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12800 screenB536700Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12832_12864 : List CellEndpoint := [
  ⟨3607101,3887573⟩,
  ⟨3607060,3887535⟩,
  ⟨3607018,3887497⟩,
  ⟨3606976,3887459⟩,
  ⟨3606934,3887421⟩,
  ⟨3606892,3887383⟩,
  ⟨3606850,3887345⟩,
  ⟨3606808,3887308⟩,
  ⟨3606767,3887270⟩,
  ⟨3606725,3887232⟩,
  ⟨3606683,3887194⟩,
  ⟨3606641,3887156⟩,
  ⟨3606599,3887119⟩,
  ⟨3606557,3887081⟩,
  ⟨3606515,3887043⟩,
  ⟨3606474,3887005⟩,
  ⟨3606432,3886967⟩,
  ⟨3606390,3886930⟩,
  ⟨3606348,3886892⟩,
  ⟨3606306,3886854⟩,
  ⟨3606264,3886816⟩,
  ⟨3606223,3886778⟩,
  ⟨3606181,3886741⟩,
  ⟨3606139,3886703⟩,
  ⟨3606097,3886665⟩,
  ⟨3606055,3886627⟩,
  ⟨3606014,3886589⟩,
  ⟨3605972,3886552⟩,
  ⟨3605930,3886514⟩,
  ⟨3605888,3886476⟩,
  ⟨3605846,3886438⟩,
  ⟨3605804,3886401⟩
]

theorem screenB536700Block12832_12864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12832 screenB536700Boundary12864 screenB536700Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12832 screenB536700Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12864_12896 : List CellEndpoint := [
  ⟨3605763,3886363⟩,
  ⟨3605721,3886325⟩,
  ⟨3605679,3886287⟩,
  ⟨3605637,3886250⟩,
  ⟨3605595,3886212⟩,
  ⟨3605554,3886174⟩,
  ⟨3605512,3886136⟩,
  ⟨3605470,3886099⟩,
  ⟨3605428,3886061⟩,
  ⟨3605387,3886023⟩,
  ⟨3605345,3885985⟩,
  ⟨3605303,3885948⟩,
  ⟨3605261,3885910⟩,
  ⟨3605219,3885872⟩,
  ⟨3605178,3885834⟩,
  ⟨3605136,3885797⟩,
  ⟨3605094,3885759⟩,
  ⟨3605052,3885721⟩,
  ⟨3605011,3885684⟩,
  ⟨3604969,3885646⟩,
  ⟨3604927,3885608⟩,
  ⟨3604885,3885570⟩,
  ⟨3604844,3885533⟩,
  ⟨3604802,3885495⟩,
  ⟨3604760,3885457⟩,
  ⟨3604718,3885420⟩,
  ⟨3604677,3885382⟩,
  ⟨3604635,3885344⟩,
  ⟨3604593,3885307⟩,
  ⟨3604551,3885269⟩,
  ⟨3604510,3885231⟩,
  ⟨3604468,3885194⟩
]

theorem screenB536700Block12864_12896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12864 screenB536700Boundary12896 screenB536700Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12864 screenB536700Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12896_12928 : List CellEndpoint := [
  ⟨3604426,3885156⟩,
  ⟨3604385,3885118⟩,
  ⟨3604343,3885081⟩,
  ⟨3604301,3885043⟩,
  ⟨3604259,3885005⟩,
  ⟨3604218,3884968⟩,
  ⟨3604176,3884930⟩,
  ⟨3604134,3884892⟩,
  ⟨3604093,3884855⟩,
  ⟨3604051,3884817⟩,
  ⟨3604009,3884779⟩,
  ⟨3603967,3884742⟩,
  ⟨3603926,3884704⟩,
  ⟨3603884,3884666⟩,
  ⟨3603842,3884629⟩,
  ⟨3603801,3884591⟩,
  ⟨3603759,3884553⟩,
  ⟨3603717,3884516⟩,
  ⟨3603676,3884478⟩,
  ⟨3603634,3884440⟩,
  ⟨3603592,3884403⟩,
  ⟨3603551,3884365⟩,
  ⟨3603509,3884328⟩,
  ⟨3603467,3884290⟩,
  ⟨3603426,3884252⟩,
  ⟨3603384,3884215⟩,
  ⟨3603342,3884177⟩,
  ⟨3603301,3884140⟩,
  ⟨3603259,3884102⟩,
  ⟨3603217,3884064⟩,
  ⟨3603176,3884027⟩,
  ⟨3603134,3883989⟩
]

theorem screenB536700Block12896_12928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12896 screenB536700Boundary12928 screenB536700Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12896 screenB536700Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12928_12960 : List CellEndpoint := [
  ⟨3603092,3883952⟩,
  ⟨3603051,3883914⟩,
  ⟨3603009,3883876⟩,
  ⟨3602968,3883839⟩,
  ⟨3602926,3883801⟩,
  ⟨3602884,3883764⟩,
  ⟨3602843,3883726⟩,
  ⟨3602801,3883688⟩,
  ⟨3602759,3883651⟩,
  ⟨3602718,3883613⟩,
  ⟨3602676,3883576⟩,
  ⟨3602635,3883538⟩,
  ⟨3602593,3883501⟩,
  ⟨3602551,3883463⟩,
  ⟨3602510,3883425⟩,
  ⟨3602468,3883388⟩,
  ⟨3602427,3883350⟩,
  ⟨3602385,3883313⟩,
  ⟨3602343,3883275⟩,
  ⟨3602302,3883238⟩,
  ⟨3602260,3883200⟩,
  ⟨3602219,3883163⟩,
  ⟨3602177,3883125⟩,
  ⟨3602136,3883088⟩,
  ⟨3602094,3883050⟩,
  ⟨3602052,3883012⟩,
  ⟨3602011,3882975⟩,
  ⟨3601969,3882937⟩,
  ⟨3601928,3882900⟩,
  ⟨3601886,3882862⟩,
  ⟨3601845,3882825⟩,
  ⟨3601803,3882787⟩
]

theorem screenB536700Block12928_12960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12928 screenB536700Boundary12960 screenB536700Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12928 screenB536700Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12960_12992 : List CellEndpoint := [
  ⟨3601761,3882750⟩,
  ⟨3601720,3882712⟩,
  ⟨3601678,3882675⟩,
  ⟨3601637,3882637⟩,
  ⟨3601595,3882600⟩,
  ⟨3601554,3882562⟩,
  ⟨3601512,3882525⟩,
  ⟨3601471,3882487⟩,
  ⟨3601429,3882450⟩,
  ⟨3601388,3882412⟩,
  ⟨3601346,3882375⟩,
  ⟨3601304,3882337⟩,
  ⟨3601263,3882300⟩,
  ⟨3601221,3882262⟩,
  ⟨3601180,3882225⟩,
  ⟨3601138,3882187⟩,
  ⟨3601097,3882150⟩,
  ⟨3601055,3882113⟩,
  ⟨3601014,3882075⟩,
  ⟨3600972,3882038⟩,
  ⟨3600931,3882000⟩,
  ⟨3600889,3881963⟩,
  ⟨3600848,3881925⟩,
  ⟨3600806,3881888⟩,
  ⟨3600765,3881850⟩,
  ⟨3600723,3881813⟩,
  ⟨3600682,3881775⟩,
  ⟨3600640,3881738⟩,
  ⟨3600599,3881701⟩,
  ⟨3600557,3881663⟩,
  ⟨3600516,3881626⟩,
  ⟨3600474,3881588⟩
]

theorem screenB536700Block12960_12992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12960 screenB536700Boundary12992 screenB536700Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12960 screenB536700Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12992_13024 : List CellEndpoint := [
  ⟨3600433,3881551⟩,
  ⟨3600391,3881513⟩,
  ⟨3600350,3881476⟩,
  ⟨3600309,3881439⟩,
  ⟨3600267,3881401⟩,
  ⟨3600226,3881364⟩,
  ⟨3600184,3881326⟩,
  ⟨3600143,3881289⟩,
  ⟨3600101,3881251⟩,
  ⟨3600060,3881214⟩,
  ⟨3600018,3881177⟩,
  ⟨3599977,3881139⟩,
  ⟨3599935,3881102⟩,
  ⟨3599894,3881064⟩,
  ⟨3599852,3881027⟩,
  ⟨3599811,3880990⟩,
  ⟨3599770,3880952⟩,
  ⟨3599728,3880915⟩,
  ⟨3599687,3880877⟩,
  ⟨3599645,3880840⟩,
  ⟨3599604,3880803⟩,
  ⟨3599562,3880765⟩,
  ⟨3599521,3880728⟩,
  ⟨3599480,3880691⟩,
  ⟨3599438,3880653⟩,
  ⟨3599397,3880616⟩,
  ⟨3599355,3880578⟩,
  ⟨3599314,3880541⟩,
  ⟨3599273,3880504⟩,
  ⟨3599231,3880466⟩,
  ⟨3599190,3880429⟩,
  ⟨3599148,3880392⟩
]

theorem screenB536700Block12992_13024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12992 screenB536700Boundary13024 screenB536700Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 12992 screenB536700Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13024_13056 : List CellEndpoint := [
  ⟨3599107,3880354⟩,
  ⟨3599066,3880317⟩,
  ⟨3599024,3880280⟩,
  ⟨3598983,3880242⟩,
  ⟨3598941,3880205⟩,
  ⟨3598900,3880168⟩,
  ⟨3598859,3880130⟩,
  ⟨3598817,3880093⟩,
  ⟨3598776,3880056⟩,
  ⟨3598734,3880018⟩,
  ⟨3598693,3879981⟩,
  ⟨3598652,3879944⟩,
  ⟨3598610,3879906⟩,
  ⟨3598569,3879869⟩,
  ⟨3598528,3879832⟩,
  ⟨3598486,3879794⟩,
  ⟨3598445,3879757⟩,
  ⟨3598404,3879720⟩,
  ⟨3598362,3879682⟩,
  ⟨3598321,3879645⟩,
  ⟨3598280,3879608⟩,
  ⟨3598238,3879571⟩,
  ⟨3598197,3879533⟩,
  ⟨3598155,3879496⟩,
  ⟨3598114,3879459⟩,
  ⟨3598073,3879421⟩,
  ⟨3598031,3879384⟩,
  ⟨3597990,3879347⟩,
  ⟨3597949,3879310⟩,
  ⟨3597908,3879272⟩,
  ⟨3597866,3879235⟩,
  ⟨3597825,3879198⟩
]

theorem screenB536700Block13024_13056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13024 screenB536700Boundary13056 screenB536700Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13024 screenB536700Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13056_13088 : List CellEndpoint := [
  ⟨3597784,3879161⟩,
  ⟨3597742,3879123⟩,
  ⟨3597701,3879086⟩,
  ⟨3597660,3879049⟩,
  ⟨3597618,3879011⟩,
  ⟨3597577,3878974⟩,
  ⟨3597536,3878937⟩,
  ⟨3597494,3878900⟩,
  ⟨3597453,3878862⟩,
  ⟨3597412,3878825⟩,
  ⟨3597370,3878788⟩,
  ⟨3597329,3878751⟩,
  ⟨3597288,3878713⟩,
  ⟨3597247,3878676⟩,
  ⟨3597205,3878639⟩,
  ⟨3597164,3878602⟩,
  ⟨3597123,3878565⟩,
  ⟨3597082,3878527⟩,
  ⟨3597040,3878490⟩,
  ⟨3596999,3878453⟩,
  ⟨3596958,3878416⟩,
  ⟨3596916,3878378⟩,
  ⟨3596875,3878341⟩,
  ⟨3596834,3878304⟩,
  ⟨3596793,3878267⟩,
  ⟨3596751,3878230⟩,
  ⟨3596710,3878192⟩,
  ⟨3596669,3878155⟩,
  ⟨3596628,3878118⟩,
  ⟨3596586,3878081⟩,
  ⟨3596545,3878044⟩,
  ⟨3596504,3878006⟩
]

theorem screenB536700Block13056_13088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13056 screenB536700Boundary13088 screenB536700Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13056 screenB536700Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13088_13120 : List CellEndpoint := [
  ⟨3596463,3877969⟩,
  ⟨3596421,3877932⟩,
  ⟨3596380,3877895⟩,
  ⟨3596339,3877858⟩,
  ⟨3596298,3877821⟩,
  ⟨3596257,3877783⟩,
  ⟨3596215,3877746⟩,
  ⟨3596174,3877709⟩,
  ⟨3596133,3877672⟩,
  ⟨3596092,3877635⟩,
  ⟨3596050,3877598⟩,
  ⟨3596009,3877560⟩,
  ⟨3595968,3877523⟩,
  ⟨3595927,3877486⟩,
  ⟨3595886,3877449⟩,
  ⟨3595844,3877412⟩,
  ⟨3595803,3877375⟩,
  ⟨3595762,3877337⟩,
  ⟨3595721,3877300⟩,
  ⟨3595680,3877263⟩,
  ⟨3595638,3877226⟩,
  ⟨3595597,3877189⟩,
  ⟨3595556,3877152⟩,
  ⟨3595515,3877115⟩,
  ⟨3595474,3877078⟩,
  ⟨3595433,3877040⟩,
  ⟨3595391,3877003⟩,
  ⟨3595350,3876966⟩,
  ⟨3595309,3876929⟩,
  ⟨3595268,3876892⟩,
  ⟨3595227,3876855⟩,
  ⟨3595186,3876818⟩
]

theorem screenB536700Block13088_13120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13088 screenB536700Boundary13120 screenB536700Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13088 screenB536700Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13120_13152 : List CellEndpoint := [
  ⟨3595144,3876781⟩,
  ⟨3595103,3876744⟩,
  ⟨3595062,3876706⟩,
  ⟨3595021,3876669⟩,
  ⟨3594980,3876632⟩,
  ⟨3594939,3876595⟩,
  ⟨3594897,3876558⟩,
  ⟨3594856,3876521⟩,
  ⟨3594815,3876484⟩,
  ⟨3594774,3876447⟩,
  ⟨3594733,3876410⟩,
  ⟨3594692,3876373⟩,
  ⟨3594651,3876336⟩,
  ⟨3594610,3876298⟩,
  ⟨3594568,3876261⟩,
  ⟨3594527,3876224⟩,
  ⟨3594486,3876187⟩,
  ⟨3594445,3876150⟩,
  ⟨3594404,3876113⟩,
  ⟨3594363,3876076⟩,
  ⟨3594322,3876039⟩,
  ⟨3594281,3876002⟩,
  ⟨3594239,3875965⟩,
  ⟨3594198,3875928⟩,
  ⟨3594157,3875891⟩,
  ⟨3594116,3875854⟩,
  ⟨3594075,3875817⟩,
  ⟨3594034,3875780⟩,
  ⟨3593993,3875743⟩,
  ⟨3593952,3875706⟩,
  ⟨3593911,3875669⟩,
  ⟨3593870,3875632⟩
]

theorem screenB536700Block13120_13152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13120 screenB536700Boundary13152 screenB536700Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13120 screenB536700Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13152_13184 : List CellEndpoint := [
  ⟨3593829,3875595⟩,
  ⟨3593787,3875557⟩,
  ⟨3593746,3875520⟩,
  ⟨3593705,3875483⟩,
  ⟨3593664,3875446⟩,
  ⟨3593623,3875409⟩,
  ⟨3593582,3875372⟩,
  ⟨3593541,3875335⟩,
  ⟨3593500,3875298⟩,
  ⟨3593459,3875261⟩,
  ⟨3593418,3875224⟩,
  ⟨3593377,3875187⟩,
  ⟨3593336,3875150⟩,
  ⟨3593295,3875113⟩,
  ⟨3593254,3875076⟩,
  ⟨3593213,3875039⟩,
  ⟨3593172,3875002⟩,
  ⟨3593130,3874965⟩,
  ⟨3593089,3874928⟩,
  ⟨3593048,3874891⟩,
  ⟨3593007,3874855⟩,
  ⟨3592966,3874818⟩,
  ⟨3592925,3874781⟩,
  ⟨3592884,3874744⟩,
  ⟨3592843,3874707⟩,
  ⟨3592802,3874670⟩,
  ⟨3592761,3874633⟩,
  ⟨3592720,3874596⟩,
  ⟨3592679,3874559⟩,
  ⟨3592638,3874522⟩,
  ⟨3592597,3874485⟩,
  ⟨3592556,3874448⟩
]

theorem screenB536700Block13152_13184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13152 screenB536700Boundary13184 screenB536700Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13152 screenB536700Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13184_13216 : List CellEndpoint := [
  ⟨3592515,3874411⟩,
  ⟨3592474,3874374⟩,
  ⟨3592433,3874337⟩,
  ⟨3592392,3874300⟩,
  ⟨3592351,3874263⟩,
  ⟨3592310,3874226⟩,
  ⟨3592269,3874189⟩,
  ⟨3592228,3874152⟩,
  ⟨3592187,3874116⟩,
  ⟨3592146,3874079⟩,
  ⟨3592105,3874042⟩,
  ⟨3592064,3874005⟩,
  ⟨3592023,3873968⟩,
  ⟨3591982,3873931⟩,
  ⟨3591941,3873894⟩,
  ⟨3591901,3873857⟩,
  ⟨3591860,3873820⟩,
  ⟨3591819,3873783⟩,
  ⟨3591778,3873746⟩,
  ⟨3591737,3873709⟩,
  ⟨3591696,3873673⟩,
  ⟨3591655,3873636⟩,
  ⟨3591614,3873599⟩,
  ⟨3591573,3873562⟩,
  ⟨3591532,3873525⟩,
  ⟨3591491,3873488⟩,
  ⟨3591450,3873451⟩,
  ⟨3591409,3873414⟩,
  ⟨3591368,3873377⟩,
  ⟨3591327,3873341⟩,
  ⟨3591286,3873304⟩,
  ⟨3591245,3873267⟩
]

theorem screenB536700Block13184_13216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13184 screenB536700Boundary13216 screenB536700Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13184 screenB536700Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13216_13248 : List CellEndpoint := [
  ⟨3591205,3873230⟩,
  ⟨3591164,3873193⟩,
  ⟨3591123,3873156⟩,
  ⟨3591082,3873119⟩,
  ⟨3591041,3873083⟩,
  ⟨3591000,3873046⟩,
  ⟨3590959,3873009⟩,
  ⟨3590918,3872972⟩,
  ⟨3590877,3872935⟩,
  ⟨3590836,3872898⟩,
  ⟨3590795,3872861⟩,
  ⟨3590754,3872825⟩,
  ⟨3590714,3872788⟩,
  ⟨3590673,3872751⟩,
  ⟨3590632,3872714⟩,
  ⟨3590591,3872677⟩,
  ⟨3590550,3872640⟩,
  ⟨3590509,3872604⟩,
  ⟨3590468,3872567⟩,
  ⟨3590427,3872530⟩,
  ⟨3590386,3872493⟩,
  ⟨3590346,3872456⟩,
  ⟨3590305,3872420⟩,
  ⟨3590264,3872383⟩,
  ⟨3590223,3872346⟩,
  ⟨3590182,3872309⟩,
  ⟨3590141,3872272⟩,
  ⟨3590100,3872236⟩,
  ⟨3590060,3872199⟩,
  ⟨3590019,3872162⟩,
  ⟨3589978,3872125⟩,
  ⟨3589937,3872088⟩
]

theorem screenB536700Block13216_13248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13216 screenB536700Boundary13248 screenB536700Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13216 screenB536700Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13248_13280 : List CellEndpoint := [
  ⟨3589896,3872052⟩,
  ⟨3589855,3872015⟩,
  ⟨3589814,3871978⟩,
  ⟨3589774,3871941⟩,
  ⟨3589733,3871904⟩,
  ⟨3589692,3871868⟩,
  ⟨3589651,3871831⟩,
  ⟨3589610,3871794⟩,
  ⟨3589569,3871757⟩,
  ⟨3589529,3871721⟩,
  ⟨3589488,3871684⟩,
  ⟨3589447,3871647⟩,
  ⟨3589406,3871610⟩,
  ⟨3589365,3871574⟩,
  ⟨3589325,3871537⟩,
  ⟨3589284,3871500⟩,
  ⟨3589243,3871463⟩,
  ⟨3589202,3871427⟩,
  ⟨3589161,3871390⟩,
  ⟨3589120,3871353⟩,
  ⟨3589080,3871316⟩,
  ⟨3589039,3871280⟩,
  ⟨3588998,3871243⟩,
  ⟨3588957,3871206⟩,
  ⟨3588917,3871169⟩,
  ⟨3588876,3871133⟩,
  ⟨3588835,3871096⟩,
  ⟨3588794,3871059⟩,
  ⟨3588753,3871022⟩,
  ⟨3588713,3870986⟩,
  ⟨3588672,3870949⟩,
  ⟨3588631,3870912⟩
]

theorem screenB536700Block13248_13280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13248 screenB536700Boundary13280 screenB536700Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13248 screenB536700Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13280_13312 : List CellEndpoint := [
  ⟨3588590,3870876⟩,
  ⟨3588549,3870839⟩,
  ⟨3588509,3870802⟩,
  ⟨3588468,3870766⟩,
  ⟨3588427,3870729⟩,
  ⟨3588386,3870692⟩,
  ⟨3588346,3870655⟩,
  ⟨3588305,3870619⟩,
  ⟨3588264,3870582⟩,
  ⟨3588223,3870545⟩,
  ⟨3588183,3870509⟩,
  ⟨3588142,3870472⟩,
  ⟨3588101,3870435⟩,
  ⟨3588060,3870399⟩,
  ⟨3588020,3870362⟩,
  ⟨3587979,3870325⟩,
  ⟨3587938,3870289⟩,
  ⟨3587898,3870252⟩,
  ⟨3587857,3870215⟩,
  ⟨3587816,3870179⟩,
  ⟨3587775,3870142⟩,
  ⟨3587735,3870105⟩,
  ⟨3587694,3870069⟩,
  ⟨3587653,3870032⟩,
  ⟨3587612,3869995⟩,
  ⟨3587572,3869959⟩,
  ⟨3587531,3869922⟩,
  ⟨3587490,3869885⟩,
  ⟨3587450,3869849⟩,
  ⟨3587409,3869812⟩,
  ⟨3587368,3869775⟩,
  ⟨3587328,3869739⟩
]

theorem screenB536700Block13280_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13280 screenB536700Boundary13312 screenB536700Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13280 screenB536700Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows12288_12352 : List CellEndpoint := screenB536700Rows12288_12320++screenB536700Rows12320_12352
theorem screenB536700Block12288_12352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary12352 screenB536700Rows12288_12352 :=
  screenB536700Block12288_12320.append screenB536700Block12320_12352

def screenB536700Rows12352_12416 : List CellEndpoint := screenB536700Rows12352_12384++screenB536700Rows12384_12416
theorem screenB536700Block12352_12416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12352 screenB536700Boundary12416 screenB536700Rows12352_12416 :=
  screenB536700Block12352_12384.append screenB536700Block12384_12416

def screenB536700Rows12288_12416 : List CellEndpoint := screenB536700Rows12288_12352++screenB536700Rows12352_12416
theorem screenB536700Block12288_12416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary12416 screenB536700Rows12288_12416 :=
  screenB536700Block12288_12352.append screenB536700Block12352_12416

def screenB536700Rows12416_12480 : List CellEndpoint := screenB536700Rows12416_12448++screenB536700Rows12448_12480
theorem screenB536700Block12416_12480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12416 screenB536700Boundary12480 screenB536700Rows12416_12480 :=
  screenB536700Block12416_12448.append screenB536700Block12448_12480

def screenB536700Rows12480_12544 : List CellEndpoint := screenB536700Rows12480_12512++screenB536700Rows12512_12544
theorem screenB536700Block12480_12544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12480 screenB536700Boundary12544 screenB536700Rows12480_12544 :=
  screenB536700Block12480_12512.append screenB536700Block12512_12544

def screenB536700Rows12416_12544 : List CellEndpoint := screenB536700Rows12416_12480++screenB536700Rows12480_12544
theorem screenB536700Block12416_12544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12416 screenB536700Boundary12544 screenB536700Rows12416_12544 :=
  screenB536700Block12416_12480.append screenB536700Block12480_12544

def screenB536700Rows12288_12544 : List CellEndpoint := screenB536700Rows12288_12416++screenB536700Rows12416_12544
theorem screenB536700Block12288_12544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary12544 screenB536700Rows12288_12544 :=
  screenB536700Block12288_12416.append screenB536700Block12416_12544

def screenB536700Rows12544_12608 : List CellEndpoint := screenB536700Rows12544_12576++screenB536700Rows12576_12608
theorem screenB536700Block12544_12608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12544 screenB536700Boundary12608 screenB536700Rows12544_12608 :=
  screenB536700Block12544_12576.append screenB536700Block12576_12608

def screenB536700Rows12608_12672 : List CellEndpoint := screenB536700Rows12608_12640++screenB536700Rows12640_12672
theorem screenB536700Block12608_12672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12608 screenB536700Boundary12672 screenB536700Rows12608_12672 :=
  screenB536700Block12608_12640.append screenB536700Block12640_12672

def screenB536700Rows12544_12672 : List CellEndpoint := screenB536700Rows12544_12608++screenB536700Rows12608_12672
theorem screenB536700Block12544_12672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12544 screenB536700Boundary12672 screenB536700Rows12544_12672 :=
  screenB536700Block12544_12608.append screenB536700Block12608_12672

def screenB536700Rows12672_12736 : List CellEndpoint := screenB536700Rows12672_12704++screenB536700Rows12704_12736
theorem screenB536700Block12672_12736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12672 screenB536700Boundary12736 screenB536700Rows12672_12736 :=
  screenB536700Block12672_12704.append screenB536700Block12704_12736

def screenB536700Rows12736_12800 : List CellEndpoint := screenB536700Rows12736_12768++screenB536700Rows12768_12800
theorem screenB536700Block12736_12800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12736 screenB536700Boundary12800 screenB536700Rows12736_12800 :=
  screenB536700Block12736_12768.append screenB536700Block12768_12800

def screenB536700Rows12672_12800 : List CellEndpoint := screenB536700Rows12672_12736++screenB536700Rows12736_12800
theorem screenB536700Block12672_12800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12672 screenB536700Boundary12800 screenB536700Rows12672_12800 :=
  screenB536700Block12672_12736.append screenB536700Block12736_12800

def screenB536700Rows12544_12800 : List CellEndpoint := screenB536700Rows12544_12672++screenB536700Rows12672_12800
theorem screenB536700Block12544_12800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12544 screenB536700Boundary12800 screenB536700Rows12544_12800 :=
  screenB536700Block12544_12672.append screenB536700Block12672_12800

def screenB536700Rows12288_12800 : List CellEndpoint := screenB536700Rows12288_12544++screenB536700Rows12544_12800
theorem screenB536700Block12288_12800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary12800 screenB536700Rows12288_12800 :=
  screenB536700Block12288_12544.append screenB536700Block12544_12800

def screenB536700Rows12800_12864 : List CellEndpoint := screenB536700Rows12800_12832++screenB536700Rows12832_12864
theorem screenB536700Block12800_12864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12800 screenB536700Boundary12864 screenB536700Rows12800_12864 :=
  screenB536700Block12800_12832.append screenB536700Block12832_12864

def screenB536700Rows12864_12928 : List CellEndpoint := screenB536700Rows12864_12896++screenB536700Rows12896_12928
theorem screenB536700Block12864_12928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12864 screenB536700Boundary12928 screenB536700Rows12864_12928 :=
  screenB536700Block12864_12896.append screenB536700Block12896_12928

def screenB536700Rows12800_12928 : List CellEndpoint := screenB536700Rows12800_12864++screenB536700Rows12864_12928
theorem screenB536700Block12800_12928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12800 screenB536700Boundary12928 screenB536700Rows12800_12928 :=
  screenB536700Block12800_12864.append screenB536700Block12864_12928

def screenB536700Rows12928_12992 : List CellEndpoint := screenB536700Rows12928_12960++screenB536700Rows12960_12992
theorem screenB536700Block12928_12992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12928 screenB536700Boundary12992 screenB536700Rows12928_12992 :=
  screenB536700Block12928_12960.append screenB536700Block12960_12992

def screenB536700Rows12992_13056 : List CellEndpoint := screenB536700Rows12992_13024++screenB536700Rows13024_13056
theorem screenB536700Block12992_13056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12992 screenB536700Boundary13056 screenB536700Rows12992_13056 :=
  screenB536700Block12992_13024.append screenB536700Block13024_13056

def screenB536700Rows12928_13056 : List CellEndpoint := screenB536700Rows12928_12992++screenB536700Rows12992_13056
theorem screenB536700Block12928_13056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12928 screenB536700Boundary13056 screenB536700Rows12928_13056 :=
  screenB536700Block12928_12992.append screenB536700Block12992_13056

def screenB536700Rows12800_13056 : List CellEndpoint := screenB536700Rows12800_12928++screenB536700Rows12928_13056
theorem screenB536700Block12800_13056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12800 screenB536700Boundary13056 screenB536700Rows12800_13056 :=
  screenB536700Block12800_12928.append screenB536700Block12928_13056

def screenB536700Rows13056_13120 : List CellEndpoint := screenB536700Rows13056_13088++screenB536700Rows13088_13120
theorem screenB536700Block13056_13120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13056 screenB536700Boundary13120 screenB536700Rows13056_13120 :=
  screenB536700Block13056_13088.append screenB536700Block13088_13120

def screenB536700Rows13120_13184 : List CellEndpoint := screenB536700Rows13120_13152++screenB536700Rows13152_13184
theorem screenB536700Block13120_13184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13120 screenB536700Boundary13184 screenB536700Rows13120_13184 :=
  screenB536700Block13120_13152.append screenB536700Block13152_13184

def screenB536700Rows13056_13184 : List CellEndpoint := screenB536700Rows13056_13120++screenB536700Rows13120_13184
theorem screenB536700Block13056_13184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13056 screenB536700Boundary13184 screenB536700Rows13056_13184 :=
  screenB536700Block13056_13120.append screenB536700Block13120_13184

def screenB536700Rows13184_13248 : List CellEndpoint := screenB536700Rows13184_13216++screenB536700Rows13216_13248
theorem screenB536700Block13184_13248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13184 screenB536700Boundary13248 screenB536700Rows13184_13248 :=
  screenB536700Block13184_13216.append screenB536700Block13216_13248

def screenB536700Rows13248_13312 : List CellEndpoint := screenB536700Rows13248_13280++screenB536700Rows13280_13312
theorem screenB536700Block13248_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13248 screenB536700Boundary13312 screenB536700Rows13248_13312 :=
  screenB536700Block13248_13280.append screenB536700Block13280_13312

def screenB536700Rows13184_13312 : List CellEndpoint := screenB536700Rows13184_13248++screenB536700Rows13248_13312
theorem screenB536700Block13184_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13184 screenB536700Boundary13312 screenB536700Rows13184_13312 :=
  screenB536700Block13184_13248.append screenB536700Block13248_13312

def screenB536700Rows13056_13312 : List CellEndpoint := screenB536700Rows13056_13184++screenB536700Rows13184_13312
theorem screenB536700Block13056_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13056 screenB536700Boundary13312 screenB536700Rows13056_13312 :=
  screenB536700Block13056_13184.append screenB536700Block13184_13312

def screenB536700Rows12800_13312 : List CellEndpoint := screenB536700Rows12800_13056++screenB536700Rows13056_13312
theorem screenB536700Block12800_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12800 screenB536700Boundary13312 screenB536700Rows12800_13312 :=
  screenB536700Block12800_13056.append screenB536700Block13056_13312

def screenB536700Rows12288_13312 : List CellEndpoint := screenB536700Rows12288_12800++screenB536700Rows12800_13312
theorem screenB536700Block12288_13312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary13312 screenB536700Rows12288_13312 :=
  screenB536700Block12288_12800.append screenB536700Block12800_13312

end V8.RealModel.ScreenGrid
