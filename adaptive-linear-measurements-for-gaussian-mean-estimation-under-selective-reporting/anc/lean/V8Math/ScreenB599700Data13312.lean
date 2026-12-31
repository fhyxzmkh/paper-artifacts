import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows13312_13344 : List CellEndpoint := [
  ⟨3617428,3896910⟩,
  ⟨3617387,3896873⟩,
  ⟨3617347,3896837⟩,
  ⟨3617307,3896800⟩,
  ⟨3617267,3896764⟩,
  ⟨3617227,3896728⟩,
  ⟨3617186,3896691⟩,
  ⟨3617146,3896655⟩,
  ⟨3617106,3896619⟩,
  ⟨3617066,3896582⟩,
  ⟨3617026,3896546⟩,
  ⟨3616985,3896509⟩,
  ⟨3616945,3896473⟩,
  ⟨3616905,3896437⟩,
  ⟨3616865,3896400⟩,
  ⟨3616825,3896364⟩,
  ⟨3616785,3896328⟩,
  ⟨3616744,3896291⟩,
  ⟨3616704,3896255⟩,
  ⟨3616664,3896219⟩,
  ⟨3616624,3896182⟩,
  ⟨3616584,3896146⟩,
  ⟨3616544,3896109⟩,
  ⟨3616503,3896073⟩,
  ⟨3616463,3896037⟩,
  ⟨3616423,3896000⟩,
  ⟨3616383,3895964⟩,
  ⟨3616343,3895928⟩,
  ⟨3616303,3895891⟩,
  ⟨3616262,3895855⟩,
  ⟨3616222,3895819⟩,
  ⟨3616182,3895782⟩
]

theorem screenB599700Block13312_13344 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary13344 screenB599700Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13312 screenB599700Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13344_13376 : List CellEndpoint := [
  ⟨3616142,3895746⟩,
  ⟨3616102,3895710⟩,
  ⟨3616062,3895673⟩,
  ⟨3616022,3895637⟩,
  ⟨3615982,3895601⟩,
  ⟨3615941,3895565⟩,
  ⟨3615901,3895528⟩,
  ⟨3615861,3895492⟩,
  ⟨3615821,3895456⟩,
  ⟨3615781,3895419⟩,
  ⟨3615741,3895383⟩,
  ⟨3615701,3895347⟩,
  ⟨3615661,3895310⟩,
  ⟨3615620,3895274⟩,
  ⟨3615580,3895238⟩,
  ⟨3615540,3895202⟩,
  ⟨3615500,3895165⟩,
  ⟨3615460,3895129⟩,
  ⟨3615420,3895093⟩,
  ⟨3615380,3895056⟩,
  ⟨3615340,3895020⟩,
  ⟨3615300,3894984⟩,
  ⟨3615260,3894948⟩,
  ⟨3615220,3894911⟩,
  ⟨3615179,3894875⟩,
  ⟨3615139,3894839⟩,
  ⟨3615099,3894803⟩,
  ⟨3615059,3894766⟩,
  ⟨3615019,3894730⟩,
  ⟨3614979,3894694⟩,
  ⟨3614939,3894658⟩,
  ⟨3614899,3894621⟩
]

theorem screenB599700Block13344_13376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13344 screenB599700Boundary13376 screenB599700Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13344 screenB599700Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13376_13408 : List CellEndpoint := [
  ⟨3614859,3894585⟩,
  ⟨3614819,3894549⟩,
  ⟨3614779,3894513⟩,
  ⟨3614739,3894476⟩,
  ⟨3614699,3894440⟩,
  ⟨3614659,3894404⟩,
  ⟨3614619,3894368⟩,
  ⟨3614579,3894331⟩,
  ⟨3614539,3894295⟩,
  ⟨3614499,3894259⟩,
  ⟨3614459,3894223⟩,
  ⟨3614418,3894186⟩,
  ⟨3614378,3894150⟩,
  ⟨3614338,3894114⟩,
  ⟨3614298,3894078⟩,
  ⟨3614258,3894042⟩,
  ⟨3614218,3894005⟩,
  ⟨3614178,3893969⟩,
  ⟨3614138,3893933⟩,
  ⟨3614098,3893897⟩,
  ⟨3614058,3893861⟩,
  ⟨3614018,3893824⟩,
  ⟨3613978,3893788⟩,
  ⟨3613938,3893752⟩,
  ⟨3613898,3893716⟩,
  ⟨3613858,3893680⟩,
  ⟨3613818,3893643⟩,
  ⟨3613778,3893607⟩,
  ⟨3613738,3893571⟩,
  ⟨3613698,3893535⟩,
  ⟨3613658,3893499⟩,
  ⟨3613618,3893463⟩
]

theorem screenB599700Block13376_13408 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13376 screenB599700Boundary13408 screenB599700Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13376 screenB599700Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13408_13440 : List CellEndpoint := [
  ⟨3613578,3893426⟩,
  ⟨3613538,3893390⟩,
  ⟨3613498,3893354⟩,
  ⟨3613458,3893318⟩,
  ⟨3613419,3893282⟩,
  ⟨3613379,3893246⟩,
  ⟨3613339,3893209⟩,
  ⟨3613299,3893173⟩,
  ⟨3613259,3893137⟩,
  ⟨3613219,3893101⟩,
  ⟨3613179,3893065⟩,
  ⟨3613139,3893029⟩,
  ⟨3613099,3892993⟩,
  ⟨3613059,3892956⟩,
  ⟨3613019,3892920⟩,
  ⟨3612979,3892884⟩,
  ⟨3612939,3892848⟩,
  ⟨3612899,3892812⟩,
  ⟨3612859,3892776⟩,
  ⟨3612819,3892740⟩,
  ⟨3612779,3892703⟩,
  ⟨3612739,3892667⟩,
  ⟨3612699,3892631⟩,
  ⟨3612660,3892595⟩,
  ⟨3612620,3892559⟩,
  ⟨3612580,3892523⟩,
  ⟨3612540,3892487⟩,
  ⟨3612500,3892451⟩,
  ⟨3612460,3892415⟩,
  ⟨3612420,3892378⟩,
  ⟨3612380,3892342⟩,
  ⟨3612340,3892306⟩
]

theorem screenB599700Block13408_13440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13408 screenB599700Boundary13440 screenB599700Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13408 screenB599700Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13440_13472 : List CellEndpoint := [
  ⟨3612300,3892270⟩,
  ⟨3612260,3892234⟩,
  ⟨3612221,3892198⟩,
  ⟨3612181,3892162⟩,
  ⟨3612141,3892126⟩,
  ⟨3612101,3892090⟩,
  ⟨3612061,3892054⟩,
  ⟨3612021,3892018⟩,
  ⟨3611981,3891982⟩,
  ⟨3611941,3891945⟩,
  ⟨3611902,3891909⟩,
  ⟨3611862,3891873⟩,
  ⟨3611822,3891837⟩,
  ⟨3611782,3891801⟩,
  ⟨3611742,3891765⟩,
  ⟨3611702,3891729⟩,
  ⟨3611662,3891693⟩,
  ⟨3611622,3891657⟩,
  ⟨3611583,3891621⟩,
  ⟨3611543,3891585⟩,
  ⟨3611503,3891549⟩,
  ⟨3611463,3891513⟩,
  ⟨3611423,3891477⟩,
  ⟨3611383,3891441⟩,
  ⟨3611343,3891405⟩,
  ⟨3611304,3891369⟩,
  ⟨3611264,3891333⟩,
  ⟨3611224,3891297⟩,
  ⟨3611184,3891261⟩,
  ⟨3611144,3891225⟩,
  ⟨3611104,3891188⟩,
  ⟨3611065,3891152⟩
]

theorem screenB599700Block13440_13472 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13440 screenB599700Boundary13472 screenB599700Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13440 screenB599700Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13472_13504 : List CellEndpoint := [
  ⟨3611025,3891116⟩,
  ⟨3610985,3891080⟩,
  ⟨3610945,3891044⟩,
  ⟨3610905,3891008⟩,
  ⟨3610865,3890972⟩,
  ⟨3610826,3890936⟩,
  ⟨3610786,3890900⟩,
  ⟨3610746,3890864⟩,
  ⟨3610706,3890828⟩,
  ⟨3610666,3890792⟩,
  ⟨3610626,3890756⟩,
  ⟨3610587,3890720⟩,
  ⟨3610547,3890684⟩,
  ⟨3610507,3890648⟩,
  ⟨3610467,3890612⟩,
  ⟨3610427,3890576⟩,
  ⟨3610388,3890541⟩,
  ⟨3610348,3890505⟩,
  ⟨3610308,3890469⟩,
  ⟨3610268,3890433⟩,
  ⟨3610228,3890397⟩,
  ⟨3610189,3890361⟩,
  ⟨3610149,3890325⟩,
  ⟨3610109,3890289⟩,
  ⟨3610069,3890253⟩,
  ⟨3610029,3890217⟩,
  ⟨3609990,3890181⟩,
  ⟨3609950,3890145⟩,
  ⟨3609910,3890109⟩,
  ⟨3609870,3890073⟩,
  ⟨3609831,3890037⟩,
  ⟨3609791,3890001⟩
]

theorem screenB599700Block13472_13504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13472 screenB599700Boundary13504 screenB599700Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13472 screenB599700Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13504_13536 : List CellEndpoint := [
  ⟨3609751,3889965⟩,
  ⟨3609711,3889929⟩,
  ⟨3609672,3889893⟩,
  ⟨3609632,3889857⟩,
  ⟨3609592,3889821⟩,
  ⟨3609552,3889785⟩,
  ⟨3609513,3889750⟩,
  ⟨3609473,3889714⟩,
  ⟨3609433,3889678⟩,
  ⟨3609393,3889642⟩,
  ⟨3609354,3889606⟩,
  ⟨3609314,3889570⟩,
  ⟨3609274,3889534⟩,
  ⟨3609234,3889498⟩,
  ⟨3609195,3889462⟩,
  ⟨3609155,3889426⟩,
  ⟨3609115,3889390⟩,
  ⟨3609075,3889355⟩,
  ⟨3609036,3889319⟩,
  ⟨3608996,3889283⟩,
  ⟨3608956,3889247⟩,
  ⟨3608917,3889211⟩,
  ⟨3608877,3889175⟩,
  ⟨3608837,3889139⟩,
  ⟨3608798,3889103⟩,
  ⟨3608758,3889067⟩,
  ⟨3608718,3889031⟩,
  ⟨3608678,3888996⟩,
  ⟨3608639,3888960⟩,
  ⟨3608599,3888924⟩,
  ⟨3608559,3888888⟩,
  ⟨3608520,3888852⟩
]

theorem screenB599700Block13504_13536 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13504 screenB599700Boundary13536 screenB599700Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13504 screenB599700Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13536_13568 : List CellEndpoint := [
  ⟨3608480,3888816⟩,
  ⟨3608440,3888780⟩,
  ⟨3608401,3888745⟩,
  ⟨3608361,3888709⟩,
  ⟨3608321,3888673⟩,
  ⟨3608282,3888637⟩,
  ⟨3608242,3888601⟩,
  ⟨3608202,3888565⟩,
  ⟨3608163,3888529⟩,
  ⟨3608123,3888494⟩,
  ⟨3608083,3888458⟩,
  ⟨3608044,3888422⟩,
  ⟨3608004,3888386⟩,
  ⟨3607964,3888350⟩,
  ⟨3607925,3888314⟩,
  ⟨3607885,3888279⟩,
  ⟨3607845,3888243⟩,
  ⟨3607806,3888207⟩,
  ⟨3607766,3888171⟩,
  ⟨3607726,3888135⟩,
  ⟨3607687,3888099⟩,
  ⟨3607647,3888064⟩,
  ⟨3607608,3888028⟩,
  ⟨3607568,3887992⟩,
  ⟨3607528,3887956⟩,
  ⟨3607489,3887920⟩,
  ⟨3607449,3887885⟩,
  ⟨3607409,3887849⟩,
  ⟨3607370,3887813⟩,
  ⟨3607330,3887777⟩,
  ⟨3607291,3887741⟩,
  ⟨3607251,3887706⟩
]

theorem screenB599700Block13536_13568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13536 screenB599700Boundary13568 screenB599700Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13536 screenB599700Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13568_13600 : List CellEndpoint := [
  ⟨3607211,3887670⟩,
  ⟨3607172,3887634⟩,
  ⟨3607132,3887598⟩,
  ⟨3607093,3887562⟩,
  ⟨3607053,3887527⟩,
  ⟨3607013,3887491⟩,
  ⟨3606974,3887455⟩,
  ⟨3606934,3887419⟩,
  ⟨3606895,3887384⟩,
  ⟨3606855,3887348⟩,
  ⟨3606815,3887312⟩,
  ⟨3606776,3887276⟩,
  ⟨3606736,3887240⟩,
  ⟨3606697,3887205⟩,
  ⟨3606657,3887169⟩,
  ⟨3606618,3887133⟩,
  ⟨3606578,3887097⟩,
  ⟨3606538,3887062⟩,
  ⟨3606499,3887026⟩,
  ⟨3606459,3886990⟩,
  ⟨3606420,3886954⟩,
  ⟨3606380,3886919⟩,
  ⟨3606341,3886883⟩,
  ⟨3606301,3886847⟩,
  ⟨3606262,3886811⟩,
  ⟨3606222,3886776⟩,
  ⟨3606182,3886740⟩,
  ⟨3606143,3886704⟩,
  ⟨3606103,3886669⟩,
  ⟨3606064,3886633⟩,
  ⟨3606024,3886597⟩,
  ⟨3605985,3886561⟩
]

theorem screenB599700Block13568_13600 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13568 screenB599700Boundary13600 screenB599700Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13568 screenB599700Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13600_13632 : List CellEndpoint := [
  ⟨3605945,3886526⟩,
  ⟨3605906,3886490⟩,
  ⟨3605866,3886454⟩,
  ⟨3605827,3886419⟩,
  ⟨3605787,3886383⟩,
  ⟨3605748,3886347⟩,
  ⟨3605708,3886311⟩,
  ⟨3605669,3886276⟩,
  ⟨3605629,3886240⟩,
  ⟨3605589,3886204⟩,
  ⟨3605550,3886169⟩,
  ⟨3605510,3886133⟩,
  ⟨3605471,3886097⟩,
  ⟨3605431,3886062⟩,
  ⟨3605392,3886026⟩,
  ⟨3605352,3885990⟩,
  ⟨3605313,3885955⟩,
  ⟨3605273,3885919⟩,
  ⟨3605234,3885883⟩,
  ⟨3605194,3885848⟩,
  ⟨3605155,3885812⟩,
  ⟨3605115,3885776⟩,
  ⟨3605076,3885741⟩,
  ⟨3605036,3885705⟩,
  ⟨3604997,3885669⟩,
  ⟨3604958,3885634⟩,
  ⟨3604918,3885598⟩,
  ⟨3604879,3885562⟩,
  ⟨3604839,3885527⟩,
  ⟨3604800,3885491⟩,
  ⟨3604760,3885455⟩,
  ⟨3604721,3885420⟩
]

theorem screenB599700Block13600_13632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13600 screenB599700Boundary13632 screenB599700Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13600 screenB599700Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13632_13664 : List CellEndpoint := [
  ⟨3604681,3885384⟩,
  ⟨3604642,3885348⟩,
  ⟨3604602,3885313⟩,
  ⟨3604563,3885277⟩,
  ⟨3604523,3885241⟩,
  ⟨3604484,3885206⟩,
  ⟨3604444,3885170⟩,
  ⟨3604405,3885135⟩,
  ⟨3604366,3885099⟩,
  ⟨3604326,3885063⟩,
  ⟨3604287,3885028⟩,
  ⟨3604247,3884992⟩,
  ⟨3604208,3884956⟩,
  ⟨3604168,3884921⟩,
  ⟨3604129,3884885⟩,
  ⟨3604089,3884850⟩,
  ⟨3604050,3884814⟩,
  ⟨3604011,3884778⟩,
  ⟨3603971,3884743⟩,
  ⟨3603932,3884707⟩,
  ⟨3603892,3884672⟩,
  ⟨3603853,3884636⟩,
  ⟨3603814,3884600⟩,
  ⟨3603774,3884565⟩,
  ⟨3603735,3884529⟩,
  ⟨3603695,3884494⟩,
  ⟨3603656,3884458⟩,
  ⟨3603616,3884423⟩,
  ⟨3603577,3884387⟩,
  ⟨3603538,3884351⟩,
  ⟨3603498,3884316⟩,
  ⟨3603459,3884280⟩
]

theorem screenB599700Block13632_13664 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13632 screenB599700Boundary13664 screenB599700Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13632 screenB599700Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13664_13696 : List CellEndpoint := [
  ⟨3603419,3884245⟩,
  ⟨3603380,3884209⟩,
  ⟨3603341,3884174⟩,
  ⟨3603301,3884138⟩,
  ⟨3603262,3884102⟩,
  ⟨3603223,3884067⟩,
  ⟨3603183,3884031⟩,
  ⟨3603144,3883996⟩,
  ⟨3603104,3883960⟩,
  ⟨3603065,3883925⟩,
  ⟨3603026,3883889⟩,
  ⟨3602986,3883854⟩,
  ⟨3602947,3883818⟩,
  ⟨3602908,3883783⟩,
  ⟨3602868,3883747⟩,
  ⟨3602829,3883711⟩,
  ⟨3602789,3883676⟩,
  ⟨3602750,3883640⟩,
  ⟨3602711,3883605⟩,
  ⟨3602671,3883569⟩,
  ⟨3602632,3883534⟩,
  ⟨3602593,3883498⟩,
  ⟨3602553,3883463⟩,
  ⟨3602514,3883427⟩,
  ⟨3602475,3883392⟩,
  ⟨3602435,3883356⟩,
  ⟨3602396,3883321⟩,
  ⟨3602357,3883285⟩,
  ⟨3602317,3883250⟩,
  ⟨3602278,3883214⟩,
  ⟨3602239,3883179⟩,
  ⟨3602199,3883143⟩
]

theorem screenB599700Block13664_13696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13664 screenB599700Boundary13696 screenB599700Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13664 screenB599700Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13696_13728 : List CellEndpoint := [
  ⟨3602160,3883108⟩,
  ⟨3602121,3883072⟩,
  ⟨3602082,3883037⟩,
  ⟨3602042,3883001⟩,
  ⟨3602003,3882966⟩,
  ⟨3601964,3882930⟩,
  ⟨3601924,3882895⟩,
  ⟨3601885,3882859⟩,
  ⟨3601846,3882824⟩,
  ⟨3601806,3882788⟩,
  ⟨3601767,3882753⟩,
  ⟨3601728,3882717⟩,
  ⟨3601689,3882682⟩,
  ⟨3601649,3882647⟩,
  ⟨3601610,3882611⟩,
  ⟨3601571,3882576⟩,
  ⟨3601531,3882540⟩,
  ⟨3601492,3882505⟩,
  ⟨3601453,3882469⟩,
  ⟨3601414,3882434⟩,
  ⟨3601374,3882398⟩,
  ⟨3601335,3882363⟩,
  ⟨3601296,3882327⟩,
  ⟨3601256,3882292⟩,
  ⟨3601217,3882257⟩,
  ⟨3601178,3882221⟩,
  ⟨3601139,3882186⟩,
  ⟨3601099,3882150⟩,
  ⟨3601060,3882115⟩,
  ⟨3601021,3882079⟩,
  ⟨3600982,3882044⟩,
  ⟨3600942,3882009⟩
]

theorem screenB599700Block13696_13728 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13696 screenB599700Boundary13728 screenB599700Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13696 screenB599700Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13728_13760 : List CellEndpoint := [
  ⟨3600903,3881973⟩,
  ⟨3600864,3881938⟩,
  ⟨3600825,3881902⟩,
  ⟨3600785,3881867⟩,
  ⟨3600746,3881831⟩,
  ⟨3600707,3881796⟩,
  ⟨3600668,3881761⟩,
  ⟨3600629,3881725⟩,
  ⟨3600589,3881690⟩,
  ⟨3600550,3881654⟩,
  ⟨3600511,3881619⟩,
  ⟨3600472,3881584⟩,
  ⟨3600432,3881548⟩,
  ⟨3600393,3881513⟩,
  ⟨3600354,3881477⟩,
  ⟨3600315,3881442⟩,
  ⟨3600276,3881407⟩,
  ⟨3600236,3881371⟩,
  ⟨3600197,3881336⟩,
  ⟨3600158,3881301⟩,
  ⟨3600119,3881265⟩,
  ⟨3600080,3881230⟩,
  ⟨3600040,3881194⟩,
  ⟨3600001,3881159⟩,
  ⟨3599962,3881124⟩,
  ⟨3599923,3881088⟩,
  ⟨3599884,3881053⟩,
  ⟨3599844,3881018⟩,
  ⟨3599805,3880982⟩,
  ⟨3599766,3880947⟩,
  ⟨3599727,3880912⟩,
  ⟨3599688,3880876⟩
]

theorem screenB599700Block13728_13760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13728 screenB599700Boundary13760 screenB599700Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13728 screenB599700Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13760_13792 : List CellEndpoint := [
  ⟨3599648,3880841⟩,
  ⟨3599609,3880806⟩,
  ⟨3599570,3880770⟩,
  ⟨3599531,3880735⟩,
  ⟨3599492,3880700⟩,
  ⟨3599453,3880664⟩,
  ⟨3599413,3880629⟩,
  ⟨3599374,3880594⟩,
  ⟨3599335,3880558⟩,
  ⟨3599296,3880523⟩,
  ⟨3599257,3880488⟩,
  ⟨3599218,3880452⟩,
  ⟨3599179,3880417⟩,
  ⟨3599139,3880382⟩,
  ⟨3599100,3880346⟩,
  ⟨3599061,3880311⟩,
  ⟨3599022,3880276⟩,
  ⟨3598983,3880240⟩,
  ⟨3598944,3880205⟩,
  ⟨3598905,3880170⟩,
  ⟨3598865,3880134⟩,
  ⟨3598826,3880099⟩,
  ⟨3598787,3880064⟩,
  ⟨3598748,3880029⟩,
  ⟨3598709,3879993⟩,
  ⟨3598670,3879958⟩,
  ⟨3598631,3879923⟩,
  ⟨3598592,3879887⟩,
  ⟨3598552,3879852⟩,
  ⟨3598513,3879817⟩,
  ⟨3598474,3879782⟩,
  ⟨3598435,3879746⟩
]

theorem screenB599700Block13760_13792 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13760 screenB599700Boundary13792 screenB599700Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13760 screenB599700Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13792_13824 : List CellEndpoint := [
  ⟨3598396,3879711⟩,
  ⟨3598357,3879676⟩,
  ⟨3598318,3879640⟩,
  ⟨3598279,3879605⟩,
  ⟨3598240,3879570⟩,
  ⟨3598201,3879535⟩,
  ⟨3598161,3879499⟩,
  ⟨3598122,3879464⟩,
  ⟨3598083,3879429⟩,
  ⟨3598044,3879394⟩,
  ⟨3598005,3879358⟩,
  ⟨3597966,3879323⟩,
  ⟨3597927,3879288⟩,
  ⟨3597888,3879253⟩,
  ⟨3597849,3879217⟩,
  ⟨3597810,3879182⟩,
  ⟨3597771,3879147⟩,
  ⟨3597732,3879112⟩,
  ⟨3597693,3879076⟩,
  ⟨3597654,3879041⟩,
  ⟨3597614,3879006⟩,
  ⟨3597575,3878971⟩,
  ⟨3597536,3878936⟩,
  ⟨3597497,3878900⟩,
  ⟨3597458,3878865⟩,
  ⟨3597419,3878830⟩,
  ⟨3597380,3878795⟩,
  ⟨3597341,3878759⟩,
  ⟨3597302,3878724⟩,
  ⟨3597263,3878689⟩,
  ⟨3597224,3878654⟩,
  ⟨3597185,3878619⟩
]

theorem screenB599700Block13792_13824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13792 screenB599700Boundary13824 screenB599700Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13792 screenB599700Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13824_13856 : List CellEndpoint := [
  ⟨3597146,3878583⟩,
  ⟨3597107,3878548⟩,
  ⟨3597068,3878513⟩,
  ⟨3597029,3878478⟩,
  ⟨3596990,3878443⟩,
  ⟨3596951,3878407⟩,
  ⟨3596912,3878372⟩,
  ⟨3596873,3878337⟩,
  ⟨3596834,3878302⟩,
  ⟨3596795,3878267⟩,
  ⟨3596756,3878231⟩,
  ⟨3596717,3878196⟩,
  ⟨3596678,3878161⟩,
  ⟨3596639,3878126⟩,
  ⟨3596600,3878091⟩,
  ⟨3596561,3878056⟩,
  ⟨3596522,3878020⟩,
  ⟨3596483,3877985⟩,
  ⟨3596444,3877950⟩,
  ⟨3596405,3877915⟩,
  ⟨3596366,3877880⟩,
  ⟨3596327,3877845⟩,
  ⟨3596288,3877810⟩,
  ⟨3596249,3877774⟩,
  ⟨3596210,3877739⟩,
  ⟨3596171,3877704⟩,
  ⟨3596132,3877669⟩,
  ⟨3596093,3877634⟩,
  ⟨3596054,3877599⟩,
  ⟨3596015,3877564⟩,
  ⟨3595976,3877528⟩,
  ⟨3595937,3877493⟩
]

theorem screenB599700Block13824_13856 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13824 screenB599700Boundary13856 screenB599700Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13824 screenB599700Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13856_13888 : List CellEndpoint := [
  ⟨3595898,3877458⟩,
  ⟨3595859,3877423⟩,
  ⟨3595820,3877388⟩,
  ⟨3595781,3877353⟩,
  ⟨3595742,3877318⟩,
  ⟨3595703,3877282⟩,
  ⟨3595664,3877247⟩,
  ⟨3595625,3877212⟩,
  ⟨3595586,3877177⟩,
  ⟨3595547,3877142⟩,
  ⟨3595509,3877107⟩,
  ⟨3595470,3877072⟩,
  ⟨3595431,3877037⟩,
  ⟨3595392,3877002⟩,
  ⟨3595353,3876967⟩,
  ⟨3595314,3876931⟩,
  ⟨3595275,3876896⟩,
  ⟨3595236,3876861⟩,
  ⟨3595197,3876826⟩,
  ⟨3595158,3876791⟩,
  ⟨3595119,3876756⟩,
  ⟨3595080,3876721⟩,
  ⟨3595041,3876686⟩,
  ⟨3595003,3876651⟩,
  ⟨3594964,3876616⟩,
  ⟨3594925,3876581⟩,
  ⟨3594886,3876546⟩,
  ⟨3594847,3876510⟩,
  ⟨3594808,3876475⟩,
  ⟨3594769,3876440⟩,
  ⟨3594730,3876405⟩,
  ⟨3594691,3876370⟩
]

theorem screenB599700Block13856_13888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13856 screenB599700Boundary13888 screenB599700Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13856 screenB599700Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13888_13920 : List CellEndpoint := [
  ⟨3594652,3876335⟩,
  ⟨3594614,3876300⟩,
  ⟨3594575,3876265⟩,
  ⟨3594536,3876230⟩,
  ⟨3594497,3876195⟩,
  ⟨3594458,3876160⟩,
  ⟨3594419,3876125⟩,
  ⟨3594380,3876090⟩,
  ⟨3594341,3876055⟩,
  ⟨3594302,3876020⟩,
  ⟨3594264,3875985⟩,
  ⟨3594225,3875950⟩,
  ⟨3594186,3875915⟩,
  ⟨3594147,3875880⟩,
  ⟨3594108,3875845⟩,
  ⟨3594069,3875810⟩,
  ⟨3594030,3875775⟩,
  ⟨3593992,3875739⟩,
  ⟨3593953,3875704⟩,
  ⟨3593914,3875669⟩,
  ⟨3593875,3875634⟩,
  ⟨3593836,3875599⟩,
  ⟨3593797,3875564⟩,
  ⟨3593759,3875529⟩,
  ⟨3593720,3875494⟩,
  ⟨3593681,3875459⟩,
  ⟨3593642,3875424⟩,
  ⟨3593603,3875389⟩,
  ⟨3593564,3875354⟩,
  ⟨3593526,3875319⟩,
  ⟨3593487,3875284⟩,
  ⟨3593448,3875249⟩
]

theorem screenB599700Block13888_13920 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13888 screenB599700Boundary13920 screenB599700Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13888 screenB599700Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13920_13952 : List CellEndpoint := [
  ⟨3593409,3875214⟩,
  ⟨3593370,3875179⟩,
  ⟨3593331,3875144⟩,
  ⟨3593293,3875110⟩,
  ⟨3593254,3875075⟩,
  ⟨3593215,3875040⟩,
  ⟨3593176,3875005⟩,
  ⟨3593137,3874970⟩,
  ⟨3593099,3874935⟩,
  ⟨3593060,3874900⟩,
  ⟨3593021,3874865⟩,
  ⟨3592982,3874830⟩,
  ⟨3592943,3874795⟩,
  ⟨3592905,3874760⟩,
  ⟨3592866,3874725⟩,
  ⟨3592827,3874690⟩,
  ⟨3592788,3874655⟩,
  ⟨3592749,3874620⟩,
  ⟨3592711,3874585⟩,
  ⟨3592672,3874550⟩,
  ⟨3592633,3874515⟩,
  ⟨3592594,3874480⟩,
  ⟨3592556,3874445⟩,
  ⟨3592517,3874410⟩,
  ⟨3592478,3874375⟩,
  ⟨3592439,3874341⟩,
  ⟨3592400,3874306⟩,
  ⟨3592362,3874271⟩,
  ⟨3592323,3874236⟩,
  ⟨3592284,3874201⟩,
  ⟨3592245,3874166⟩,
  ⟨3592207,3874131⟩
]

theorem screenB599700Block13920_13952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13920 screenB599700Boundary13952 screenB599700Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13920 screenB599700Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13952_13984 : List CellEndpoint := [
  ⟨3592168,3874096⟩,
  ⟨3592129,3874061⟩,
  ⟨3592090,3874026⟩,
  ⟨3592052,3873991⟩,
  ⟨3592013,3873956⟩,
  ⟨3591974,3873922⟩,
  ⟨3591936,3873887⟩,
  ⟨3591897,3873852⟩,
  ⟨3591858,3873817⟩,
  ⟨3591819,3873782⟩,
  ⟨3591781,3873747⟩,
  ⟨3591742,3873712⟩,
  ⟨3591703,3873677⟩,
  ⟨3591664,3873642⟩,
  ⟨3591626,3873607⟩,
  ⟨3591587,3873573⟩,
  ⟨3591548,3873538⟩,
  ⟨3591510,3873503⟩,
  ⟨3591471,3873468⟩,
  ⟨3591432,3873433⟩,
  ⟨3591393,3873398⟩,
  ⟨3591355,3873363⟩,
  ⟨3591316,3873328⟩,
  ⟨3591277,3873294⟩,
  ⟨3591239,3873259⟩,
  ⟨3591200,3873224⟩,
  ⟨3591161,3873189⟩,
  ⟨3591123,3873154⟩,
  ⟨3591084,3873119⟩,
  ⟨3591045,3873084⟩,
  ⟨3591006,3873050⟩,
  ⟨3590968,3873015⟩
]

theorem screenB599700Block13952_13984 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13952 screenB599700Boundary13984 screenB599700Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13952 screenB599700Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13984_14016 : List CellEndpoint := [
  ⟨3590929,3872980⟩,
  ⟨3590890,3872945⟩,
  ⟨3590852,3872910⟩,
  ⟨3590813,3872875⟩,
  ⟨3590774,3872841⟩,
  ⟨3590736,3872806⟩,
  ⟨3590697,3872771⟩,
  ⟨3590658,3872736⟩,
  ⟨3590620,3872701⟩,
  ⟨3590581,3872666⟩,
  ⟨3590542,3872632⟩,
  ⟨3590504,3872597⟩,
  ⟨3590465,3872562⟩,
  ⟨3590426,3872527⟩,
  ⟨3590388,3872492⟩,
  ⟨3590349,3872458⟩,
  ⟨3590310,3872423⟩,
  ⟨3590272,3872388⟩,
  ⟨3590233,3872353⟩,
  ⟨3590195,3872318⟩,
  ⟨3590156,3872284⟩,
  ⟨3590117,3872249⟩,
  ⟨3590079,3872214⟩,
  ⟨3590040,3872179⟩,
  ⟨3590001,3872144⟩,
  ⟨3589963,3872110⟩,
  ⟨3589924,3872075⟩,
  ⟨3589885,3872040⟩,
  ⟨3589847,3872005⟩,
  ⟨3589808,3871970⟩,
  ⟨3589770,3871936⟩,
  ⟨3589731,3871901⟩
]

theorem screenB599700Block13984_14016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13984 screenB599700Boundary14016 screenB599700Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 13984 screenB599700Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14016_14048 : List CellEndpoint := [
  ⟨3589692,3871866⟩,
  ⟨3589654,3871831⟩,
  ⟨3589615,3871797⟩,
  ⟨3589577,3871762⟩,
  ⟨3589538,3871727⟩,
  ⟨3589499,3871692⟩,
  ⟨3589461,3871657⟩,
  ⟨3589422,3871623⟩,
  ⟨3589384,3871588⟩,
  ⟨3589345,3871553⟩,
  ⟨3589306,3871518⟩,
  ⟨3589268,3871484⟩,
  ⟨3589229,3871449⟩,
  ⟨3589191,3871414⟩,
  ⟨3589152,3871379⟩,
  ⟨3589113,3871345⟩,
  ⟨3589075,3871310⟩,
  ⟨3589036,3871275⟩,
  ⟨3588998,3871241⟩,
  ⟨3588959,3871206⟩,
  ⟨3588921,3871171⟩,
  ⟨3588882,3871136⟩,
  ⟨3588843,3871102⟩,
  ⟨3588805,3871067⟩,
  ⟨3588766,3871032⟩,
  ⟨3588728,3870997⟩,
  ⟨3588689,3870963⟩,
  ⟨3588651,3870928⟩,
  ⟨3588612,3870893⟩,
  ⟨3588574,3870859⟩,
  ⟨3588535,3870824⟩,
  ⟨3588496,3870789⟩
]

theorem screenB599700Block14016_14048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14016 screenB599700Boundary14048 screenB599700Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14016 screenB599700Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14048_14080 : List CellEndpoint := [
  ⟨3588458,3870754⟩,
  ⟨3588419,3870720⟩,
  ⟨3588381,3870685⟩,
  ⟨3588342,3870650⟩,
  ⟨3588304,3870616⟩,
  ⟨3588265,3870581⟩,
  ⟨3588227,3870546⟩,
  ⟨3588188,3870512⟩,
  ⟨3588150,3870477⟩,
  ⟨3588111,3870442⟩,
  ⟨3588073,3870408⟩,
  ⟨3588034,3870373⟩,
  ⟨3587996,3870338⟩,
  ⟨3587957,3870304⟩,
  ⟨3587919,3870269⟩,
  ⟨3587880,3870234⟩,
  ⟨3587841,3870200⟩,
  ⟨3587803,3870165⟩,
  ⟨3587764,3870130⟩,
  ⟨3587726,3870096⟩,
  ⟨3587687,3870061⟩,
  ⟨3587649,3870026⟩,
  ⟨3587610,3869992⟩,
  ⟨3587572,3869957⟩,
  ⟨3587533,3869922⟩,
  ⟨3587495,3869888⟩,
  ⟨3587457,3869853⟩,
  ⟨3587418,3869818⟩,
  ⟨3587380,3869784⟩,
  ⟨3587341,3869749⟩,
  ⟨3587303,3869714⟩,
  ⟨3587264,3869680⟩
]

theorem screenB599700Block14048_14080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14048 screenB599700Boundary14080 screenB599700Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14048 screenB599700Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14080_14112 : List CellEndpoint := [
  ⟨3587226,3869645⟩,
  ⟨3587187,3869610⟩,
  ⟨3587149,3869576⟩,
  ⟨3587110,3869541⟩,
  ⟨3587072,3869507⟩,
  ⟨3587033,3869472⟩,
  ⟨3586995,3869437⟩,
  ⟨3586956,3869403⟩,
  ⟨3586918,3869368⟩,
  ⟨3586879,3869333⟩,
  ⟨3586841,3869299⟩,
  ⟨3586803,3869264⟩,
  ⟨3586764,3869230⟩,
  ⟨3586726,3869195⟩,
  ⟨3586687,3869160⟩,
  ⟨3586649,3869126⟩,
  ⟨3586610,3869091⟩,
  ⟨3586572,3869057⟩,
  ⟨3586533,3869022⟩,
  ⟨3586495,3868987⟩,
  ⟨3586457,3868953⟩,
  ⟨3586418,3868918⟩,
  ⟨3586380,3868884⟩,
  ⟨3586341,3868849⟩,
  ⟨3586303,3868815⟩,
  ⟨3586265,3868780⟩,
  ⟨3586226,3868745⟩,
  ⟨3586188,3868711⟩,
  ⟨3586149,3868676⟩,
  ⟨3586111,3868642⟩,
  ⟨3586072,3868607⟩,
  ⟨3586034,3868573⟩
]

theorem screenB599700Block14080_14112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14080 screenB599700Boundary14112 screenB599700Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14080 screenB599700Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14112_14144 : List CellEndpoint := [
  ⟨3585996,3868538⟩,
  ⟨3585957,3868503⟩,
  ⟨3585919,3868469⟩,
  ⟨3585880,3868434⟩,
  ⟨3585842,3868400⟩,
  ⟨3585804,3868365⟩,
  ⟨3585765,3868331⟩,
  ⟨3585727,3868296⟩,
  ⟨3585689,3868262⟩,
  ⟨3585650,3868227⟩,
  ⟨3585612,3868192⟩,
  ⟨3585573,3868158⟩,
  ⟨3585535,3868123⟩,
  ⟨3585497,3868089⟩,
  ⟨3585458,3868054⟩,
  ⟨3585420,3868020⟩,
  ⟨3585382,3867985⟩,
  ⟨3585343,3867951⟩,
  ⟨3585305,3867916⟩,
  ⟨3585266,3867882⟩,
  ⟨3585228,3867847⟩,
  ⟨3585190,3867813⟩,
  ⟨3585151,3867778⟩,
  ⟨3585113,3867744⟩,
  ⟨3585075,3867709⟩,
  ⟨3585036,3867675⟩,
  ⟨3584998,3867640⟩,
  ⟨3584960,3867606⟩,
  ⟨3584921,3867571⟩,
  ⟨3584883,3867537⟩,
  ⟨3584845,3867502⟩,
  ⟨3584806,3867468⟩
]

theorem screenB599700Block14112_14144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14112 screenB599700Boundary14144 screenB599700Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14112 screenB599700Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14144_14176 : List CellEndpoint := [
  ⟨3584768,3867433⟩,
  ⟨3584730,3867399⟩,
  ⟨3584691,3867364⟩,
  ⟨3584653,3867330⟩,
  ⟨3584615,3867295⟩,
  ⟨3584576,3867261⟩,
  ⟨3584538,3867226⟩,
  ⟨3584500,3867192⟩,
  ⟨3584461,3867157⟩,
  ⟨3584423,3867123⟩,
  ⟨3584385,3867088⟩,
  ⟨3584346,3867054⟩,
  ⟨3584308,3867019⟩,
  ⟨3584270,3866985⟩,
  ⟨3584231,3866950⟩,
  ⟨3584193,3866916⟩,
  ⟨3584155,3866881⟩,
  ⟨3584116,3866847⟩,
  ⟨3584078,3866813⟩,
  ⟨3584040,3866778⟩,
  ⟨3584002,3866744⟩,
  ⟨3583963,3866709⟩,
  ⟨3583925,3866675⟩,
  ⟨3583887,3866640⟩,
  ⟨3583848,3866606⟩,
  ⟨3583810,3866571⟩,
  ⟨3583772,3866537⟩,
  ⟨3583734,3866503⟩,
  ⟨3583695,3866468⟩,
  ⟨3583657,3866434⟩,
  ⟨3583619,3866399⟩,
  ⟨3583580,3866365⟩
]

theorem screenB599700Block14144_14176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14144 screenB599700Boundary14176 screenB599700Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14144 screenB599700Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14176_14208 : List CellEndpoint := [
  ⟨3583542,3866330⟩,
  ⟨3583504,3866296⟩,
  ⟨3583466,3866262⟩,
  ⟨3583427,3866227⟩,
  ⟨3583389,3866193⟩,
  ⟨3583351,3866158⟩,
  ⟨3583313,3866124⟩,
  ⟨3583274,3866089⟩,
  ⟨3583236,3866055⟩,
  ⟨3583198,3866021⟩,
  ⟨3583160,3865986⟩,
  ⟨3583121,3865952⟩,
  ⟨3583083,3865917⟩,
  ⟨3583045,3865883⟩,
  ⟨3583007,3865849⟩,
  ⟨3582968,3865814⟩,
  ⟨3582930,3865780⟩,
  ⟨3582892,3865745⟩,
  ⟨3582854,3865711⟩,
  ⟨3582815,3865677⟩,
  ⟨3582777,3865642⟩,
  ⟨3582739,3865608⟩,
  ⟨3582701,3865574⟩,
  ⟨3582662,3865539⟩,
  ⟨3582624,3865505⟩,
  ⟨3582586,3865470⟩,
  ⟨3582548,3865436⟩,
  ⟨3582510,3865402⟩,
  ⟨3582471,3865367⟩,
  ⟨3582433,3865333⟩,
  ⟨3582395,3865299⟩,
  ⟨3582357,3865264⟩
]

theorem screenB599700Block14176_14208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14176 screenB599700Boundary14208 screenB599700Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14176 screenB599700Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14208_14240 : List CellEndpoint := [
  ⟨3582318,3865230⟩,
  ⟨3582280,3865196⟩,
  ⟨3582242,3865161⟩,
  ⟨3582204,3865127⟩,
  ⟨3582166,3865092⟩,
  ⟨3582127,3865058⟩,
  ⟨3582089,3865024⟩,
  ⟨3582051,3864989⟩,
  ⟨3582013,3864955⟩,
  ⟨3581975,3864921⟩,
  ⟨3581937,3864886⟩,
  ⟨3581898,3864852⟩,
  ⟨3581860,3864818⟩,
  ⟨3581822,3864783⟩,
  ⟨3581784,3864749⟩,
  ⟨3581746,3864715⟩,
  ⟨3581707,3864680⟩,
  ⟨3581669,3864646⟩,
  ⟨3581631,3864612⟩,
  ⟨3581593,3864578⟩,
  ⟨3581555,3864543⟩,
  ⟨3581517,3864509⟩,
  ⟨3581479,3864475⟩,
  ⟨3581440,3864440⟩,
  ⟨3581402,3864406⟩,
  ⟨3581364,3864372⟩,
  ⟨3581326,3864337⟩,
  ⟨3581288,3864303⟩,
  ⟨3581250,3864269⟩,
  ⟨3581211,3864234⟩,
  ⟨3581173,3864200⟩,
  ⟨3581135,3864166⟩
]

theorem screenB599700Block14208_14240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14208 screenB599700Boundary14240 screenB599700Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14208 screenB599700Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14240_14272 : List CellEndpoint := [
  ⟨3581097,3864132⟩,
  ⟨3581059,3864097⟩,
  ⟨3581021,3864063⟩,
  ⟨3580983,3864029⟩,
  ⟨3580945,3863994⟩,
  ⟨3580906,3863960⟩,
  ⟨3580868,3863926⟩,
  ⟨3580830,3863892⟩,
  ⟨3580792,3863857⟩,
  ⟨3580754,3863823⟩,
  ⟨3580716,3863789⟩,
  ⟨3580678,3863755⟩,
  ⟨3580640,3863720⟩,
  ⟨3580602,3863686⟩,
  ⟨3580563,3863652⟩,
  ⟨3580525,3863618⟩,
  ⟨3580487,3863583⟩,
  ⟨3580449,3863549⟩,
  ⟨3580411,3863515⟩,
  ⟨3580373,3863481⟩,
  ⟨3580335,3863446⟩,
  ⟨3580297,3863412⟩,
  ⟨3580259,3863378⟩,
  ⟨3580221,3863344⟩,
  ⟨3580182,3863309⟩,
  ⟨3580144,3863275⟩,
  ⟨3580106,3863241⟩,
  ⟨3580068,3863207⟩,
  ⟨3580030,3863172⟩,
  ⟨3579992,3863138⟩,
  ⟨3579954,3863104⟩,
  ⟨3579916,3863070⟩
]

theorem screenB599700Block14240_14272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14240 screenB599700Boundary14272 screenB599700Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14240 screenB599700Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14272_14304 : List CellEndpoint := [
  ⟨3579878,3863035⟩,
  ⟨3579840,3863001⟩,
  ⟨3579802,3862967⟩,
  ⟨3579764,3862933⟩,
  ⟨3579726,3862899⟩,
  ⟨3579688,3862864⟩,
  ⟨3579650,3862830⟩,
  ⟨3579611,3862796⟩,
  ⟨3579573,3862762⟩,
  ⟨3579535,3862728⟩,
  ⟨3579497,3862693⟩,
  ⟨3579459,3862659⟩,
  ⟨3579421,3862625⟩,
  ⟨3579383,3862591⟩,
  ⟨3579345,3862557⟩,
  ⟨3579307,3862522⟩,
  ⟨3579269,3862488⟩,
  ⟨3579231,3862454⟩,
  ⟨3579193,3862420⟩,
  ⟨3579155,3862386⟩,
  ⟨3579117,3862352⟩,
  ⟨3579079,3862317⟩,
  ⟨3579041,3862283⟩,
  ⟨3579003,3862249⟩,
  ⟨3578965,3862215⟩,
  ⟨3578927,3862181⟩,
  ⟨3578889,3862147⟩,
  ⟨3578851,3862112⟩,
  ⟨3578813,3862078⟩,
  ⟨3578775,3862044⟩,
  ⟨3578737,3862010⟩,
  ⟨3578699,3861976⟩
]

theorem screenB599700Block14272_14304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14272 screenB599700Boundary14304 screenB599700Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14272 screenB599700Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows14304_14336 : List CellEndpoint := [
  ⟨3578661,3861942⟩,
  ⟨3578623,3861907⟩,
  ⟨3578585,3861873⟩,
  ⟨3578547,3861839⟩,
  ⟨3578509,3861805⟩,
  ⟨3578471,3861771⟩,
  ⟨3578433,3861737⟩,
  ⟨3578395,3861703⟩,
  ⟨3578357,3861668⟩,
  ⟨3578319,3861634⟩,
  ⟨3578281,3861600⟩,
  ⟨3578243,3861566⟩,
  ⟨3578205,3861532⟩,
  ⟨3578167,3861498⟩,
  ⟨3578129,3861464⟩,
  ⟨3578091,3861430⟩,
  ⟨3578053,3861395⟩,
  ⟨3578015,3861361⟩,
  ⟨3577977,3861327⟩,
  ⟨3577939,3861293⟩,
  ⟨3577901,3861259⟩,
  ⟨3577863,3861225⟩,
  ⟨3577825,3861191⟩,
  ⟨3577787,3861157⟩,
  ⟨3577749,3861123⟩,
  ⟨3577712,3861088⟩,
  ⟨3577674,3861054⟩,
  ⟨3577636,3861020⟩,
  ⟨3577598,3860986⟩,
  ⟨3577560,3860952⟩,
  ⟨3577522,3860918⟩,
  ⟨3577484,3860884⟩
]

theorem screenB599700Block14304_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14304 screenB599700Boundary14336 screenB599700Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 14304 screenB599700Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows13312_13376 : List CellEndpoint := screenB599700Rows13312_13344++screenB599700Rows13344_13376
theorem screenB599700Block13312_13376 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary13376 screenB599700Rows13312_13376 :=
  screenB599700Block13312_13344.append screenB599700Block13344_13376

def screenB599700Rows13376_13440 : List CellEndpoint := screenB599700Rows13376_13408++screenB599700Rows13408_13440
theorem screenB599700Block13376_13440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13376 screenB599700Boundary13440 screenB599700Rows13376_13440 :=
  screenB599700Block13376_13408.append screenB599700Block13408_13440

def screenB599700Rows13312_13440 : List CellEndpoint := screenB599700Rows13312_13376++screenB599700Rows13376_13440
theorem screenB599700Block13312_13440 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary13440 screenB599700Rows13312_13440 :=
  screenB599700Block13312_13376.append screenB599700Block13376_13440

def screenB599700Rows13440_13504 : List CellEndpoint := screenB599700Rows13440_13472++screenB599700Rows13472_13504
theorem screenB599700Block13440_13504 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13440 screenB599700Boundary13504 screenB599700Rows13440_13504 :=
  screenB599700Block13440_13472.append screenB599700Block13472_13504

def screenB599700Rows13504_13568 : List CellEndpoint := screenB599700Rows13504_13536++screenB599700Rows13536_13568
theorem screenB599700Block13504_13568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13504 screenB599700Boundary13568 screenB599700Rows13504_13568 :=
  screenB599700Block13504_13536.append screenB599700Block13536_13568

def screenB599700Rows13440_13568 : List CellEndpoint := screenB599700Rows13440_13504++screenB599700Rows13504_13568
theorem screenB599700Block13440_13568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13440 screenB599700Boundary13568 screenB599700Rows13440_13568 :=
  screenB599700Block13440_13504.append screenB599700Block13504_13568

def screenB599700Rows13312_13568 : List CellEndpoint := screenB599700Rows13312_13440++screenB599700Rows13440_13568
theorem screenB599700Block13312_13568 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary13568 screenB599700Rows13312_13568 :=
  screenB599700Block13312_13440.append screenB599700Block13440_13568

def screenB599700Rows13568_13632 : List CellEndpoint := screenB599700Rows13568_13600++screenB599700Rows13600_13632
theorem screenB599700Block13568_13632 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13568 screenB599700Boundary13632 screenB599700Rows13568_13632 :=
  screenB599700Block13568_13600.append screenB599700Block13600_13632

def screenB599700Rows13632_13696 : List CellEndpoint := screenB599700Rows13632_13664++screenB599700Rows13664_13696
theorem screenB599700Block13632_13696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13632 screenB599700Boundary13696 screenB599700Rows13632_13696 :=
  screenB599700Block13632_13664.append screenB599700Block13664_13696

def screenB599700Rows13568_13696 : List CellEndpoint := screenB599700Rows13568_13632++screenB599700Rows13632_13696
theorem screenB599700Block13568_13696 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13568 screenB599700Boundary13696 screenB599700Rows13568_13696 :=
  screenB599700Block13568_13632.append screenB599700Block13632_13696

def screenB599700Rows13696_13760 : List CellEndpoint := screenB599700Rows13696_13728++screenB599700Rows13728_13760
theorem screenB599700Block13696_13760 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13696 screenB599700Boundary13760 screenB599700Rows13696_13760 :=
  screenB599700Block13696_13728.append screenB599700Block13728_13760

def screenB599700Rows13760_13824 : List CellEndpoint := screenB599700Rows13760_13792++screenB599700Rows13792_13824
theorem screenB599700Block13760_13824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13760 screenB599700Boundary13824 screenB599700Rows13760_13824 :=
  screenB599700Block13760_13792.append screenB599700Block13792_13824

def screenB599700Rows13696_13824 : List CellEndpoint := screenB599700Rows13696_13760++screenB599700Rows13760_13824
theorem screenB599700Block13696_13824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13696 screenB599700Boundary13824 screenB599700Rows13696_13824 :=
  screenB599700Block13696_13760.append screenB599700Block13760_13824

def screenB599700Rows13568_13824 : List CellEndpoint := screenB599700Rows13568_13696++screenB599700Rows13696_13824
theorem screenB599700Block13568_13824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13568 screenB599700Boundary13824 screenB599700Rows13568_13824 :=
  screenB599700Block13568_13696.append screenB599700Block13696_13824

def screenB599700Rows13312_13824 : List CellEndpoint := screenB599700Rows13312_13568++screenB599700Rows13568_13824
theorem screenB599700Block13312_13824 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary13824 screenB599700Rows13312_13824 :=
  screenB599700Block13312_13568.append screenB599700Block13568_13824

def screenB599700Rows13824_13888 : List CellEndpoint := screenB599700Rows13824_13856++screenB599700Rows13856_13888
theorem screenB599700Block13824_13888 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13824 screenB599700Boundary13888 screenB599700Rows13824_13888 :=
  screenB599700Block13824_13856.append screenB599700Block13856_13888

def screenB599700Rows13888_13952 : List CellEndpoint := screenB599700Rows13888_13920++screenB599700Rows13920_13952
theorem screenB599700Block13888_13952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13888 screenB599700Boundary13952 screenB599700Rows13888_13952 :=
  screenB599700Block13888_13920.append screenB599700Block13920_13952

def screenB599700Rows13824_13952 : List CellEndpoint := screenB599700Rows13824_13888++screenB599700Rows13888_13952
theorem screenB599700Block13824_13952 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13824 screenB599700Boundary13952 screenB599700Rows13824_13952 :=
  screenB599700Block13824_13888.append screenB599700Block13888_13952

def screenB599700Rows13952_14016 : List CellEndpoint := screenB599700Rows13952_13984++screenB599700Rows13984_14016
theorem screenB599700Block13952_14016 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13952 screenB599700Boundary14016 screenB599700Rows13952_14016 :=
  screenB599700Block13952_13984.append screenB599700Block13984_14016

def screenB599700Rows14016_14080 : List CellEndpoint := screenB599700Rows14016_14048++screenB599700Rows14048_14080
theorem screenB599700Block14016_14080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14016 screenB599700Boundary14080 screenB599700Rows14016_14080 :=
  screenB599700Block14016_14048.append screenB599700Block14048_14080

def screenB599700Rows13952_14080 : List CellEndpoint := screenB599700Rows13952_14016++screenB599700Rows14016_14080
theorem screenB599700Block13952_14080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13952 screenB599700Boundary14080 screenB599700Rows13952_14080 :=
  screenB599700Block13952_14016.append screenB599700Block14016_14080

def screenB599700Rows13824_14080 : List CellEndpoint := screenB599700Rows13824_13952++screenB599700Rows13952_14080
theorem screenB599700Block13824_14080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13824 screenB599700Boundary14080 screenB599700Rows13824_14080 :=
  screenB599700Block13824_13952.append screenB599700Block13952_14080

def screenB599700Rows14080_14144 : List CellEndpoint := screenB599700Rows14080_14112++screenB599700Rows14112_14144
theorem screenB599700Block14080_14144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14080 screenB599700Boundary14144 screenB599700Rows14080_14144 :=
  screenB599700Block14080_14112.append screenB599700Block14112_14144

def screenB599700Rows14144_14208 : List CellEndpoint := screenB599700Rows14144_14176++screenB599700Rows14176_14208
theorem screenB599700Block14144_14208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14144 screenB599700Boundary14208 screenB599700Rows14144_14208 :=
  screenB599700Block14144_14176.append screenB599700Block14176_14208

def screenB599700Rows14080_14208 : List CellEndpoint := screenB599700Rows14080_14144++screenB599700Rows14144_14208
theorem screenB599700Block14080_14208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14080 screenB599700Boundary14208 screenB599700Rows14080_14208 :=
  screenB599700Block14080_14144.append screenB599700Block14144_14208

def screenB599700Rows14208_14272 : List CellEndpoint := screenB599700Rows14208_14240++screenB599700Rows14240_14272
theorem screenB599700Block14208_14272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14208 screenB599700Boundary14272 screenB599700Rows14208_14272 :=
  screenB599700Block14208_14240.append screenB599700Block14240_14272

def screenB599700Rows14272_14336 : List CellEndpoint := screenB599700Rows14272_14304++screenB599700Rows14304_14336
theorem screenB599700Block14272_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14272 screenB599700Boundary14336 screenB599700Rows14272_14336 :=
  screenB599700Block14272_14304.append screenB599700Block14304_14336

def screenB599700Rows14208_14336 : List CellEndpoint := screenB599700Rows14208_14272++screenB599700Rows14272_14336
theorem screenB599700Block14208_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14208 screenB599700Boundary14336 screenB599700Rows14208_14336 :=
  screenB599700Block14208_14272.append screenB599700Block14272_14336

def screenB599700Rows14080_14336 : List CellEndpoint := screenB599700Rows14080_14208++screenB599700Rows14208_14336
theorem screenB599700Block14080_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14080 screenB599700Boundary14336 screenB599700Rows14080_14336 :=
  screenB599700Block14080_14208.append screenB599700Block14208_14336

def screenB599700Rows13824_14336 : List CellEndpoint := screenB599700Rows13824_14080++screenB599700Rows14080_14336
theorem screenB599700Block13824_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13824 screenB599700Boundary14336 screenB599700Rows13824_14336 :=
  screenB599700Block13824_14080.append screenB599700Block14080_14336

def screenB599700Rows13312_14336 : List CellEndpoint := screenB599700Rows13312_13824++screenB599700Rows13824_14336
theorem screenB599700Block13312_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary13312 screenB599700Boundary14336 screenB599700Rows13312_14336 :=
  screenB599700Block13312_13824.append screenB599700Block13824_14336

end V8.RealModel.ScreenGrid
