import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows13312_13344 : List CellEndpoint := [
  ⟨3443184,3735159⟩,
  ⟨3443142,3735121⟩,
  ⟨3443100,3735083⟩,
  ⟨3443058,3735046⟩,
  ⟨3443016,3735008⟩,
  ⟨3442974,3734970⟩,
  ⟨3442932,3734932⟩,
  ⟨3442889,3734894⟩,
  ⟨3442847,3734857⟩,
  ⟨3442805,3734819⟩,
  ⟨3442763,3734781⟩,
  ⟨3442721,3734743⟩,
  ⟨3442679,3734706⟩,
  ⟨3442637,3734668⟩,
  ⟨3442595,3734630⟩,
  ⟨3442552,3734592⟩,
  ⟨3442510,3734554⟩,
  ⟨3442468,3734517⟩,
  ⟨3442426,3734479⟩,
  ⟨3442384,3734441⟩,
  ⟨3442342,3734403⟩,
  ⟨3442300,3734366⟩,
  ⟨3442258,3734328⟩,
  ⟨3442216,3734290⟩,
  ⟨3442173,3734252⟩,
  ⟨3442131,3734215⟩,
  ⟨3442089,3734177⟩,
  ⟨3442047,3734139⟩,
  ⟨3442005,3734101⟩,
  ⟨3441963,3734064⟩,
  ⟨3441921,3734026⟩,
  ⟨3441879,3733988⟩
]

theorem screenA322300Block13312_13344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary13344 screenA322300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13312 screenA322300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13344_13376 : List CellEndpoint := [
  ⟨3441837,3733951⟩,
  ⟨3441795,3733913⟩,
  ⟨3441753,3733875⟩,
  ⟨3441711,3733837⟩,
  ⟨3441668,3733800⟩,
  ⟨3441626,3733762⟩,
  ⟨3441584,3733724⟩,
  ⟨3441542,3733686⟩,
  ⟨3441500,3733649⟩,
  ⟨3441458,3733611⟩,
  ⟨3441416,3733573⟩,
  ⟨3441374,3733536⟩,
  ⟨3441332,3733498⟩,
  ⟨3441290,3733460⟩,
  ⟨3441248,3733423⟩,
  ⟨3441206,3733385⟩,
  ⟨3441164,3733347⟩,
  ⟨3441122,3733309⟩,
  ⟨3441080,3733272⟩,
  ⟨3441038,3733234⟩,
  ⟨3440996,3733196⟩,
  ⟨3440954,3733159⟩,
  ⟨3440912,3733121⟩,
  ⟨3440870,3733083⟩,
  ⟨3440828,3733046⟩,
  ⟨3440786,3733008⟩,
  ⟨3440744,3732970⟩,
  ⟨3440702,3732933⟩,
  ⟨3440660,3732895⟩,
  ⟨3440618,3732857⟩,
  ⟨3440576,3732820⟩,
  ⟨3440534,3732782⟩
]

theorem screenA322300Block13344_13376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13344 screenA322300Boundary13376 screenA322300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13344 screenA322300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13376_13408 : List CellEndpoint := [
  ⟨3440492,3732744⟩,
  ⟨3440450,3732707⟩,
  ⟨3440408,3732669⟩,
  ⟨3440366,3732632⟩,
  ⟨3440324,3732594⟩,
  ⟨3440282,3732556⟩,
  ⟨3440240,3732519⟩,
  ⟨3440198,3732481⟩,
  ⟨3440156,3732443⟩,
  ⟨3440114,3732406⟩,
  ⟨3440072,3732368⟩,
  ⟨3440030,3732330⟩,
  ⟨3439988,3732293⟩,
  ⟨3439946,3732255⟩,
  ⟨3439904,3732218⟩,
  ⟨3439862,3732180⟩,
  ⟨3439820,3732142⟩,
  ⟨3439778,3732105⟩,
  ⟨3439736,3732067⟩,
  ⟨3439694,3732030⟩,
  ⟨3439652,3731992⟩,
  ⟨3439610,3731954⟩,
  ⟨3439568,3731917⟩,
  ⟨3439526,3731879⟩,
  ⟨3439484,3731842⟩,
  ⟨3439442,3731804⟩,
  ⟨3439400,3731766⟩,
  ⟨3439358,3731729⟩,
  ⟨3439316,3731691⟩,
  ⟨3439274,3731654⟩,
  ⟨3439233,3731616⟩,
  ⟨3439191,3731579⟩
]

theorem screenA322300Block13376_13408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13376 screenA322300Boundary13408 screenA322300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13376 screenA322300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13408_13440 : List CellEndpoint := [
  ⟨3439149,3731541⟩,
  ⟨3439107,3731503⟩,
  ⟨3439065,3731466⟩,
  ⟨3439023,3731428⟩,
  ⟨3438981,3731391⟩,
  ⟨3438939,3731353⟩,
  ⟨3438897,3731316⟩,
  ⟨3438855,3731278⟩,
  ⟨3438813,3731241⟩,
  ⟨3438771,3731203⟩,
  ⟨3438730,3731165⟩,
  ⟨3438688,3731128⟩,
  ⟨3438646,3731090⟩,
  ⟨3438604,3731053⟩,
  ⟨3438562,3731015⟩,
  ⟨3438520,3730978⟩,
  ⟨3438478,3730940⟩,
  ⟨3438436,3730903⟩,
  ⟨3438394,3730865⟩,
  ⟨3438353,3730828⟩,
  ⟨3438311,3730790⟩,
  ⟨3438269,3730753⟩,
  ⟨3438227,3730715⟩,
  ⟨3438185,3730678⟩,
  ⟨3438143,3730640⟩,
  ⟨3438101,3730603⟩,
  ⟨3438059,3730565⟩,
  ⟨3438018,3730527⟩,
  ⟨3437976,3730490⟩,
  ⟨3437934,3730452⟩,
  ⟨3437892,3730415⟩,
  ⟨3437850,3730378⟩
]

theorem screenA322300Block13408_13440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13408 screenA322300Boundary13440 screenA322300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13408 screenA322300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13440_13472 : List CellEndpoint := [
  ⟨3437808,3730340⟩,
  ⟨3437767,3730303⟩,
  ⟨3437725,3730265⟩,
  ⟨3437683,3730228⟩,
  ⟨3437641,3730190⟩,
  ⟨3437599,3730153⟩,
  ⟨3437557,3730115⟩,
  ⟨3437515,3730078⟩,
  ⟨3437474,3730040⟩,
  ⟨3437432,3730003⟩,
  ⟨3437390,3729965⟩,
  ⟨3437348,3729928⟩,
  ⟨3437306,3729890⟩,
  ⟨3437265,3729853⟩,
  ⟨3437223,3729815⟩,
  ⟨3437181,3729778⟩,
  ⟨3437139,3729740⟩,
  ⟨3437097,3729703⟩,
  ⟨3437056,3729666⟩,
  ⟨3437014,3729628⟩,
  ⟨3436972,3729591⟩,
  ⟨3436930,3729553⟩,
  ⟨3436888,3729516⟩,
  ⟨3436847,3729478⟩,
  ⟨3436805,3729441⟩,
  ⟨3436763,3729404⟩,
  ⟨3436721,3729366⟩,
  ⟨3436679,3729329⟩,
  ⟨3436638,3729291⟩,
  ⟨3436596,3729254⟩,
  ⟨3436554,3729216⟩,
  ⟨3436512,3729179⟩
]

theorem screenA322300Block13440_13472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13440 screenA322300Boundary13472 screenA322300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13440 screenA322300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13472_13504 : List CellEndpoint := [
  ⟨3436471,3729142⟩,
  ⟨3436429,3729104⟩,
  ⟨3436387,3729067⟩,
  ⟨3436345,3729029⟩,
  ⟨3436303,3728992⟩,
  ⟨3436262,3728955⟩,
  ⟨3436220,3728917⟩,
  ⟨3436178,3728880⟩,
  ⟨3436136,3728842⟩,
  ⟨3436095,3728805⟩,
  ⟨3436053,3728768⟩,
  ⟨3436011,3728730⟩,
  ⟨3435970,3728693⟩,
  ⟨3435928,3728655⟩,
  ⟨3435886,3728618⟩,
  ⟨3435844,3728581⟩,
  ⟨3435803,3728543⟩,
  ⟨3435761,3728506⟩,
  ⟨3435719,3728469⟩,
  ⟨3435677,3728431⟩,
  ⟨3435636,3728394⟩,
  ⟨3435594,3728356⟩,
  ⟨3435552,3728319⟩,
  ⟨3435511,3728282⟩,
  ⟨3435469,3728244⟩,
  ⟨3435427,3728207⟩,
  ⟨3435385,3728170⟩,
  ⟨3435344,3728132⟩,
  ⟨3435302,3728095⟩,
  ⟨3435260,3728058⟩,
  ⟨3435219,3728020⟩,
  ⟨3435177,3727983⟩
]

theorem screenA322300Block13472_13504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13472 screenA322300Boundary13504 screenA322300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13472 screenA322300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13504_13536 : List CellEndpoint := [
  ⟨3435135,3727946⟩,
  ⟨3435094,3727908⟩,
  ⟨3435052,3727871⟩,
  ⟨3435010,3727834⟩,
  ⟨3434968,3727796⟩,
  ⟨3434927,3727759⟩,
  ⟨3434885,3727722⟩,
  ⟨3434843,3727684⟩,
  ⟨3434802,3727647⟩,
  ⟨3434760,3727610⟩,
  ⟨3434718,3727572⟩,
  ⟨3434677,3727535⟩,
  ⟨3434635,3727498⟩,
  ⟨3434593,3727460⟩,
  ⟨3434552,3727423⟩,
  ⟨3434510,3727386⟩,
  ⟨3434468,3727349⟩,
  ⟨3434427,3727311⟩,
  ⟨3434385,3727274⟩,
  ⟨3434343,3727237⟩,
  ⟨3434302,3727199⟩,
  ⟨3434260,3727162⟩,
  ⟨3434219,3727125⟩,
  ⟨3434177,3727088⟩,
  ⟨3434135,3727050⟩,
  ⟨3434094,3727013⟩,
  ⟨3434052,3726976⟩,
  ⟨3434010,3726938⟩,
  ⟨3433969,3726901⟩,
  ⟨3433927,3726864⟩,
  ⟨3433885,3726827⟩,
  ⟨3433844,3726789⟩
]

theorem screenA322300Block13504_13536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13504 screenA322300Boundary13536 screenA322300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13504 screenA322300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13536_13568 : List CellEndpoint := [
  ⟨3433802,3726752⟩,
  ⟨3433761,3726715⟩,
  ⟨3433719,3726678⟩,
  ⟨3433677,3726640⟩,
  ⟨3433636,3726603⟩,
  ⟨3433594,3726566⟩,
  ⟨3433553,3726529⟩,
  ⟨3433511,3726491⟩,
  ⟨3433469,3726454⟩,
  ⟨3433428,3726417⟩,
  ⟨3433386,3726380⟩,
  ⟨3433345,3726342⟩,
  ⟨3433303,3726305⟩,
  ⟨3433261,3726268⟩,
  ⟨3433220,3726231⟩,
  ⟨3433178,3726194⟩,
  ⟨3433137,3726156⟩,
  ⟨3433095,3726119⟩,
  ⟨3433053,3726082⟩,
  ⟨3433012,3726045⟩,
  ⟨3432970,3726007⟩,
  ⟨3432929,3725970⟩,
  ⟨3432887,3725933⟩,
  ⟨3432846,3725896⟩,
  ⟨3432804,3725859⟩,
  ⟨3432762,3725821⟩,
  ⟨3432721,3725784⟩,
  ⟨3432679,3725747⟩,
  ⟨3432638,3725710⟩,
  ⟨3432596,3725673⟩,
  ⟨3432555,3725636⟩,
  ⟨3432513,3725598⟩
]

theorem screenA322300Block13536_13568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13536 screenA322300Boundary13568 screenA322300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13536 screenA322300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13568_13600 : List CellEndpoint := [
  ⟨3432472,3725561⟩,
  ⟨3432430,3725524⟩,
  ⟨3432388,3725487⟩,
  ⟨3432347,3725450⟩,
  ⟨3432305,3725412⟩,
  ⟨3432264,3725375⟩,
  ⟨3432222,3725338⟩,
  ⟨3432181,3725301⟩,
  ⟨3432139,3725264⟩,
  ⟨3432098,3725227⟩,
  ⟨3432056,3725189⟩,
  ⟨3432015,3725152⟩,
  ⟨3431973,3725115⟩,
  ⟨3431932,3725078⟩,
  ⟨3431890,3725041⟩,
  ⟨3431849,3725004⟩,
  ⟨3431807,3724967⟩,
  ⟨3431766,3724929⟩,
  ⟨3431724,3724892⟩,
  ⟨3431683,3724855⟩,
  ⟨3431641,3724818⟩,
  ⟨3431600,3724781⟩,
  ⟨3431558,3724744⟩,
  ⟨3431517,3724707⟩,
  ⟨3431475,3724670⟩,
  ⟨3431434,3724632⟩,
  ⟨3431392,3724595⟩,
  ⟨3431351,3724558⟩,
  ⟨3431309,3724521⟩,
  ⟨3431268,3724484⟩,
  ⟨3431226,3724447⟩,
  ⟨3431185,3724410⟩
]

theorem screenA322300Block13568_13600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13568 screenA322300Boundary13600 screenA322300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13568 screenA322300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13600_13632 : List CellEndpoint := [
  ⟨3431143,3724373⟩,
  ⟨3431102,3724336⟩,
  ⟨3431060,3724298⟩,
  ⟨3431019,3724261⟩,
  ⟨3430978,3724224⟩,
  ⟨3430936,3724187⟩,
  ⟨3430895,3724150⟩,
  ⟨3430853,3724113⟩,
  ⟨3430812,3724076⟩,
  ⟨3430770,3724039⟩,
  ⟨3430729,3724002⟩,
  ⟨3430687,3723965⟩,
  ⟨3430646,3723928⟩,
  ⟨3430605,3723891⟩,
  ⟨3430563,3723853⟩,
  ⟨3430522,3723816⟩,
  ⟨3430480,3723779⟩,
  ⟨3430439,3723742⟩,
  ⟨3430397,3723705⟩,
  ⟨3430356,3723668⟩,
  ⟨3430315,3723631⟩,
  ⟨3430273,3723594⟩,
  ⟨3430232,3723557⟩,
  ⟨3430190,3723520⟩,
  ⟨3430149,3723483⟩,
  ⟨3430107,3723446⟩,
  ⟨3430066,3723409⟩,
  ⟨3430025,3723372⟩,
  ⟨3429983,3723335⟩,
  ⟨3429942,3723298⟩,
  ⟨3429900,3723261⟩,
  ⟨3429859,3723224⟩
]

theorem screenA322300Block13600_13632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13600 screenA322300Boundary13632 screenA322300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13600 screenA322300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13632_13664 : List CellEndpoint := [
  ⟨3429818,3723187⟩,
  ⟨3429776,3723150⟩,
  ⟨3429735,3723113⟩,
  ⟨3429693,3723076⟩,
  ⟨3429652,3723038⟩,
  ⟨3429611,3723001⟩,
  ⟨3429569,3722964⟩,
  ⟨3429528,3722927⟩,
  ⟨3429487,3722890⟩,
  ⟨3429445,3722853⟩,
  ⟨3429404,3722816⟩,
  ⟨3429363,3722779⟩,
  ⟨3429321,3722742⟩,
  ⟨3429280,3722705⟩,
  ⟨3429238,3722668⟩,
  ⟨3429197,3722631⟩,
  ⟨3429156,3722594⟩,
  ⟨3429114,3722557⟩,
  ⟨3429073,3722520⟩,
  ⟨3429032,3722484⟩,
  ⟨3428990,3722447⟩,
  ⟨3428949,3722410⟩,
  ⟨3428908,3722373⟩,
  ⟨3428866,3722336⟩,
  ⟨3428825,3722299⟩,
  ⟨3428784,3722262⟩,
  ⟨3428742,3722225⟩,
  ⟨3428701,3722188⟩,
  ⟨3428660,3722151⟩,
  ⟨3428618,3722114⟩,
  ⟨3428577,3722077⟩,
  ⟨3428536,3722040⟩
]

theorem screenA322300Block13632_13664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13632 screenA322300Boundary13664 screenA322300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13632 screenA322300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13664_13696 : List CellEndpoint := [
  ⟨3428494,3722003⟩,
  ⟨3428453,3721966⟩,
  ⟨3428412,3721929⟩,
  ⟨3428371,3721892⟩,
  ⟨3428329,3721855⟩,
  ⟨3428288,3721818⟩,
  ⟨3428247,3721781⟩,
  ⟨3428205,3721744⟩,
  ⟨3428164,3721707⟩,
  ⟨3428123,3721671⟩,
  ⟨3428081,3721634⟩,
  ⟨3428040,3721597⟩,
  ⟨3427999,3721560⟩,
  ⟨3427957,3721523⟩,
  ⟨3427916,3721486⟩,
  ⟨3427875,3721449⟩,
  ⟨3427834,3721412⟩,
  ⟨3427792,3721375⟩,
  ⟨3427751,3721338⟩,
  ⟨3427710,3721301⟩,
  ⟨3427668,3721264⟩,
  ⟨3427627,3721228⟩,
  ⟨3427586,3721191⟩,
  ⟨3427545,3721154⟩,
  ⟨3427503,3721117⟩,
  ⟨3427462,3721080⟩,
  ⟨3427421,3721043⟩,
  ⟨3427380,3721006⟩,
  ⟨3427338,3720969⟩,
  ⟨3427297,3720932⟩,
  ⟨3427256,3720896⟩,
  ⟨3427215,3720859⟩
]

theorem screenA322300Block13664_13696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13664 screenA322300Boundary13696 screenA322300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13664 screenA322300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13696_13728 : List CellEndpoint := [
  ⟨3427173,3720822⟩,
  ⟨3427132,3720785⟩,
  ⟨3427091,3720748⟩,
  ⟨3427050,3720711⟩,
  ⟨3427008,3720674⟩,
  ⟨3426967,3720637⟩,
  ⟨3426926,3720601⟩,
  ⟨3426885,3720564⟩,
  ⟨3426843,3720527⟩,
  ⟨3426802,3720490⟩,
  ⟨3426761,3720453⟩,
  ⟨3426720,3720416⟩,
  ⟨3426679,3720379⟩,
  ⟨3426637,3720343⟩,
  ⟨3426596,3720306⟩,
  ⟨3426555,3720269⟩,
  ⟨3426514,3720232⟩,
  ⟨3426473,3720195⟩,
  ⟨3426431,3720158⟩,
  ⟨3426390,3720122⟩,
  ⟨3426349,3720085⟩,
  ⟨3426308,3720048⟩,
  ⟨3426267,3720011⟩,
  ⟨3426225,3719974⟩,
  ⟨3426184,3719937⟩,
  ⟨3426143,3719901⟩,
  ⟨3426102,3719864⟩,
  ⟨3426061,3719827⟩,
  ⟨3426019,3719790⟩,
  ⟨3425978,3719753⟩,
  ⟨3425937,3719717⟩,
  ⟨3425896,3719680⟩
]

theorem screenA322300Block13696_13728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13696 screenA322300Boundary13728 screenA322300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13696 screenA322300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13728_13760 : List CellEndpoint := [
  ⟨3425855,3719643⟩,
  ⟨3425814,3719606⟩,
  ⟨3425772,3719569⟩,
  ⟨3425731,3719533⟩,
  ⟨3425690,3719496⟩,
  ⟨3425649,3719459⟩,
  ⟨3425608,3719422⟩,
  ⟨3425567,3719385⟩,
  ⟨3425525,3719349⟩,
  ⟨3425484,3719312⟩,
  ⟨3425443,3719275⟩,
  ⟨3425402,3719238⟩,
  ⟨3425361,3719202⟩,
  ⟨3425320,3719165⟩,
  ⟨3425279,3719128⟩,
  ⟨3425237,3719091⟩,
  ⟨3425196,3719055⟩,
  ⟨3425155,3719018⟩,
  ⟨3425114,3718981⟩,
  ⟨3425073,3718944⟩,
  ⟨3425032,3718908⟩,
  ⟨3424991,3718871⟩,
  ⟨3424949,3718834⟩,
  ⟨3424908,3718797⟩,
  ⟨3424867,3718761⟩,
  ⟨3424826,3718724⟩,
  ⟨3424785,3718687⟩,
  ⟨3424744,3718650⟩,
  ⟨3424703,3718614⟩,
  ⟨3424662,3718577⟩,
  ⟨3424621,3718540⟩,
  ⟨3424579,3718503⟩
]

theorem screenA322300Block13728_13760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13728 screenA322300Boundary13760 screenA322300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13728 screenA322300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13760_13792 : List CellEndpoint := [
  ⟨3424538,3718467⟩,
  ⟨3424497,3718430⟩,
  ⟨3424456,3718393⟩,
  ⟨3424415,3718357⟩,
  ⟨3424374,3718320⟩,
  ⟨3424333,3718283⟩,
  ⟨3424292,3718246⟩,
  ⟨3424251,3718210⟩,
  ⟨3424210,3718173⟩,
  ⟨3424169,3718136⟩,
  ⟨3424128,3718100⟩,
  ⟨3424086,3718063⟩,
  ⟨3424045,3718026⟩,
  ⟨3424004,3717989⟩,
  ⟨3423963,3717953⟩,
  ⟨3423922,3717916⟩,
  ⟨3423881,3717879⟩,
  ⟨3423840,3717843⟩,
  ⟨3423799,3717806⟩,
  ⟨3423758,3717769⟩,
  ⟨3423717,3717733⟩,
  ⟨3423676,3717696⟩,
  ⟨3423635,3717659⟩,
  ⟨3423594,3717623⟩,
  ⟨3423553,3717586⟩,
  ⟨3423512,3717549⟩,
  ⟨3423471,3717513⟩,
  ⟨3423430,3717476⟩,
  ⟨3423389,3717439⟩,
  ⟨3423348,3717403⟩,
  ⟨3423307,3717366⟩,
  ⟨3423266,3717329⟩
]

theorem screenA322300Block13760_13792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13760 screenA322300Boundary13792 screenA322300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13760 screenA322300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13792_13824 : List CellEndpoint := [
  ⟨3423225,3717293⟩,
  ⟨3423184,3717256⟩,
  ⟨3423143,3717219⟩,
  ⟨3423101,3717183⟩,
  ⟨3423060,3717146⟩,
  ⟨3423019,3717110⟩,
  ⟨3422978,3717073⟩,
  ⟨3422937,3717036⟩,
  ⟨3422896,3717000⟩,
  ⟨3422855,3716963⟩,
  ⟨3422814,3716926⟩,
  ⟨3422773,3716890⟩,
  ⟨3422732,3716853⟩,
  ⟨3422691,3716816⟩,
  ⟨3422650,3716780⟩,
  ⟨3422609,3716743⟩,
  ⟨3422569,3716707⟩,
  ⟨3422528,3716670⟩,
  ⟨3422487,3716633⟩,
  ⟨3422446,3716597⟩,
  ⟨3422405,3716560⟩,
  ⟨3422364,3716524⟩,
  ⟨3422323,3716487⟩,
  ⟨3422282,3716450⟩,
  ⟨3422241,3716414⟩,
  ⟨3422200,3716377⟩,
  ⟨3422159,3716341⟩,
  ⟨3422118,3716304⟩,
  ⟨3422077,3716267⟩,
  ⟨3422036,3716231⟩,
  ⟨3421995,3716194⟩,
  ⟨3421954,3716158⟩
]

theorem screenA322300Block13792_13824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13792 screenA322300Boundary13824 screenA322300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13792 screenA322300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13312_13376 : List CellEndpoint := screenA322300Rows13312_13344++screenA322300Rows13344_13376
theorem screenA322300Block13312_13376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary13376 screenA322300Rows13312_13376 :=
  screenA322300Block13312_13344.append screenA322300Block13344_13376

def screenA322300Rows13376_13440 : List CellEndpoint := screenA322300Rows13376_13408++screenA322300Rows13408_13440
theorem screenA322300Block13376_13440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13376 screenA322300Boundary13440 screenA322300Rows13376_13440 :=
  screenA322300Block13376_13408.append screenA322300Block13408_13440

def screenA322300Rows13312_13440 : List CellEndpoint := screenA322300Rows13312_13376++screenA322300Rows13376_13440
theorem screenA322300Block13312_13440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary13440 screenA322300Rows13312_13440 :=
  screenA322300Block13312_13376.append screenA322300Block13376_13440

def screenA322300Rows13440_13504 : List CellEndpoint := screenA322300Rows13440_13472++screenA322300Rows13472_13504
theorem screenA322300Block13440_13504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13440 screenA322300Boundary13504 screenA322300Rows13440_13504 :=
  screenA322300Block13440_13472.append screenA322300Block13472_13504

def screenA322300Rows13504_13568 : List CellEndpoint := screenA322300Rows13504_13536++screenA322300Rows13536_13568
theorem screenA322300Block13504_13568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13504 screenA322300Boundary13568 screenA322300Rows13504_13568 :=
  screenA322300Block13504_13536.append screenA322300Block13536_13568

def screenA322300Rows13440_13568 : List CellEndpoint := screenA322300Rows13440_13504++screenA322300Rows13504_13568
theorem screenA322300Block13440_13568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13440 screenA322300Boundary13568 screenA322300Rows13440_13568 :=
  screenA322300Block13440_13504.append screenA322300Block13504_13568

def screenA322300Rows13312_13568 : List CellEndpoint := screenA322300Rows13312_13440++screenA322300Rows13440_13568
theorem screenA322300Block13312_13568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary13568 screenA322300Rows13312_13568 :=
  screenA322300Block13312_13440.append screenA322300Block13440_13568

def screenA322300Rows13568_13632 : List CellEndpoint := screenA322300Rows13568_13600++screenA322300Rows13600_13632
theorem screenA322300Block13568_13632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13568 screenA322300Boundary13632 screenA322300Rows13568_13632 :=
  screenA322300Block13568_13600.append screenA322300Block13600_13632

def screenA322300Rows13632_13696 : List CellEndpoint := screenA322300Rows13632_13664++screenA322300Rows13664_13696
theorem screenA322300Block13632_13696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13632 screenA322300Boundary13696 screenA322300Rows13632_13696 :=
  screenA322300Block13632_13664.append screenA322300Block13664_13696

def screenA322300Rows13568_13696 : List CellEndpoint := screenA322300Rows13568_13632++screenA322300Rows13632_13696
theorem screenA322300Block13568_13696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13568 screenA322300Boundary13696 screenA322300Rows13568_13696 :=
  screenA322300Block13568_13632.append screenA322300Block13632_13696

def screenA322300Rows13696_13760 : List CellEndpoint := screenA322300Rows13696_13728++screenA322300Rows13728_13760
theorem screenA322300Block13696_13760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13696 screenA322300Boundary13760 screenA322300Rows13696_13760 :=
  screenA322300Block13696_13728.append screenA322300Block13728_13760

def screenA322300Rows13760_13824 : List CellEndpoint := screenA322300Rows13760_13792++screenA322300Rows13792_13824
theorem screenA322300Block13760_13824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13760 screenA322300Boundary13824 screenA322300Rows13760_13824 :=
  screenA322300Block13760_13792.append screenA322300Block13792_13824

def screenA322300Rows13696_13824 : List CellEndpoint := screenA322300Rows13696_13760++screenA322300Rows13760_13824
theorem screenA322300Block13696_13824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13696 screenA322300Boundary13824 screenA322300Rows13696_13824 :=
  screenA322300Block13696_13760.append screenA322300Block13760_13824

def screenA322300Rows13568_13824 : List CellEndpoint := screenA322300Rows13568_13696++screenA322300Rows13696_13824
theorem screenA322300Block13568_13824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13568 screenA322300Boundary13824 screenA322300Rows13568_13824 :=
  screenA322300Block13568_13696.append screenA322300Block13696_13824

def screenA322300Rows13312_13824 : List CellEndpoint := screenA322300Rows13312_13568++screenA322300Rows13568_13824
theorem screenA322300Block13312_13824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary13824 screenA322300Rows13312_13824 :=
  screenA322300Block13312_13568.append screenA322300Block13568_13824

end V8.RealModel.ScreenGrid
