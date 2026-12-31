import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows06144_06176 : List CellEndpoint := [
  ⟨3627645,3902422⟩,
  ⟨3627561,3902343⟩,
  ⟨3627476,3902264⟩,
  ⟨3627392,3902185⟩,
  ⟨3627308,3902107⟩,
  ⟨3627224,3902028⟩,
  ⟨3627140,3901949⟩,
  ⟨3627055,3901871⟩,
  ⟨3626971,3901792⟩,
  ⟨3626887,3901713⟩,
  ⟨3626803,3901635⟩,
  ⟨3626719,3901556⟩,
  ⟨3626635,3901477⟩,
  ⟨3626551,3901399⟩,
  ⟨3626467,3901320⟩,
  ⟨3626382,3901241⟩,
  ⟨3626298,3901163⟩,
  ⟨3626214,3901084⟩,
  ⟨3626130,3901006⟩,
  ⟨3626046,3900927⟩,
  ⟨3625962,3900849⟩,
  ⟨3625878,3900770⟩,
  ⟨3625794,3900691⟩,
  ⟨3625710,3900613⟩,
  ⟨3625626,3900534⟩,
  ⟨3625542,3900456⟩,
  ⟨3625458,3900377⟩,
  ⟨3625374,3900299⟩,
  ⟨3625290,3900221⟩,
  ⟨3625206,3900142⟩,
  ⟨3625123,3900064⟩,
  ⟨3625039,3899985⟩
]

theorem screenA142000Block06144_06176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary06176 screenA142000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6144 screenA142000Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06176_06208 : List CellEndpoint := [
  ⟨3624955,3899907⟩,
  ⟨3624871,3899828⟩,
  ⟨3624787,3899750⟩,
  ⟨3624703,3899672⟩,
  ⟨3624619,3899593⟩,
  ⟨3624536,3899515⟩,
  ⟨3624452,3899437⟩,
  ⟨3624368,3899358⟩,
  ⟨3624284,3899280⟩,
  ⟨3624200,3899202⟩,
  ⟨3624117,3899123⟩,
  ⟨3624033,3899045⟩,
  ⟨3623949,3898967⟩,
  ⟨3623865,3898889⟩,
  ⟨3623782,3898810⟩,
  ⟨3623698,3898732⟩,
  ⟨3623614,3898654⟩,
  ⟨3623531,3898576⟩,
  ⟨3623447,3898497⟩,
  ⟨3623363,3898419⟩,
  ⟨3623280,3898341⟩,
  ⟨3623196,3898263⟩,
  ⟨3623112,3898185⟩,
  ⟨3623029,3898107⟩,
  ⟨3622945,3898028⟩,
  ⟨3622861,3897950⟩,
  ⟨3622778,3897872⟩,
  ⟨3622694,3897794⟩,
  ⟨3622611,3897716⟩,
  ⟨3622527,3897638⟩,
  ⟨3622444,3897560⟩,
  ⟨3622360,3897482⟩
]

theorem screenA142000Block06176_06208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06176 screenA142000Boundary06208 screenA142000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6176 screenA142000Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06208_06240 : List CellEndpoint := [
  ⟨3622277,3897404⟩,
  ⟨3622193,3897326⟩,
  ⟨3622110,3897248⟩,
  ⟨3622026,3897170⟩,
  ⟨3621943,3897092⟩,
  ⟨3621859,3897014⟩,
  ⟨3621776,3896936⟩,
  ⟨3621692,3896858⟩,
  ⟨3621609,3896780⟩,
  ⟨3621525,3896702⟩,
  ⟨3621442,3896624⟩,
  ⟨3621359,3896546⟩,
  ⟨3621275,3896468⟩,
  ⟨3621192,3896390⟩,
  ⟨3621109,3896312⟩,
  ⟨3621025,3896234⟩,
  ⟨3620942,3896156⟩,
  ⟨3620859,3896078⟩,
  ⟨3620775,3896001⟩,
  ⟨3620692,3895923⟩,
  ⟨3620609,3895845⟩,
  ⟨3620525,3895767⟩,
  ⟨3620442,3895689⟩,
  ⟨3620359,3895612⟩,
  ⟨3620276,3895534⟩,
  ⟨3620192,3895456⟩,
  ⟨3620109,3895378⟩,
  ⟨3620026,3895300⟩,
  ⟨3619943,3895223⟩,
  ⟨3619860,3895145⟩,
  ⟨3619776,3895067⟩,
  ⟨3619693,3894990⟩
]

theorem screenA142000Block06208_06240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06208 screenA142000Boundary06240 screenA142000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6208 screenA142000Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06240_06272 : List CellEndpoint := [
  ⟨3619610,3894912⟩,
  ⟨3619527,3894834⟩,
  ⟨3619444,3894757⟩,
  ⟨3619361,3894679⟩,
  ⟨3619278,3894601⟩,
  ⟨3619195,3894524⟩,
  ⟨3619112,3894446⟩,
  ⟨3619028,3894368⟩,
  ⟨3618945,3894291⟩,
  ⟨3618862,3894213⟩,
  ⟨3618779,3894136⟩,
  ⟨3618696,3894058⟩,
  ⟨3618613,3893980⟩,
  ⟨3618530,3893903⟩,
  ⟨3618447,3893825⟩,
  ⟨3618364,3893748⟩,
  ⟨3618281,3893670⟩,
  ⟨3618198,3893593⟩,
  ⟨3618116,3893515⟩,
  ⟨3618033,3893438⟩,
  ⟨3617950,3893360⟩,
  ⟨3617867,3893283⟩,
  ⟨3617784,3893205⟩,
  ⟨3617701,3893128⟩,
  ⟨3617618,3893050⟩,
  ⟨3617535,3892973⟩,
  ⟨3617452,3892896⟩,
  ⟨3617370,3892818⟩,
  ⟨3617287,3892741⟩,
  ⟨3617204,3892664⟩,
  ⟨3617121,3892586⟩,
  ⟨3617038,3892509⟩
]

theorem screenA142000Block06240_06272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06240 screenA142000Boundary06272 screenA142000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6240 screenA142000Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06272_06304 : List CellEndpoint := [
  ⟨3616956,3892431⟩,
  ⟨3616873,3892354⟩,
  ⟨3616790,3892277⟩,
  ⟨3616707,3892199⟩,
  ⟨3616625,3892122⟩,
  ⟨3616542,3892045⟩,
  ⟨3616459,3891968⟩,
  ⟨3616376,3891890⟩,
  ⟨3616294,3891813⟩,
  ⟨3616211,3891736⟩,
  ⟨3616128,3891659⟩,
  ⟨3616046,3891581⟩,
  ⟨3615963,3891504⟩,
  ⟨3615880,3891427⟩,
  ⟨3615798,3891350⟩,
  ⟨3615715,3891273⟩,
  ⟨3615633,3891195⟩,
  ⟨3615550,3891118⟩,
  ⟨3615467,3891041⟩,
  ⟨3615385,3890964⟩,
  ⟨3615302,3890887⟩,
  ⟨3615220,3890810⟩,
  ⟨3615137,3890733⟩,
  ⟨3615055,3890656⟩,
  ⟨3614972,3890578⟩,
  ⟨3614890,3890501⟩,
  ⟨3614807,3890424⟩,
  ⟨3614725,3890347⟩,
  ⟨3614642,3890270⟩,
  ⟨3614560,3890193⟩,
  ⟨3614477,3890116⟩,
  ⟨3614395,3890039⟩
]

theorem screenA142000Block06272_06304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06272 screenA142000Boundary06304 screenA142000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6272 screenA142000Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06304_06336 : List CellEndpoint := [
  ⟨3614312,3889962⟩,
  ⟨3614230,3889885⟩,
  ⟨3614148,3889808⟩,
  ⟨3614065,3889731⟩,
  ⟨3613983,3889654⟩,
  ⟨3613901,3889577⟩,
  ⟨3613818,3889500⟩,
  ⟨3613736,3889424⟩,
  ⟨3613654,3889347⟩,
  ⟨3613571,3889270⟩,
  ⟨3613489,3889193⟩,
  ⟨3613407,3889116⟩,
  ⟨3613324,3889039⟩,
  ⟨3613242,3888962⟩,
  ⟨3613160,3888885⟩,
  ⟨3613078,3888809⟩,
  ⟨3612995,3888732⟩,
  ⟨3612913,3888655⟩,
  ⟨3612831,3888578⟩,
  ⟨3612749,3888501⟩,
  ⟨3612666,3888425⟩,
  ⟨3612584,3888348⟩,
  ⟨3612502,3888271⟩,
  ⟨3612420,3888194⟩,
  ⟨3612338,3888118⟩,
  ⟨3612256,3888041⟩,
  ⟨3612173,3887964⟩,
  ⟨3612091,3887887⟩,
  ⟨3612009,3887811⟩,
  ⟨3611927,3887734⟩,
  ⟨3611845,3887657⟩,
  ⟨3611763,3887581⟩
]

theorem screenA142000Block06304_06336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06304 screenA142000Boundary06336 screenA142000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6304 screenA142000Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06336_06368 : List CellEndpoint := [
  ⟨3611681,3887504⟩,
  ⟨3611599,3887427⟩,
  ⟨3611517,3887351⟩,
  ⟨3611435,3887274⟩,
  ⟨3611353,3887198⟩,
  ⟨3611271,3887121⟩,
  ⟨3611189,3887044⟩,
  ⟨3611107,3886968⟩,
  ⟨3611025,3886891⟩,
  ⟨3610943,3886815⟩,
  ⟨3610861,3886738⟩,
  ⟨3610779,3886662⟩,
  ⟨3610697,3886585⟩,
  ⟨3610615,3886509⟩,
  ⟨3610533,3886432⟩,
  ⟨3610451,3886356⟩,
  ⟨3610369,3886279⟩,
  ⟨3610288,3886203⟩,
  ⟨3610206,3886126⟩,
  ⟨3610124,3886050⟩,
  ⟨3610042,3885973⟩,
  ⟨3609960,3885897⟩,
  ⟨3609878,3885821⟩,
  ⟨3609797,3885744⟩,
  ⟨3609715,3885668⟩,
  ⟨3609633,3885591⟩,
  ⟨3609551,3885515⟩,
  ⟨3609469,3885439⟩,
  ⟨3609388,3885362⟩,
  ⟨3609306,3885286⟩,
  ⟨3609224,3885210⟩,
  ⟨3609142,3885133⟩
]

theorem screenA142000Block06336_06368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06336 screenA142000Boundary06368 screenA142000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6336 screenA142000Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06368_06400 : List CellEndpoint := [
  ⟨3609061,3885057⟩,
  ⟨3608979,3884981⟩,
  ⟨3608897,3884904⟩,
  ⟨3608816,3884828⟩,
  ⟨3608734,3884752⟩,
  ⟨3608652,3884676⟩,
  ⟨3608571,3884599⟩,
  ⟨3608489,3884523⟩,
  ⟨3608407,3884447⟩,
  ⟨3608326,3884371⟩,
  ⟨3608244,3884294⟩,
  ⟨3608163,3884218⟩,
  ⟨3608081,3884142⟩,
  ⟨3608000,3884066⟩,
  ⟨3607918,3883990⟩,
  ⟨3607836,3883914⟩,
  ⟨3607755,3883837⟩,
  ⟨3607673,3883761⟩,
  ⟨3607592,3883685⟩,
  ⟨3607510,3883609⟩,
  ⟨3607429,3883533⟩,
  ⟨3607347,3883457⟩,
  ⟨3607266,3883381⟩,
  ⟨3607184,3883305⟩,
  ⟨3607103,3883229⟩,
  ⟨3607021,3883153⟩,
  ⟨3606940,3883077⟩,
  ⟨3606859,3883001⟩,
  ⟨3606777,3882925⟩,
  ⟨3606696,3882849⟩,
  ⟨3606614,3882773⟩,
  ⟨3606533,3882697⟩
]

theorem screenA142000Block06368_06400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06368 screenA142000Boundary06400 screenA142000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6368 screenA142000Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06400_06432 : List CellEndpoint := [
  ⟨3606452,3882621⟩,
  ⟨3606370,3882545⟩,
  ⟨3606289,3882469⟩,
  ⟨3606208,3882393⟩,
  ⟨3606126,3882317⟩,
  ⟨3606045,3882241⟩,
  ⟨3605964,3882165⟩,
  ⟨3605883,3882089⟩,
  ⟨3605801,3882013⟩,
  ⟨3605720,3881937⟩,
  ⟨3605639,3881862⟩,
  ⟨3605557,3881786⟩,
  ⟨3605476,3881710⟩,
  ⟨3605395,3881634⟩,
  ⟨3605314,3881558⟩,
  ⟨3605233,3881482⟩,
  ⟨3605151,3881407⟩,
  ⟨3605070,3881331⟩,
  ⟨3604989,3881255⟩,
  ⟨3604908,3881179⟩,
  ⟨3604827,3881104⟩,
  ⟨3604746,3881028⟩,
  ⟨3604665,3880952⟩,
  ⟨3604583,3880876⟩,
  ⟨3604502,3880801⟩,
  ⟨3604421,3880725⟩,
  ⟨3604340,3880649⟩,
  ⟨3604259,3880574⟩,
  ⟨3604178,3880498⟩,
  ⟨3604097,3880422⟩,
  ⟨3604016,3880347⟩,
  ⟨3603935,3880271⟩
]

theorem screenA142000Block06400_06432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06400 screenA142000Boundary06432 screenA142000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6400 screenA142000Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06432_06464 : List CellEndpoint := [
  ⟨3603854,3880195⟩,
  ⟨3603773,3880120⟩,
  ⟨3603692,3880044⟩,
  ⟨3603611,3879968⟩,
  ⟨3603530,3879893⟩,
  ⟨3603449,3879817⟩,
  ⟨3603368,3879742⟩,
  ⟨3603287,3879666⟩,
  ⟨3603206,3879591⟩,
  ⟨3603125,3879515⟩,
  ⟨3603044,3879440⟩,
  ⟨3602964,3879364⟩,
  ⟨3602883,3879288⟩,
  ⟨3602802,3879213⟩,
  ⟨3602721,3879138⟩,
  ⟨3602640,3879062⟩,
  ⟨3602559,3878987⟩,
  ⟨3602478,3878911⟩,
  ⟨3602398,3878836⟩,
  ⟨3602317,3878760⟩,
  ⟨3602236,3878685⟩,
  ⟨3602155,3878609⟩,
  ⟨3602074,3878534⟩,
  ⟨3601994,3878459⟩,
  ⟨3601913,3878383⟩,
  ⟨3601832,3878308⟩,
  ⟨3601751,3878232⟩,
  ⟨3601671,3878157⟩,
  ⟨3601590,3878082⟩,
  ⟨3601509,3878006⟩,
  ⟨3601429,3877931⟩,
  ⟨3601348,3877856⟩
]

theorem screenA142000Block06432_06464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06432 screenA142000Boundary06464 screenA142000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6432 screenA142000Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06464_06496 : List CellEndpoint := [
  ⟨3601267,3877781⟩,
  ⟨3601187,3877705⟩,
  ⟨3601106,3877630⟩,
  ⟨3601025,3877555⟩,
  ⟨3600945,3877479⟩,
  ⟨3600864,3877404⟩,
  ⟨3600783,3877329⟩,
  ⟨3600703,3877254⟩,
  ⟨3600622,3877178⟩,
  ⟨3600542,3877103⟩,
  ⟨3600461,3877028⟩,
  ⟨3600381,3876953⟩,
  ⟨3600300,3876878⟩,
  ⟨3600220,3876803⟩,
  ⟨3600139,3876727⟩,
  ⟨3600058,3876652⟩,
  ⟨3599978,3876577⟩,
  ⟨3599897,3876502⟩,
  ⟨3599817,3876427⟩,
  ⟨3599736,3876352⟩,
  ⟨3599656,3876277⟩,
  ⟨3599576,3876202⟩,
  ⟨3599495,3876127⟩,
  ⟨3599415,3876051⟩,
  ⟨3599334,3875976⟩,
  ⟨3599254,3875901⟩,
  ⟨3599173,3875826⟩,
  ⟨3599093,3875751⟩,
  ⟨3599013,3875676⟩,
  ⟨3598932,3875601⟩,
  ⟨3598852,3875526⟩,
  ⟨3598772,3875451⟩
]

theorem screenA142000Block06464_06496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06464 screenA142000Boundary06496 screenA142000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6464 screenA142000Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06496_06528 : List CellEndpoint := [
  ⟨3598691,3875376⟩,
  ⟨3598611,3875301⟩,
  ⟨3598531,3875226⟩,
  ⟨3598450,3875151⟩,
  ⟨3598370,3875077⟩,
  ⟨3598290,3875002⟩,
  ⟨3598210,3874927⟩,
  ⟨3598129,3874852⟩,
  ⟨3598049,3874777⟩,
  ⟨3597969,3874702⟩,
  ⟨3597889,3874627⟩,
  ⟨3597808,3874552⟩,
  ⟨3597728,3874477⟩,
  ⟨3597648,3874403⟩,
  ⟨3597568,3874328⟩,
  ⟨3597488,3874253⟩,
  ⟨3597407,3874178⟩,
  ⟨3597327,3874103⟩,
  ⟨3597247,3874029⟩,
  ⟨3597167,3873954⟩,
  ⟨3597087,3873879⟩,
  ⟨3597007,3873804⟩,
  ⟨3596927,3873730⟩,
  ⟨3596847,3873655⟩,
  ⟨3596766,3873580⟩,
  ⟨3596686,3873505⟩,
  ⟨3596606,3873431⟩,
  ⟨3596526,3873356⟩,
  ⟨3596446,3873281⟩,
  ⟨3596366,3873207⟩,
  ⟨3596286,3873132⟩,
  ⟨3596206,3873057⟩
]

theorem screenA142000Block06496_06528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06496 screenA142000Boundary06528 screenA142000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6496 screenA142000Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06528_06560 : List CellEndpoint := [
  ⟨3596126,3872983⟩,
  ⟨3596046,3872908⟩,
  ⟨3595966,3872833⟩,
  ⟨3595886,3872759⟩,
  ⟨3595806,3872684⟩,
  ⟨3595726,3872610⟩,
  ⟨3595647,3872535⟩,
  ⟨3595567,3872460⟩,
  ⟨3595487,3872386⟩,
  ⟨3595407,3872311⟩,
  ⟨3595327,3872237⟩,
  ⟨3595247,3872162⟩,
  ⟨3595167,3872088⟩,
  ⟨3595087,3872013⟩,
  ⟨3595007,3871939⟩,
  ⟨3594928,3871864⟩,
  ⟨3594848,3871790⟩,
  ⟨3594768,3871715⟩,
  ⟨3594688,3871641⟩,
  ⟨3594608,3871566⟩,
  ⟨3594529,3871492⟩,
  ⟨3594449,3871417⟩,
  ⟨3594369,3871343⟩,
  ⟨3594289,3871269⟩,
  ⟨3594210,3871194⟩,
  ⟨3594130,3871120⟩,
  ⟨3594050,3871045⟩,
  ⟨3593970,3870971⟩,
  ⟨3593891,3870897⟩,
  ⟨3593811,3870822⟩,
  ⟨3593731,3870748⟩,
  ⟨3593652,3870674⟩
]

theorem screenA142000Block06528_06560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06528 screenA142000Boundary06560 screenA142000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6528 screenA142000Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06560_06592 : List CellEndpoint := [
  ⟨3593572,3870599⟩,
  ⟨3593492,3870525⟩,
  ⟨3593413,3870451⟩,
  ⟨3593333,3870376⟩,
  ⟨3593254,3870302⟩,
  ⟨3593174,3870228⟩,
  ⟨3593094,3870154⟩,
  ⟨3593015,3870079⟩,
  ⟨3592935,3870005⟩,
  ⟨3592856,3869931⟩,
  ⟨3592776,3869857⟩,
  ⟨3592697,3869782⟩,
  ⟨3592617,3869708⟩,
  ⟨3592537,3869634⟩,
  ⟨3592458,3869560⟩,
  ⟨3592378,3869486⟩,
  ⟨3592299,3869412⟩,
  ⟨3592219,3869337⟩,
  ⟨3592140,3869263⟩,
  ⟨3592060,3869189⟩,
  ⟨3591981,3869115⟩,
  ⟨3591902,3869041⟩,
  ⟨3591822,3868967⟩,
  ⟨3591743,3868893⟩,
  ⟨3591663,3868819⟩,
  ⟨3591584,3868745⟩,
  ⟨3591504,3868670⟩,
  ⟨3591425,3868596⟩,
  ⟨3591346,3868522⟩,
  ⟨3591266,3868448⟩,
  ⟨3591187,3868374⟩,
  ⟨3591108,3868300⟩
]

theorem screenA142000Block06560_06592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06560 screenA142000Boundary06592 screenA142000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6560 screenA142000Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06592_06624 : List CellEndpoint := [
  ⟨3591028,3868226⟩,
  ⟨3590949,3868152⟩,
  ⟨3590870,3868078⟩,
  ⟨3590790,3868004⟩,
  ⟨3590711,3867930⟩,
  ⟨3590632,3867856⟩,
  ⟨3590553,3867783⟩,
  ⟨3590473,3867709⟩,
  ⟨3590394,3867635⟩,
  ⟨3590315,3867561⟩,
  ⟨3590236,3867487⟩,
  ⟨3590156,3867413⟩,
  ⟨3590077,3867339⟩,
  ⟨3589998,3867265⟩,
  ⟨3589919,3867191⟩,
  ⟨3589840,3867117⟩,
  ⟨3589760,3867044⟩,
  ⟨3589681,3866970⟩,
  ⟨3589602,3866896⟩,
  ⟨3589523,3866822⟩,
  ⟨3589444,3866748⟩,
  ⟨3589365,3866675⟩,
  ⟨3589286,3866601⟩,
  ⟨3589206,3866527⟩,
  ⟨3589127,3866453⟩,
  ⟨3589048,3866379⟩,
  ⟨3588969,3866306⟩,
  ⟨3588890,3866232⟩,
  ⟨3588811,3866158⟩,
  ⟨3588732,3866085⟩,
  ⟨3588653,3866011⟩,
  ⟨3588574,3865937⟩
]

theorem screenA142000Block06592_06624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06592 screenA142000Boundary06624 screenA142000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6592 screenA142000Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06624_06656 : List CellEndpoint := [
  ⟨3588495,3865863⟩,
  ⟨3588416,3865790⟩,
  ⟨3588337,3865716⟩,
  ⟨3588258,3865642⟩,
  ⟨3588179,3865569⟩,
  ⟨3588100,3865495⟩,
  ⟨3588021,3865422⟩,
  ⟨3587942,3865348⟩,
  ⟨3587863,3865274⟩,
  ⟨3587784,3865201⟩,
  ⟨3587706,3865127⟩,
  ⟨3587627,3865054⟩,
  ⟨3587548,3864980⟩,
  ⟨3587469,3864906⟩,
  ⟨3587390,3864833⟩,
  ⟨3587311,3864759⟩,
  ⟨3587232,3864686⟩,
  ⟨3587154,3864612⟩,
  ⟨3587075,3864539⟩,
  ⟨3586996,3864465⟩,
  ⟨3586917,3864392⟩,
  ⟨3586838,3864318⟩,
  ⟨3586760,3864245⟩,
  ⟨3586681,3864171⟩,
  ⟨3586602,3864098⟩,
  ⟨3586523,3864025⟩,
  ⟨3586445,3863951⟩,
  ⟨3586366,3863878⟩,
  ⟨3586287,3863804⟩,
  ⟨3586208,3863731⟩,
  ⟨3586130,3863658⟩,
  ⟨3586051,3863584⟩
]

theorem screenA142000Block06624_06656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06624 screenA142000Boundary06656 screenA142000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6624 screenA142000Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06144_06208 : List CellEndpoint := screenA142000Rows06144_06176++screenA142000Rows06176_06208
theorem screenA142000Block06144_06208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary06208 screenA142000Rows06144_06208 :=
  screenA142000Block06144_06176.append screenA142000Block06176_06208

def screenA142000Rows06208_06272 : List CellEndpoint := screenA142000Rows06208_06240++screenA142000Rows06240_06272
theorem screenA142000Block06208_06272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06208 screenA142000Boundary06272 screenA142000Rows06208_06272 :=
  screenA142000Block06208_06240.append screenA142000Block06240_06272

def screenA142000Rows06144_06272 : List CellEndpoint := screenA142000Rows06144_06208++screenA142000Rows06208_06272
theorem screenA142000Block06144_06272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary06272 screenA142000Rows06144_06272 :=
  screenA142000Block06144_06208.append screenA142000Block06208_06272

def screenA142000Rows06272_06336 : List CellEndpoint := screenA142000Rows06272_06304++screenA142000Rows06304_06336
theorem screenA142000Block06272_06336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06272 screenA142000Boundary06336 screenA142000Rows06272_06336 :=
  screenA142000Block06272_06304.append screenA142000Block06304_06336

def screenA142000Rows06336_06400 : List CellEndpoint := screenA142000Rows06336_06368++screenA142000Rows06368_06400
theorem screenA142000Block06336_06400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06336 screenA142000Boundary06400 screenA142000Rows06336_06400 :=
  screenA142000Block06336_06368.append screenA142000Block06368_06400

def screenA142000Rows06272_06400 : List CellEndpoint := screenA142000Rows06272_06336++screenA142000Rows06336_06400
theorem screenA142000Block06272_06400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06272 screenA142000Boundary06400 screenA142000Rows06272_06400 :=
  screenA142000Block06272_06336.append screenA142000Block06336_06400

def screenA142000Rows06144_06400 : List CellEndpoint := screenA142000Rows06144_06272++screenA142000Rows06272_06400
theorem screenA142000Block06144_06400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary06400 screenA142000Rows06144_06400 :=
  screenA142000Block06144_06272.append screenA142000Block06272_06400

def screenA142000Rows06400_06464 : List CellEndpoint := screenA142000Rows06400_06432++screenA142000Rows06432_06464
theorem screenA142000Block06400_06464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06400 screenA142000Boundary06464 screenA142000Rows06400_06464 :=
  screenA142000Block06400_06432.append screenA142000Block06432_06464

def screenA142000Rows06464_06528 : List CellEndpoint := screenA142000Rows06464_06496++screenA142000Rows06496_06528
theorem screenA142000Block06464_06528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06464 screenA142000Boundary06528 screenA142000Rows06464_06528 :=
  screenA142000Block06464_06496.append screenA142000Block06496_06528

def screenA142000Rows06400_06528 : List CellEndpoint := screenA142000Rows06400_06464++screenA142000Rows06464_06528
theorem screenA142000Block06400_06528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06400 screenA142000Boundary06528 screenA142000Rows06400_06528 :=
  screenA142000Block06400_06464.append screenA142000Block06464_06528

def screenA142000Rows06528_06592 : List CellEndpoint := screenA142000Rows06528_06560++screenA142000Rows06560_06592
theorem screenA142000Block06528_06592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06528 screenA142000Boundary06592 screenA142000Rows06528_06592 :=
  screenA142000Block06528_06560.append screenA142000Block06560_06592

def screenA142000Rows06592_06656 : List CellEndpoint := screenA142000Rows06592_06624++screenA142000Rows06624_06656
theorem screenA142000Block06592_06656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06592 screenA142000Boundary06656 screenA142000Rows06592_06656 :=
  screenA142000Block06592_06624.append screenA142000Block06624_06656

def screenA142000Rows06528_06656 : List CellEndpoint := screenA142000Rows06528_06592++screenA142000Rows06592_06656
theorem screenA142000Block06528_06656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06528 screenA142000Boundary06656 screenA142000Rows06528_06656 :=
  screenA142000Block06528_06592.append screenA142000Block06592_06656

def screenA142000Rows06400_06656 : List CellEndpoint := screenA142000Rows06400_06528++screenA142000Rows06528_06656
theorem screenA142000Block06400_06656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06400 screenA142000Boundary06656 screenA142000Rows06400_06656 :=
  screenA142000Block06400_06528.append screenA142000Block06528_06656

def screenA142000Rows06144_06656 : List CellEndpoint := screenA142000Rows06144_06400++screenA142000Rows06400_06656
theorem screenA142000Block06144_06656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary06656 screenA142000Rows06144_06656 :=
  screenA142000Block06144_06400.append screenA142000Block06400_06656

end V8.RealModel.ScreenGrid
