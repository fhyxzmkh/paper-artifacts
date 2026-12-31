import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows13312_13344 : List CellEndpoint := [
  ⟨3598148,3879488⟩,
  ⟨3598107,3879452⟩,
  ⟨3598067,3879415⟩,
  ⟨3598026,3879379⟩,
  ⟨3597986,3879342⟩,
  ⟨3597945,3879306⟩,
  ⟨3597905,3879269⟩,
  ⟨3597864,3879233⟩,
  ⟨3597824,3879196⟩,
  ⟨3597783,3879160⟩,
  ⟨3597743,3879123⟩,
  ⟨3597702,3879087⟩,
  ⟨3597662,3879050⟩,
  ⟨3597621,3879013⟩,
  ⟨3597581,3878977⟩,
  ⟨3597540,3878940⟩,
  ⟨3597500,3878904⟩,
  ⟨3597459,3878867⟩,
  ⟨3597419,3878831⟩,
  ⟨3597378,3878794⟩,
  ⟨3597338,3878758⟩,
  ⟨3597298,3878721⟩,
  ⟨3597257,3878685⟩,
  ⟨3597217,3878648⟩,
  ⟨3597176,3878612⟩,
  ⟨3597136,3878575⟩,
  ⟨3597095,3878539⟩,
  ⟨3597055,3878502⟩,
  ⟨3597014,3878466⟩,
  ⟨3596974,3878430⟩,
  ⟨3596933,3878393⟩,
  ⟨3596893,3878357⟩
]

theorem screenB558500Block13312_13344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary13344 screenB558500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13312 screenB558500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13344_13376 : List CellEndpoint := [
  ⟨3596853,3878320⟩,
  ⟨3596812,3878284⟩,
  ⟨3596772,3878247⟩,
  ⟨3596731,3878211⟩,
  ⟨3596691,3878174⟩,
  ⟨3596650,3878138⟩,
  ⟨3596610,3878101⟩,
  ⟨3596570,3878065⟩,
  ⟨3596529,3878028⟩,
  ⟨3596489,3877992⟩,
  ⟨3596448,3877956⟩,
  ⟨3596408,3877919⟩,
  ⟨3596367,3877883⟩,
  ⟨3596327,3877846⟩,
  ⟨3596287,3877810⟩,
  ⟨3596246,3877773⟩,
  ⟨3596206,3877737⟩,
  ⟨3596165,3877700⟩,
  ⟨3596125,3877664⟩,
  ⟨3596085,3877628⟩,
  ⟨3596044,3877591⟩,
  ⟨3596004,3877555⟩,
  ⟨3595963,3877518⟩,
  ⟨3595923,3877482⟩,
  ⟨3595883,3877446⟩,
  ⟨3595842,3877409⟩,
  ⟨3595802,3877373⟩,
  ⟨3595762,3877336⟩,
  ⟨3595721,3877300⟩,
  ⟨3595681,3877264⟩,
  ⟨3595640,3877227⟩,
  ⟨3595600,3877191⟩
]

theorem screenB558500Block13344_13376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13344 screenB558500Boundary13376 screenB558500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13344 screenB558500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13376_13408 : List CellEndpoint := [
  ⟨3595560,3877154⟩,
  ⟨3595519,3877118⟩,
  ⟨3595479,3877082⟩,
  ⟨3595439,3877045⟩,
  ⟨3595398,3877009⟩,
  ⟨3595358,3876972⟩,
  ⟨3595318,3876936⟩,
  ⟨3595277,3876900⟩,
  ⟨3595237,3876863⟩,
  ⟨3595197,3876827⟩,
  ⟨3595156,3876791⟩,
  ⟨3595116,3876754⟩,
  ⟨3595076,3876718⟩,
  ⟨3595035,3876681⟩,
  ⟨3594995,3876645⟩,
  ⟨3594955,3876609⟩,
  ⟨3594914,3876572⟩,
  ⟨3594874,3876536⟩,
  ⟨3594834,3876500⟩,
  ⟨3594793,3876463⟩,
  ⟨3594753,3876427⟩,
  ⟨3594713,3876391⟩,
  ⟨3594672,3876354⟩,
  ⟨3594632,3876318⟩,
  ⟨3594592,3876282⟩,
  ⟨3594551,3876245⟩,
  ⟨3594511,3876209⟩,
  ⟨3594471,3876173⟩,
  ⟨3594430,3876136⟩,
  ⟨3594390,3876100⟩,
  ⟨3594350,3876064⟩,
  ⟨3594310,3876027⟩
]

theorem screenB558500Block13376_13408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13376 screenB558500Boundary13408 screenB558500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13376 screenB558500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13408_13440 : List CellEndpoint := [
  ⟨3594269,3875991⟩,
  ⟨3594229,3875955⟩,
  ⟨3594189,3875918⟩,
  ⟨3594148,3875882⟩,
  ⟨3594108,3875846⟩,
  ⟨3594068,3875809⟩,
  ⟨3594028,3875773⟩,
  ⟨3593987,3875737⟩,
  ⟨3593947,3875701⟩,
  ⟨3593907,3875664⟩,
  ⟨3593866,3875628⟩,
  ⟨3593826,3875592⟩,
  ⟨3593786,3875555⟩,
  ⟨3593746,3875519⟩,
  ⟨3593705,3875483⟩,
  ⟨3593665,3875447⟩,
  ⟨3593625,3875410⟩,
  ⟨3593585,3875374⟩,
  ⟨3593544,3875338⟩,
  ⟨3593504,3875301⟩,
  ⟨3593464,3875265⟩,
  ⟨3593424,3875229⟩,
  ⟨3593383,3875193⟩,
  ⟨3593343,3875156⟩,
  ⟨3593303,3875120⟩,
  ⟨3593263,3875084⟩,
  ⟨3593223,3875048⟩,
  ⟨3593182,3875011⟩,
  ⟨3593142,3874975⟩,
  ⟨3593102,3874939⟩,
  ⟨3593062,3874903⟩,
  ⟨3593021,3874866⟩
]

theorem screenB558500Block13408_13440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13408 screenB558500Boundary13440 screenB558500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13408 screenB558500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13440_13472 : List CellEndpoint := [
  ⟨3592981,3874830⟩,
  ⟨3592941,3874794⟩,
  ⟨3592901,3874758⟩,
  ⟨3592861,3874721⟩,
  ⟨3592820,3874685⟩,
  ⟨3592780,3874649⟩,
  ⟨3592740,3874613⟩,
  ⟨3592700,3874577⟩,
  ⟨3592660,3874540⟩,
  ⟨3592619,3874504⟩,
  ⟨3592579,3874468⟩,
  ⟨3592539,3874432⟩,
  ⟨3592499,3874395⟩,
  ⟨3592459,3874359⟩,
  ⟨3592418,3874323⟩,
  ⟨3592378,3874287⟩,
  ⟨3592338,3874251⟩,
  ⟨3592298,3874214⟩,
  ⟨3592258,3874178⟩,
  ⟨3592218,3874142⟩,
  ⟨3592177,3874106⟩,
  ⟨3592137,3874070⟩,
  ⟨3592097,3874034⟩,
  ⟨3592057,3873997⟩,
  ⟨3592017,3873961⟩,
  ⟨3591977,3873925⟩,
  ⟨3591937,3873889⟩,
  ⟨3591896,3873853⟩,
  ⟨3591856,3873816⟩,
  ⟨3591816,3873780⟩,
  ⟨3591776,3873744⟩,
  ⟨3591736,3873708⟩
]

theorem screenB558500Block13440_13472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13440 screenB558500Boundary13472 screenB558500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13440 screenB558500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13472_13504 : List CellEndpoint := [
  ⟨3591696,3873672⟩,
  ⟨3591656,3873636⟩,
  ⟨3591615,3873599⟩,
  ⟨3591575,3873563⟩,
  ⟨3591535,3873527⟩,
  ⟨3591495,3873491⟩,
  ⟨3591455,3873455⟩,
  ⟨3591415,3873419⟩,
  ⟨3591375,3873383⟩,
  ⟨3591335,3873346⟩,
  ⟨3591294,3873310⟩,
  ⟨3591254,3873274⟩,
  ⟨3591214,3873238⟩,
  ⟨3591174,3873202⟩,
  ⟨3591134,3873166⟩,
  ⟨3591094,3873130⟩,
  ⟨3591054,3873093⟩,
  ⟨3591014,3873057⟩,
  ⟨3590974,3873021⟩,
  ⟨3590933,3872985⟩,
  ⟨3590893,3872949⟩,
  ⟨3590853,3872913⟩,
  ⟨3590813,3872877⟩,
  ⟨3590773,3872841⟩,
  ⟨3590733,3872805⟩,
  ⟨3590693,3872768⟩,
  ⟨3590653,3872732⟩,
  ⟨3590613,3872696⟩,
  ⟨3590573,3872660⟩,
  ⟨3590533,3872624⟩,
  ⟨3590493,3872588⟩,
  ⟨3590452,3872552⟩
]

theorem screenB558500Block13472_13504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13472 screenB558500Boundary13504 screenB558500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13472 screenB558500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13504_13536 : List CellEndpoint := [
  ⟨3590412,3872516⟩,
  ⟨3590372,3872480⟩,
  ⟨3590332,3872444⟩,
  ⟨3590292,3872408⟩,
  ⟨3590252,3872371⟩,
  ⟨3590212,3872335⟩,
  ⟨3590172,3872299⟩,
  ⟨3590132,3872263⟩,
  ⟨3590092,3872227⟩,
  ⟨3590052,3872191⟩,
  ⟨3590012,3872155⟩,
  ⟨3589972,3872119⟩,
  ⟨3589932,3872083⟩,
  ⟨3589892,3872047⟩,
  ⟨3589852,3872011⟩,
  ⟨3589812,3871975⟩,
  ⟨3589772,3871939⟩,
  ⟨3589732,3871903⟩,
  ⟨3589692,3871867⟩,
  ⟨3589652,3871831⟩,
  ⟨3589612,3871795⟩,
  ⟨3589572,3871759⟩,
  ⟨3589532,3871722⟩,
  ⟨3589492,3871686⟩,
  ⟨3589452,3871650⟩,
  ⟨3589412,3871614⟩,
  ⟨3589372,3871578⟩,
  ⟨3589332,3871542⟩,
  ⟨3589292,3871506⟩,
  ⟨3589252,3871470⟩,
  ⟨3589212,3871434⟩,
  ⟨3589172,3871398⟩
]

theorem screenB558500Block13504_13536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13504 screenB558500Boundary13536 screenB558500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13504 screenB558500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13536_13568 : List CellEndpoint := [
  ⟨3589132,3871362⟩,
  ⟨3589092,3871326⟩,
  ⟨3589052,3871290⟩,
  ⟨3589012,3871254⟩,
  ⟨3588972,3871218⟩,
  ⟨3588932,3871182⟩,
  ⟨3588892,3871146⟩,
  ⟨3588852,3871110⟩,
  ⟨3588812,3871074⟩,
  ⟨3588772,3871038⟩,
  ⟨3588732,3871002⟩,
  ⟨3588692,3870966⟩,
  ⟨3588652,3870930⟩,
  ⟨3588612,3870894⟩,
  ⟨3588572,3870858⟩,
  ⟨3588532,3870822⟩,
  ⟨3588492,3870786⟩,
  ⟨3588452,3870750⟩,
  ⟨3588412,3870714⟩,
  ⟨3588372,3870679⟩,
  ⟨3588332,3870643⟩,
  ⟨3588292,3870607⟩,
  ⟨3588252,3870571⟩,
  ⟨3588212,3870535⟩,
  ⟨3588172,3870499⟩,
  ⟨3588132,3870463⟩,
  ⟨3588093,3870427⟩,
  ⟨3588053,3870391⟩,
  ⟨3588013,3870355⟩,
  ⟨3587973,3870319⟩,
  ⟨3587933,3870283⟩,
  ⟨3587893,3870247⟩
]

theorem screenB558500Block13536_13568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13536 screenB558500Boundary13568 screenB558500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13536 screenB558500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13568_13600 : List CellEndpoint := [
  ⟨3587853,3870211⟩,
  ⟨3587813,3870175⟩,
  ⟨3587773,3870139⟩,
  ⟨3587733,3870103⟩,
  ⟨3587693,3870067⟩,
  ⟨3587653,3870032⟩,
  ⟨3587614,3869996⟩,
  ⟨3587574,3869960⟩,
  ⟨3587534,3869924⟩,
  ⟨3587494,3869888⟩,
  ⟨3587454,3869852⟩,
  ⟨3587414,3869816⟩,
  ⟨3587374,3869780⟩,
  ⟨3587334,3869744⟩,
  ⟨3587294,3869708⟩,
  ⟨3587255,3869672⟩,
  ⟨3587215,3869636⟩,
  ⟨3587175,3869601⟩,
  ⟨3587135,3869565⟩,
  ⟨3587095,3869529⟩,
  ⟨3587055,3869493⟩,
  ⟨3587015,3869457⟩,
  ⟨3586975,3869421⟩,
  ⟨3586936,3869385⟩,
  ⟨3586896,3869349⟩,
  ⟨3586856,3869314⟩,
  ⟨3586816,3869278⟩,
  ⟨3586776,3869242⟩,
  ⟨3586736,3869206⟩,
  ⟨3586696,3869170⟩,
  ⟨3586657,3869134⟩,
  ⟨3586617,3869098⟩
]

theorem screenB558500Block13568_13600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13568 screenB558500Boundary13600 screenB558500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13568 screenB558500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13600_13632 : List CellEndpoint := [
  ⟨3586577,3869062⟩,
  ⟨3586537,3869027⟩,
  ⟨3586497,3868991⟩,
  ⟨3586457,3868955⟩,
  ⟨3586418,3868919⟩,
  ⟨3586378,3868883⟩,
  ⟨3586338,3868847⟩,
  ⟨3586298,3868811⟩,
  ⟨3586258,3868776⟩,
  ⟨3586218,3868740⟩,
  ⟨3586179,3868704⟩,
  ⟨3586139,3868668⟩,
  ⟨3586099,3868632⟩,
  ⟨3586059,3868596⟩,
  ⟨3586019,3868561⟩,
  ⟨3585980,3868525⟩,
  ⟨3585940,3868489⟩,
  ⟨3585900,3868453⟩,
  ⟨3585860,3868417⟩,
  ⟨3585820,3868382⟩,
  ⟨3585781,3868346⟩,
  ⟨3585741,3868310⟩,
  ⟨3585701,3868274⟩,
  ⟨3585661,3868238⟩,
  ⟨3585621,3868202⟩,
  ⟨3585582,3868167⟩,
  ⟨3585542,3868131⟩,
  ⟨3585502,3868095⟩,
  ⟨3585462,3868059⟩,
  ⟨3585423,3868023⟩,
  ⟨3585383,3867988⟩,
  ⟨3585343,3867952⟩
]

theorem screenB558500Block13600_13632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13600 screenB558500Boundary13632 screenB558500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13600 screenB558500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13632_13664 : List CellEndpoint := [
  ⟨3585303,3867916⟩,
  ⟨3585264,3867880⟩,
  ⟨3585224,3867845⟩,
  ⟨3585184,3867809⟩,
  ⟨3585144,3867773⟩,
  ⟨3585105,3867737⟩,
  ⟨3585065,3867701⟩,
  ⟨3585025,3867666⟩,
  ⟨3584985,3867630⟩,
  ⟨3584946,3867594⟩,
  ⟨3584906,3867558⟩,
  ⟨3584866,3867523⟩,
  ⟨3584826,3867487⟩,
  ⟨3584787,3867451⟩,
  ⟨3584747,3867415⟩,
  ⟨3584707,3867380⟩,
  ⟨3584667,3867344⟩,
  ⟨3584628,3867308⟩,
  ⟨3584588,3867272⟩,
  ⟨3584548,3867237⟩,
  ⟨3584508,3867201⟩,
  ⟨3584469,3867165⟩,
  ⟨3584429,3867129⟩,
  ⟨3584389,3867094⟩,
  ⟨3584350,3867058⟩,
  ⟨3584310,3867022⟩,
  ⟨3584270,3866986⟩,
  ⟨3584230,3866951⟩,
  ⟨3584191,3866915⟩,
  ⟨3584151,3866879⟩,
  ⟨3584111,3866844⟩,
  ⟨3584072,3866808⟩
]

theorem screenB558500Block13632_13664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13632 screenB558500Boundary13664 screenB558500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13632 screenB558500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13664_13696 : List CellEndpoint := [
  ⟨3584032,3866772⟩,
  ⟨3583992,3866736⟩,
  ⟨3583952,3866701⟩,
  ⟨3583913,3866665⟩,
  ⟨3583873,3866629⟩,
  ⟨3583833,3866594⟩,
  ⟨3583794,3866558⟩,
  ⟨3583754,3866522⟩,
  ⟨3583714,3866487⟩,
  ⟨3583675,3866451⟩,
  ⟨3583635,3866415⟩,
  ⟨3583595,3866380⟩,
  ⟨3583556,3866344⟩,
  ⟨3583516,3866308⟩,
  ⟨3583476,3866272⟩,
  ⟨3583437,3866237⟩,
  ⟨3583397,3866201⟩,
  ⟨3583357,3866165⟩,
  ⟨3583318,3866130⟩,
  ⟨3583278,3866094⟩,
  ⟨3583238,3866058⟩,
  ⟨3583199,3866023⟩,
  ⟨3583159,3865987⟩,
  ⟨3583119,3865951⟩,
  ⟨3583080,3865916⟩,
  ⟨3583040,3865880⟩,
  ⟨3583000,3865844⟩,
  ⟨3582961,3865809⟩,
  ⟨3582921,3865773⟩,
  ⟨3582882,3865738⟩,
  ⟨3582842,3865702⟩,
  ⟨3582802,3865666⟩
]

theorem screenB558500Block13664_13696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13664 screenB558500Boundary13696 screenB558500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13664 screenB558500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13696_13728 : List CellEndpoint := [
  ⟨3582763,3865631⟩,
  ⟨3582723,3865595⟩,
  ⟨3582683,3865559⟩,
  ⟨3582644,3865524⟩,
  ⟨3582604,3865488⟩,
  ⟨3582565,3865452⟩,
  ⟨3582525,3865417⟩,
  ⟨3582485,3865381⟩,
  ⟨3582446,3865346⟩,
  ⟨3582406,3865310⟩,
  ⟨3582367,3865274⟩,
  ⟨3582327,3865239⟩,
  ⟨3582287,3865203⟩,
  ⟨3582248,3865168⟩,
  ⟨3582208,3865132⟩,
  ⟨3582169,3865096⟩,
  ⟨3582129,3865061⟩,
  ⟨3582089,3865025⟩,
  ⟨3582050,3864990⟩,
  ⟨3582010,3864954⟩,
  ⟨3581971,3864918⟩,
  ⟨3581931,3864883⟩,
  ⟨3581891,3864847⟩,
  ⟨3581852,3864812⟩,
  ⟨3581812,3864776⟩,
  ⟨3581773,3864740⟩,
  ⟨3581733,3864705⟩,
  ⟨3581694,3864669⟩,
  ⟨3581654,3864634⟩,
  ⟨3581615,3864598⟩,
  ⟨3581575,3864563⟩,
  ⟨3581535,3864527⟩
]

theorem screenB558500Block13696_13728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13696 screenB558500Boundary13728 screenB558500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13696 screenB558500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13728_13760 : List CellEndpoint := [
  ⟨3581496,3864491⟩,
  ⟨3581456,3864456⟩,
  ⟨3581417,3864420⟩,
  ⟨3581377,3864385⟩,
  ⟨3581338,3864349⟩,
  ⟨3581298,3864314⟩,
  ⟨3581259,3864278⟩,
  ⟨3581219,3864243⟩,
  ⟨3581180,3864207⟩,
  ⟨3581140,3864171⟩,
  ⟨3581100,3864136⟩,
  ⟨3581061,3864100⟩,
  ⟨3581021,3864065⟩,
  ⟨3580982,3864029⟩,
  ⟨3580942,3863994⟩,
  ⟨3580903,3863958⟩,
  ⟨3580863,3863923⟩,
  ⟨3580824,3863887⟩,
  ⟨3580784,3863852⟩,
  ⟨3580745,3863816⟩,
  ⟨3580705,3863781⟩,
  ⟨3580666,3863745⟩,
  ⟨3580626,3863710⟩,
  ⟨3580587,3863674⟩,
  ⟨3580547,3863639⟩,
  ⟨3580508,3863603⟩,
  ⟨3580468,3863568⟩,
  ⟨3580429,3863532⟩,
  ⟨3580389,3863497⟩,
  ⟨3580350,3863461⟩,
  ⟨3580310,3863426⟩,
  ⟨3580271,3863390⟩
]

theorem screenB558500Block13728_13760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13728 screenB558500Boundary13760 screenB558500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13728 screenB558500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13760_13792 : List CellEndpoint := [
  ⟨3580231,3863355⟩,
  ⟨3580192,3863319⟩,
  ⟨3580152,3863284⟩,
  ⟨3580113,3863248⟩,
  ⟨3580074,3863213⟩,
  ⟨3580034,3863177⟩,
  ⟨3579995,3863142⟩,
  ⟨3579955,3863106⟩,
  ⟨3579916,3863071⟩,
  ⟨3579876,3863035⟩,
  ⟨3579837,3863000⟩,
  ⟨3579797,3862964⟩,
  ⟨3579758,3862929⟩,
  ⟨3579718,3862893⟩,
  ⟨3579679,3862858⟩,
  ⟨3579640,3862822⟩,
  ⟨3579600,3862787⟩,
  ⟨3579561,3862752⟩,
  ⟨3579521,3862716⟩,
  ⟨3579482,3862681⟩,
  ⟨3579442,3862645⟩,
  ⟨3579403,3862610⟩,
  ⟨3579364,3862574⟩,
  ⟨3579324,3862539⟩,
  ⟨3579285,3862503⟩,
  ⟨3579245,3862468⟩,
  ⟨3579206,3862433⟩,
  ⟨3579166,3862397⟩,
  ⟨3579127,3862362⟩,
  ⟨3579088,3862326⟩,
  ⟨3579048,3862291⟩,
  ⟨3579009,3862255⟩
]

theorem screenB558500Block13760_13792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13760 screenB558500Boundary13792 screenB558500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13760 screenB558500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13792_13824 : List CellEndpoint := [
  ⟨3578969,3862220⟩,
  ⟨3578930,3862185⟩,
  ⟨3578891,3862149⟩,
  ⟨3578851,3862114⟩,
  ⟨3578812,3862078⟩,
  ⟨3578772,3862043⟩,
  ⟨3578733,3862008⟩,
  ⟨3578694,3861972⟩,
  ⟨3578654,3861937⟩,
  ⟨3578615,3861901⟩,
  ⟨3578576,3861866⟩,
  ⟨3578536,3861831⟩,
  ⟨3578497,3861795⟩,
  ⟨3578457,3861760⟩,
  ⟨3578418,3861724⟩,
  ⟨3578379,3861689⟩,
  ⟨3578339,3861654⟩,
  ⟨3578300,3861618⟩,
  ⟨3578261,3861583⟩,
  ⟨3578221,3861548⟩,
  ⟨3578182,3861512⟩,
  ⟨3578142,3861477⟩,
  ⟨3578103,3861441⟩,
  ⟨3578064,3861406⟩,
  ⟨3578024,3861371⟩,
  ⟨3577985,3861335⟩,
  ⟨3577946,3861300⟩,
  ⟨3577906,3861265⟩,
  ⟨3577867,3861229⟩,
  ⟨3577828,3861194⟩,
  ⟨3577788,3861159⟩,
  ⟨3577749,3861123⟩
]

theorem screenB558500Block13792_13824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13792 screenB558500Boundary13824 screenB558500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13792 screenB558500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13824_13856 : List CellEndpoint := [
  ⟨3577710,3861088⟩,
  ⟨3577670,3861053⟩,
  ⟨3577631,3861017⟩,
  ⟨3577592,3860982⟩,
  ⟨3577552,3860947⟩,
  ⟨3577513,3860911⟩,
  ⟨3577474,3860876⟩,
  ⟨3577434,3860841⟩,
  ⟨3577395,3860805⟩,
  ⟨3577356,3860770⟩,
  ⟨3577316,3860735⟩,
  ⟨3577277,3860699⟩,
  ⟨3577238,3860664⟩,
  ⟨3577198,3860629⟩,
  ⟨3577159,3860593⟩,
  ⟨3577120,3860558⟩,
  ⟨3577080,3860523⟩,
  ⟨3577041,3860487⟩,
  ⟨3577002,3860452⟩,
  ⟨3576963,3860417⟩,
  ⟨3576923,3860381⟩,
  ⟨3576884,3860346⟩,
  ⟨3576845,3860311⟩,
  ⟨3576805,3860276⟩,
  ⟨3576766,3860240⟩,
  ⟨3576727,3860205⟩,
  ⟨3576687,3860170⟩,
  ⟨3576648,3860134⟩,
  ⟨3576609,3860099⟩,
  ⟨3576570,3860064⟩,
  ⟨3576530,3860029⟩,
  ⟨3576491,3859993⟩
]

theorem screenB558500Block13824_13856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13824 screenB558500Boundary13856 screenB558500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13824 screenB558500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13856_13888 : List CellEndpoint := [
  ⟨3576452,3859958⟩,
  ⟨3576413,3859923⟩,
  ⟨3576373,3859888⟩,
  ⟨3576334,3859852⟩,
  ⟨3576295,3859817⟩,
  ⟨3576256,3859782⟩,
  ⟨3576216,3859746⟩,
  ⟨3576177,3859711⟩,
  ⟨3576138,3859676⟩,
  ⟨3576099,3859641⟩,
  ⟨3576059,3859605⟩,
  ⟨3576020,3859570⟩,
  ⟨3575981,3859535⟩,
  ⟨3575942,3859500⟩,
  ⟨3575902,3859464⟩,
  ⟨3575863,3859429⟩,
  ⟨3575824,3859394⟩,
  ⟨3575785,3859359⟩,
  ⟨3575745,3859324⟩,
  ⟨3575706,3859288⟩,
  ⟨3575667,3859253⟩,
  ⟨3575628,3859218⟩,
  ⟨3575589,3859183⟩,
  ⟨3575549,3859147⟩,
  ⟨3575510,3859112⟩,
  ⟨3575471,3859077⟩,
  ⟨3575432,3859042⟩,
  ⟨3575393,3859007⟩,
  ⟨3575353,3858971⟩,
  ⟨3575314,3858936⟩,
  ⟨3575275,3858901⟩,
  ⟨3575236,3858866⟩
]

theorem screenB558500Block13856_13888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13856 screenB558500Boundary13888 screenB558500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13856 screenB558500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13888_13920 : List CellEndpoint := [
  ⟨3575197,3858831⟩,
  ⟨3575157,3858795⟩,
  ⟨3575118,3858760⟩,
  ⟨3575079,3858725⟩,
  ⟨3575040,3858690⟩,
  ⟨3575001,3858655⟩,
  ⟨3574961,3858619⟩,
  ⟨3574922,3858584⟩,
  ⟨3574883,3858549⟩,
  ⟨3574844,3858514⟩,
  ⟨3574805,3858479⟩,
  ⟨3574766,3858443⟩,
  ⟨3574726,3858408⟩,
  ⟨3574687,3858373⟩,
  ⟨3574648,3858338⟩,
  ⟨3574609,3858303⟩,
  ⟨3574570,3858268⟩,
  ⟨3574531,3858232⟩,
  ⟨3574491,3858197⟩,
  ⟨3574452,3858162⟩,
  ⟨3574413,3858127⟩,
  ⟨3574374,3858092⟩,
  ⟨3574335,3858057⟩,
  ⟨3574296,3858022⟩,
  ⟨3574257,3857986⟩,
  ⟨3574217,3857951⟩,
  ⟨3574178,3857916⟩,
  ⟨3574139,3857881⟩,
  ⟨3574100,3857846⟩,
  ⟨3574061,3857811⟩,
  ⟨3574022,3857776⟩,
  ⟨3573983,3857740⟩
]

theorem screenB558500Block13888_13920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13888 screenB558500Boundary13920 screenB558500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13888 screenB558500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13920_13952 : List CellEndpoint := [
  ⟨3573943,3857705⟩,
  ⟨3573904,3857670⟩,
  ⟨3573865,3857635⟩,
  ⟨3573826,3857600⟩,
  ⟨3573787,3857565⟩,
  ⟨3573748,3857530⟩,
  ⟨3573709,3857495⟩,
  ⟨3573670,3857459⟩,
  ⟨3573631,3857424⟩,
  ⟨3573591,3857389⟩,
  ⟨3573552,3857354⟩,
  ⟨3573513,3857319⟩,
  ⟨3573474,3857284⟩,
  ⟨3573435,3857249⟩,
  ⟨3573396,3857214⟩,
  ⟨3573357,3857179⟩,
  ⟨3573318,3857144⟩,
  ⟨3573279,3857108⟩,
  ⟨3573240,3857073⟩,
  ⟨3573201,3857038⟩,
  ⟨3573162,3857003⟩,
  ⟨3573122,3856968⟩,
  ⟨3573083,3856933⟩,
  ⟨3573044,3856898⟩,
  ⟨3573005,3856863⟩,
  ⟨3572966,3856828⟩,
  ⟨3572927,3856793⟩,
  ⟨3572888,3856758⟩,
  ⟨3572849,3856723⟩,
  ⟨3572810,3856687⟩,
  ⟨3572771,3856652⟩,
  ⟨3572732,3856617⟩
]

theorem screenB558500Block13920_13952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13920 screenB558500Boundary13952 screenB558500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13920 screenB558500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13952_13984 : List CellEndpoint := [
  ⟨3572693,3856582⟩,
  ⟨3572654,3856547⟩,
  ⟨3572615,3856512⟩,
  ⟨3572576,3856477⟩,
  ⟨3572537,3856442⟩,
  ⟨3572498,3856407⟩,
  ⟨3572459,3856372⟩,
  ⟨3572419,3856337⟩,
  ⟨3572380,3856302⟩,
  ⟨3572341,3856267⟩,
  ⟨3572302,3856232⟩,
  ⟨3572263,3856197⟩,
  ⟨3572224,3856162⟩,
  ⟨3572185,3856127⟩,
  ⟨3572146,3856092⟩,
  ⟨3572107,3856057⟩,
  ⟨3572068,3856022⟩,
  ⟨3572029,3855987⟩,
  ⟨3571990,3855952⟩,
  ⟨3571951,3855917⟩,
  ⟨3571912,3855882⟩,
  ⟨3571873,3855847⟩,
  ⟨3571834,3855812⟩,
  ⟨3571795,3855777⟩,
  ⟨3571756,3855742⟩,
  ⟨3571717,3855707⟩,
  ⟨3571678,3855672⟩,
  ⟨3571639,3855637⟩,
  ⟨3571600,3855602⟩,
  ⟨3571561,3855567⟩,
  ⟨3571522,3855532⟩,
  ⟨3571483,3855497⟩
]

theorem screenB558500Block13952_13984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13952 screenB558500Boundary13984 screenB558500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13952 screenB558500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13984_14016 : List CellEndpoint := [
  ⟨3571444,3855462⟩,
  ⟨3571405,3855427⟩,
  ⟨3571366,3855392⟩,
  ⟨3571327,3855357⟩,
  ⟨3571288,3855322⟩,
  ⟨3571249,3855287⟩,
  ⟨3571210,3855252⟩,
  ⟨3571171,3855217⟩,
  ⟨3571132,3855182⟩,
  ⟨3571093,3855147⟩,
  ⟨3571054,3855112⟩,
  ⟨3571015,3855077⟩,
  ⟨3570976,3855042⟩,
  ⟨3570938,3855007⟩,
  ⟨3570899,3854972⟩,
  ⟨3570860,3854937⟩,
  ⟨3570821,3854902⟩,
  ⟨3570782,3854867⟩,
  ⟨3570743,3854832⟩,
  ⟨3570704,3854797⟩,
  ⟨3570665,3854762⟩,
  ⟨3570626,3854727⟩,
  ⟨3570587,3854693⟩,
  ⟨3570548,3854658⟩,
  ⟨3570509,3854623⟩,
  ⟨3570470,3854588⟩,
  ⟨3570431,3854553⟩,
  ⟨3570392,3854518⟩,
  ⟨3570353,3854483⟩,
  ⟨3570314,3854448⟩,
  ⟨3570276,3854413⟩,
  ⟨3570237,3854378⟩
]

theorem screenB558500Block13984_14016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13984 screenB558500Boundary14016 screenB558500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13984 screenB558500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14016_14048 : List CellEndpoint := [
  ⟨3570198,3854343⟩,
  ⟨3570159,3854308⟩,
  ⟨3570120,3854273⟩,
  ⟨3570081,3854239⟩,
  ⟨3570042,3854204⟩,
  ⟨3570003,3854169⟩,
  ⟨3569964,3854134⟩,
  ⟨3569925,3854099⟩,
  ⟨3569886,3854064⟩,
  ⟨3569848,3854029⟩,
  ⟨3569809,3853994⟩,
  ⟨3569770,3853959⟩,
  ⟨3569731,3853924⟩,
  ⟨3569692,3853890⟩,
  ⟨3569653,3853855⟩,
  ⟨3569614,3853820⟩,
  ⟨3569575,3853785⟩,
  ⟨3569537,3853750⟩,
  ⟨3569498,3853715⟩,
  ⟨3569459,3853680⟩,
  ⟨3569420,3853645⟩,
  ⟨3569381,3853611⟩,
  ⟨3569342,3853576⟩,
  ⟨3569303,3853541⟩,
  ⟨3569264,3853506⟩,
  ⟨3569226,3853471⟩,
  ⟨3569187,3853436⟩,
  ⟨3569148,3853401⟩,
  ⟨3569109,3853366⟩,
  ⟨3569070,3853332⟩,
  ⟨3569031,3853297⟩,
  ⟨3568992,3853262⟩
]

theorem screenB558500Block14016_14048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14016 screenB558500Boundary14048 screenB558500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14016 screenB558500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14048_14080 : List CellEndpoint := [
  ⟨3568954,3853227⟩,
  ⟨3568915,3853192⟩,
  ⟨3568876,3853157⟩,
  ⟨3568837,3853123⟩,
  ⟨3568798,3853088⟩,
  ⟨3568759,3853053⟩,
  ⟨3568721,3853018⟩,
  ⟨3568682,3852983⟩,
  ⟨3568643,3852948⟩,
  ⟨3568604,3852914⟩,
  ⟨3568565,3852879⟩,
  ⟨3568526,3852844⟩,
  ⟨3568488,3852809⟩,
  ⟨3568449,3852774⟩,
  ⟨3568410,3852740⟩,
  ⟨3568371,3852705⟩,
  ⟨3568332,3852670⟩,
  ⟨3568294,3852635⟩,
  ⟨3568255,3852600⟩,
  ⟨3568216,3852565⟩,
  ⟨3568177,3852531⟩,
  ⟨3568138,3852496⟩,
  ⟨3568100,3852461⟩,
  ⟨3568061,3852426⟩,
  ⟨3568022,3852391⟩,
  ⟨3567983,3852357⟩,
  ⟨3567944,3852322⟩,
  ⟨3567906,3852287⟩,
  ⟨3567867,3852252⟩,
  ⟨3567828,3852218⟩,
  ⟨3567789,3852183⟩,
  ⟨3567751,3852148⟩
]

theorem screenB558500Block14048_14080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14048 screenB558500Boundary14080 screenB558500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14048 screenB558500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14080_14112 : List CellEndpoint := [
  ⟨3567712,3852113⟩,
  ⟨3567673,3852078⟩,
  ⟨3567634,3852044⟩,
  ⟨3567596,3852009⟩,
  ⟨3567557,3851974⟩,
  ⟨3567518,3851939⟩,
  ⟨3567479,3851905⟩,
  ⟨3567440,3851870⟩,
  ⟨3567402,3851835⟩,
  ⟨3567363,3851800⟩,
  ⟨3567324,3851766⟩,
  ⟨3567285,3851731⟩,
  ⟨3567247,3851696⟩,
  ⟨3567208,3851661⟩,
  ⟨3567169,3851627⟩,
  ⟨3567130,3851592⟩,
  ⟨3567092,3851557⟩,
  ⟨3567053,3851522⟩,
  ⟨3567014,3851488⟩,
  ⟨3566976,3851453⟩,
  ⟨3566937,3851418⟩,
  ⟨3566898,3851383⟩,
  ⟨3566859,3851349⟩,
  ⟨3566821,3851314⟩,
  ⟨3566782,3851279⟩,
  ⟨3566743,3851245⟩,
  ⟨3566704,3851210⟩,
  ⟨3566666,3851175⟩,
  ⟨3566627,3851140⟩,
  ⟨3566588,3851106⟩,
  ⟨3566550,3851071⟩,
  ⟨3566511,3851036⟩
]

theorem screenB558500Block14080_14112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14080 screenB558500Boundary14112 screenB558500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14080 screenB558500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14112_14144 : List CellEndpoint := [
  ⟨3566472,3851002⟩,
  ⟨3566433,3850967⟩,
  ⟨3566395,3850932⟩,
  ⟨3566356,3850897⟩,
  ⟨3566317,3850863⟩,
  ⟨3566279,3850828⟩,
  ⟨3566240,3850793⟩,
  ⟨3566201,3850759⟩,
  ⟨3566163,3850724⟩,
  ⟨3566124,3850689⟩,
  ⟨3566085,3850655⟩,
  ⟨3566047,3850620⟩,
  ⟨3566008,3850585⟩,
  ⟨3565969,3850551⟩,
  ⟨3565931,3850516⟩,
  ⟨3565892,3850481⟩,
  ⟨3565853,3850447⟩,
  ⟨3565814,3850412⟩,
  ⟨3565776,3850377⟩,
  ⟨3565737,3850343⟩,
  ⟨3565698,3850308⟩,
  ⟨3565660,3850273⟩,
  ⟨3565621,3850239⟩,
  ⟨3565582,3850204⟩,
  ⟨3565544,3850169⟩,
  ⟨3565505,3850135⟩,
  ⟨3565467,3850100⟩,
  ⟨3565428,3850065⟩,
  ⟨3565389,3850031⟩,
  ⟨3565351,3849996⟩,
  ⟨3565312,3849961⟩,
  ⟨3565273,3849927⟩
]

theorem screenB558500Block14112_14144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14112 screenB558500Boundary14144 screenB558500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14112 screenB558500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14144_14176 : List CellEndpoint := [
  ⟨3565235,3849892⟩,
  ⟨3565196,3849858⟩,
  ⟨3565157,3849823⟩,
  ⟨3565119,3849788⟩,
  ⟨3565080,3849754⟩,
  ⟨3565041,3849719⟩,
  ⟨3565003,3849684⟩,
  ⟨3564964,3849650⟩,
  ⟨3564926,3849615⟩,
  ⟨3564887,3849581⟩,
  ⟨3564848,3849546⟩,
  ⟨3564810,3849511⟩,
  ⟨3564771,3849477⟩,
  ⟨3564732,3849442⟩,
  ⟨3564694,3849407⟩,
  ⟨3564655,3849373⟩,
  ⟨3564617,3849338⟩,
  ⟨3564578,3849304⟩,
  ⟨3564539,3849269⟩,
  ⟨3564501,3849234⟩,
  ⟨3564462,3849200⟩,
  ⟨3564424,3849165⟩,
  ⟨3564385,3849131⟩,
  ⟨3564346,3849096⟩,
  ⟨3564308,3849062⟩,
  ⟨3564269,3849027⟩,
  ⟨3564231,3848992⟩,
  ⟨3564192,3848958⟩,
  ⟨3564153,3848923⟩,
  ⟨3564115,3848889⟩,
  ⟨3564076,3848854⟩,
  ⟨3564038,3848820⟩
]

theorem screenB558500Block14144_14176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14144 screenB558500Boundary14176 screenB558500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14144 screenB558500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14176_14208 : List CellEndpoint := [
  ⟨3563999,3848785⟩,
  ⟨3563961,3848750⟩,
  ⟨3563922,3848716⟩,
  ⟨3563883,3848681⟩,
  ⟨3563845,3848647⟩,
  ⟨3563806,3848612⟩,
  ⟨3563768,3848578⟩,
  ⟨3563729,3848543⟩,
  ⟨3563691,3848509⟩,
  ⟨3563652,3848474⟩,
  ⟨3563614,3848439⟩,
  ⟨3563575,3848405⟩,
  ⟨3563536,3848370⟩,
  ⟨3563498,3848336⟩,
  ⟨3563459,3848301⟩,
  ⟨3563421,3848267⟩,
  ⟨3563382,3848232⟩,
  ⟨3563344,3848198⟩,
  ⟨3563305,3848163⟩,
  ⟨3563267,3848129⟩,
  ⟨3563228,3848094⟩,
  ⟨3563190,3848060⟩,
  ⟨3563151,3848025⟩,
  ⟨3563113,3847991⟩,
  ⟨3563074,3847956⟩,
  ⟨3563036,3847921⟩,
  ⟨3562997,3847887⟩,
  ⟨3562959,3847852⟩,
  ⟨3562920,3847818⟩,
  ⟨3562882,3847783⟩,
  ⟨3562843,3847749⟩,
  ⟨3562805,3847714⟩
]

theorem screenB558500Block14176_14208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14176 screenB558500Boundary14208 screenB558500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14176 screenB558500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14208_14240 : List CellEndpoint := [
  ⟨3562766,3847680⟩,
  ⟨3562728,3847645⟩,
  ⟨3562689,3847611⟩,
  ⟨3562651,3847576⟩,
  ⟨3562612,3847542⟩,
  ⟨3562574,3847508⟩,
  ⟨3562535,3847473⟩,
  ⟨3562497,3847439⟩,
  ⟨3562458,3847404⟩,
  ⟨3562420,3847370⟩,
  ⟨3562381,3847335⟩,
  ⟨3562343,3847301⟩,
  ⟨3562304,3847266⟩,
  ⟨3562266,3847232⟩,
  ⟨3562227,3847197⟩,
  ⟨3562189,3847163⟩,
  ⟨3562150,3847128⟩,
  ⟨3562112,3847094⟩,
  ⟨3562073,3847059⟩,
  ⟨3562035,3847025⟩,
  ⟨3561996,3846990⟩,
  ⟨3561958,3846956⟩,
  ⟨3561920,3846922⟩,
  ⟨3561881,3846887⟩,
  ⟨3561843,3846853⟩,
  ⟨3561804,3846818⟩,
  ⟨3561766,3846784⟩,
  ⟨3561727,3846749⟩,
  ⟨3561689,3846715⟩,
  ⟨3561650,3846680⟩,
  ⟨3561612,3846646⟩,
  ⟨3561574,3846612⟩
]

theorem screenB558500Block14208_14240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14208 screenB558500Boundary14240 screenB558500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14208 screenB558500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14240_14272 : List CellEndpoint := [
  ⟨3561535,3846577⟩,
  ⟨3561497,3846543⟩,
  ⟨3561458,3846508⟩,
  ⟨3561420,3846474⟩,
  ⟨3561381,3846439⟩,
  ⟨3561343,3846405⟩,
  ⟨3561305,3846371⟩,
  ⟨3561266,3846336⟩,
  ⟨3561228,3846302⟩,
  ⟨3561189,3846267⟩,
  ⟨3561151,3846233⟩,
  ⟨3561112,3846199⟩,
  ⟨3561074,3846164⟩,
  ⟨3561036,3846130⟩,
  ⟨3560997,3846095⟩,
  ⟨3560959,3846061⟩,
  ⟨3560920,3846027⟩,
  ⟨3560882,3845992⟩,
  ⟨3560844,3845958⟩,
  ⟨3560805,3845923⟩,
  ⟨3560767,3845889⟩,
  ⟨3560728,3845855⟩,
  ⟨3560690,3845820⟩,
  ⟨3560652,3845786⟩,
  ⟨3560613,3845752⟩,
  ⟨3560575,3845717⟩,
  ⟨3560537,3845683⟩,
  ⟨3560498,3845648⟩,
  ⟨3560460,3845614⟩,
  ⟨3560421,3845580⟩,
  ⟨3560383,3845545⟩,
  ⟨3560345,3845511⟩
]

theorem screenB558500Block14240_14272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14240 screenB558500Boundary14272 screenB558500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14240 screenB558500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14272_14304 : List CellEndpoint := [
  ⟨3560306,3845477⟩,
  ⟨3560268,3845442⟩,
  ⟨3560230,3845408⟩,
  ⟨3560191,3845374⟩,
  ⟨3560153,3845339⟩,
  ⟨3560115,3845305⟩,
  ⟨3560076,3845270⟩,
  ⟨3560038,3845236⟩,
  ⟨3559999,3845202⟩,
  ⟨3559961,3845167⟩,
  ⟨3559923,3845133⟩,
  ⟨3559884,3845099⟩,
  ⟨3559846,3845064⟩,
  ⟨3559808,3845030⟩,
  ⟨3559769,3844996⟩,
  ⟨3559731,3844961⟩,
  ⟨3559693,3844927⟩,
  ⟨3559654,3844893⟩,
  ⟨3559616,3844858⟩,
  ⟨3559578,3844824⟩,
  ⟨3559539,3844790⟩,
  ⟨3559501,3844756⟩,
  ⟨3559463,3844721⟩,
  ⟨3559424,3844687⟩,
  ⟨3559386,3844653⟩,
  ⟨3559348,3844618⟩,
  ⟨3559310,3844584⟩,
  ⟨3559271,3844550⟩,
  ⟨3559233,3844515⟩,
  ⟨3559195,3844481⟩,
  ⟨3559156,3844447⟩,
  ⟨3559118,3844412⟩
]

theorem screenB558500Block14272_14304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14272 screenB558500Boundary14304 screenB558500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14272 screenB558500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14304_14336 : List CellEndpoint := [
  ⟨3559080,3844378⟩,
  ⟨3559041,3844344⟩,
  ⟨3559003,3844310⟩,
  ⟨3558965,3844275⟩,
  ⟨3558926,3844241⟩,
  ⟨3558888,3844207⟩,
  ⟨3558850,3844172⟩,
  ⟨3558812,3844138⟩,
  ⟨3558773,3844104⟩,
  ⟨3558735,3844070⟩,
  ⟨3558697,3844035⟩,
  ⟨3558658,3844001⟩,
  ⟨3558620,3843967⟩,
  ⟨3558582,3843933⟩,
  ⟨3558544,3843898⟩,
  ⟨3558505,3843864⟩,
  ⟨3558467,3843830⟩,
  ⟨3558429,3843796⟩,
  ⟨3558391,3843761⟩,
  ⟨3558352,3843727⟩,
  ⟨3558314,3843693⟩,
  ⟨3558276,3843659⟩,
  ⟨3558238,3843624⟩,
  ⟨3558199,3843590⟩,
  ⟨3558161,3843556⟩,
  ⟨3558123,3843522⟩,
  ⟨3558084,3843487⟩,
  ⟨3558046,3843453⟩,
  ⟨3558008,3843419⟩,
  ⟨3557970,3843385⟩,
  ⟨3557932,3843350⟩,
  ⟨3557893,3843316⟩
]

theorem screenB558500Block14304_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14304 screenB558500Boundary14336 screenB558500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14304 screenB558500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13312_13376 : List CellEndpoint := screenB558500Rows13312_13344++screenB558500Rows13344_13376
theorem screenB558500Block13312_13376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary13376 screenB558500Rows13312_13376 :=
  screenB558500Block13312_13344.append screenB558500Block13344_13376

def screenB558500Rows13376_13440 : List CellEndpoint := screenB558500Rows13376_13408++screenB558500Rows13408_13440
theorem screenB558500Block13376_13440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13376 screenB558500Boundary13440 screenB558500Rows13376_13440 :=
  screenB558500Block13376_13408.append screenB558500Block13408_13440

def screenB558500Rows13312_13440 : List CellEndpoint := screenB558500Rows13312_13376++screenB558500Rows13376_13440
theorem screenB558500Block13312_13440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary13440 screenB558500Rows13312_13440 :=
  screenB558500Block13312_13376.append screenB558500Block13376_13440

def screenB558500Rows13440_13504 : List CellEndpoint := screenB558500Rows13440_13472++screenB558500Rows13472_13504
theorem screenB558500Block13440_13504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13440 screenB558500Boundary13504 screenB558500Rows13440_13504 :=
  screenB558500Block13440_13472.append screenB558500Block13472_13504

def screenB558500Rows13504_13568 : List CellEndpoint := screenB558500Rows13504_13536++screenB558500Rows13536_13568
theorem screenB558500Block13504_13568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13504 screenB558500Boundary13568 screenB558500Rows13504_13568 :=
  screenB558500Block13504_13536.append screenB558500Block13536_13568

def screenB558500Rows13440_13568 : List CellEndpoint := screenB558500Rows13440_13504++screenB558500Rows13504_13568
theorem screenB558500Block13440_13568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13440 screenB558500Boundary13568 screenB558500Rows13440_13568 :=
  screenB558500Block13440_13504.append screenB558500Block13504_13568

def screenB558500Rows13312_13568 : List CellEndpoint := screenB558500Rows13312_13440++screenB558500Rows13440_13568
theorem screenB558500Block13312_13568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary13568 screenB558500Rows13312_13568 :=
  screenB558500Block13312_13440.append screenB558500Block13440_13568

def screenB558500Rows13568_13632 : List CellEndpoint := screenB558500Rows13568_13600++screenB558500Rows13600_13632
theorem screenB558500Block13568_13632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13568 screenB558500Boundary13632 screenB558500Rows13568_13632 :=
  screenB558500Block13568_13600.append screenB558500Block13600_13632

def screenB558500Rows13632_13696 : List CellEndpoint := screenB558500Rows13632_13664++screenB558500Rows13664_13696
theorem screenB558500Block13632_13696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13632 screenB558500Boundary13696 screenB558500Rows13632_13696 :=
  screenB558500Block13632_13664.append screenB558500Block13664_13696

def screenB558500Rows13568_13696 : List CellEndpoint := screenB558500Rows13568_13632++screenB558500Rows13632_13696
theorem screenB558500Block13568_13696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13568 screenB558500Boundary13696 screenB558500Rows13568_13696 :=
  screenB558500Block13568_13632.append screenB558500Block13632_13696

def screenB558500Rows13696_13760 : List CellEndpoint := screenB558500Rows13696_13728++screenB558500Rows13728_13760
theorem screenB558500Block13696_13760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13696 screenB558500Boundary13760 screenB558500Rows13696_13760 :=
  screenB558500Block13696_13728.append screenB558500Block13728_13760

def screenB558500Rows13760_13824 : List CellEndpoint := screenB558500Rows13760_13792++screenB558500Rows13792_13824
theorem screenB558500Block13760_13824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13760 screenB558500Boundary13824 screenB558500Rows13760_13824 :=
  screenB558500Block13760_13792.append screenB558500Block13792_13824

def screenB558500Rows13696_13824 : List CellEndpoint := screenB558500Rows13696_13760++screenB558500Rows13760_13824
theorem screenB558500Block13696_13824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13696 screenB558500Boundary13824 screenB558500Rows13696_13824 :=
  screenB558500Block13696_13760.append screenB558500Block13760_13824

def screenB558500Rows13568_13824 : List CellEndpoint := screenB558500Rows13568_13696++screenB558500Rows13696_13824
theorem screenB558500Block13568_13824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13568 screenB558500Boundary13824 screenB558500Rows13568_13824 :=
  screenB558500Block13568_13696.append screenB558500Block13696_13824

def screenB558500Rows13312_13824 : List CellEndpoint := screenB558500Rows13312_13568++screenB558500Rows13568_13824
theorem screenB558500Block13312_13824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary13824 screenB558500Rows13312_13824 :=
  screenB558500Block13312_13568.append screenB558500Block13568_13824

def screenB558500Rows13824_13888 : List CellEndpoint := screenB558500Rows13824_13856++screenB558500Rows13856_13888
theorem screenB558500Block13824_13888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13824 screenB558500Boundary13888 screenB558500Rows13824_13888 :=
  screenB558500Block13824_13856.append screenB558500Block13856_13888

def screenB558500Rows13888_13952 : List CellEndpoint := screenB558500Rows13888_13920++screenB558500Rows13920_13952
theorem screenB558500Block13888_13952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13888 screenB558500Boundary13952 screenB558500Rows13888_13952 :=
  screenB558500Block13888_13920.append screenB558500Block13920_13952

def screenB558500Rows13824_13952 : List CellEndpoint := screenB558500Rows13824_13888++screenB558500Rows13888_13952
theorem screenB558500Block13824_13952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13824 screenB558500Boundary13952 screenB558500Rows13824_13952 :=
  screenB558500Block13824_13888.append screenB558500Block13888_13952

def screenB558500Rows13952_14016 : List CellEndpoint := screenB558500Rows13952_13984++screenB558500Rows13984_14016
theorem screenB558500Block13952_14016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13952 screenB558500Boundary14016 screenB558500Rows13952_14016 :=
  screenB558500Block13952_13984.append screenB558500Block13984_14016

def screenB558500Rows14016_14080 : List CellEndpoint := screenB558500Rows14016_14048++screenB558500Rows14048_14080
theorem screenB558500Block14016_14080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14016 screenB558500Boundary14080 screenB558500Rows14016_14080 :=
  screenB558500Block14016_14048.append screenB558500Block14048_14080

def screenB558500Rows13952_14080 : List CellEndpoint := screenB558500Rows13952_14016++screenB558500Rows14016_14080
theorem screenB558500Block13952_14080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13952 screenB558500Boundary14080 screenB558500Rows13952_14080 :=
  screenB558500Block13952_14016.append screenB558500Block14016_14080

def screenB558500Rows13824_14080 : List CellEndpoint := screenB558500Rows13824_13952++screenB558500Rows13952_14080
theorem screenB558500Block13824_14080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13824 screenB558500Boundary14080 screenB558500Rows13824_14080 :=
  screenB558500Block13824_13952.append screenB558500Block13952_14080

def screenB558500Rows14080_14144 : List CellEndpoint := screenB558500Rows14080_14112++screenB558500Rows14112_14144
theorem screenB558500Block14080_14144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14080 screenB558500Boundary14144 screenB558500Rows14080_14144 :=
  screenB558500Block14080_14112.append screenB558500Block14112_14144

def screenB558500Rows14144_14208 : List CellEndpoint := screenB558500Rows14144_14176++screenB558500Rows14176_14208
theorem screenB558500Block14144_14208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14144 screenB558500Boundary14208 screenB558500Rows14144_14208 :=
  screenB558500Block14144_14176.append screenB558500Block14176_14208

def screenB558500Rows14080_14208 : List CellEndpoint := screenB558500Rows14080_14144++screenB558500Rows14144_14208
theorem screenB558500Block14080_14208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14080 screenB558500Boundary14208 screenB558500Rows14080_14208 :=
  screenB558500Block14080_14144.append screenB558500Block14144_14208

def screenB558500Rows14208_14272 : List CellEndpoint := screenB558500Rows14208_14240++screenB558500Rows14240_14272
theorem screenB558500Block14208_14272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14208 screenB558500Boundary14272 screenB558500Rows14208_14272 :=
  screenB558500Block14208_14240.append screenB558500Block14240_14272

def screenB558500Rows14272_14336 : List CellEndpoint := screenB558500Rows14272_14304++screenB558500Rows14304_14336
theorem screenB558500Block14272_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14272 screenB558500Boundary14336 screenB558500Rows14272_14336 :=
  screenB558500Block14272_14304.append screenB558500Block14304_14336

def screenB558500Rows14208_14336 : List CellEndpoint := screenB558500Rows14208_14272++screenB558500Rows14272_14336
theorem screenB558500Block14208_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14208 screenB558500Boundary14336 screenB558500Rows14208_14336 :=
  screenB558500Block14208_14272.append screenB558500Block14272_14336

def screenB558500Rows14080_14336 : List CellEndpoint := screenB558500Rows14080_14208++screenB558500Rows14208_14336
theorem screenB558500Block14080_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14080 screenB558500Boundary14336 screenB558500Rows14080_14336 :=
  screenB558500Block14080_14208.append screenB558500Block14208_14336

def screenB558500Rows13824_14336 : List CellEndpoint := screenB558500Rows13824_14080++screenB558500Rows14080_14336
theorem screenB558500Block13824_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13824 screenB558500Boundary14336 screenB558500Rows13824_14336 :=
  screenB558500Block13824_14080.append screenB558500Block14080_14336

def screenB558500Rows13312_14336 : List CellEndpoint := screenB558500Rows13312_13824++screenB558500Rows13824_14336
theorem screenB558500Block13312_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13312 screenB558500Boundary14336 screenB558500Rows13312_14336 :=
  screenB558500Block13312_13824.append screenB558500Block13824_14336

end V8.RealModel.ScreenGrid
