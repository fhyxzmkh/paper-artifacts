import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows15872_15904 : List CellEndpoint := [
  ⟨3369616,3669658⟩,
  ⟨3369579,3669625⟩,
  ⟨3369543,3669593⟩,
  ⟨3369506,3669561⟩,
  ⟨3369470,3669529⟩,
  ⟨3369434,3669497⟩,
  ⟨3369397,3669464⟩,
  ⟨3369361,3669432⟩,
  ⟨3369324,3669400⟩,
  ⟨3369288,3669368⟩,
  ⟨3369251,3669336⟩,
  ⟨3369215,3669303⟩,
  ⟨3369179,3669271⟩,
  ⟨3369142,3669239⟩,
  ⟨3369106,3669207⟩,
  ⟨3369069,3669175⟩,
  ⟨3369033,3669142⟩,
  ⟨3368996,3669110⟩,
  ⟨3368960,3669078⟩,
  ⟨3368924,3669046⟩,
  ⟨3368887,3669014⟩,
  ⟨3368851,3668982⟩,
  ⟨3368814,3668949⟩,
  ⟨3368778,3668917⟩,
  ⟨3368741,3668885⟩,
  ⟨3368705,3668853⟩,
  ⟨3368669,3668821⟩,
  ⟨3368632,3668789⟩,
  ⟨3368596,3668756⟩,
  ⟨3368559,3668724⟩,
  ⟨3368523,3668692⟩,
  ⟨3368487,3668660⟩
]

theorem screenA353500Block15872_15904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15872 screenA353500Boundary15904 screenA353500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15872 screenA353500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15904_15936 : List CellEndpoint := [
  ⟨3368450,3668628⟩,
  ⟨3368414,3668596⟩,
  ⟨3368377,3668563⟩,
  ⟨3368341,3668531⟩,
  ⟨3368305,3668499⟩,
  ⟨3368268,3668467⟩,
  ⟨3368232,3668435⟩,
  ⟨3368196,3668403⟩,
  ⟨3368159,3668371⟩,
  ⟨3368123,3668338⟩,
  ⟨3368086,3668306⟩,
  ⟨3368050,3668274⟩,
  ⟨3368014,3668242⟩,
  ⟨3367977,3668210⟩,
  ⟨3367941,3668178⟩,
  ⟨3367904,3668146⟩,
  ⟨3367868,3668113⟩,
  ⟨3367832,3668081⟩,
  ⟨3367795,3668049⟩,
  ⟨3367759,3668017⟩,
  ⟨3367723,3667985⟩,
  ⟨3367686,3667953⟩,
  ⟨3367650,3667921⟩,
  ⟨3367614,3667889⟩,
  ⟨3367577,3667856⟩,
  ⟨3367541,3667824⟩,
  ⟨3367505,3667792⟩,
  ⟨3367468,3667760⟩,
  ⟨3367432,3667728⟩,
  ⟨3367395,3667696⟩,
  ⟨3367359,3667664⟩,
  ⟨3367323,3667632⟩
]

theorem screenA353500Block15904_15936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15904 screenA353500Boundary15936 screenA353500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15904 screenA353500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15936_15968 : List CellEndpoint := [
  ⟨3367286,3667600⟩,
  ⟨3367250,3667568⟩,
  ⟨3367214,3667535⟩,
  ⟨3367177,3667503⟩,
  ⟨3367141,3667471⟩,
  ⟨3367105,3667439⟩,
  ⟨3367068,3667407⟩,
  ⟨3367032,3667375⟩,
  ⟨3366996,3667343⟩,
  ⟨3366959,3667311⟩,
  ⟨3366923,3667279⟩,
  ⟨3366887,3667247⟩,
  ⟨3366850,3667215⟩,
  ⟨3366814,3667182⟩,
  ⟨3366778,3667150⟩,
  ⟨3366741,3667118⟩,
  ⟨3366705,3667086⟩,
  ⟨3366669,3667054⟩,
  ⟨3366632,3667022⟩,
  ⟨3366596,3666990⟩,
  ⟨3366560,3666958⟩,
  ⟨3366524,3666926⟩,
  ⟨3366487,3666894⟩,
  ⟨3366451,3666862⟩,
  ⟨3366415,3666830⟩,
  ⟨3366378,3666798⟩,
  ⟨3366342,3666766⟩,
  ⟨3366306,3666734⟩,
  ⟨3366269,3666702⟩,
  ⟨3366233,3666669⟩,
  ⟨3366197,3666637⟩,
  ⟨3366161,3666605⟩
]

theorem screenA353500Block15936_15968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15936 screenA353500Boundary15968 screenA353500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15936 screenA353500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15968_16000 : List CellEndpoint := [
  ⟨3366124,3666573⟩,
  ⟨3366088,3666541⟩,
  ⟨3366052,3666509⟩,
  ⟨3366015,3666477⟩,
  ⟨3365979,3666445⟩,
  ⟨3365943,3666413⟩,
  ⟨3365907,3666381⟩,
  ⟨3365870,3666349⟩,
  ⟨3365834,3666317⟩,
  ⟨3365798,3666285⟩,
  ⟨3365761,3666253⟩,
  ⟨3365725,3666221⟩,
  ⟨3365689,3666189⟩,
  ⟨3365653,3666157⟩,
  ⟨3365616,3666125⟩,
  ⟨3365580,3666093⟩,
  ⟨3365544,3666061⟩,
  ⟨3365508,3666029⟩,
  ⟨3365471,3665997⟩,
  ⟨3365435,3665965⟩,
  ⟨3365399,3665933⟩,
  ⟨3365363,3665901⟩,
  ⟨3365326,3665869⟩,
  ⟨3365290,3665837⟩,
  ⟨3365254,3665805⟩,
  ⟨3365218,3665773⟩,
  ⟨3365181,3665741⟩,
  ⟨3365145,3665709⟩,
  ⟨3365109,3665677⟩,
  ⟨3365073,3665645⟩,
  ⟨3365036,3665613⟩,
  ⟨3365000,3665581⟩
]

theorem screenA353500Block15968_16000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15968 screenA353500Boundary16000 screenA353500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15968 screenA353500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16000_16032 : List CellEndpoint := [
  ⟨3364964,3665549⟩,
  ⟨3364928,3665517⟩,
  ⟨3364891,3665485⟩,
  ⟨3364855,3665453⟩,
  ⟨3364819,3665421⟩,
  ⟨3364783,3665389⟩,
  ⟨3364747,3665357⟩,
  ⟨3364710,3665325⟩,
  ⟨3364674,3665293⟩,
  ⟨3364638,3665261⟩,
  ⟨3364602,3665229⟩,
  ⟨3364565,3665197⟩,
  ⟨3364529,3665165⟩,
  ⟨3364493,3665133⟩,
  ⟨3364457,3665101⟩,
  ⟨3364421,3665069⟩,
  ⟨3364384,3665037⟩,
  ⟨3364348,3665005⟩,
  ⟨3364312,3664973⟩,
  ⟨3364276,3664941⟩,
  ⟨3364240,3664909⟩,
  ⟨3364203,3664878⟩,
  ⟨3364167,3664846⟩,
  ⟨3364131,3664814⟩,
  ⟨3364095,3664782⟩,
  ⟨3364059,3664750⟩,
  ⟨3364022,3664718⟩,
  ⟨3363986,3664686⟩,
  ⟨3363950,3664654⟩,
  ⟨3363914,3664622⟩,
  ⟨3363878,3664590⟩,
  ⟨3363841,3664558⟩
]

theorem screenA353500Block16000_16032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16000 screenA353500Boundary16032 screenA353500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16000 screenA353500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16032_16064 : List CellEndpoint := [
  ⟨3363805,3664526⟩,
  ⟨3363769,3664494⟩,
  ⟨3363733,3664462⟩,
  ⟨3363697,3664430⟩,
  ⟨3363661,3664398⟩,
  ⟨3363624,3664367⟩,
  ⟨3363588,3664335⟩,
  ⟨3363552,3664303⟩,
  ⟨3363516,3664271⟩,
  ⟨3363480,3664239⟩,
  ⟨3363444,3664207⟩,
  ⟨3363407,3664175⟩,
  ⟨3363371,3664143⟩,
  ⟨3363335,3664111⟩,
  ⟨3363299,3664079⟩,
  ⟨3363263,3664047⟩,
  ⟨3363227,3664015⟩,
  ⟨3363191,3663984⟩,
  ⟨3363154,3663952⟩,
  ⟨3363118,3663920⟩,
  ⟨3363082,3663888⟩,
  ⟨3363046,3663856⟩,
  ⟨3363010,3663824⟩,
  ⟨3362974,3663792⟩,
  ⟨3362938,3663760⟩,
  ⟨3362901,3663728⟩,
  ⟨3362865,3663697⟩,
  ⟨3362829,3663665⟩,
  ⟨3362793,3663633⟩,
  ⟨3362757,3663601⟩,
  ⟨3362721,3663569⟩,
  ⟨3362685,3663537⟩
]

theorem screenA353500Block16032_16064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16032 screenA353500Boundary16064 screenA353500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16032 screenA353500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16064_16096 : List CellEndpoint := [
  ⟨3362649,3663505⟩,
  ⟨3362612,3663473⟩,
  ⟨3362576,3663442⟩,
  ⟨3362540,3663410⟩,
  ⟨3362504,3663378⟩,
  ⟨3362468,3663346⟩,
  ⟨3362432,3663314⟩,
  ⟨3362396,3663282⟩,
  ⟨3362360,3663250⟩,
  ⟨3362324,3663218⟩,
  ⟨3362287,3663187⟩,
  ⟨3362251,3663155⟩,
  ⟨3362215,3663123⟩,
  ⟨3362179,3663091⟩,
  ⟨3362143,3663059⟩,
  ⟨3362107,3663027⟩,
  ⟨3362071,3662995⟩,
  ⟨3362035,3662964⟩,
  ⟨3361999,3662932⟩,
  ⟨3361963,3662900⟩,
  ⟨3361926,3662868⟩,
  ⟨3361890,3662836⟩,
  ⟨3361854,3662804⟩,
  ⟨3361818,3662773⟩,
  ⟨3361782,3662741⟩,
  ⟨3361746,3662709⟩,
  ⟨3361710,3662677⟩,
  ⟨3361674,3662645⟩,
  ⟨3361638,3662613⟩,
  ⟨3361602,3662582⟩,
  ⟨3361566,3662550⟩,
  ⟨3361530,3662518⟩
]

theorem screenA353500Block16064_16096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16064 screenA353500Boundary16096 screenA353500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16064 screenA353500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16096_16128 : List CellEndpoint := [
  ⟨3361494,3662486⟩,
  ⟨3361457,3662454⟩,
  ⟨3361421,3662423⟩,
  ⟨3361385,3662391⟩,
  ⟨3361349,3662359⟩,
  ⟨3361313,3662327⟩,
  ⟨3361277,3662295⟩,
  ⟨3361241,3662263⟩,
  ⟨3361205,3662232⟩,
  ⟨3361169,3662200⟩,
  ⟨3361133,3662168⟩,
  ⟨3361097,3662136⟩,
  ⟨3361061,3662104⟩,
  ⟨3361025,3662073⟩,
  ⟨3360989,3662041⟩,
  ⟨3360953,3662009⟩,
  ⟨3360917,3661977⟩,
  ⟨3360881,3661945⟩,
  ⟨3360845,3661914⟩,
  ⟨3360809,3661882⟩,
  ⟨3360773,3661850⟩,
  ⟨3360736,3661818⟩,
  ⟨3360700,3661787⟩,
  ⟨3360664,3661755⟩,
  ⟨3360628,3661723⟩,
  ⟨3360592,3661691⟩,
  ⟨3360556,3661659⟩,
  ⟨3360520,3661628⟩,
  ⟨3360484,3661596⟩,
  ⟨3360448,3661564⟩,
  ⟨3360412,3661532⟩,
  ⟨3360376,3661501⟩
]

theorem screenA353500Block16096_16128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16096 screenA353500Boundary16128 screenA353500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16096 screenA353500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16128_16160 : List CellEndpoint := [
  ⟨3360340,3661469⟩,
  ⟨3360304,3661437⟩,
  ⟨3360268,3661405⟩,
  ⟨3360232,3661374⟩,
  ⟨3360196,3661342⟩,
  ⟨3360160,3661310⟩,
  ⟨3360124,3661278⟩,
  ⟨3360088,3661246⟩,
  ⟨3360052,3661215⟩,
  ⟨3360016,3661183⟩,
  ⟨3359980,3661151⟩,
  ⟨3359944,3661119⟩,
  ⟨3359908,3661088⟩,
  ⟨3359872,3661056⟩,
  ⟨3359836,3661024⟩,
  ⟨3359800,3660993⟩,
  ⟨3359764,3660961⟩,
  ⟨3359728,3660929⟩,
  ⟨3359692,3660897⟩,
  ⟨3359656,3660866⟩,
  ⟨3359620,3660834⟩,
  ⟨3359584,3660802⟩,
  ⟨3359548,3660770⟩,
  ⟨3359512,3660739⟩,
  ⟨3359476,3660707⟩,
  ⟨3359440,3660675⟩,
  ⟨3359404,3660643⟩,
  ⟨3359368,3660612⟩,
  ⟨3359332,3660580⟩,
  ⟨3359296,3660548⟩,
  ⟨3359260,3660517⟩,
  ⟨3359224,3660485⟩
]

theorem screenA353500Block16128_16160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16128 screenA353500Boundary16160 screenA353500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16128 screenA353500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16160_16192 : List CellEndpoint := [
  ⟨3359188,3660453⟩,
  ⟨3359152,3660421⟩,
  ⟨3359117,3660390⟩,
  ⟨3359081,3660358⟩,
  ⟨3359045,3660326⟩,
  ⟨3359009,3660295⟩,
  ⟨3358973,3660263⟩,
  ⟨3358937,3660231⟩,
  ⟨3358901,3660200⟩,
  ⟨3358865,3660168⟩,
  ⟨3358829,3660136⟩,
  ⟨3358793,3660105⟩,
  ⟨3358757,3660073⟩,
  ⟨3358721,3660041⟩,
  ⟨3358685,3660009⟩,
  ⟨3358649,3659978⟩,
  ⟨3358613,3659946⟩,
  ⟨3358577,3659914⟩,
  ⟨3358541,3659883⟩,
  ⟨3358505,3659851⟩,
  ⟨3358470,3659819⟩,
  ⟨3358434,3659788⟩,
  ⟨3358398,3659756⟩,
  ⟨3358362,3659724⟩,
  ⟨3358326,3659693⟩,
  ⟨3358290,3659661⟩,
  ⟨3358254,3659629⟩,
  ⟨3358218,3659598⟩,
  ⟨3358182,3659566⟩,
  ⟨3358146,3659534⟩,
  ⟨3358110,3659503⟩,
  ⟨3358074,3659471⟩
]

theorem screenA353500Block16160_16192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16160 screenA353500Boundary16192 screenA353500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16160 screenA353500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16192_16224 : List CellEndpoint := [
  ⟨3358038,3659439⟩,
  ⟨3358003,3659408⟩,
  ⟨3357967,3659376⟩,
  ⟨3357931,3659344⟩,
  ⟨3357895,3659313⟩,
  ⟨3357859,3659281⟩,
  ⟨3357823,3659249⟩,
  ⟨3357787,3659218⟩,
  ⟨3357751,3659186⟩,
  ⟨3357715,3659155⟩,
  ⟨3357679,3659123⟩,
  ⟨3357644,3659091⟩,
  ⟨3357608,3659060⟩,
  ⟨3357572,3659028⟩,
  ⟨3357536,3658996⟩,
  ⟨3357500,3658965⟩,
  ⟨3357464,3658933⟩,
  ⟨3357428,3658901⟩,
  ⟨3357392,3658870⟩,
  ⟨3357357,3658838⟩,
  ⟨3357321,3658807⟩,
  ⟨3357285,3658775⟩,
  ⟨3357249,3658743⟩,
  ⟨3357213,3658712⟩,
  ⟨3357177,3658680⟩,
  ⟨3357141,3658649⟩,
  ⟨3357105,3658617⟩,
  ⟨3357070,3658585⟩,
  ⟨3357034,3658554⟩,
  ⟨3356998,3658522⟩,
  ⟨3356962,3658491⟩,
  ⟨3356926,3658459⟩
]

theorem screenA353500Block16192_16224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16192 screenA353500Boundary16224 screenA353500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16192 screenA353500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16224_16256 : List CellEndpoint := [
  ⟨3356890,3658427⟩,
  ⟨3356854,3658396⟩,
  ⟨3356819,3658364⟩,
  ⟨3356783,3658333⟩,
  ⟨3356747,3658301⟩,
  ⟨3356711,3658269⟩,
  ⟨3356675,3658238⟩,
  ⟨3356639,3658206⟩,
  ⟨3356604,3658175⟩,
  ⟨3356568,3658143⟩,
  ⟨3356532,3658111⟩,
  ⟨3356496,3658080⟩,
  ⟨3356460,3658048⟩,
  ⟨3356424,3658017⟩,
  ⟨3356389,3657985⟩,
  ⟨3356353,3657953⟩,
  ⟨3356317,3657922⟩,
  ⟨3356281,3657890⟩,
  ⟨3356245,3657859⟩,
  ⟨3356209,3657827⟩,
  ⟨3356174,3657796⟩,
  ⟨3356138,3657764⟩,
  ⟨3356102,3657733⟩,
  ⟨3356066,3657701⟩,
  ⟨3356030,3657669⟩,
  ⟨3355995,3657638⟩,
  ⟨3355959,3657606⟩,
  ⟨3355923,3657575⟩,
  ⟨3355887,3657543⟩,
  ⟨3355851,3657512⟩,
  ⟨3355816,3657480⟩,
  ⟨3355780,3657449⟩
]

theorem screenA353500Block16224_16256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16224 screenA353500Boundary16256 screenA353500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16224 screenA353500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16256_16288 : List CellEndpoint := [
  ⟨3355744,3657417⟩,
  ⟨3355708,3657385⟩,
  ⟨3355672,3657354⟩,
  ⟨3355637,3657322⟩,
  ⟨3355601,3657291⟩,
  ⟨3355565,3657259⟩,
  ⟨3355529,3657228⟩,
  ⟨3355493,3657196⟩,
  ⟨3355458,3657165⟩,
  ⟨3355422,3657133⟩,
  ⟨3355386,3657102⟩,
  ⟨3355350,3657070⟩,
  ⟨3355314,3657039⟩,
  ⟨3355279,3657007⟩,
  ⟨3355243,3656976⟩,
  ⟨3355207,3656944⟩,
  ⟨3355171,3656912⟩,
  ⟨3355135,3656881⟩,
  ⟨3355100,3656849⟩,
  ⟨3355064,3656818⟩,
  ⟨3355028,3656786⟩,
  ⟨3354992,3656755⟩,
  ⟨3354957,3656723⟩,
  ⟨3354921,3656692⟩,
  ⟨3354885,3656660⟩,
  ⟨3354849,3656629⟩,
  ⟨3354814,3656597⟩,
  ⟨3354778,3656566⟩,
  ⟨3354742,3656534⟩,
  ⟨3354706,3656503⟩,
  ⟨3354671,3656471⟩,
  ⟨3354635,3656440⟩
]

theorem screenA353500Block16256_16288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16256 screenA353500Boundary16288 screenA353500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16256 screenA353500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16288_16320 : List CellEndpoint := [
  ⟨3354599,3656408⟩,
  ⟨3354563,3656377⟩,
  ⟨3354528,3656345⟩,
  ⟨3354492,3656314⟩,
  ⟨3354456,3656282⟩,
  ⟨3354420,3656251⟩,
  ⟨3354385,3656219⟩,
  ⟨3354349,3656188⟩,
  ⟨3354313,3656157⟩,
  ⟨3354277,3656125⟩,
  ⟨3354242,3656094⟩,
  ⟨3354206,3656062⟩,
  ⟨3354170,3656031⟩,
  ⟨3354134,3655999⟩,
  ⟨3354099,3655968⟩,
  ⟨3354063,3655936⟩,
  ⟨3354027,3655905⟩,
  ⟨3353992,3655873⟩,
  ⟨3353956,3655842⟩,
  ⟨3353920,3655810⟩,
  ⟨3353884,3655779⟩,
  ⟨3353849,3655747⟩,
  ⟨3353813,3655716⟩,
  ⟨3353777,3655685⟩,
  ⟨3353742,3655653⟩,
  ⟨3353706,3655622⟩,
  ⟨3353670,3655590⟩,
  ⟨3353634,3655559⟩,
  ⟨3353599,3655527⟩,
  ⟨3353563,3655496⟩,
  ⟨3353527,3655464⟩,
  ⟨3353492,3655433⟩
]

theorem screenA353500Block16288_16320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16288 screenA353500Boundary16320 screenA353500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16288 screenA353500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16320_16352 : List CellEndpoint := [
  ⟨3353456,3655402⟩,
  ⟨3353420,3655370⟩,
  ⟨3353385,3655339⟩,
  ⟨3353349,3655307⟩,
  ⟨3353313,3655276⟩,
  ⟨3353278,3655244⟩,
  ⟨3353242,3655213⟩,
  ⟨3353206,3655182⟩,
  ⟨3353170,3655150⟩,
  ⟨3353135,3655119⟩,
  ⟨3353099,3655087⟩,
  ⟨3353063,3655056⟩,
  ⟨3353028,3655024⟩,
  ⟨3352992,3654993⟩,
  ⟨3352956,3654962⟩,
  ⟨3352921,3654930⟩,
  ⟨3352885,3654899⟩,
  ⟨3352849,3654867⟩,
  ⟨3352814,3654836⟩,
  ⟨3352778,3654805⟩,
  ⟨3352742,3654773⟩,
  ⟨3352707,3654742⟩,
  ⟨3352671,3654710⟩,
  ⟨3352635,3654679⟩,
  ⟨3352600,3654648⟩,
  ⟨3352564,3654616⟩,
  ⟨3352528,3654585⟩,
  ⟨3352493,3654553⟩,
  ⟨3352457,3654522⟩,
  ⟨3352421,3654491⟩,
  ⟨3352386,3654459⟩,
  ⟨3352350,3654428⟩
]

theorem screenA353500Block16320_16352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16320 screenA353500Boundary16352 screenA353500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16320 screenA353500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows16352_16384 : List CellEndpoint := [
  ⟨3352315,3654396⟩,
  ⟨3352279,3654365⟩,
  ⟨3352243,3654334⟩,
  ⟨3352208,3654302⟩,
  ⟨3352172,3654271⟩,
  ⟨3352136,3654240⟩,
  ⟨3352101,3654208⟩,
  ⟨3352065,3654177⟩,
  ⟨3352029,3654145⟩,
  ⟨3351994,3654114⟩,
  ⟨3351958,3654083⟩,
  ⟨3351923,3654051⟩,
  ⟨3351887,3654020⟩,
  ⟨3351851,3653989⟩,
  ⟨3351816,3653957⟩,
  ⟨3351780,3653926⟩,
  ⟨3351745,3653894⟩,
  ⟨3351709,3653863⟩,
  ⟨3351673,3653832⟩,
  ⟨3351638,3653800⟩,
  ⟨3351602,3653769⟩,
  ⟨3351566,3653738⟩,
  ⟨3351531,3653706⟩,
  ⟨3351495,3653675⟩,
  ⟨3351460,3653644⟩,
  ⟨3351424,3653612⟩,
  ⟨3351388,3653581⟩,
  ⟨3351353,3653550⟩,
  ⟨3351317,3653518⟩,
  ⟨3351282,3653487⟩,
  ⟨3351246,3653456⟩,
  ⟨3351210,3653424⟩
]

theorem screenA353500Block16352_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16352 screenA353500Boundary16384 screenA353500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 16352 screenA353500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15872_15936 : List CellEndpoint := screenA353500Rows15872_15904++screenA353500Rows15904_15936
theorem screenA353500Block15872_15936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15872 screenA353500Boundary15936 screenA353500Rows15872_15936 :=
  screenA353500Block15872_15904.append screenA353500Block15904_15936

def screenA353500Rows15936_16000 : List CellEndpoint := screenA353500Rows15936_15968++screenA353500Rows15968_16000
theorem screenA353500Block15936_16000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15936 screenA353500Boundary16000 screenA353500Rows15936_16000 :=
  screenA353500Block15936_15968.append screenA353500Block15968_16000

def screenA353500Rows15872_16000 : List CellEndpoint := screenA353500Rows15872_15936++screenA353500Rows15936_16000
theorem screenA353500Block15872_16000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15872 screenA353500Boundary16000 screenA353500Rows15872_16000 :=
  screenA353500Block15872_15936.append screenA353500Block15936_16000

def screenA353500Rows16000_16064 : List CellEndpoint := screenA353500Rows16000_16032++screenA353500Rows16032_16064
theorem screenA353500Block16000_16064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16000 screenA353500Boundary16064 screenA353500Rows16000_16064 :=
  screenA353500Block16000_16032.append screenA353500Block16032_16064

def screenA353500Rows16064_16128 : List CellEndpoint := screenA353500Rows16064_16096++screenA353500Rows16096_16128
theorem screenA353500Block16064_16128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16064 screenA353500Boundary16128 screenA353500Rows16064_16128 :=
  screenA353500Block16064_16096.append screenA353500Block16096_16128

def screenA353500Rows16000_16128 : List CellEndpoint := screenA353500Rows16000_16064++screenA353500Rows16064_16128
theorem screenA353500Block16000_16128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16000 screenA353500Boundary16128 screenA353500Rows16000_16128 :=
  screenA353500Block16000_16064.append screenA353500Block16064_16128

def screenA353500Rows15872_16128 : List CellEndpoint := screenA353500Rows15872_16000++screenA353500Rows16000_16128
theorem screenA353500Block15872_16128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15872 screenA353500Boundary16128 screenA353500Rows15872_16128 :=
  screenA353500Block15872_16000.append screenA353500Block16000_16128

def screenA353500Rows16128_16192 : List CellEndpoint := screenA353500Rows16128_16160++screenA353500Rows16160_16192
theorem screenA353500Block16128_16192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16128 screenA353500Boundary16192 screenA353500Rows16128_16192 :=
  screenA353500Block16128_16160.append screenA353500Block16160_16192

def screenA353500Rows16192_16256 : List CellEndpoint := screenA353500Rows16192_16224++screenA353500Rows16224_16256
theorem screenA353500Block16192_16256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16192 screenA353500Boundary16256 screenA353500Rows16192_16256 :=
  screenA353500Block16192_16224.append screenA353500Block16224_16256

def screenA353500Rows16128_16256 : List CellEndpoint := screenA353500Rows16128_16192++screenA353500Rows16192_16256
theorem screenA353500Block16128_16256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16128 screenA353500Boundary16256 screenA353500Rows16128_16256 :=
  screenA353500Block16128_16192.append screenA353500Block16192_16256

def screenA353500Rows16256_16320 : List CellEndpoint := screenA353500Rows16256_16288++screenA353500Rows16288_16320
theorem screenA353500Block16256_16320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16256 screenA353500Boundary16320 screenA353500Rows16256_16320 :=
  screenA353500Block16256_16288.append screenA353500Block16288_16320

def screenA353500Rows16320_16384 : List CellEndpoint := screenA353500Rows16320_16352++screenA353500Rows16352_16384
theorem screenA353500Block16320_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16320 screenA353500Boundary16384 screenA353500Rows16320_16384 :=
  screenA353500Block16320_16352.append screenA353500Block16352_16384

def screenA353500Rows16256_16384 : List CellEndpoint := screenA353500Rows16256_16320++screenA353500Rows16320_16384
theorem screenA353500Block16256_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16256 screenA353500Boundary16384 screenA353500Rows16256_16384 :=
  screenA353500Block16256_16320.append screenA353500Block16320_16384

def screenA353500Rows16128_16384 : List CellEndpoint := screenA353500Rows16128_16256++screenA353500Rows16256_16384
theorem screenA353500Block16128_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary16128 screenA353500Boundary16384 screenA353500Rows16128_16384 :=
  screenA353500Block16128_16256.append screenA353500Block16256_16384

def screenA353500Rows15872_16384 : List CellEndpoint := screenA353500Rows15872_16128++screenA353500Rows16128_16384
theorem screenA353500Block15872_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15872 screenA353500Boundary16384 screenA353500Rows15872_16384 :=
  screenA353500Block15872_16128.append screenA353500Block16128_16384

end V8.RealModel.ScreenGrid
