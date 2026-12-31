import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows07168_07200 : List CellEndpoint := [
  ⟨3744055,4011618⟩,
  ⟨3743985,4011552⟩,
  ⟨3743914,4011486⟩,
  ⟨3743844,4011420⟩,
  ⟨3743774,4011355⟩,
  ⟨3743704,4011289⟩,
  ⟨3743634,4011223⟩,
  ⟨3743564,4011157⟩,
  ⟨3743493,4011091⟩,
  ⟨3743423,4011026⟩,
  ⟨3743353,4010960⟩,
  ⟨3743283,4010894⟩,
  ⟨3743213,4010828⟩,
  ⟨3743143,4010762⟩,
  ⟨3743073,4010697⟩,
  ⟨3743003,4010631⟩,
  ⟨3742933,4010565⟩,
  ⟨3742862,4010500⟩,
  ⟨3742792,4010434⟩,
  ⟨3742722,4010368⟩,
  ⟨3742652,4010302⟩,
  ⟨3742582,4010237⟩,
  ⟨3742512,4010171⟩,
  ⟨3742442,4010105⟩,
  ⟨3742372,4010040⟩,
  ⟨3742302,4009974⟩,
  ⟨3742232,4009908⟩,
  ⟨3742162,4009843⟩,
  ⟨3742092,4009777⟩,
  ⟨3742022,4009711⟩,
  ⟨3741952,4009646⟩,
  ⟨3741882,4009580⟩
]

theorem screenA294200Block07168_07200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary07200 screenA294200Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7168 screenA294200Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07200_07232 : List CellEndpoint := [
  ⟨3741812,4009515⟩,
  ⟨3741742,4009449⟩,
  ⟨3741672,4009383⟩,
  ⟨3741603,4009318⟩,
  ⟨3741533,4009252⟩,
  ⟨3741463,4009187⟩,
  ⟨3741393,4009121⟩,
  ⟨3741323,4009056⟩,
  ⟨3741253,4008990⟩,
  ⟨3741183,4008925⟩,
  ⟨3741113,4008859⟩,
  ⟨3741043,4008794⟩,
  ⟨3740974,4008728⟩,
  ⟨3740904,4008663⟩,
  ⟨3740834,4008597⟩,
  ⟨3740764,4008532⟩,
  ⟨3740694,4008466⟩,
  ⟨3740625,4008401⟩,
  ⟨3740555,4008335⟩,
  ⟨3740485,4008270⟩,
  ⟨3740415,4008204⟩,
  ⟨3740345,4008139⟩,
  ⟨3740276,4008074⟩,
  ⟨3740206,4008008⟩,
  ⟨3740136,4007943⟩,
  ⟨3740066,4007877⟩,
  ⟨3739997,4007812⟩,
  ⟨3739927,4007747⟩,
  ⟨3739857,4007681⟩,
  ⟨3739787,4007616⟩,
  ⟨3739718,4007550⟩,
  ⟨3739648,4007485⟩
]

theorem screenA294200Block07200_07232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07200 screenA294200Boundary07232 screenA294200Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7200 screenA294200Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07232_07264 : List CellEndpoint := [
  ⟨3739578,4007420⟩,
  ⟨3739509,4007354⟩,
  ⟨3739439,4007289⟩,
  ⟨3739369,4007224⟩,
  ⟨3739300,4007158⟩,
  ⟨3739230,4007093⟩,
  ⟨3739161,4007028⟩,
  ⟨3739091,4006963⟩,
  ⟨3739021,4006897⟩,
  ⟨3738952,4006832⟩,
  ⟨3738882,4006767⟩,
  ⟨3738813,4006702⟩,
  ⟨3738743,4006636⟩,
  ⟨3738673,4006571⟩,
  ⟨3738604,4006506⟩,
  ⟨3738534,4006441⟩,
  ⟨3738465,4006375⟩,
  ⟨3738395,4006310⟩,
  ⟨3738326,4006245⟩,
  ⟨3738256,4006180⟩,
  ⟨3738187,4006115⟩,
  ⟨3738117,4006049⟩,
  ⟨3738048,4005984⟩,
  ⟨3737978,4005919⟩,
  ⟨3737909,4005854⟩,
  ⟨3737839,4005789⟩,
  ⟨3737770,4005724⟩,
  ⟨3737700,4005659⟩,
  ⟨3737631,4005593⟩,
  ⟨3737561,4005528⟩,
  ⟨3737492,4005463⟩,
  ⟨3737423,4005398⟩
]

theorem screenA294200Block07232_07264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07232 screenA294200Boundary07264 screenA294200Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7232 screenA294200Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07264_07296 : List CellEndpoint := [
  ⟨3737353,4005333⟩,
  ⟨3737284,4005268⟩,
  ⟨3737214,4005203⟩,
  ⟨3737145,4005138⟩,
  ⟨3737076,4005073⟩,
  ⟨3737006,4005008⟩,
  ⟨3736937,4004943⟩,
  ⟨3736867,4004878⟩,
  ⟨3736798,4004813⟩,
  ⟨3736729,4004748⟩,
  ⟨3736659,4004683⟩,
  ⟨3736590,4004618⟩,
  ⟨3736521,4004553⟩,
  ⟨3736452,4004488⟩,
  ⟨3736382,4004423⟩,
  ⟨3736313,4004358⟩,
  ⟨3736244,4004293⟩,
  ⟨3736174,4004228⟩,
  ⟨3736105,4004163⟩,
  ⟨3736036,4004098⟩,
  ⟨3735967,4004033⟩,
  ⟨3735897,4003968⟩,
  ⟨3735828,4003903⟩,
  ⟨3735759,4003838⟩,
  ⟨3735690,4003774⟩,
  ⟨3735621,4003709⟩,
  ⟨3735551,4003644⟩,
  ⟨3735482,4003579⟩,
  ⟨3735413,4003514⟩,
  ⟨3735344,4003449⟩,
  ⟨3735275,4003384⟩,
  ⟨3735206,4003319⟩
]

theorem screenA294200Block07264_07296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07264 screenA294200Boundary07296 screenA294200Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7264 screenA294200Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07296_07328 : List CellEndpoint := [
  ⟨3735136,4003255⟩,
  ⟨3735067,4003190⟩,
  ⟨3734998,4003125⟩,
  ⟨3734929,4003060⟩,
  ⟨3734860,4002995⟩,
  ⟨3734791,4002931⟩,
  ⟨3734722,4002866⟩,
  ⟨3734653,4002801⟩,
  ⟨3734583,4002736⟩,
  ⟨3734514,4002672⟩,
  ⟨3734445,4002607⟩,
  ⟨3734376,4002542⟩,
  ⟨3734307,4002477⟩,
  ⟨3734238,4002413⟩,
  ⟨3734169,4002348⟩,
  ⟨3734100,4002283⟩,
  ⟨3734031,4002218⟩,
  ⟨3733962,4002154⟩,
  ⟨3733893,4002089⟩,
  ⟨3733824,4002024⟩,
  ⟨3733755,4001960⟩,
  ⟨3733686,4001895⟩,
  ⟨3733617,4001830⟩,
  ⟨3733548,4001766⟩,
  ⟨3733479,4001701⟩,
  ⟨3733410,4001637⟩,
  ⟨3733341,4001572⟩,
  ⟨3733272,4001507⟩,
  ⟨3733203,4001443⟩,
  ⟨3733135,4001378⟩,
  ⟨3733066,4001313⟩,
  ⟨3732997,4001249⟩
]

theorem screenA294200Block07296_07328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07296 screenA294200Boundary07328 screenA294200Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7296 screenA294200Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07328_07360 : List CellEndpoint := [
  ⟨3732928,4001184⟩,
  ⟨3732859,4001120⟩,
  ⟨3732790,4001055⟩,
  ⟨3732721,4000991⟩,
  ⟨3732652,4000926⟩,
  ⟨3732583,4000862⟩,
  ⟨3732515,4000797⟩,
  ⟨3732446,4000733⟩,
  ⟨3732377,4000668⟩,
  ⟨3732308,4000604⟩,
  ⟨3732239,4000539⟩,
  ⟨3732171,4000475⟩,
  ⟨3732102,4000410⟩,
  ⟨3732033,4000346⟩,
  ⟨3731964,4000281⟩,
  ⟨3731895,4000217⟩,
  ⟨3731827,4000152⟩,
  ⟨3731758,4000088⟩,
  ⟨3731689,4000023⟩,
  ⟨3731620,3999959⟩,
  ⟨3731552,3999894⟩,
  ⟨3731483,3999830⟩,
  ⟨3731414,3999766⟩,
  ⟨3731346,3999701⟩,
  ⟨3731277,3999637⟩,
  ⟨3731208,3999573⟩,
  ⟨3731140,3999508⟩,
  ⟨3731071,3999444⟩,
  ⟨3731002,3999379⟩,
  ⟨3730934,3999315⟩,
  ⟨3730865,3999251⟩,
  ⟨3730796,3999186⟩
]

theorem screenA294200Block07328_07360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07328 screenA294200Boundary07360 screenA294200Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7328 screenA294200Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07360_07392 : List CellEndpoint := [
  ⟨3730728,3999122⟩,
  ⟨3730659,3999058⟩,
  ⟨3730590,3998993⟩,
  ⟨3730522,3998929⟩,
  ⟨3730453,3998865⟩,
  ⟨3730385,3998801⟩,
  ⟨3730316,3998736⟩,
  ⟨3730247,3998672⟩,
  ⟨3730179,3998608⟩,
  ⟨3730110,3998543⟩,
  ⟨3730042,3998479⟩,
  ⟨3729973,3998415⟩,
  ⟨3729905,3998351⟩,
  ⟨3729836,3998287⟩,
  ⟨3729768,3998222⟩,
  ⟨3729699,3998158⟩,
  ⟨3729631,3998094⟩,
  ⟨3729562,3998030⟩,
  ⟨3729494,3997966⟩,
  ⟨3729425,3997901⟩,
  ⟨3729357,3997837⟩,
  ⟨3729288,3997773⟩,
  ⟨3729220,3997709⟩,
  ⟨3729151,3997645⟩,
  ⟨3729083,3997581⟩,
  ⟨3729015,3997516⟩,
  ⟨3728946,3997452⟩,
  ⟨3728878,3997388⟩,
  ⟨3728809,3997324⟩,
  ⟨3728741,3997260⟩,
  ⟨3728673,3997196⟩,
  ⟨3728604,3997132⟩
]

theorem screenA294200Block07360_07392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07360 screenA294200Boundary07392 screenA294200Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7360 screenA294200Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07392_07424 : List CellEndpoint := [
  ⟨3728536,3997068⟩,
  ⟨3728467,3997004⟩,
  ⟨3728399,3996940⟩,
  ⟨3728331,3996876⟩,
  ⟨3728262,3996812⟩,
  ⟨3728194,3996748⟩,
  ⟨3728126,3996684⟩,
  ⟨3728057,3996619⟩,
  ⟨3727989,3996555⟩,
  ⟨3727921,3996491⟩,
  ⟨3727853,3996427⟩,
  ⟨3727784,3996363⟩,
  ⟨3727716,3996299⟩,
  ⟨3727648,3996236⟩,
  ⟨3727579,3996172⟩,
  ⟨3727511,3996108⟩,
  ⟨3727443,3996044⟩,
  ⟨3727375,3995980⟩,
  ⟨3727306,3995916⟩,
  ⟨3727238,3995852⟩,
  ⟨3727170,3995788⟩,
  ⟨3727102,3995724⟩,
  ⟨3727034,3995660⟩,
  ⟨3726965,3995596⟩,
  ⟨3726897,3995532⟩,
  ⟨3726829,3995468⟩,
  ⟨3726761,3995405⟩,
  ⟨3726693,3995341⟩,
  ⟨3726625,3995277⟩,
  ⟨3726556,3995213⟩,
  ⟨3726488,3995149⟩,
  ⟨3726420,3995085⟩
]

theorem screenA294200Block07392_07424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07392 screenA294200Boundary07424 screenA294200Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7392 screenA294200Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07424_07456 : List CellEndpoint := [
  ⟨3726352,3995021⟩,
  ⟨3726284,3994958⟩,
  ⟨3726216,3994894⟩,
  ⟨3726148,3994830⟩,
  ⟨3726080,3994766⟩,
  ⟨3726012,3994702⟩,
  ⟨3725943,3994639⟩,
  ⟨3725875,3994575⟩,
  ⟨3725807,3994511⟩,
  ⟨3725739,3994447⟩,
  ⟨3725671,3994384⟩,
  ⟨3725603,3994320⟩,
  ⟨3725535,3994256⟩,
  ⟨3725467,3994192⟩,
  ⟨3725399,3994129⟩,
  ⟨3725331,3994065⟩,
  ⟨3725263,3994001⟩,
  ⟨3725195,3993938⟩,
  ⟨3725127,3993874⟩,
  ⟨3725059,3993810⟩,
  ⟨3724991,3993746⟩,
  ⟨3724923,3993683⟩,
  ⟨3724855,3993619⟩,
  ⟨3724787,3993556⟩,
  ⟨3724719,3993492⟩,
  ⟨3724652,3993428⟩,
  ⟨3724584,3993365⟩,
  ⟨3724516,3993301⟩,
  ⟨3724448,3993237⟩,
  ⟨3724380,3993174⟩,
  ⟨3724312,3993110⟩,
  ⟨3724244,3993047⟩
]

theorem screenA294200Block07424_07456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07424 screenA294200Boundary07456 screenA294200Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7424 screenA294200Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07456_07488 : List CellEndpoint := [
  ⟨3724176,3992983⟩,
  ⟨3724108,3992919⟩,
  ⟨3724041,3992856⟩,
  ⟨3723973,3992792⟩,
  ⟨3723905,3992729⟩,
  ⟨3723837,3992665⟩,
  ⟨3723769,3992602⟩,
  ⟨3723701,3992538⟩,
  ⟨3723634,3992475⟩,
  ⟨3723566,3992411⟩,
  ⟨3723498,3992348⟩,
  ⟨3723430,3992284⟩,
  ⟨3723362,3992221⟩,
  ⟨3723295,3992157⟩,
  ⟨3723227,3992094⟩,
  ⟨3723159,3992030⟩,
  ⟨3723091,3991967⟩,
  ⟨3723024,3991903⟩,
  ⟨3722956,3991840⟩,
  ⟨3722888,3991776⟩,
  ⟨3722821,3991713⟩,
  ⟨3722753,3991649⟩,
  ⟨3722685,3991586⟩,
  ⟨3722617,3991523⟩,
  ⟨3722550,3991459⟩,
  ⟨3722482,3991396⟩,
  ⟨3722414,3991332⟩,
  ⟨3722347,3991269⟩,
  ⟨3722279,3991206⟩,
  ⟨3722212,3991142⟩,
  ⟨3722144,3991079⟩,
  ⟨3722076,3991016⟩
]

theorem screenA294200Block07456_07488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07456 screenA294200Boundary07488 screenA294200Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7456 screenA294200Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07488_07520 : List CellEndpoint := [
  ⟨3722009,3990952⟩,
  ⟨3721941,3990889⟩,
  ⟨3721873,3990826⟩,
  ⟨3721806,3990762⟩,
  ⟨3721738,3990699⟩,
  ⟨3721671,3990636⟩,
  ⟨3721603,3990572⟩,
  ⟨3721536,3990509⟩,
  ⟨3721468,3990446⟩,
  ⟨3721400,3990383⟩,
  ⟨3721333,3990319⟩,
  ⟨3721265,3990256⟩,
  ⟨3721198,3990193⟩,
  ⟨3721130,3990130⟩,
  ⟨3721063,3990066⟩,
  ⟨3720995,3990003⟩,
  ⟨3720928,3989940⟩,
  ⟨3720860,3989877⟩,
  ⟨3720793,3989813⟩,
  ⟨3720725,3989750⟩,
  ⟨3720658,3989687⟩,
  ⟨3720591,3989624⟩,
  ⟨3720523,3989561⟩,
  ⟨3720456,3989498⟩,
  ⟨3720388,3989434⟩,
  ⟨3720321,3989371⟩,
  ⟨3720253,3989308⟩,
  ⟨3720186,3989245⟩,
  ⟨3720119,3989182⟩,
  ⟨3720051,3989119⟩,
  ⟨3719984,3989056⟩,
  ⟨3719916,3988992⟩
]

theorem screenA294200Block07488_07520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07488 screenA294200Boundary07520 screenA294200Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7488 screenA294200Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07520_07552 : List CellEndpoint := [
  ⟨3719849,3988929⟩,
  ⟨3719782,3988866⟩,
  ⟨3719714,3988803⟩,
  ⟨3719647,3988740⟩,
  ⟨3719580,3988677⟩,
  ⟨3719512,3988614⟩,
  ⟨3719445,3988551⟩,
  ⟨3719378,3988488⟩,
  ⟨3719310,3988425⟩,
  ⟨3719243,3988362⟩,
  ⟨3719176,3988299⟩,
  ⟨3719108,3988236⟩,
  ⟨3719041,3988173⟩,
  ⟨3718974,3988110⟩,
  ⟨3718907,3988047⟩,
  ⟨3718839,3987984⟩,
  ⟨3718772,3987921⟩,
  ⟨3718705,3987858⟩,
  ⟨3718638,3987795⟩,
  ⟨3718570,3987732⟩,
  ⟨3718503,3987669⟩,
  ⟨3718436,3987606⟩,
  ⟨3718369,3987543⟩,
  ⟨3718302,3987480⟩,
  ⟨3718234,3987417⟩,
  ⟨3718167,3987354⟩,
  ⟨3718100,3987291⟩,
  ⟨3718033,3987228⟩,
  ⟨3717966,3987166⟩,
  ⟨3717899,3987103⟩,
  ⟨3717831,3987040⟩,
  ⟨3717764,3986977⟩
]

theorem screenA294200Block07520_07552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07520 screenA294200Boundary07552 screenA294200Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7520 screenA294200Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07552_07584 : List CellEndpoint := [
  ⟨3717697,3986914⟩,
  ⟨3717630,3986851⟩,
  ⟨3717563,3986788⟩,
  ⟨3717496,3986726⟩,
  ⟨3717429,3986663⟩,
  ⟨3717362,3986600⟩,
  ⟨3717295,3986537⟩,
  ⟨3717228,3986474⟩,
  ⟨3717160,3986411⟩,
  ⟨3717093,3986349⟩,
  ⟨3717026,3986286⟩,
  ⟨3716959,3986223⟩,
  ⟨3716892,3986160⟩,
  ⟨3716825,3986098⟩,
  ⟨3716758,3986035⟩,
  ⟨3716691,3985972⟩,
  ⟨3716624,3985909⟩,
  ⟨3716557,3985847⟩,
  ⟨3716490,3985784⟩,
  ⟨3716423,3985721⟩,
  ⟨3716356,3985658⟩,
  ⟨3716289,3985596⟩,
  ⟨3716222,3985533⟩,
  ⟨3716155,3985470⟩,
  ⟨3716088,3985408⟩,
  ⟨3716022,3985345⟩,
  ⟨3715955,3985282⟩,
  ⟨3715888,3985220⟩,
  ⟨3715821,3985157⟩,
  ⟨3715754,3985094⟩,
  ⟨3715687,3985032⟩,
  ⟨3715620,3984969⟩
]

theorem screenA294200Block07552_07584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07552 screenA294200Boundary07584 screenA294200Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7552 screenA294200Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07584_07616 : List CellEndpoint := [
  ⟨3715553,3984906⟩,
  ⟨3715486,3984844⟩,
  ⟨3715419,3984781⟩,
  ⟨3715353,3984719⟩,
  ⟨3715286,3984656⟩,
  ⟨3715219,3984593⟩,
  ⟨3715152,3984531⟩,
  ⟨3715085,3984468⟩,
  ⟨3715018,3984406⟩,
  ⟨3714952,3984343⟩,
  ⟨3714885,3984281⟩,
  ⟨3714818,3984218⟩,
  ⟨3714751,3984155⟩,
  ⟨3714684,3984093⟩,
  ⟨3714618,3984030⟩,
  ⟨3714551,3983968⟩,
  ⟨3714484,3983905⟩,
  ⟨3714417,3983843⟩,
  ⟨3714351,3983780⟩,
  ⟨3714284,3983718⟩,
  ⟨3714217,3983655⟩,
  ⟨3714150,3983593⟩,
  ⟨3714084,3983530⟩,
  ⟨3714017,3983468⟩,
  ⟨3713950,3983406⟩,
  ⟨3713884,3983343⟩,
  ⟨3713817,3983281⟩,
  ⟨3713750,3983218⟩,
  ⟨3713684,3983156⟩,
  ⟨3713617,3983093⟩,
  ⟨3713550,3983031⟩,
  ⟨3713484,3982969⟩
]

theorem screenA294200Block07584_07616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07584 screenA294200Boundary07616 screenA294200Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7584 screenA294200Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07616_07648 : List CellEndpoint := [
  ⟨3713417,3982906⟩,
  ⟨3713350,3982844⟩,
  ⟨3713284,3982781⟩,
  ⟨3713217,3982719⟩,
  ⟨3713151,3982657⟩,
  ⟨3713084,3982594⟩,
  ⟨3713017,3982532⟩,
  ⟨3712951,3982470⟩,
  ⟨3712884,3982407⟩,
  ⟨3712818,3982345⟩,
  ⟨3712751,3982283⟩,
  ⟨3712684,3982220⟩,
  ⟨3712618,3982158⟩,
  ⟨3712551,3982096⟩,
  ⟨3712485,3982034⟩,
  ⟨3712418,3981971⟩,
  ⟨3712352,3981909⟩,
  ⟨3712285,3981847⟩,
  ⟨3712219,3981784⟩,
  ⟨3712152,3981722⟩,
  ⟨3712086,3981660⟩,
  ⟨3712019,3981598⟩,
  ⟨3711953,3981536⟩,
  ⟨3711886,3981473⟩,
  ⟨3711820,3981411⟩,
  ⟨3711753,3981349⟩,
  ⟨3711687,3981287⟩,
  ⟨3711621,3981224⟩,
  ⟨3711554,3981162⟩,
  ⟨3711488,3981100⟩,
  ⟨3711421,3981038⟩,
  ⟨3711355,3980976⟩
]

theorem screenA294200Block07616_07648 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07616 screenA294200Boundary07648 screenA294200Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7616 screenA294200Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07648_07680 : List CellEndpoint := [
  ⟨3711289,3980914⟩,
  ⟨3711222,3980851⟩,
  ⟨3711156,3980789⟩,
  ⟨3711089,3980727⟩,
  ⟨3711023,3980665⟩,
  ⟨3710957,3980603⟩,
  ⟨3710890,3980541⟩,
  ⟨3710824,3980479⟩,
  ⟨3710758,3980417⟩,
  ⟨3710691,3980355⟩,
  ⟨3710625,3980292⟩,
  ⟨3710559,3980230⟩,
  ⟨3710492,3980168⟩,
  ⟨3710426,3980106⟩,
  ⟨3710360,3980044⟩,
  ⟨3710293,3979982⟩,
  ⟨3710227,3979920⟩,
  ⟨3710161,3979858⟩,
  ⟨3710095,3979796⟩,
  ⟨3710028,3979734⟩,
  ⟨3709962,3979672⟩,
  ⟨3709896,3979610⟩,
  ⟨3709830,3979548⟩,
  ⟨3709763,3979486⟩,
  ⟨3709697,3979424⟩,
  ⟨3709631,3979362⟩,
  ⟨3709565,3979300⟩,
  ⟨3709498,3979238⟩,
  ⟨3709432,3979176⟩,
  ⟨3709366,3979114⟩,
  ⟨3709300,3979052⟩,
  ⟨3709234,3978990⟩
]

theorem screenA294200Block07648_07680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07648 screenA294200Boundary07680 screenA294200Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7648 screenA294200Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07168_07232 : List CellEndpoint := screenA294200Rows07168_07200++screenA294200Rows07200_07232
theorem screenA294200Block07168_07232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary07232 screenA294200Rows07168_07232 :=
  screenA294200Block07168_07200.append screenA294200Block07200_07232

def screenA294200Rows07232_07296 : List CellEndpoint := screenA294200Rows07232_07264++screenA294200Rows07264_07296
theorem screenA294200Block07232_07296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07232 screenA294200Boundary07296 screenA294200Rows07232_07296 :=
  screenA294200Block07232_07264.append screenA294200Block07264_07296

def screenA294200Rows07168_07296 : List CellEndpoint := screenA294200Rows07168_07232++screenA294200Rows07232_07296
theorem screenA294200Block07168_07296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary07296 screenA294200Rows07168_07296 :=
  screenA294200Block07168_07232.append screenA294200Block07232_07296

def screenA294200Rows07296_07360 : List CellEndpoint := screenA294200Rows07296_07328++screenA294200Rows07328_07360
theorem screenA294200Block07296_07360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07296 screenA294200Boundary07360 screenA294200Rows07296_07360 :=
  screenA294200Block07296_07328.append screenA294200Block07328_07360

def screenA294200Rows07360_07424 : List CellEndpoint := screenA294200Rows07360_07392++screenA294200Rows07392_07424
theorem screenA294200Block07360_07424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07360 screenA294200Boundary07424 screenA294200Rows07360_07424 :=
  screenA294200Block07360_07392.append screenA294200Block07392_07424

def screenA294200Rows07296_07424 : List CellEndpoint := screenA294200Rows07296_07360++screenA294200Rows07360_07424
theorem screenA294200Block07296_07424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07296 screenA294200Boundary07424 screenA294200Rows07296_07424 :=
  screenA294200Block07296_07360.append screenA294200Block07360_07424

def screenA294200Rows07168_07424 : List CellEndpoint := screenA294200Rows07168_07296++screenA294200Rows07296_07424
theorem screenA294200Block07168_07424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary07424 screenA294200Rows07168_07424 :=
  screenA294200Block07168_07296.append screenA294200Block07296_07424

def screenA294200Rows07424_07488 : List CellEndpoint := screenA294200Rows07424_07456++screenA294200Rows07456_07488
theorem screenA294200Block07424_07488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07424 screenA294200Boundary07488 screenA294200Rows07424_07488 :=
  screenA294200Block07424_07456.append screenA294200Block07456_07488

def screenA294200Rows07488_07552 : List CellEndpoint := screenA294200Rows07488_07520++screenA294200Rows07520_07552
theorem screenA294200Block07488_07552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07488 screenA294200Boundary07552 screenA294200Rows07488_07552 :=
  screenA294200Block07488_07520.append screenA294200Block07520_07552

def screenA294200Rows07424_07552 : List CellEndpoint := screenA294200Rows07424_07488++screenA294200Rows07488_07552
theorem screenA294200Block07424_07552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07424 screenA294200Boundary07552 screenA294200Rows07424_07552 :=
  screenA294200Block07424_07488.append screenA294200Block07488_07552

def screenA294200Rows07552_07616 : List CellEndpoint := screenA294200Rows07552_07584++screenA294200Rows07584_07616
theorem screenA294200Block07552_07616 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07552 screenA294200Boundary07616 screenA294200Rows07552_07616 :=
  screenA294200Block07552_07584.append screenA294200Block07584_07616

def screenA294200Rows07616_07680 : List CellEndpoint := screenA294200Rows07616_07648++screenA294200Rows07648_07680
theorem screenA294200Block07616_07680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07616 screenA294200Boundary07680 screenA294200Rows07616_07680 :=
  screenA294200Block07616_07648.append screenA294200Block07648_07680

def screenA294200Rows07552_07680 : List CellEndpoint := screenA294200Rows07552_07616++screenA294200Rows07616_07680
theorem screenA294200Block07552_07680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07552 screenA294200Boundary07680 screenA294200Rows07552_07680 :=
  screenA294200Block07552_07616.append screenA294200Block07616_07680

def screenA294200Rows07424_07680 : List CellEndpoint := screenA294200Rows07424_07552++screenA294200Rows07552_07680
theorem screenA294200Block07424_07680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07424 screenA294200Boundary07680 screenA294200Rows07424_07680 :=
  screenA294200Block07424_07552.append screenA294200Block07552_07680

def screenA294200Rows07168_07680 : List CellEndpoint := screenA294200Rows07168_07424++screenA294200Rows07424_07680
theorem screenA294200Block07168_07680 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary07680 screenA294200Rows07168_07680 :=
  screenA294200Block07168_07424.append screenA294200Block07424_07680

end V8.RealModel.ScreenGrid
