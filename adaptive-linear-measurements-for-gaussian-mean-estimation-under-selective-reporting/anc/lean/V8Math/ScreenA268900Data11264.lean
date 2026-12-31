import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows11264_11296 : List CellEndpoint := [
  ⟨3483558,3770231⟩,
  ⟨3483509,3770187⟩,
  ⟨3483461,3770143⟩,
  ⟨3483412,3770098⟩,
  ⟨3483364,3770054⟩,
  ⟨3483315,3770010⟩,
  ⟨3483266,3769965⟩,
  ⟨3483218,3769921⟩,
  ⟨3483169,3769877⟩,
  ⟨3483120,3769832⟩,
  ⟨3483072,3769788⟩,
  ⟨3483023,3769744⟩,
  ⟨3482974,3769700⟩,
  ⟨3482926,3769655⟩,
  ⟨3482877,3769611⟩,
  ⟨3482829,3769567⟩,
  ⟨3482780,3769523⟩,
  ⟨3482731,3769478⟩,
  ⟨3482683,3769434⟩,
  ⟨3482634,3769390⟩,
  ⟨3482585,3769346⟩,
  ⟨3482537,3769301⟩,
  ⟨3482488,3769257⟩,
  ⟨3482440,3769213⟩,
  ⟨3482391,3769169⟩,
  ⟨3482343,3769124⟩,
  ⟨3482294,3769080⟩,
  ⟨3482245,3769036⟩,
  ⟨3482197,3768992⟩,
  ⟨3482148,3768948⟩,
  ⟨3482100,3768903⟩,
  ⟨3482051,3768859⟩
]

theorem screenA268900Block11264_11296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11264 screenA268900Boundary11296 screenA268900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11264 screenA268900Rows11264_11296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11296_11328 : List CellEndpoint := [
  ⟨3482003,3768815⟩,
  ⟨3481954,3768771⟩,
  ⟨3481905,3768727⟩,
  ⟨3481857,3768682⟩,
  ⟨3481808,3768638⟩,
  ⟨3481760,3768594⟩,
  ⟨3481711,3768550⟩,
  ⟨3481663,3768506⟩,
  ⟨3481614,3768461⟩,
  ⟨3481566,3768417⟩,
  ⟨3481517,3768373⟩,
  ⟨3481469,3768329⟩,
  ⟨3481420,3768285⟩,
  ⟨3481371,3768241⟩,
  ⟨3481323,3768197⟩,
  ⟨3481274,3768152⟩,
  ⟨3481226,3768108⟩,
  ⟨3481177,3768064⟩,
  ⟨3481129,3768020⟩,
  ⟨3481080,3767976⟩,
  ⟨3481032,3767932⟩,
  ⟨3480983,3767888⟩,
  ⟨3480935,3767843⟩,
  ⟨3480886,3767799⟩,
  ⟨3480838,3767755⟩,
  ⟨3480789,3767711⟩,
  ⟨3480741,3767667⟩,
  ⟨3480693,3767623⟩,
  ⟨3480644,3767579⟩,
  ⟨3480596,3767535⟩,
  ⟨3480547,3767491⟩,
  ⟨3480499,3767446⟩
]

theorem screenA268900Block11296_11328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11296 screenA268900Boundary11328 screenA268900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11296 screenA268900Rows11296_11328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11328_11360 : List CellEndpoint := [
  ⟨3480450,3767402⟩,
  ⟨3480402,3767358⟩,
  ⟨3480353,3767314⟩,
  ⟨3480305,3767270⟩,
  ⟨3480256,3767226⟩,
  ⟨3480208,3767182⟩,
  ⟨3480159,3767138⟩,
  ⟨3480111,3767094⟩,
  ⟨3480063,3767050⟩,
  ⟨3480014,3767006⟩,
  ⟨3479966,3766962⟩,
  ⟨3479917,3766918⟩,
  ⟨3479869,3766873⟩,
  ⟨3479821,3766829⟩,
  ⟨3479772,3766785⟩,
  ⟨3479724,3766741⟩,
  ⟨3479675,3766697⟩,
  ⟨3479627,3766653⟩,
  ⟨3479579,3766609⟩,
  ⟨3479530,3766565⟩,
  ⟨3479482,3766521⟩,
  ⟨3479433,3766477⟩,
  ⟨3479385,3766433⟩,
  ⟨3479337,3766389⟩,
  ⟨3479288,3766345⟩,
  ⟨3479240,3766301⟩,
  ⟨3479191,3766257⟩,
  ⟨3479143,3766213⟩,
  ⟨3479095,3766169⟩,
  ⟨3479046,3766125⟩,
  ⟨3478998,3766081⟩,
  ⟨3478950,3766037⟩
]

theorem screenA268900Block11328_11360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11328 screenA268900Boundary11360 screenA268900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11328 screenA268900Rows11328_11360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11360_11392 : List CellEndpoint := [
  ⟨3478901,3765993⟩,
  ⟨3478853,3765949⟩,
  ⟨3478805,3765905⟩,
  ⟨3478756,3765861⟩,
  ⟨3478708,3765817⟩,
  ⟨3478660,3765773⟩,
  ⟨3478611,3765729⟩,
  ⟨3478563,3765685⟩,
  ⟨3478515,3765641⟩,
  ⟨3478466,3765597⟩,
  ⟨3478418,3765554⟩,
  ⟨3478370,3765510⟩,
  ⟨3478321,3765466⟩,
  ⟨3478273,3765422⟩,
  ⟨3478225,3765378⟩,
  ⟨3478177,3765334⟩,
  ⟨3478128,3765290⟩,
  ⟨3478080,3765246⟩,
  ⟨3478032,3765202⟩,
  ⟨3477983,3765158⟩,
  ⟨3477935,3765114⟩,
  ⟨3477887,3765070⟩,
  ⟨3477839,3765026⟩,
  ⟨3477790,3764983⟩,
  ⟨3477742,3764939⟩,
  ⟨3477694,3764895⟩,
  ⟨3477646,3764851⟩,
  ⟨3477597,3764807⟩,
  ⟨3477549,3764763⟩,
  ⟨3477501,3764719⟩,
  ⟨3477453,3764675⟩,
  ⟨3477404,3764631⟩
]

theorem screenA268900Block11360_11392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11360 screenA268900Boundary11392 screenA268900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11360 screenA268900Rows11360_11392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11392_11424 : List CellEndpoint := [
  ⟨3477356,3764588⟩,
  ⟨3477308,3764544⟩,
  ⟨3477260,3764500⟩,
  ⟨3477211,3764456⟩,
  ⟨3477163,3764412⟩,
  ⟨3477115,3764368⟩,
  ⟨3477067,3764324⟩,
  ⟨3477018,3764281⟩,
  ⟨3476970,3764237⟩,
  ⟨3476922,3764193⟩,
  ⟨3476874,3764149⟩,
  ⟨3476826,3764105⟩,
  ⟨3476777,3764061⟩,
  ⟨3476729,3764018⟩,
  ⟨3476681,3763974⟩,
  ⟨3476633,3763930⟩,
  ⟨3476585,3763886⟩,
  ⟨3476537,3763842⟩,
  ⟨3476488,3763798⟩,
  ⟨3476440,3763755⟩,
  ⟨3476392,3763711⟩,
  ⟨3476344,3763667⟩,
  ⟨3476296,3763623⟩,
  ⟨3476247,3763579⟩,
  ⟨3476199,3763536⟩,
  ⟨3476151,3763492⟩,
  ⟨3476103,3763448⟩,
  ⟨3476055,3763404⟩,
  ⟨3476007,3763360⟩,
  ⟨3475959,3763317⟩,
  ⟨3475910,3763273⟩,
  ⟨3475862,3763229⟩
]

theorem screenA268900Block11392_11424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11392 screenA268900Boundary11424 screenA268900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11392 screenA268900Rows11392_11424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11424_11456 : List CellEndpoint := [
  ⟨3475814,3763185⟩,
  ⟨3475766,3763142⟩,
  ⟨3475718,3763098⟩,
  ⟨3475670,3763054⟩,
  ⟨3475622,3763010⟩,
  ⟨3475574,3762967⟩,
  ⟨3475525,3762923⟩,
  ⟨3475477,3762879⟩,
  ⟨3475429,3762835⟩,
  ⟨3475381,3762792⟩,
  ⟨3475333,3762748⟩,
  ⟨3475285,3762704⟩,
  ⟨3475237,3762660⟩,
  ⟨3475189,3762617⟩,
  ⟨3475141,3762573⟩,
  ⟨3475092,3762529⟩,
  ⟨3475044,3762486⟩,
  ⟨3474996,3762442⟩,
  ⟨3474948,3762398⟩,
  ⟨3474900,3762354⟩,
  ⟨3474852,3762311⟩,
  ⟨3474804,3762267⟩,
  ⟨3474756,3762223⟩,
  ⟨3474708,3762180⟩,
  ⟨3474660,3762136⟩,
  ⟨3474612,3762092⟩,
  ⟨3474564,3762049⟩,
  ⟨3474516,3762005⟩,
  ⟨3474468,3761961⟩,
  ⟨3474420,3761918⟩,
  ⟨3474371,3761874⟩,
  ⟨3474323,3761830⟩
]

theorem screenA268900Block11424_11456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11424 screenA268900Boundary11456 screenA268900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11424 screenA268900Rows11424_11456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11456_11488 : List CellEndpoint := [
  ⟨3474275,3761787⟩,
  ⟨3474227,3761743⟩,
  ⟨3474179,3761699⟩,
  ⟨3474131,3761656⟩,
  ⟨3474083,3761612⟩,
  ⟨3474035,3761568⟩,
  ⟨3473987,3761525⟩,
  ⟨3473939,3761481⟩,
  ⟨3473891,3761438⟩,
  ⟨3473843,3761394⟩,
  ⟨3473795,3761350⟩,
  ⟨3473747,3761307⟩,
  ⟨3473699,3761263⟩,
  ⟨3473651,3761219⟩,
  ⟨3473603,3761176⟩,
  ⟨3473555,3761132⟩,
  ⟨3473507,3761089⟩,
  ⟨3473459,3761045⟩,
  ⟨3473411,3761001⟩,
  ⟨3473363,3760958⟩,
  ⟨3473316,3760914⟩,
  ⟨3473268,3760871⟩,
  ⟨3473220,3760827⟩,
  ⟨3473172,3760783⟩,
  ⟨3473124,3760740⟩,
  ⟨3473076,3760696⟩,
  ⟨3473028,3760653⟩,
  ⟨3472980,3760609⟩,
  ⟨3472932,3760566⟩,
  ⟨3472884,3760522⟩,
  ⟨3472836,3760479⟩,
  ⟨3472788,3760435⟩
]

theorem screenA268900Block11456_11488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11456 screenA268900Boundary11488 screenA268900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11456 screenA268900Rows11456_11488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11488_11520 : List CellEndpoint := [
  ⟨3472740,3760391⟩,
  ⟨3472692,3760348⟩,
  ⟨3472644,3760304⟩,
  ⟨3472596,3760261⟩,
  ⟨3472549,3760217⟩,
  ⟨3472501,3760174⟩,
  ⟨3472453,3760130⟩,
  ⟨3472405,3760087⟩,
  ⟨3472357,3760043⟩,
  ⟨3472309,3760000⟩,
  ⟨3472261,3759956⟩,
  ⟨3472213,3759913⟩,
  ⟨3472165,3759869⟩,
  ⟨3472118,3759826⟩,
  ⟨3472070,3759782⟩,
  ⟨3472022,3759739⟩,
  ⟨3471974,3759695⟩,
  ⟨3471926,3759652⟩,
  ⟨3471878,3759608⟩,
  ⟨3471830,3759565⟩,
  ⟨3471783,3759521⟩,
  ⟨3471735,3759478⟩,
  ⟨3471687,3759434⟩,
  ⟨3471639,3759391⟩,
  ⟨3471591,3759347⟩,
  ⟨3471543,3759304⟩,
  ⟨3471495,3759260⟩,
  ⟨3471448,3759217⟩,
  ⟨3471400,3759173⟩,
  ⟨3471352,3759130⟩,
  ⟨3471304,3759086⟩,
  ⟨3471256,3759043⟩
]

theorem screenA268900Block11488_11520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11488 screenA268900Boundary11520 screenA268900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11488 screenA268900Rows11488_11520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11264_11328 : List CellEndpoint := screenA268900Rows11264_11296++screenA268900Rows11296_11328
theorem screenA268900Block11264_11328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11264 screenA268900Boundary11328 screenA268900Rows11264_11328 :=
  screenA268900Block11264_11296.append screenA268900Block11296_11328

def screenA268900Rows11328_11392 : List CellEndpoint := screenA268900Rows11328_11360++screenA268900Rows11360_11392
theorem screenA268900Block11328_11392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11328 screenA268900Boundary11392 screenA268900Rows11328_11392 :=
  screenA268900Block11328_11360.append screenA268900Block11360_11392

def screenA268900Rows11264_11392 : List CellEndpoint := screenA268900Rows11264_11328++screenA268900Rows11328_11392
theorem screenA268900Block11264_11392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11264 screenA268900Boundary11392 screenA268900Rows11264_11392 :=
  screenA268900Block11264_11328.append screenA268900Block11328_11392

def screenA268900Rows11392_11456 : List CellEndpoint := screenA268900Rows11392_11424++screenA268900Rows11424_11456
theorem screenA268900Block11392_11456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11392 screenA268900Boundary11456 screenA268900Rows11392_11456 :=
  screenA268900Block11392_11424.append screenA268900Block11424_11456

def screenA268900Rows11456_11520 : List CellEndpoint := screenA268900Rows11456_11488++screenA268900Rows11488_11520
theorem screenA268900Block11456_11520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11456 screenA268900Boundary11520 screenA268900Rows11456_11520 :=
  screenA268900Block11456_11488.append screenA268900Block11488_11520

def screenA268900Rows11392_11520 : List CellEndpoint := screenA268900Rows11392_11456++screenA268900Rows11456_11520
theorem screenA268900Block11392_11520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11392 screenA268900Boundary11520 screenA268900Rows11392_11520 :=
  screenA268900Block11392_11456.append screenA268900Block11456_11520

def screenA268900Rows11264_11520 : List CellEndpoint := screenA268900Rows11264_11392++screenA268900Rows11392_11520
theorem screenA268900Block11264_11520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11264 screenA268900Boundary11520 screenA268900Rows11264_11520 :=
  screenA268900Block11264_11392.append screenA268900Block11392_11520

end V8.RealModel.ScreenGrid
