import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows14336_14368 : List CellEndpoint := [
  ⟨3347702,3648098⟩,
  ⟨3347662,3648062⟩,
  ⟨3347622,3648026⟩,
  ⟨3347581,3647990⟩,
  ⟨3347541,3647954⟩,
  ⟨3347500,3647918⟩,
  ⟨3347460,3647883⟩,
  ⟨3347420,3647847⟩,
  ⟨3347379,3647811⟩,
  ⟨3347339,3647775⟩,
  ⟨3347298,3647739⟩,
  ⟨3347258,3647703⟩,
  ⟨3347218,3647668⟩,
  ⟨3347177,3647632⟩,
  ⟨3347137,3647596⟩,
  ⟨3347097,3647560⟩,
  ⟨3347056,3647524⟩,
  ⟨3347016,3647488⟩,
  ⟨3346975,3647453⟩,
  ⟨3346935,3647417⟩,
  ⟨3346895,3647381⟩,
  ⟨3346854,3647345⟩,
  ⟨3346814,3647309⟩,
  ⟨3346773,3647274⟩,
  ⟨3346733,3647238⟩,
  ⟨3346693,3647202⟩,
  ⟨3346652,3647166⟩,
  ⟨3346612,3647130⟩,
  ⟨3346572,3647095⟩,
  ⟨3346531,3647059⟩,
  ⟨3346491,3647023⟩,
  ⟨3346451,3646987⟩
]

theorem screenA268900Block14336_14368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14336 screenA268900Boundary14368 screenA268900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14336 screenA268900Rows14336_14368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14368_14400 : List CellEndpoint := [
  ⟨3346410,3646951⟩,
  ⟨3346370,3646916⟩,
  ⟨3346330,3646880⟩,
  ⟨3346289,3646844⟩,
  ⟨3346249,3646808⟩,
  ⟨3346208,3646773⟩,
  ⟨3346168,3646737⟩,
  ⟨3346128,3646701⟩,
  ⟨3346087,3646665⟩,
  ⟨3346047,3646630⟩,
  ⟨3346007,3646594⟩,
  ⟨3345966,3646558⟩,
  ⟨3345926,3646522⟩,
  ⟨3345886,3646487⟩,
  ⟨3345845,3646451⟩,
  ⟨3345805,3646415⟩,
  ⟨3345765,3646379⟩,
  ⟨3345725,3646344⟩,
  ⟨3345684,3646308⟩,
  ⟨3345644,3646272⟩,
  ⟨3345604,3646236⟩,
  ⟨3345563,3646201⟩,
  ⟨3345523,3646165⟩,
  ⟨3345483,3646129⟩,
  ⟨3345442,3646093⟩,
  ⟨3345402,3646058⟩,
  ⟨3345362,3646022⟩,
  ⟨3345321,3645986⟩,
  ⟨3345281,3645950⟩,
  ⟨3345241,3645915⟩,
  ⟨3345201,3645879⟩,
  ⟨3345160,3645843⟩
]

theorem screenA268900Block14368_14400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14368 screenA268900Boundary14400 screenA268900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14368 screenA268900Rows14368_14400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14400_14432 : List CellEndpoint := [
  ⟨3345120,3645808⟩,
  ⟨3345080,3645772⟩,
  ⟨3345039,3645736⟩,
  ⟨3344999,3645700⟩,
  ⟨3344959,3645665⟩,
  ⟨3344919,3645629⟩,
  ⟨3344878,3645593⟩,
  ⟨3344838,3645558⟩,
  ⟨3344798,3645522⟩,
  ⟨3344758,3645486⟩,
  ⟨3344717,3645451⟩,
  ⟨3344677,3645415⟩,
  ⟨3344637,3645379⟩,
  ⟨3344596,3645344⟩,
  ⟨3344556,3645308⟩,
  ⟨3344516,3645272⟩,
  ⟨3344476,3645236⟩,
  ⟨3344435,3645201⟩,
  ⟨3344395,3645165⟩,
  ⟨3344355,3645129⟩,
  ⟨3344315,3645094⟩,
  ⟨3344275,3645058⟩,
  ⟨3344234,3645022⟩,
  ⟨3344194,3644987⟩,
  ⟨3344154,3644951⟩,
  ⟨3344114,3644915⟩,
  ⟨3344073,3644880⟩,
  ⟨3344033,3644844⟩,
  ⟨3343993,3644808⟩,
  ⟨3343953,3644773⟩,
  ⟨3343912,3644737⟩,
  ⟨3343872,3644702⟩
]

theorem screenA268900Block14400_14432 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14400 screenA268900Boundary14432 screenA268900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14400 screenA268900Rows14400_14432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14432_14464 : List CellEndpoint := [
  ⟨3343832,3644666⟩,
  ⟨3343792,3644630⟩,
  ⟨3343752,3644595⟩,
  ⟨3343711,3644559⟩,
  ⟨3343671,3644523⟩,
  ⟨3343631,3644488⟩,
  ⟨3343591,3644452⟩,
  ⟨3343551,3644416⟩,
  ⟨3343510,3644381⟩,
  ⟨3343470,3644345⟩,
  ⟨3343430,3644310⟩,
  ⟨3343390,3644274⟩,
  ⟨3343350,3644238⟩,
  ⟨3343309,3644203⟩,
  ⟨3343269,3644167⟩,
  ⟨3343229,3644132⟩,
  ⟨3343189,3644096⟩,
  ⟨3343149,3644060⟩,
  ⟨3343109,3644025⟩,
  ⟨3343068,3643989⟩,
  ⟨3343028,3643953⟩,
  ⟨3342988,3643918⟩,
  ⟨3342948,3643882⟩,
  ⟨3342908,3643847⟩,
  ⟨3342868,3643811⟩,
  ⟨3342827,3643776⟩,
  ⟨3342787,3643740⟩,
  ⟨3342747,3643704⟩,
  ⟨3342707,3643669⟩,
  ⟨3342667,3643633⟩,
  ⟨3342627,3643598⟩,
  ⟨3342587,3643562⟩
]

theorem screenA268900Block14432_14464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14432 screenA268900Boundary14464 screenA268900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14432 screenA268900Rows14432_14464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14464_14496 : List CellEndpoint := [
  ⟨3342546,3643526⟩,
  ⟨3342506,3643491⟩,
  ⟨3342466,3643455⟩,
  ⟨3342426,3643420⟩,
  ⟨3342386,3643384⟩,
  ⟨3342346,3643349⟩,
  ⟨3342306,3643313⟩,
  ⟨3342265,3643277⟩,
  ⟨3342225,3643242⟩,
  ⟨3342185,3643206⟩,
  ⟨3342145,3643171⟩,
  ⟨3342105,3643135⟩,
  ⟨3342065,3643100⟩,
  ⟨3342025,3643064⟩,
  ⟨3341985,3643029⟩,
  ⟨3341944,3642993⟩,
  ⟨3341904,3642958⟩,
  ⟨3341864,3642922⟩,
  ⟨3341824,3642886⟩,
  ⟨3341784,3642851⟩,
  ⟨3341744,3642815⟩,
  ⟨3341704,3642780⟩,
  ⟨3341664,3642744⟩,
  ⟨3341624,3642709⟩,
  ⟨3341583,3642673⟩,
  ⟨3341543,3642638⟩,
  ⟨3341503,3642602⟩,
  ⟨3341463,3642567⟩,
  ⟨3341423,3642531⟩,
  ⟨3341383,3642496⟩,
  ⟨3341343,3642460⟩,
  ⟨3341303,3642425⟩
]

theorem screenA268900Block14464_14496 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14464 screenA268900Boundary14496 screenA268900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14464 screenA268900Rows14464_14496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14496_14528 : List CellEndpoint := [
  ⟨3341263,3642389⟩,
  ⟨3341223,3642354⟩,
  ⟨3341183,3642318⟩,
  ⟨3341143,3642283⟩,
  ⟨3341103,3642247⟩,
  ⟨3341062,3642212⟩,
  ⟨3341022,3642176⟩,
  ⟨3340982,3642141⟩,
  ⟨3340942,3642105⟩,
  ⟨3340902,3642070⟩,
  ⟨3340862,3642034⟩,
  ⟨3340822,3641999⟩,
  ⟨3340782,3641963⟩,
  ⟨3340742,3641928⟩,
  ⟨3340702,3641892⟩,
  ⟨3340662,3641857⟩,
  ⟨3340622,3641821⟩,
  ⟨3340582,3641786⟩,
  ⟨3340542,3641750⟩,
  ⟨3340502,3641715⟩,
  ⟨3340462,3641680⟩,
  ⟨3340421,3641644⟩,
  ⟨3340381,3641609⟩,
  ⟨3340341,3641573⟩,
  ⟨3340301,3641538⟩,
  ⟨3340261,3641502⟩,
  ⟨3340221,3641467⟩,
  ⟨3340181,3641431⟩,
  ⟨3340141,3641396⟩,
  ⟨3340101,3641360⟩,
  ⟨3340061,3641325⟩,
  ⟨3340021,3641290⟩
]

theorem screenA268900Block14496_14528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14496 screenA268900Boundary14528 screenA268900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14496 screenA268900Rows14496_14528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14528_14560 : List CellEndpoint := [
  ⟨3339981,3641254⟩,
  ⟨3339941,3641219⟩,
  ⟨3339901,3641183⟩,
  ⟨3339861,3641148⟩,
  ⟨3339821,3641112⟩,
  ⟨3339781,3641077⟩,
  ⟨3339741,3641042⟩,
  ⟨3339701,3641006⟩,
  ⟨3339661,3640971⟩,
  ⟨3339621,3640935⟩,
  ⟨3339581,3640900⟩,
  ⟨3339541,3640864⟩,
  ⟨3339501,3640829⟩,
  ⟨3339461,3640794⟩,
  ⟨3339421,3640758⟩,
  ⟨3339381,3640723⟩,
  ⟨3339341,3640687⟩,
  ⟨3339301,3640652⟩,
  ⟨3339261,3640617⟩,
  ⟨3339221,3640581⟩,
  ⟨3339181,3640546⟩,
  ⟨3339141,3640510⟩,
  ⟨3339101,3640475⟩,
  ⟨3339061,3640440⟩,
  ⟨3339021,3640404⟩,
  ⟨3338981,3640369⟩,
  ⟨3338941,3640333⟩,
  ⟨3338901,3640298⟩,
  ⟨3338862,3640263⟩,
  ⟨3338822,3640227⟩,
  ⟨3338782,3640192⟩,
  ⟨3338742,3640157⟩
]

theorem screenA268900Block14528_14560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14528 screenA268900Boundary14560 screenA268900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14528 screenA268900Rows14528_14560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14560_14592 : List CellEndpoint := [
  ⟨3338702,3640121⟩,
  ⟨3338662,3640086⟩,
  ⟨3338622,3640051⟩,
  ⟨3338582,3640015⟩,
  ⟨3338542,3639980⟩,
  ⟨3338502,3639944⟩,
  ⟨3338462,3639909⟩,
  ⟨3338422,3639874⟩,
  ⟨3338382,3639838⟩,
  ⟨3338342,3639803⟩,
  ⟨3338302,3639768⟩,
  ⟨3338262,3639732⟩,
  ⟨3338222,3639697⟩,
  ⟨3338183,3639662⟩,
  ⟨3338143,3639626⟩,
  ⟨3338103,3639591⟩,
  ⟨3338063,3639556⟩,
  ⟨3338023,3639520⟩,
  ⟨3337983,3639485⟩,
  ⟨3337943,3639450⟩,
  ⟨3337903,3639414⟩,
  ⟨3337863,3639379⟩,
  ⟨3337823,3639344⟩,
  ⟨3337783,3639308⟩,
  ⟨3337744,3639273⟩,
  ⟨3337704,3639238⟩,
  ⟨3337664,3639202⟩,
  ⟨3337624,3639167⟩,
  ⟨3337584,3639132⟩,
  ⟨3337544,3639096⟩,
  ⟨3337504,3639061⟩,
  ⟨3337464,3639026⟩
]

theorem screenA268900Block14560_14592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14560 screenA268900Boundary14592 screenA268900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14560 screenA268900Rows14560_14592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14336_14400 : List CellEndpoint := screenA268900Rows14336_14368++screenA268900Rows14368_14400
theorem screenA268900Block14336_14400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14336 screenA268900Boundary14400 screenA268900Rows14336_14400 :=
  screenA268900Block14336_14368.append screenA268900Block14368_14400

def screenA268900Rows14400_14464 : List CellEndpoint := screenA268900Rows14400_14432++screenA268900Rows14432_14464
theorem screenA268900Block14400_14464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14400 screenA268900Boundary14464 screenA268900Rows14400_14464 :=
  screenA268900Block14400_14432.append screenA268900Block14432_14464

def screenA268900Rows14336_14464 : List CellEndpoint := screenA268900Rows14336_14400++screenA268900Rows14400_14464
theorem screenA268900Block14336_14464 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14336 screenA268900Boundary14464 screenA268900Rows14336_14464 :=
  screenA268900Block14336_14400.append screenA268900Block14400_14464

def screenA268900Rows14464_14528 : List CellEndpoint := screenA268900Rows14464_14496++screenA268900Rows14496_14528
theorem screenA268900Block14464_14528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14464 screenA268900Boundary14528 screenA268900Rows14464_14528 :=
  screenA268900Block14464_14496.append screenA268900Block14496_14528

def screenA268900Rows14528_14592 : List CellEndpoint := screenA268900Rows14528_14560++screenA268900Rows14560_14592
theorem screenA268900Block14528_14592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14528 screenA268900Boundary14592 screenA268900Rows14528_14592 :=
  screenA268900Block14528_14560.append screenA268900Block14560_14592

def screenA268900Rows14464_14592 : List CellEndpoint := screenA268900Rows14464_14528++screenA268900Rows14528_14592
theorem screenA268900Block14464_14592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14464 screenA268900Boundary14592 screenA268900Rows14464_14592 :=
  screenA268900Block14464_14528.append screenA268900Block14528_14592

def screenA268900Rows14336_14592 : List CellEndpoint := screenA268900Rows14336_14464++screenA268900Rows14464_14592
theorem screenA268900Block14336_14592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14336 screenA268900Boundary14592 screenA268900Rows14336_14592 :=
  screenA268900Block14336_14464.append screenA268900Block14464_14592

end V8.RealModel.ScreenGrid
