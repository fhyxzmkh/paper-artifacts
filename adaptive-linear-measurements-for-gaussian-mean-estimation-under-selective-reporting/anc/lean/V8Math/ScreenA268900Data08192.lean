import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows08192_08224 : List CellEndpoint := [
  ⟨3652804,3926291⟩,
  ⟨3652741,3926232⟩,
  ⟨3652678,3926173⟩,
  ⟨3652615,3926115⟩,
  ⟨3652552,3926056⟩,
  ⟨3652489,3925997⟩,
  ⟨3652426,3925938⟩,
  ⟨3652362,3925880⟩,
  ⟨3652299,3925821⟩,
  ⟨3652236,3925762⟩,
  ⟨3652173,3925704⟩,
  ⟨3652110,3925645⟩,
  ⟨3652048,3925586⟩,
  ⟨3651985,3925528⟩,
  ⟨3651922,3925469⟩,
  ⟨3651859,3925410⟩,
  ⟨3651796,3925352⟩,
  ⟨3651733,3925293⟩,
  ⟨3651670,3925234⟩,
  ⟨3651607,3925176⟩,
  ⟨3651544,3925117⟩,
  ⟨3651481,3925058⟩,
  ⟨3651418,3925000⟩,
  ⟨3651355,3924941⟩,
  ⟨3651292,3924883⟩,
  ⟨3651229,3924824⟩,
  ⟨3651166,3924765⟩,
  ⟨3651103,3924707⟩,
  ⟨3651041,3924648⟩,
  ⟨3650978,3924590⟩,
  ⟨3650915,3924531⟩,
  ⟨3650852,3924473⟩
]

theorem screenA268900Block08192_08224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08192 screenA268900Boundary08224 screenA268900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8192 screenA268900Rows08192_08224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08224_08256 : List CellEndpoint := [
  ⟨3650789,3924414⟩,
  ⟨3650726,3924355⟩,
  ⟨3650663,3924297⟩,
  ⟨3650601,3924238⟩,
  ⟨3650538,3924180⟩,
  ⟨3650475,3924121⟩,
  ⟨3650412,3924063⟩,
  ⟨3650349,3924004⟩,
  ⟨3650286,3923946⟩,
  ⟨3650224,3923887⟩,
  ⟨3650161,3923829⟩,
  ⟨3650098,3923770⟩,
  ⟨3650035,3923712⟩,
  ⟨3649972,3923653⟩,
  ⟨3649910,3923595⟩,
  ⟨3649847,3923536⟩,
  ⟨3649784,3923478⟩,
  ⟨3649721,3923420⟩,
  ⟨3649659,3923361⟩,
  ⟨3649596,3923303⟩,
  ⟨3649533,3923244⟩,
  ⟨3649470,3923186⟩,
  ⟨3649408,3923127⟩,
  ⟨3649345,3923069⟩,
  ⟨3649282,3923011⟩,
  ⟨3649220,3922952⟩,
  ⟨3649157,3922894⟩,
  ⟨3649094,3922835⟩,
  ⟨3649032,3922777⟩,
  ⟨3648969,3922719⟩,
  ⟨3648906,3922660⟩,
  ⟨3648844,3922602⟩
]

theorem screenA268900Block08224_08256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08224 screenA268900Boundary08256 screenA268900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8224 screenA268900Rows08224_08256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08256_08288 : List CellEndpoint := [
  ⟨3648781,3922544⟩,
  ⟨3648718,3922485⟩,
  ⟨3648656,3922427⟩,
  ⟨3648593,3922369⟩,
  ⟨3648530,3922310⟩,
  ⟨3648468,3922252⟩,
  ⟨3648405,3922194⟩,
  ⟨3648343,3922135⟩,
  ⟨3648280,3922077⟩,
  ⟨3648217,3922019⟩,
  ⟨3648155,3921960⟩,
  ⟨3648092,3921902⟩,
  ⟨3648030,3921844⟩,
  ⟨3647967,3921786⟩,
  ⟨3647905,3921727⟩,
  ⟨3647842,3921669⟩,
  ⟨3647779,3921611⟩,
  ⟨3647717,3921553⟩,
  ⟨3647654,3921494⟩,
  ⟨3647592,3921436⟩,
  ⟨3647529,3921378⟩,
  ⟨3647467,3921320⟩,
  ⟨3647404,3921261⟩,
  ⟨3647342,3921203⟩,
  ⟨3647279,3921145⟩,
  ⟨3647217,3921087⟩,
  ⟨3647154,3921029⟩,
  ⟨3647092,3920971⟩,
  ⟨3647029,3920912⟩,
  ⟨3646967,3920854⟩,
  ⟨3646904,3920796⟩,
  ⟨3646842,3920738⟩
]

theorem screenA268900Block08256_08288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08256 screenA268900Boundary08288 screenA268900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8256 screenA268900Rows08256_08288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08288_08320 : List CellEndpoint := [
  ⟨3646780,3920680⟩,
  ⟨3646717,3920622⟩,
  ⟨3646655,3920563⟩,
  ⟨3646592,3920505⟩,
  ⟨3646530,3920447⟩,
  ⟨3646467,3920389⟩,
  ⟨3646405,3920331⟩,
  ⟨3646343,3920273⟩,
  ⟨3646280,3920215⟩,
  ⟨3646218,3920157⟩,
  ⟨3646155,3920099⟩,
  ⟨3646093,3920040⟩,
  ⟨3646031,3919982⟩,
  ⟨3645968,3919924⟩,
  ⟨3645906,3919866⟩,
  ⟨3645844,3919808⟩,
  ⟨3645781,3919750⟩,
  ⟨3645719,3919692⟩,
  ⟨3645657,3919634⟩,
  ⟨3645594,3919576⟩,
  ⟨3645532,3919518⟩,
  ⟨3645470,3919460⟩,
  ⟨3645407,3919402⟩,
  ⟨3645345,3919344⟩,
  ⟨3645283,3919286⟩,
  ⟨3645220,3919228⟩,
  ⟨3645158,3919170⟩,
  ⟨3645096,3919112⟩,
  ⟨3645034,3919054⟩,
  ⟨3644971,3918996⟩,
  ⟨3644909,3918938⟩,
  ⟨3644847,3918880⟩
]

theorem screenA268900Block08288_08320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08288 screenA268900Boundary08320 screenA268900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8288 screenA268900Rows08288_08320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08320_08352 : List CellEndpoint := [
  ⟨3644785,3918822⟩,
  ⟨3644722,3918764⟩,
  ⟨3644660,3918706⟩,
  ⟨3644598,3918648⟩,
  ⟨3644536,3918590⟩,
  ⟨3644473,3918533⟩,
  ⟨3644411,3918475⟩,
  ⟨3644349,3918417⟩,
  ⟨3644287,3918359⟩,
  ⟨3644225,3918301⟩,
  ⟨3644162,3918243⟩,
  ⟨3644100,3918185⟩,
  ⟨3644038,3918127⟩,
  ⟨3643976,3918069⟩,
  ⟨3643914,3918012⟩,
  ⟨3643852,3917954⟩,
  ⟨3643789,3917896⟩,
  ⟨3643727,3917838⟩,
  ⟨3643665,3917780⟩,
  ⟨3643603,3917722⟩,
  ⟨3643541,3917664⟩,
  ⟨3643479,3917607⟩,
  ⟨3643417,3917549⟩,
  ⟨3643354,3917491⟩,
  ⟨3643292,3917433⟩,
  ⟨3643230,3917375⟩,
  ⟨3643168,3917318⟩,
  ⟨3643106,3917260⟩,
  ⟨3643044,3917202⟩,
  ⟨3642982,3917144⟩,
  ⟨3642920,3917087⟩,
  ⟨3642858,3917029⟩
]

theorem screenA268900Block08320_08352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08320 screenA268900Boundary08352 screenA268900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8320 screenA268900Rows08320_08352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08352_08384 : List CellEndpoint := [
  ⟨3642796,3916971⟩,
  ⟨3642734,3916913⟩,
  ⟨3642672,3916856⟩,
  ⟨3642610,3916798⟩,
  ⟨3642548,3916740⟩,
  ⟨3642486,3916682⟩,
  ⟨3642424,3916625⟩,
  ⟨3642362,3916567⟩,
  ⟨3642300,3916509⟩,
  ⟨3642238,3916452⟩,
  ⟨3642176,3916394⟩,
  ⟨3642114,3916336⟩,
  ⟨3642052,3916278⟩,
  ⟨3641990,3916221⟩,
  ⟨3641928,3916163⟩,
  ⟨3641866,3916105⟩,
  ⟨3641804,3916048⟩,
  ⟨3641742,3915990⟩,
  ⟨3641680,3915933⟩,
  ⟨3641618,3915875⟩,
  ⟨3641556,3915817⟩,
  ⟨3641494,3915760⟩,
  ⟨3641432,3915702⟩,
  ⟨3641370,3915644⟩,
  ⟨3641309,3915587⟩,
  ⟨3641247,3915529⟩,
  ⟨3641185,3915472⟩,
  ⟨3641123,3915414⟩,
  ⟨3641061,3915356⟩,
  ⟨3640999,3915299⟩,
  ⟨3640937,3915241⟩,
  ⟨3640875,3915184⟩
]

theorem screenA268900Block08352_08384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08352 screenA268900Boundary08384 screenA268900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8352 screenA268900Rows08352_08384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08384_08416 : List CellEndpoint := [
  ⟨3640814,3915126⟩,
  ⟨3640752,3915069⟩,
  ⟨3640690,3915011⟩,
  ⟨3640628,3914954⟩,
  ⟨3640566,3914896⟩,
  ⟨3640504,3914838⟩,
  ⟨3640443,3914781⟩,
  ⟨3640381,3914723⟩,
  ⟨3640319,3914666⟩,
  ⟨3640257,3914608⟩,
  ⟨3640195,3914551⟩,
  ⟨3640134,3914493⟩,
  ⟨3640072,3914436⟩,
  ⟨3640010,3914378⟩,
  ⟨3639948,3914321⟩,
  ⟨3639887,3914264⟩,
  ⟨3639825,3914206⟩,
  ⟨3639763,3914149⟩,
  ⟨3639701,3914091⟩,
  ⟨3639640,3914034⟩,
  ⟨3639578,3913976⟩,
  ⟨3639516,3913919⟩,
  ⟨3639455,3913861⟩,
  ⟨3639393,3913804⟩,
  ⟨3639331,3913747⟩,
  ⟨3639269,3913689⟩,
  ⟨3639208,3913632⟩,
  ⟨3639146,3913574⟩,
  ⟨3639084,3913517⟩,
  ⟨3639023,3913460⟩,
  ⟨3638961,3913402⟩,
  ⟨3638899,3913345⟩
]

theorem screenA268900Block08384_08416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08384 screenA268900Boundary08416 screenA268900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8384 screenA268900Rows08384_08416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08416_08448 : List CellEndpoint := [
  ⟨3638838,3913288⟩,
  ⟨3638776,3913230⟩,
  ⟨3638715,3913173⟩,
  ⟨3638653,3913115⟩,
  ⟨3638591,3913058⟩,
  ⟨3638530,3913001⟩,
  ⟨3638468,3912943⟩,
  ⟨3638407,3912886⟩,
  ⟨3638345,3912829⟩,
  ⟨3638283,3912772⟩,
  ⟨3638222,3912714⟩,
  ⟨3638160,3912657⟩,
  ⟨3638099,3912600⟩,
  ⟨3638037,3912542⟩,
  ⟨3637975,3912485⟩,
  ⟨3637914,3912428⟩,
  ⟨3637852,3912371⟩,
  ⟨3637791,3912313⟩,
  ⟨3637729,3912256⟩,
  ⟨3637668,3912199⟩,
  ⟨3637606,3912142⟩,
  ⟨3637545,3912084⟩,
  ⟨3637483,3912027⟩,
  ⟨3637421,3911970⟩,
  ⟨3637360,3911913⟩,
  ⟨3637298,3911855⟩,
  ⟨3637237,3911798⟩,
  ⟨3637175,3911741⟩,
  ⟨3637114,3911684⟩,
  ⟨3637052,3911627⟩,
  ⟨3636991,3911569⟩,
  ⟨3636930,3911512⟩
]

theorem screenA268900Block08416_08448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08416 screenA268900Boundary08448 screenA268900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8416 screenA268900Rows08416_08448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08192_08256 : List CellEndpoint := screenA268900Rows08192_08224++screenA268900Rows08224_08256
theorem screenA268900Block08192_08256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08192 screenA268900Boundary08256 screenA268900Rows08192_08256 :=
  screenA268900Block08192_08224.append screenA268900Block08224_08256

def screenA268900Rows08256_08320 : List CellEndpoint := screenA268900Rows08256_08288++screenA268900Rows08288_08320
theorem screenA268900Block08256_08320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08256 screenA268900Boundary08320 screenA268900Rows08256_08320 :=
  screenA268900Block08256_08288.append screenA268900Block08288_08320

def screenA268900Rows08192_08320 : List CellEndpoint := screenA268900Rows08192_08256++screenA268900Rows08256_08320
theorem screenA268900Block08192_08320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08192 screenA268900Boundary08320 screenA268900Rows08192_08320 :=
  screenA268900Block08192_08256.append screenA268900Block08256_08320

def screenA268900Rows08320_08384 : List CellEndpoint := screenA268900Rows08320_08352++screenA268900Rows08352_08384
theorem screenA268900Block08320_08384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08320 screenA268900Boundary08384 screenA268900Rows08320_08384 :=
  screenA268900Block08320_08352.append screenA268900Block08352_08384

def screenA268900Rows08384_08448 : List CellEndpoint := screenA268900Rows08384_08416++screenA268900Rows08416_08448
theorem screenA268900Block08384_08448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08384 screenA268900Boundary08448 screenA268900Rows08384_08448 :=
  screenA268900Block08384_08416.append screenA268900Block08416_08448

def screenA268900Rows08320_08448 : List CellEndpoint := screenA268900Rows08320_08384++screenA268900Rows08384_08448
theorem screenA268900Block08320_08448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08320 screenA268900Boundary08448 screenA268900Rows08320_08448 :=
  screenA268900Block08320_08384.append screenA268900Block08384_08448

def screenA268900Rows08192_08448 : List CellEndpoint := screenA268900Rows08192_08320++screenA268900Rows08320_08448
theorem screenA268900Block08192_08448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08192 screenA268900Boundary08448 screenA268900Rows08192_08448 :=
  screenA268900Block08192_08320.append screenA268900Block08320_08448

end V8.RealModel.ScreenGrid
