import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows15360_15392 : List CellEndpoint := [
  ⟨3307383,3612483⟩,
  ⟨3307345,3612450⟩,
  ⟨3307307,3612416⟩,
  ⟨3307268,3612382⟩,
  ⟨3307230,3612348⟩,
  ⟨3307192,3612315⟩,
  ⟨3307153,3612281⟩,
  ⟨3307115,3612247⟩,
  ⟨3307077,3612213⟩,
  ⟨3307038,3612180⟩,
  ⟨3307000,3612146⟩,
  ⟨3306961,3612112⟩,
  ⟨3306923,3612078⟩,
  ⟨3306885,3612045⟩,
  ⟨3306846,3612011⟩,
  ⟨3306808,3611977⟩,
  ⟨3306770,3611944⟩,
  ⟨3306731,3611910⟩,
  ⟨3306693,3611876⟩,
  ⟨3306655,3611842⟩,
  ⟨3306616,3611809⟩,
  ⟨3306578,3611775⟩,
  ⟨3306540,3611741⟩,
  ⟨3306501,3611708⟩,
  ⟨3306463,3611674⟩,
  ⟨3306425,3611640⟩,
  ⟨3306386,3611606⟩,
  ⟨3306348,3611573⟩,
  ⟨3306310,3611539⟩,
  ⟨3306271,3611505⟩,
  ⟨3306233,3611472⟩,
  ⟨3306195,3611438⟩
]

theorem screenA268900Block15360_15392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15360 screenA268900Boundary15392 screenA268900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15360 screenA268900Rows15360_15392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15392_15424 : List CellEndpoint := [
  ⟨3306157,3611404⟩,
  ⟨3306118,3611371⟩,
  ⟨3306080,3611337⟩,
  ⟨3306042,3611303⟩,
  ⟨3306003,3611270⟩,
  ⟨3305965,3611236⟩,
  ⟨3305927,3611202⟩,
  ⟨3305888,3611168⟩,
  ⟨3305850,3611135⟩,
  ⟨3305812,3611101⟩,
  ⟨3305773,3611067⟩,
  ⟨3305735,3611034⟩,
  ⟨3305697,3611000⟩,
  ⟨3305659,3610966⟩,
  ⟨3305620,3610933⟩,
  ⟨3305582,3610899⟩,
  ⟨3305544,3610865⟩,
  ⟨3305505,3610832⟩,
  ⟨3305467,3610798⟩,
  ⟨3305429,3610764⟩,
  ⟨3305391,3610731⟩,
  ⟨3305352,3610697⟩,
  ⟨3305314,3610663⟩,
  ⟨3305276,3610630⟩,
  ⟨3305237,3610596⟩,
  ⟨3305199,3610563⟩,
  ⟨3305161,3610529⟩,
  ⟨3305123,3610495⟩,
  ⟨3305084,3610462⟩,
  ⟨3305046,3610428⟩,
  ⟨3305008,3610394⟩,
  ⟨3304970,3610361⟩
]

theorem screenA268900Block15392_15424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15392 screenA268900Boundary15424 screenA268900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15392 screenA268900Rows15392_15424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15424_15456 : List CellEndpoint := [
  ⟨3304931,3610327⟩,
  ⟨3304893,3610293⟩,
  ⟨3304855,3610260⟩,
  ⟨3304817,3610226⟩,
  ⟨3304778,3610193⟩,
  ⟨3304740,3610159⟩,
  ⟨3304702,3610125⟩,
  ⟨3304664,3610092⟩,
  ⟨3304625,3610058⟩,
  ⟨3304587,3610024⟩,
  ⟨3304549,3609991⟩,
  ⟨3304511,3609957⟩,
  ⟨3304472,3609924⟩,
  ⟨3304434,3609890⟩,
  ⟨3304396,3609856⟩,
  ⟨3304358,3609823⟩,
  ⟨3304319,3609789⟩,
  ⟨3304281,3609756⟩,
  ⟨3304243,3609722⟩,
  ⟨3304205,3609688⟩,
  ⟨3304167,3609655⟩,
  ⟨3304128,3609621⟩,
  ⟨3304090,3609588⟩,
  ⟨3304052,3609554⟩,
  ⟨3304014,3609520⟩,
  ⟨3303975,3609487⟩,
  ⟨3303937,3609453⟩,
  ⟨3303899,3609420⟩,
  ⟨3303861,3609386⟩,
  ⟨3303823,3609353⟩,
  ⟨3303784,3609319⟩,
  ⟨3303746,3609285⟩
]

theorem screenA268900Block15424_15456 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15424 screenA268900Boundary15456 screenA268900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15424 screenA268900Rows15424_15456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15456_15488 : List CellEndpoint := [
  ⟨3303708,3609252⟩,
  ⟨3303670,3609218⟩,
  ⟨3303632,3609185⟩,
  ⟨3303593,3609151⟩,
  ⟨3303555,3609118⟩,
  ⟨3303517,3609084⟩,
  ⟨3303479,3609050⟩,
  ⟨3303441,3609017⟩,
  ⟨3303403,3608983⟩,
  ⟨3303364,3608950⟩,
  ⟨3303326,3608916⟩,
  ⟨3303288,3608883⟩,
  ⟨3303250,3608849⟩,
  ⟨3303212,3608816⟩,
  ⟨3303173,3608782⟩,
  ⟨3303135,3608749⟩,
  ⟨3303097,3608715⟩,
  ⟨3303059,3608681⟩,
  ⟨3303021,3608648⟩,
  ⟨3302983,3608614⟩,
  ⟨3302944,3608581⟩,
  ⟨3302906,3608547⟩,
  ⟨3302868,3608514⟩,
  ⟨3302830,3608480⟩,
  ⟨3302792,3608447⟩,
  ⟨3302754,3608413⟩,
  ⟨3302716,3608380⟩,
  ⟨3302677,3608346⟩,
  ⟨3302639,3608313⟩,
  ⟨3302601,3608279⟩,
  ⟨3302563,3608246⟩,
  ⟨3302525,3608212⟩
]

theorem screenA268900Block15456_15488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15456 screenA268900Boundary15488 screenA268900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15456 screenA268900Rows15456_15488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15488_15520 : List CellEndpoint := [
  ⟨3302487,3608179⟩,
  ⟨3302449,3608145⟩,
  ⟨3302410,3608112⟩,
  ⟨3302372,3608078⟩,
  ⟨3302334,3608045⟩,
  ⟨3302296,3608011⟩,
  ⟨3302258,3607978⟩,
  ⟨3302220,3607944⟩,
  ⟨3302182,3607911⟩,
  ⟨3302144,3607877⟩,
  ⟨3302105,3607844⟩,
  ⟨3302067,3607810⟩,
  ⟨3302029,3607777⟩,
  ⟨3301991,3607743⟩,
  ⟨3301953,3607710⟩,
  ⟨3301915,3607676⟩,
  ⟨3301877,3607643⟩,
  ⟨3301839,3607609⟩,
  ⟨3301801,3607576⟩,
  ⟨3301762,3607542⟩,
  ⟨3301724,3607509⟩,
  ⟨3301686,3607475⟩,
  ⟨3301648,3607442⟩,
  ⟨3301610,3607408⟩,
  ⟨3301572,3607375⟩,
  ⟨3301534,3607341⟩,
  ⟨3301496,3607308⟩,
  ⟨3301458,3607274⟩,
  ⟨3301420,3607241⟩,
  ⟨3301382,3607208⟩,
  ⟨3301343,3607174⟩,
  ⟨3301305,3607141⟩
]

theorem screenA268900Block15488_15520 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15488 screenA268900Boundary15520 screenA268900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15488 screenA268900Rows15488_15520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15520_15552 : List CellEndpoint := [
  ⟨3301267,3607107⟩,
  ⟨3301229,3607074⟩,
  ⟨3301191,3607040⟩,
  ⟨3301153,3607007⟩,
  ⟨3301115,3606973⟩,
  ⟨3301077,3606940⟩,
  ⟨3301039,3606907⟩,
  ⟨3301001,3606873⟩,
  ⟨3300963,3606840⟩,
  ⟨3300925,3606806⟩,
  ⟨3300887,3606773⟩,
  ⟨3300849,3606739⟩,
  ⟨3300810,3606706⟩,
  ⟨3300772,3606673⟩,
  ⟨3300734,3606639⟩,
  ⟨3300696,3606606⟩,
  ⟨3300658,3606572⟩,
  ⟨3300620,3606539⟩,
  ⟨3300582,3606505⟩,
  ⟨3300544,3606472⟩,
  ⟨3300506,3606439⟩,
  ⟨3300468,3606405⟩,
  ⟨3300430,3606372⟩,
  ⟨3300392,3606338⟩,
  ⟨3300354,3606305⟩,
  ⟨3300316,3606272⟩,
  ⟨3300278,3606238⟩,
  ⟨3300240,3606205⟩,
  ⟨3300202,3606171⟩,
  ⟨3300164,3606138⟩,
  ⟨3300126,3606105⟩,
  ⟨3300088,3606071⟩
]

theorem screenA268900Block15520_15552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15520 screenA268900Boundary15552 screenA268900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15520 screenA268900Rows15520_15552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15552_15584 : List CellEndpoint := [
  ⟨3300050,3606038⟩,
  ⟨3300012,3606004⟩,
  ⟨3299974,3605971⟩,
  ⟨3299936,3605938⟩,
  ⟨3299898,3605904⟩,
  ⟨3299860,3605871⟩,
  ⟨3299822,3605837⟩,
  ⟨3299784,3605804⟩,
  ⟨3299746,3605771⟩,
  ⟨3299707,3605737⟩,
  ⟨3299669,3605704⟩,
  ⟨3299631,3605671⟩,
  ⟨3299593,3605637⟩,
  ⟨3299555,3605604⟩,
  ⟨3299517,3605571⟩,
  ⟨3299479,3605537⟩,
  ⟨3299441,3605504⟩,
  ⟨3299403,3605470⟩,
  ⟨3299365,3605437⟩,
  ⟨3299328,3605404⟩,
  ⟨3299290,3605370⟩,
  ⟨3299252,3605337⟩,
  ⟨3299214,3605304⟩,
  ⟨3299176,3605270⟩,
  ⟨3299138,3605237⟩,
  ⟨3299100,3605204⟩,
  ⟨3299062,3605170⟩,
  ⟨3299024,3605137⟩,
  ⟨3298986,3605104⟩,
  ⟨3298948,3605070⟩,
  ⟨3298910,3605037⟩,
  ⟨3298872,3605004⟩
]

theorem screenA268900Block15552_15584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15552 screenA268900Boundary15584 screenA268900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15552 screenA268900Rows15552_15584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15584_15616 : List CellEndpoint := [
  ⟨3298834,3604970⟩,
  ⟨3298796,3604937⟩,
  ⟨3298758,3604904⟩,
  ⟨3298720,3604870⟩,
  ⟨3298682,3604837⟩,
  ⟨3298644,3604804⟩,
  ⟨3298606,3604770⟩,
  ⟨3298568,3604737⟩,
  ⟨3298530,3604704⟩,
  ⟨3298492,3604670⟩,
  ⟨3298454,3604637⟩,
  ⟨3298416,3604604⟩,
  ⟨3298378,3604570⟩,
  ⟨3298340,3604537⟩,
  ⟨3298303,3604504⟩,
  ⟨3298265,3604471⟩,
  ⟨3298227,3604437⟩,
  ⟨3298189,3604404⟩,
  ⟨3298151,3604371⟩,
  ⟨3298113,3604337⟩,
  ⟨3298075,3604304⟩,
  ⟨3298037,3604271⟩,
  ⟨3297999,3604237⟩,
  ⟨3297961,3604204⟩,
  ⟨3297923,3604171⟩,
  ⟨3297885,3604138⟩,
  ⟨3297847,3604104⟩,
  ⟨3297810,3604071⟩,
  ⟨3297772,3604038⟩,
  ⟨3297734,3604005⟩,
  ⟨3297696,3603971⟩,
  ⟨3297658,3603938⟩
]

theorem screenA268900Block15584_15616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15584 screenA268900Boundary15616 screenA268900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15584 screenA268900Rows15584_15616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15360_15424 : List CellEndpoint := screenA268900Rows15360_15392++screenA268900Rows15392_15424
theorem screenA268900Block15360_15424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15360 screenA268900Boundary15424 screenA268900Rows15360_15424 :=
  screenA268900Block15360_15392.append screenA268900Block15392_15424

def screenA268900Rows15424_15488 : List CellEndpoint := screenA268900Rows15424_15456++screenA268900Rows15456_15488
theorem screenA268900Block15424_15488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15424 screenA268900Boundary15488 screenA268900Rows15424_15488 :=
  screenA268900Block15424_15456.append screenA268900Block15456_15488

def screenA268900Rows15360_15488 : List CellEndpoint := screenA268900Rows15360_15424++screenA268900Rows15424_15488
theorem screenA268900Block15360_15488 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15360 screenA268900Boundary15488 screenA268900Rows15360_15488 :=
  screenA268900Block15360_15424.append screenA268900Block15424_15488

def screenA268900Rows15488_15552 : List CellEndpoint := screenA268900Rows15488_15520++screenA268900Rows15520_15552
theorem screenA268900Block15488_15552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15488 screenA268900Boundary15552 screenA268900Rows15488_15552 :=
  screenA268900Block15488_15520.append screenA268900Block15520_15552

def screenA268900Rows15552_15616 : List CellEndpoint := screenA268900Rows15552_15584++screenA268900Rows15584_15616
theorem screenA268900Block15552_15616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15552 screenA268900Boundary15616 screenA268900Rows15552_15616 :=
  screenA268900Block15552_15584.append screenA268900Block15584_15616

def screenA268900Rows15488_15616 : List CellEndpoint := screenA268900Rows15488_15552++screenA268900Rows15552_15616
theorem screenA268900Block15488_15616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15488 screenA268900Boundary15616 screenA268900Rows15488_15616 :=
  screenA268900Block15488_15552.append screenA268900Block15552_15616

def screenA268900Rows15360_15616 : List CellEndpoint := screenA268900Rows15360_15488++screenA268900Rows15488_15616
theorem screenA268900Block15360_15616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15360 screenA268900Boundary15616 screenA268900Rows15360_15616 :=
  screenA268900Block15360_15488.append screenA268900Block15488_15616

end V8.RealModel.ScreenGrid
