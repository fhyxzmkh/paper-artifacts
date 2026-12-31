import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows07424_07456 : List CellEndpoint := [
  ⟨3429108,3717683⟩,
  ⟨3429034,3717615⟩,
  ⟨3428960,3717547⟩,
  ⟨3428887,3717478⟩,
  ⟨3428813,3717410⟩,
  ⟨3428739,3717342⟩,
  ⟨3428665,3717274⟩,
  ⟨3428592,3717206⟩,
  ⟨3428518,3717138⟩,
  ⟨3428444,3717070⟩,
  ⟨3428370,3717002⟩,
  ⟨3428297,3716934⟩,
  ⟨3428223,3716866⟩,
  ⟨3428149,3716798⟩,
  ⟨3428076,3716730⟩,
  ⟨3428002,3716662⟩,
  ⟨3427928,3716594⟩,
  ⟨3427855,3716527⟩,
  ⟨3427781,3716459⟩,
  ⟨3427707,3716391⟩,
  ⟨3427634,3716323⟩,
  ⟨3427560,3716255⟩,
  ⟨3427486,3716187⟩,
  ⟨3427413,3716119⟩,
  ⟨3427339,3716051⟩,
  ⟨3427266,3715983⟩,
  ⟨3427192,3715915⟩,
  ⟨3427118,3715848⟩,
  ⟨3427045,3715780⟩,
  ⟨3426971,3715712⟩,
  ⟨3426898,3715644⟩,
  ⟨3426824,3715576⟩
]

theorem screenExample100000Block07424_07456 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07424 screenExample100000Boundary07456 screenExample100000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7424 screenExample100000Rows07424_07456 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07456_07488 : List CellEndpoint := [
  ⟨3426751,3715508⟩,
  ⟨3426677,3715440⟩,
  ⟨3426604,3715373⟩,
  ⟨3426530,3715305⟩,
  ⟨3426457,3715237⟩,
  ⟨3426383,3715169⟩,
  ⟨3426310,3715102⟩,
  ⟨3426236,3715034⟩,
  ⟨3426163,3714966⟩,
  ⟨3426089,3714898⟩,
  ⟨3426016,3714830⟩,
  ⟨3425942,3714763⟩,
  ⟨3425869,3714695⟩,
  ⟨3425795,3714627⟩,
  ⟨3425722,3714560⟩,
  ⟨3425649,3714492⟩,
  ⟨3425575,3714424⟩,
  ⟨3425502,3714357⟩,
  ⟨3425428,3714289⟩,
  ⟨3425355,3714221⟩,
  ⟨3425282,3714153⟩,
  ⟨3425208,3714086⟩,
  ⟨3425135,3714018⟩,
  ⟨3425062,3713951⟩,
  ⟨3424988,3713883⟩,
  ⟨3424915,3713815⟩,
  ⟨3424842,3713748⟩,
  ⟨3424768,3713680⟩,
  ⟨3424695,3713612⟩,
  ⟨3424622,3713545⟩,
  ⟨3424548,3713477⟩,
  ⟨3424475,3713410⟩
]

theorem screenExample100000Block07456_07488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07456 screenExample100000Boundary07488 screenExample100000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7456 screenExample100000Rows07456_07488 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07488_07520 : List CellEndpoint := [
  ⟨3424402,3713342⟩,
  ⟨3424328,3713275⟩,
  ⟨3424255,3713207⟩,
  ⟨3424182,3713139⟩,
  ⟨3424109,3713072⟩,
  ⟨3424035,3713004⟩,
  ⟨3423962,3712937⟩,
  ⟨3423889,3712869⟩,
  ⟨3423816,3712802⟩,
  ⟨3423743,3712734⟩,
  ⟨3423669,3712667⟩,
  ⟨3423596,3712599⟩,
  ⟨3423523,3712532⟩,
  ⟨3423450,3712464⟩,
  ⟨3423377,3712397⟩,
  ⟨3423303,3712330⟩,
  ⟨3423230,3712262⟩,
  ⟨3423157,3712195⟩,
  ⟨3423084,3712127⟩,
  ⟨3423011,3712060⟩,
  ⟨3422938,3711992⟩,
  ⟨3422865,3711925⟩,
  ⟨3422792,3711858⟩,
  ⟨3422718,3711790⟩,
  ⟨3422645,3711723⟩,
  ⟨3422572,3711655⟩,
  ⟨3422499,3711588⟩,
  ⟨3422426,3711521⟩,
  ⟨3422353,3711453⟩,
  ⟨3422280,3711386⟩,
  ⟨3422207,3711319⟩,
  ⟨3422134,3711251⟩
]

theorem screenExample100000Block07488_07520 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07488 screenExample100000Boundary07520 screenExample100000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7488 screenExample100000Rows07488_07520 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07520_07552 : List CellEndpoint := [
  ⟨3422061,3711184⟩,
  ⟨3421988,3711117⟩,
  ⟨3421915,3711049⟩,
  ⟨3421842,3710982⟩,
  ⟨3421769,3710915⟩,
  ⟨3421696,3710848⟩,
  ⟨3421623,3710780⟩,
  ⟨3421550,3710713⟩,
  ⟨3421477,3710646⟩,
  ⟨3421404,3710579⟩,
  ⟨3421331,3710511⟩,
  ⟨3421258,3710444⟩,
  ⟨3421185,3710377⟩,
  ⟨3421112,3710310⟩,
  ⟨3421039,3710242⟩,
  ⟨3420966,3710175⟩,
  ⟨3420893,3710108⟩,
  ⟨3420821,3710041⟩,
  ⟨3420748,3709974⟩,
  ⟨3420675,3709907⟩,
  ⟨3420602,3709839⟩,
  ⟨3420529,3709772⟩,
  ⟨3420456,3709705⟩,
  ⟨3420383,3709638⟩,
  ⟨3420311,3709571⟩,
  ⟨3420238,3709504⟩,
  ⟨3420165,3709437⟩,
  ⟨3420092,3709369⟩,
  ⟨3420019,3709302⟩,
  ⟨3419946,3709235⟩,
  ⟨3419874,3709168⟩,
  ⟨3419801,3709101⟩
]

theorem screenExample100000Block07520_07552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07520 screenExample100000Boundary07552 screenExample100000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7520 screenExample100000Rows07520_07552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07552_07584 : List CellEndpoint := [
  ⟨3419728,3709034⟩,
  ⟨3419655,3708967⟩,
  ⟨3419583,3708900⟩,
  ⟨3419510,3708833⟩,
  ⟨3419437,3708766⟩,
  ⟨3419364,3708699⟩,
  ⟨3419292,3708632⟩,
  ⟨3419219,3708565⟩,
  ⟨3419146,3708498⟩,
  ⟨3419073,3708431⟩,
  ⟨3419001,3708364⟩,
  ⟨3418928,3708297⟩,
  ⟨3418855,3708230⟩,
  ⟨3418783,3708163⟩,
  ⟨3418710,3708096⟩,
  ⟨3418637,3708029⟩,
  ⟨3418565,3707962⟩,
  ⟨3418492,3707895⟩,
  ⟨3418419,3707828⟩,
  ⟨3418347,3707761⟩,
  ⟨3418274,3707694⟩,
  ⟨3418202,3707627⟩,
  ⟨3418129,3707561⟩,
  ⟨3418056,3707494⟩,
  ⟨3417984,3707427⟩,
  ⟨3417911,3707360⟩,
  ⟨3417839,3707293⟩,
  ⟨3417766,3707226⟩,
  ⟨3417694,3707159⟩,
  ⟨3417621,3707093⟩,
  ⟨3417548,3707026⟩,
  ⟨3417476,3706959⟩
]

theorem screenExample100000Block07552_07584 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07552 screenExample100000Boundary07584 screenExample100000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7552 screenExample100000Rows07552_07584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07584_07616 : List CellEndpoint := [
  ⟨3417403,3706892⟩,
  ⟨3417331,3706825⟩,
  ⟨3417258,3706758⟩,
  ⟨3417186,3706692⟩,
  ⟨3417113,3706625⟩,
  ⟨3417041,3706558⟩,
  ⟨3416968,3706491⟩,
  ⟨3416896,3706425⟩,
  ⟨3416823,3706358⟩,
  ⟨3416751,3706291⟩,
  ⟨3416679,3706224⟩,
  ⟨3416606,3706158⟩,
  ⟨3416534,3706091⟩,
  ⟨3416461,3706024⟩,
  ⟨3416389,3705957⟩,
  ⟨3416316,3705891⟩,
  ⟨3416244,3705824⟩,
  ⟨3416172,3705757⟩,
  ⟨3416099,3705691⟩,
  ⟨3416027,3705624⟩,
  ⟨3415955,3705557⟩,
  ⟨3415882,3705491⟩,
  ⟨3415810,3705424⟩,
  ⟨3415738,3705357⟩,
  ⟨3415665,3705291⟩,
  ⟨3415593,3705224⟩,
  ⟨3415521,3705158⟩,
  ⟨3415448,3705091⟩,
  ⟨3415376,3705024⟩,
  ⟨3415304,3704958⟩,
  ⟨3415231,3704891⟩,
  ⟨3415159,3704825⟩
]

theorem screenExample100000Block07584_07616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07584 screenExample100000Boundary07616 screenExample100000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7584 screenExample100000Rows07584_07616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07616_07648 : List CellEndpoint := [
  ⟨3415087,3704758⟩,
  ⟨3415014,3704691⟩,
  ⟨3414942,3704625⟩,
  ⟨3414870,3704558⟩,
  ⟨3414798,3704492⟩,
  ⟨3414725,3704425⟩,
  ⟨3414653,3704359⟩,
  ⟨3414581,3704292⟩,
  ⟨3414509,3704226⟩,
  ⟨3414437,3704159⟩,
  ⟨3414364,3704093⟩,
  ⟨3414292,3704026⟩,
  ⟨3414220,3703960⟩,
  ⟨3414148,3703893⟩,
  ⟨3414076,3703827⟩,
  ⟨3414004,3703760⟩,
  ⟨3413931,3703694⟩,
  ⟨3413859,3703627⟩,
  ⟨3413787,3703561⟩,
  ⟨3413715,3703495⟩,
  ⟨3413643,3703428⟩,
  ⟨3413571,3703362⟩,
  ⟨3413499,3703295⟩,
  ⟨3413427,3703229⟩,
  ⟨3413354,3703163⟩,
  ⟨3413282,3703096⟩,
  ⟨3413210,3703030⟩,
  ⟨3413138,3702963⟩,
  ⟨3413066,3702897⟩,
  ⟨3412994,3702831⟩,
  ⟨3412922,3702764⟩,
  ⟨3412850,3702698⟩
]

theorem screenExample100000Block07616_07648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07616 screenExample100000Boundary07648 screenExample100000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7616 screenExample100000Rows07616_07648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07648_07680 : List CellEndpoint := [
  ⟨3412778,3702632⟩,
  ⟨3412706,3702565⟩,
  ⟨3412634,3702499⟩,
  ⟨3412562,3702433⟩,
  ⟨3412490,3702367⟩,
  ⟨3412418,3702300⟩,
  ⟨3412346,3702234⟩,
  ⟨3412274,3702168⟩,
  ⟨3412202,3702101⟩,
  ⟨3412130,3702035⟩,
  ⟨3412058,3701969⟩,
  ⟨3411986,3701903⟩,
  ⟨3411914,3701836⟩,
  ⟨3411842,3701770⟩,
  ⟨3411770,3701704⟩,
  ⟨3411698,3701638⟩,
  ⟨3411627,3701572⟩,
  ⟨3411555,3701505⟩,
  ⟨3411483,3701439⟩,
  ⟨3411411,3701373⟩,
  ⟨3411339,3701307⟩,
  ⟨3411267,3701241⟩,
  ⟨3411195,3701174⟩,
  ⟨3411123,3701108⟩,
  ⟨3411052,3701042⟩,
  ⟨3410980,3700976⟩,
  ⟨3410908,3700910⟩,
  ⟨3410836,3700844⟩,
  ⟨3410764,3700778⟩,
  ⟨3410692,3700712⟩,
  ⟨3410621,3700645⟩,
  ⟨3410549,3700579⟩
]

theorem screenExample100000Block07648_07680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07648 screenExample100000Boundary07680 screenExample100000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7648 screenExample100000Rows07648_07680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07424_07488 : List CellEndpoint := screenExample100000Rows07424_07456++screenExample100000Rows07456_07488
theorem screenExample100000Block07424_07488 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07424 screenExample100000Boundary07488 screenExample100000Rows07424_07488 :=
  screenExample100000Block07424_07456.append screenExample100000Block07456_07488

def screenExample100000Rows07488_07552 : List CellEndpoint := screenExample100000Rows07488_07520++screenExample100000Rows07520_07552
theorem screenExample100000Block07488_07552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07488 screenExample100000Boundary07552 screenExample100000Rows07488_07552 :=
  screenExample100000Block07488_07520.append screenExample100000Block07520_07552

def screenExample100000Rows07424_07552 : List CellEndpoint := screenExample100000Rows07424_07488++screenExample100000Rows07488_07552
theorem screenExample100000Block07424_07552 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07424 screenExample100000Boundary07552 screenExample100000Rows07424_07552 :=
  screenExample100000Block07424_07488.append screenExample100000Block07488_07552

def screenExample100000Rows07552_07616 : List CellEndpoint := screenExample100000Rows07552_07584++screenExample100000Rows07584_07616
theorem screenExample100000Block07552_07616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07552 screenExample100000Boundary07616 screenExample100000Rows07552_07616 :=
  screenExample100000Block07552_07584.append screenExample100000Block07584_07616

def screenExample100000Rows07616_07680 : List CellEndpoint := screenExample100000Rows07616_07648++screenExample100000Rows07648_07680
theorem screenExample100000Block07616_07680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07616 screenExample100000Boundary07680 screenExample100000Rows07616_07680 :=
  screenExample100000Block07616_07648.append screenExample100000Block07648_07680

def screenExample100000Rows07552_07680 : List CellEndpoint := screenExample100000Rows07552_07616++screenExample100000Rows07616_07680
theorem screenExample100000Block07552_07680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07552 screenExample100000Boundary07680 screenExample100000Rows07552_07680 :=
  screenExample100000Block07552_07616.append screenExample100000Block07616_07680

def screenExample100000Rows07424_07680 : List CellEndpoint := screenExample100000Rows07424_07552++screenExample100000Rows07552_07680
theorem screenExample100000Block07424_07680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07424 screenExample100000Boundary07680 screenExample100000Rows07424_07680 :=
  screenExample100000Block07424_07552.append screenExample100000Block07552_07680

end V8.RealModel.ScreenGrid
