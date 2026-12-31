import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows15616_15648 : List CellEndpoint := [
  ⟨3297620,3603905⟩,
  ⟨3297582,3603871⟩,
  ⟨3297544,3603838⟩,
  ⟨3297506,3603805⟩,
  ⟨3297468,3603772⟩,
  ⟨3297430,3603738⟩,
  ⟨3297393,3603705⟩,
  ⟨3297355,3603672⟩,
  ⟨3297317,3603639⟩,
  ⟨3297279,3603605⟩,
  ⟨3297241,3603572⟩,
  ⟨3297203,3603539⟩,
  ⟨3297165,3603506⟩,
  ⟨3297127,3603472⟩,
  ⟨3297090,3603439⟩,
  ⟨3297052,3603406⟩,
  ⟨3297014,3603373⟩,
  ⟨3296976,3603339⟩,
  ⟨3296938,3603306⟩,
  ⟨3296900,3603273⟩,
  ⟨3296862,3603240⟩,
  ⟨3296824,3603206⟩,
  ⟨3296787,3603173⟩,
  ⟨3296749,3603140⟩,
  ⟨3296711,3603107⟩,
  ⟨3296673,3603074⟩,
  ⟨3296635,3603040⟩,
  ⟨3296597,3603007⟩,
  ⟨3296559,3602974⟩,
  ⟨3296522,3602941⟩,
  ⟨3296484,3602907⟩,
  ⟨3296446,3602874⟩
]

theorem screenA268900Block15616_15648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15616 screenA268900Boundary15648 screenA268900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15616 screenA268900Rows15616_15648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15648_15680 : List CellEndpoint := [
  ⟨3296408,3602841⟩,
  ⟨3296370,3602808⟩,
  ⟨3296332,3602775⟩,
  ⟨3296295,3602741⟩,
  ⟨3296257,3602708⟩,
  ⟨3296219,3602675⟩,
  ⟨3296181,3602642⟩,
  ⟨3296143,3602609⟩,
  ⟨3296105,3602575⟩,
  ⟨3296068,3602542⟩,
  ⟨3296030,3602509⟩,
  ⟨3295992,3602476⟩,
  ⟨3295954,3602443⟩,
  ⟨3295916,3602409⟩,
  ⟨3295878,3602376⟩,
  ⟨3295841,3602343⟩,
  ⟨3295803,3602310⟩,
  ⟨3295765,3602277⟩,
  ⟨3295727,3602243⟩,
  ⟨3295689,3602210⟩,
  ⟨3295652,3602177⟩,
  ⟨3295614,3602144⟩,
  ⟨3295576,3602111⟩,
  ⟨3295538,3602078⟩,
  ⟨3295500,3602044⟩,
  ⟨3295463,3602011⟩,
  ⟨3295425,3601978⟩,
  ⟨3295387,3601945⟩,
  ⟨3295349,3601912⟩,
  ⟨3295311,3601879⟩,
  ⟨3295274,3601845⟩,
  ⟨3295236,3601812⟩
]

theorem screenA268900Block15648_15680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15648 screenA268900Boundary15680 screenA268900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15648 screenA268900Rows15648_15680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15680_15712 : List CellEndpoint := [
  ⟨3295198,3601779⟩,
  ⟨3295160,3601746⟩,
  ⟨3295122,3601713⟩,
  ⟨3295085,3601680⟩,
  ⟨3295047,3601647⟩,
  ⟨3295009,3601613⟩,
  ⟨3294971,3601580⟩,
  ⟨3294933,3601547⟩,
  ⟨3294896,3601514⟩,
  ⟨3294858,3601481⟩,
  ⟨3294820,3601448⟩,
  ⟨3294782,3601415⟩,
  ⟨3294745,3601381⟩,
  ⟨3294707,3601348⟩,
  ⟨3294669,3601315⟩,
  ⟨3294631,3601282⟩,
  ⟨3294594,3601249⟩,
  ⟨3294556,3601216⟩,
  ⟨3294518,3601183⟩,
  ⟨3294480,3601150⟩,
  ⟨3294442,3601117⟩,
  ⟨3294405,3601083⟩,
  ⟨3294367,3601050⟩,
  ⟨3294329,3601017⟩,
  ⟨3294291,3600984⟩,
  ⟨3294254,3600951⟩,
  ⟨3294216,3600918⟩,
  ⟨3294178,3600885⟩,
  ⟨3294140,3600852⟩,
  ⟨3294103,3600819⟩,
  ⟨3294065,3600785⟩,
  ⟨3294027,3600752⟩
]

theorem screenA268900Block15680_15712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15680 screenA268900Boundary15712 screenA268900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15680 screenA268900Rows15680_15712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15712_15744 : List CellEndpoint := [
  ⟨3293990,3600719⟩,
  ⟨3293952,3600686⟩,
  ⟨3293914,3600653⟩,
  ⟨3293876,3600620⟩,
  ⟨3293839,3600587⟩,
  ⟨3293801,3600554⟩,
  ⟨3293763,3600521⟩,
  ⟨3293725,3600488⟩,
  ⟨3293688,3600455⟩,
  ⟨3293650,3600422⟩,
  ⟨3293612,3600388⟩,
  ⟨3293575,3600355⟩,
  ⟨3293537,3600322⟩,
  ⟨3293499,3600289⟩,
  ⟨3293461,3600256⟩,
  ⟨3293424,3600223⟩,
  ⟨3293386,3600190⟩,
  ⟨3293348,3600157⟩,
  ⟨3293311,3600124⟩,
  ⟨3293273,3600091⟩,
  ⟨3293235,3600058⟩,
  ⟨3293198,3600025⟩,
  ⟨3293160,3599992⟩,
  ⟨3293122,3599959⟩,
  ⟨3293084,3599926⟩,
  ⟨3293047,3599893⟩,
  ⟨3293009,3599859⟩,
  ⟨3292971,3599826⟩,
  ⟨3292934,3599793⟩,
  ⟨3292896,3599760⟩,
  ⟨3292858,3599727⟩,
  ⟨3292821,3599694⟩
]

theorem screenA268900Block15712_15744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15712 screenA268900Boundary15744 screenA268900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15712 screenA268900Rows15712_15744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15744_15776 : List CellEndpoint := [
  ⟨3292783,3599661⟩,
  ⟨3292745,3599628⟩,
  ⟨3292708,3599595⟩,
  ⟨3292670,3599562⟩,
  ⟨3292632,3599529⟩,
  ⟨3292595,3599496⟩,
  ⟨3292557,3599463⟩,
  ⟨3292519,3599430⟩,
  ⟨3292482,3599397⟩,
  ⟨3292444,3599364⟩,
  ⟨3292406,3599331⟩,
  ⟨3292369,3599298⟩,
  ⟨3292331,3599265⟩,
  ⟨3292293,3599232⟩,
  ⟨3292256,3599199⟩,
  ⟨3292218,3599166⟩,
  ⟨3292180,3599133⟩,
  ⟨3292143,3599100⟩,
  ⟨3292105,3599067⟩,
  ⟨3292067,3599034⟩,
  ⟨3292030,3599001⟩,
  ⟨3291992,3598968⟩,
  ⟨3291955,3598935⟩,
  ⟨3291917,3598902⟩,
  ⟨3291879,3598869⟩,
  ⟨3291842,3598836⟩,
  ⟨3291804,3598803⟩,
  ⟨3291766,3598770⟩,
  ⟨3291729,3598737⟩,
  ⟨3291691,3598704⟩,
  ⟨3291654,3598671⟩,
  ⟨3291616,3598638⟩
]

theorem screenA268900Block15744_15776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15744 screenA268900Boundary15776 screenA268900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15744 screenA268900Rows15744_15776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15776_15808 : List CellEndpoint := [
  ⟨3291578,3598605⟩,
  ⟨3291541,3598572⟩,
  ⟨3291503,3598539⟩,
  ⟨3291465,3598506⟩,
  ⟨3291428,3598473⟩,
  ⟨3291390,3598440⟩,
  ⟨3291353,3598407⟩,
  ⟨3291315,3598374⟩,
  ⟨3291277,3598341⟩,
  ⟨3291240,3598308⟩,
  ⟨3291202,3598275⟩,
  ⟨3291165,3598242⟩,
  ⟨3291127,3598210⟩,
  ⟨3291089,3598177⟩,
  ⟨3291052,3598144⟩,
  ⟨3291014,3598111⟩,
  ⟨3290977,3598078⟩,
  ⟨3290939,3598045⟩,
  ⟨3290901,3598012⟩,
  ⟨3290864,3597979⟩,
  ⟨3290826,3597946⟩,
  ⟨3290789,3597913⟩,
  ⟨3290751,3597880⟩,
  ⟨3290714,3597847⟩,
  ⟨3290676,3597814⟩,
  ⟨3290638,3597781⟩,
  ⟨3290601,3597748⟩,
  ⟨3290563,3597715⟩,
  ⟨3290526,3597682⟩,
  ⟨3290488,3597650⟩,
  ⟨3290451,3597617⟩,
  ⟨3290413,3597584⟩
]

theorem screenA268900Block15776_15808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15776 screenA268900Boundary15808 screenA268900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15776 screenA268900Rows15776_15808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15808_15840 : List CellEndpoint := [
  ⟨3290375,3597551⟩,
  ⟨3290338,3597518⟩,
  ⟨3290300,3597485⟩,
  ⟨3290263,3597452⟩,
  ⟨3290225,3597419⟩,
  ⟨3290188,3597386⟩,
  ⟨3290150,3597353⟩,
  ⟨3290113,3597320⟩,
  ⟨3290075,3597288⟩,
  ⟨3290037,3597255⟩,
  ⟨3290000,3597222⟩,
  ⟨3289962,3597189⟩,
  ⟨3289925,3597156⟩,
  ⟨3289887,3597123⟩,
  ⟨3289850,3597090⟩,
  ⟨3289812,3597057⟩,
  ⟨3289775,3597024⟩,
  ⟨3289737,3596991⟩,
  ⟨3289700,3596959⟩,
  ⟨3289662,3596926⟩,
  ⟨3289625,3596893⟩,
  ⟨3289587,3596860⟩,
  ⟨3289550,3596827⟩,
  ⟨3289512,3596794⟩,
  ⟨3289475,3596761⟩,
  ⟨3289437,3596728⟩,
  ⟨3289400,3596696⟩,
  ⟨3289362,3596663⟩,
  ⟨3289325,3596630⟩,
  ⟨3289287,3596597⟩,
  ⟨3289250,3596564⟩,
  ⟨3289212,3596531⟩
]

theorem screenA268900Block15808_15840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15808 screenA268900Boundary15840 screenA268900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15808 screenA268900Rows15808_15840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15840_15872 : List CellEndpoint := [
  ⟨3289175,3596498⟩,
  ⟨3289137,3596466⟩,
  ⟨3289100,3596433⟩,
  ⟨3289062,3596400⟩,
  ⟨3289025,3596367⟩,
  ⟨3288987,3596334⟩,
  ⟨3288950,3596301⟩,
  ⟨3288912,3596268⟩,
  ⟨3288875,3596236⟩,
  ⟨3288837,3596203⟩,
  ⟨3288800,3596170⟩,
  ⟨3288762,3596137⟩,
  ⟨3288725,3596104⟩,
  ⟨3288687,3596071⟩,
  ⟨3288650,3596039⟩,
  ⟨3288612,3596006⟩,
  ⟨3288575,3595973⟩,
  ⟨3288537,3595940⟩,
  ⟨3288500,3595907⟩,
  ⟨3288462,3595874⟩,
  ⟨3288425,3595842⟩,
  ⟨3288387,3595809⟩,
  ⟨3288350,3595776⟩,
  ⟨3288312,3595743⟩,
  ⟨3288275,3595710⟩,
  ⟨3288237,3595677⟩,
  ⟨3288200,3595645⟩,
  ⟨3288163,3595612⟩,
  ⟨3288125,3595579⟩,
  ⟨3288088,3595546⟩,
  ⟨3288050,3595513⟩,
  ⟨3288013,3595481⟩
]

theorem screenA268900Block15840_15872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15840 screenA268900Boundary15872 screenA268900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15840 screenA268900Rows15840_15872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15616_15680 : List CellEndpoint := screenA268900Rows15616_15648++screenA268900Rows15648_15680
theorem screenA268900Block15616_15680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15616 screenA268900Boundary15680 screenA268900Rows15616_15680 :=
  screenA268900Block15616_15648.append screenA268900Block15648_15680

def screenA268900Rows15680_15744 : List CellEndpoint := screenA268900Rows15680_15712++screenA268900Rows15712_15744
theorem screenA268900Block15680_15744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15680 screenA268900Boundary15744 screenA268900Rows15680_15744 :=
  screenA268900Block15680_15712.append screenA268900Block15712_15744

def screenA268900Rows15616_15744 : List CellEndpoint := screenA268900Rows15616_15680++screenA268900Rows15680_15744
theorem screenA268900Block15616_15744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15616 screenA268900Boundary15744 screenA268900Rows15616_15744 :=
  screenA268900Block15616_15680.append screenA268900Block15680_15744

def screenA268900Rows15744_15808 : List CellEndpoint := screenA268900Rows15744_15776++screenA268900Rows15776_15808
theorem screenA268900Block15744_15808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15744 screenA268900Boundary15808 screenA268900Rows15744_15808 :=
  screenA268900Block15744_15776.append screenA268900Block15776_15808

def screenA268900Rows15808_15872 : List CellEndpoint := screenA268900Rows15808_15840++screenA268900Rows15840_15872
theorem screenA268900Block15808_15872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15808 screenA268900Boundary15872 screenA268900Rows15808_15872 :=
  screenA268900Block15808_15840.append screenA268900Block15840_15872

def screenA268900Rows15744_15872 : List CellEndpoint := screenA268900Rows15744_15808++screenA268900Rows15808_15872
theorem screenA268900Block15744_15872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15744 screenA268900Boundary15872 screenA268900Rows15744_15872 :=
  screenA268900Block15744_15808.append screenA268900Block15808_15872

def screenA268900Rows15616_15872 : List CellEndpoint := screenA268900Rows15616_15744++screenA268900Rows15744_15872
theorem screenA268900Block15616_15872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15616 screenA268900Boundary15872 screenA268900Rows15616_15872 :=
  screenA268900Block15616_15744.append screenA268900Block15744_15872

end V8.RealModel.ScreenGrid
