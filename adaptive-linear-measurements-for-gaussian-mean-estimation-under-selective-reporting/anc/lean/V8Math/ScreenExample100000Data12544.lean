import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows12544_12576 : List CellEndpoint := [
  ⟨3125098,3443607⟩,
  ⟨3125049,3443564⟩,
  ⟨3125000,3443521⟩,
  ⟨3124950,3443478⟩,
  ⟨3124901,3443435⟩,
  ⟨3124852,3443391⟩,
  ⟨3124803,3443348⟩,
  ⟨3124754,3443305⟩,
  ⟨3124704,3443262⟩,
  ⟨3124655,3443219⟩,
  ⟨3124606,3443176⟩,
  ⟨3124557,3443133⟩,
  ⟨3124508,3443090⟩,
  ⟨3124458,3443047⟩,
  ⟨3124409,3443004⟩,
  ⟨3124360,3442961⟩,
  ⟨3124311,3442918⟩,
  ⟨3124262,3442875⟩,
  ⟨3124212,3442831⟩,
  ⟨3124163,3442788⟩,
  ⟨3124114,3442745⟩,
  ⟨3124065,3442702⟩,
  ⟨3124016,3442659⟩,
  ⟨3123967,3442616⟩,
  ⟨3123917,3442573⟩,
  ⟨3123868,3442530⟩,
  ⟨3123819,3442487⟩,
  ⟨3123770,3442444⟩,
  ⟨3123721,3442401⟩,
  ⟨3123672,3442358⟩,
  ⟨3123623,3442315⟩,
  ⟨3123573,3442272⟩
]

theorem screenExample100000Block12544_12576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12544 screenExample100000Boundary12576 screenExample100000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12544 screenExample100000Rows12544_12576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12576_12608 : List CellEndpoint := [
  ⟨3123524,3442229⟩,
  ⟨3123475,3442186⟩,
  ⟨3123426,3442143⟩,
  ⟨3123377,3442100⟩,
  ⟨3123328,3442057⟩,
  ⟨3123279,3442014⟩,
  ⟨3123229,3441971⟩,
  ⟨3123180,3441928⟩,
  ⟨3123131,3441885⟩,
  ⟨3123082,3441842⟩,
  ⟨3123033,3441799⟩,
  ⟨3122984,3441756⟩,
  ⟨3122935,3441713⟩,
  ⟨3122886,3441670⟩,
  ⟨3122837,3441627⟩,
  ⟨3122787,3441584⟩,
  ⟨3122738,3441541⟩,
  ⟨3122689,3441498⟩,
  ⟨3122640,3441455⟩,
  ⟨3122591,3441412⟩,
  ⟨3122542,3441369⟩,
  ⟨3122493,3441326⟩,
  ⟨3122444,3441283⟩,
  ⟨3122395,3441240⟩,
  ⟨3122346,3441197⟩,
  ⟨3122297,3441154⟩,
  ⟨3122248,3441111⟩,
  ⟨3122199,3441069⟩,
  ⟨3122149,3441026⟩,
  ⟨3122100,3440983⟩,
  ⟨3122051,3440940⟩,
  ⟨3122002,3440897⟩
]

theorem screenExample100000Block12576_12608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12576 screenExample100000Boundary12608 screenExample100000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12576 screenExample100000Rows12576_12608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12608_12640 : List CellEndpoint := [
  ⟨3121953,3440854⟩,
  ⟨3121904,3440811⟩,
  ⟨3121855,3440768⟩,
  ⟨3121806,3440725⟩,
  ⟨3121757,3440682⟩,
  ⟨3121708,3440639⟩,
  ⟨3121659,3440596⟩,
  ⟨3121610,3440553⟩,
  ⟨3121561,3440511⟩,
  ⟨3121512,3440468⟩,
  ⟨3121463,3440425⟩,
  ⟨3121414,3440382⟩,
  ⟨3121365,3440339⟩,
  ⟨3121316,3440296⟩,
  ⟨3121267,3440253⟩,
  ⟨3121218,3440210⟩,
  ⟨3121169,3440167⟩,
  ⟨3121120,3440125⟩,
  ⟨3121071,3440082⟩,
  ⟨3121022,3440039⟩,
  ⟨3120973,3439996⟩,
  ⟨3120924,3439953⟩,
  ⟨3120875,3439910⟩,
  ⟨3120826,3439867⟩,
  ⟨3120777,3439825⟩,
  ⟨3120728,3439782⟩,
  ⟨3120679,3439739⟩,
  ⟨3120630,3439696⟩,
  ⟨3120581,3439653⟩,
  ⟨3120532,3439610⟩,
  ⟨3120483,3439568⟩,
  ⟨3120434,3439525⟩
]

theorem screenExample100000Block12608_12640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12608 screenExample100000Boundary12640 screenExample100000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12608 screenExample100000Rows12608_12640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12640_12660 : List CellEndpoint := [
  ⟨3120385,3439482⟩,
  ⟨3120336,3439439⟩,
  ⟨3120287,3439396⟩,
  ⟨3120238,3439353⟩,
  ⟨3120189,3439311⟩,
  ⟨3120141,3439268⟩,
  ⟨3120092,3439225⟩,
  ⟨3120043,3439182⟩,
  ⟨3119994,3439139⟩,
  ⟨3119945,3439096⟩,
  ⟨3119896,3439054⟩,
  ⟨3119847,3439011⟩,
  ⟨3119798,3438968⟩,
  ⟨3119749,3438925⟩,
  ⟨3119700,3438883⟩,
  ⟨3119651,3438840⟩,
  ⟨3119602,3438797⟩,
  ⟨3119553,3438754⟩,
  ⟨3119505,3438711⟩,
  ⟨3119456,3438669⟩
]

theorem screenExample100000Block12640_12660 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12640 screenExample100000Boundary12660 screenExample100000Rows12640_12660 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12640 screenExample100000Rows12640_12660 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12660_12672 : List CellEndpoint := [
  ⟨3119407,3438626⟩,
  ⟨3119358,3438583⟩,
  ⟨3119309,3438540⟩,
  ⟨3119260,3438498⟩,
  ⟨3119211,3438455⟩,
  ⟨3119162,3438412⟩,
  ⟨3119113,3438369⟩,
  ⟨3119065,3438327⟩,
  ⟨3119016,3438284⟩,
  ⟨3118967,3438241⟩,
  ⟨3118918,3438198⟩,
  ⟨3118869,3438156⟩
]

theorem screenExample100000Block12660_12672 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12660 screenExample100000Boundary12672 screenExample100000Rows12660_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12660 screenExample100000Rows12660_12672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12672_12704 : List CellEndpoint := [
  ⟨3118820,3438113⟩,
  ⟨3118771,3438070⟩,
  ⟨3118722,3438027⟩,
  ⟨3118674,3437985⟩,
  ⟨3118625,3437942⟩,
  ⟨3118576,3437899⟩,
  ⟨3118527,3437856⟩,
  ⟨3118478,3437814⟩,
  ⟨3118429,3437771⟩,
  ⟨3118380,3437728⟩,
  ⟨3118332,3437686⟩,
  ⟨3118283,3437643⟩,
  ⟨3118234,3437600⟩,
  ⟨3118185,3437557⟩,
  ⟨3118136,3437515⟩,
  ⟨3118088,3437472⟩,
  ⟨3118039,3437429⟩,
  ⟨3117990,3437387⟩,
  ⟨3117941,3437344⟩,
  ⟨3117892,3437301⟩,
  ⟨3117843,3437259⟩,
  ⟨3117795,3437216⟩,
  ⟨3117746,3437173⟩,
  ⟨3117697,3437131⟩,
  ⟨3117648,3437088⟩,
  ⟨3117599,3437045⟩,
  ⟨3117551,3437003⟩,
  ⟨3117502,3436960⟩,
  ⟨3117453,3436917⟩,
  ⟨3117404,3436875⟩,
  ⟨3117355,3436832⟩,
  ⟨3117307,3436789⟩
]

theorem screenExample100000Block12672_12704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12672 screenExample100000Boundary12704 screenExample100000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12672 screenExample100000Rows12672_12704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12704_12736 : List CellEndpoint := [
  ⟨3117258,3436747⟩,
  ⟨3117209,3436704⟩,
  ⟨3117160,3436661⟩,
  ⟨3117112,3436619⟩,
  ⟨3117063,3436576⟩,
  ⟨3117014,3436534⟩,
  ⟨3116965,3436491⟩,
  ⟨3116916,3436448⟩,
  ⟨3116868,3436406⟩,
  ⟨3116819,3436363⟩,
  ⟨3116770,3436320⟩,
  ⟨3116721,3436278⟩,
  ⟨3116673,3436235⟩,
  ⟨3116624,3436193⟩,
  ⟨3116575,3436150⟩,
  ⟨3116526,3436107⟩,
  ⟨3116478,3436065⟩,
  ⟨3116429,3436022⟩,
  ⟨3116380,3435980⟩,
  ⟨3116332,3435937⟩,
  ⟨3116283,3435894⟩,
  ⟨3116234,3435852⟩,
  ⟨3116185,3435809⟩,
  ⟨3116137,3435767⟩,
  ⟨3116088,3435724⟩,
  ⟨3116039,3435682⟩,
  ⟨3115991,3435639⟩,
  ⟨3115942,3435596⟩,
  ⟨3115893,3435554⟩,
  ⟨3115844,3435511⟩,
  ⟨3115796,3435469⟩,
  ⟨3115747,3435426⟩
]

theorem screenExample100000Block12704_12736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12704 screenExample100000Boundary12736 screenExample100000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12704 screenExample100000Rows12704_12736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12736_12768 : List CellEndpoint := [
  ⟨3115698,3435384⟩,
  ⟨3115650,3435341⟩,
  ⟨3115601,3435299⟩,
  ⟨3115552,3435256⟩,
  ⟨3115504,3435213⟩,
  ⟨3115455,3435171⟩,
  ⟨3115406,3435128⟩,
  ⟨3115358,3435086⟩,
  ⟨3115309,3435043⟩,
  ⟨3115260,3435001⟩,
  ⟨3115212,3434958⟩,
  ⟨3115163,3434916⟩,
  ⟨3115114,3434873⟩,
  ⟨3115066,3434831⟩,
  ⟨3115017,3434788⟩,
  ⟨3114968,3434746⟩,
  ⟨3114920,3434703⟩,
  ⟨3114871,3434661⟩,
  ⟨3114822,3434618⟩,
  ⟨3114774,3434576⟩,
  ⟨3114725,3434533⟩,
  ⟨3114676,3434491⟩,
  ⟨3114628,3434448⟩,
  ⟨3114579,3434406⟩,
  ⟨3114531,3434363⟩,
  ⟨3114482,3434321⟩,
  ⟨3114433,3434278⟩,
  ⟨3114385,3434236⟩,
  ⟨3114336,3434193⟩,
  ⟨3114287,3434151⟩,
  ⟨3114239,3434108⟩,
  ⟨3114190,3434066⟩
]

theorem screenExample100000Block12736_12768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12736 screenExample100000Boundary12768 screenExample100000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12736 screenExample100000Rows12736_12768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12768_12800 : List CellEndpoint := [
  ⟨3114142,3434023⟩,
  ⟨3114093,3433981⟩,
  ⟨3114044,3433939⟩,
  ⟨3113996,3433896⟩,
  ⟨3113947,3433854⟩,
  ⟨3113899,3433811⟩,
  ⟨3113850,3433769⟩,
  ⟨3113802,3433726⟩,
  ⟨3113753,3433684⟩,
  ⟨3113704,3433641⟩,
  ⟨3113656,3433599⟩,
  ⟨3113607,3433557⟩,
  ⟨3113559,3433514⟩,
  ⟨3113510,3433472⟩,
  ⟨3113462,3433429⟩,
  ⟨3113413,3433387⟩,
  ⟨3113364,3433344⟩,
  ⟨3113316,3433302⟩,
  ⟨3113267,3433260⟩,
  ⟨3113219,3433217⟩,
  ⟨3113170,3433175⟩,
  ⟨3113122,3433132⟩,
  ⟨3113073,3433090⟩,
  ⟨3113025,3433048⟩,
  ⟨3112976,3433005⟩,
  ⟨3112928,3432963⟩,
  ⟨3112879,3432920⟩,
  ⟨3112830,3432878⟩,
  ⟨3112782,3432836⟩,
  ⟨3112733,3432793⟩,
  ⟨3112685,3432751⟩,
  ⟨3112636,3432709⟩
]

theorem screenExample100000Block12768_12800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12768 screenExample100000Boundary12800 screenExample100000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12768 screenExample100000Rows12768_12800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12544_12608 : List CellEndpoint := screenExample100000Rows12544_12576++screenExample100000Rows12576_12608
theorem screenExample100000Block12544_12608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12544 screenExample100000Boundary12608 screenExample100000Rows12544_12608 :=
  screenExample100000Block12544_12576.append screenExample100000Block12576_12608

def screenExample100000Rows12608_12660 : List CellEndpoint := screenExample100000Rows12608_12640++screenExample100000Rows12640_12660
theorem screenExample100000Block12608_12660 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12608 screenExample100000Boundary12660 screenExample100000Rows12608_12660 :=
  screenExample100000Block12608_12640.append screenExample100000Block12640_12660

def screenExample100000Rows12544_12660 : List CellEndpoint := screenExample100000Rows12544_12608++screenExample100000Rows12608_12660
theorem screenExample100000Block12544_12660 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12544 screenExample100000Boundary12660 screenExample100000Rows12544_12660 :=
  screenExample100000Block12544_12608.append screenExample100000Block12608_12660

def screenExample100000Rows12660_12704 : List CellEndpoint := screenExample100000Rows12660_12672++screenExample100000Rows12672_12704
theorem screenExample100000Block12660_12704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12660 screenExample100000Boundary12704 screenExample100000Rows12660_12704 :=
  screenExample100000Block12660_12672.append screenExample100000Block12672_12704

def screenExample100000Rows12736_12800 : List CellEndpoint := screenExample100000Rows12736_12768++screenExample100000Rows12768_12800
theorem screenExample100000Block12736_12800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12736 screenExample100000Boundary12800 screenExample100000Rows12736_12800 :=
  screenExample100000Block12736_12768.append screenExample100000Block12768_12800

def screenExample100000Rows12704_12800 : List CellEndpoint := screenExample100000Rows12704_12736++screenExample100000Rows12736_12800
theorem screenExample100000Block12704_12800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12704 screenExample100000Boundary12800 screenExample100000Rows12704_12800 :=
  screenExample100000Block12704_12736.append screenExample100000Block12736_12800

def screenExample100000Rows12660_12800 : List CellEndpoint := screenExample100000Rows12660_12704++screenExample100000Rows12704_12800
theorem screenExample100000Block12660_12800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12660 screenExample100000Boundary12800 screenExample100000Rows12660_12800 :=
  screenExample100000Block12660_12704.append screenExample100000Block12704_12800

end V8.RealModel.ScreenGrid
