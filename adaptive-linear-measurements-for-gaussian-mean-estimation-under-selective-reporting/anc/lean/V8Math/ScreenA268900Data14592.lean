import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows14592_14624 : List CellEndpoint := [
  ⟨3337424,3638991⟩,
  ⟨3337385,3638955⟩,
  ⟨3337345,3638920⟩,
  ⟨3337305,3638885⟩,
  ⟨3337265,3638849⟩,
  ⟨3337225,3638814⟩,
  ⟨3337185,3638779⟩,
  ⟨3337145,3638743⟩,
  ⟨3337105,3638708⟩,
  ⟨3337066,3638673⟩,
  ⟨3337026,3638638⟩,
  ⟨3336986,3638602⟩,
  ⟨3336946,3638567⟩,
  ⟨3336906,3638532⟩,
  ⟨3336866,3638497⟩,
  ⟨3336826,3638461⟩,
  ⟨3336787,3638426⟩,
  ⟨3336747,3638391⟩,
  ⟨3336707,3638355⟩,
  ⟨3336667,3638320⟩,
  ⟨3336627,3638285⟩,
  ⟨3336587,3638250⟩,
  ⟨3336548,3638214⟩,
  ⟨3336508,3638179⟩,
  ⟨3336468,3638144⟩,
  ⟨3336428,3638109⟩,
  ⟨3336388,3638073⟩,
  ⟨3336348,3638038⟩,
  ⟨3336309,3638003⟩,
  ⟨3336269,3637968⟩,
  ⟨3336229,3637932⟩,
  ⟨3336189,3637897⟩
]

theorem screenA268900Block14592_14624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14592 screenA268900Boundary14624 screenA268900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14592 screenA268900Rows14592_14624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14624_14656 : List CellEndpoint := [
  ⟨3336149,3637862⟩,
  ⟨3336110,3637827⟩,
  ⟨3336070,3637792⟩,
  ⟨3336030,3637756⟩,
  ⟨3335990,3637721⟩,
  ⟨3335950,3637686⟩,
  ⟨3335911,3637651⟩,
  ⟨3335871,3637615⟩,
  ⟨3335831,3637580⟩,
  ⟨3335791,3637545⟩,
  ⟨3335751,3637510⟩,
  ⟨3335712,3637475⟩,
  ⟨3335672,3637439⟩,
  ⟨3335632,3637404⟩,
  ⟨3335592,3637369⟩,
  ⟨3335552,3637334⟩,
  ⟨3335513,3637299⟩,
  ⟨3335473,3637263⟩,
  ⟨3335433,3637228⟩,
  ⟨3335393,3637193⟩,
  ⟨3335354,3637158⟩,
  ⟨3335314,3637123⟩,
  ⟨3335274,3637087⟩,
  ⟨3335234,3637052⟩,
  ⟨3335194,3637017⟩,
  ⟨3335155,3636982⟩,
  ⟨3335115,3636947⟩,
  ⟨3335075,3636911⟩,
  ⟨3335035,3636876⟩,
  ⟨3334996,3636841⟩,
  ⟨3334956,3636806⟩,
  ⟨3334916,3636771⟩
]

theorem screenA268900Block14624_14656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14624 screenA268900Boundary14656 screenA268900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14624 screenA268900Rows14624_14656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14656_14688 : List CellEndpoint := [
  ⟨3334876,3636736⟩,
  ⟨3334837,3636700⟩,
  ⟨3334797,3636665⟩,
  ⟨3334757,3636630⟩,
  ⟨3334717,3636595⟩,
  ⟨3334678,3636560⟩,
  ⟨3334638,3636525⟩,
  ⟨3334598,3636490⟩,
  ⟨3334558,3636454⟩,
  ⟨3334519,3636419⟩,
  ⟨3334479,3636384⟩,
  ⟨3334439,3636349⟩,
  ⟨3334400,3636314⟩,
  ⟨3334360,3636279⟩,
  ⟨3334320,3636243⟩,
  ⟨3334280,3636208⟩,
  ⟨3334241,3636173⟩,
  ⟨3334201,3636138⟩,
  ⟨3334161,3636103⟩,
  ⟨3334121,3636068⟩,
  ⟨3334082,3636033⟩,
  ⟨3334042,3635998⟩,
  ⟨3334002,3635962⟩,
  ⟨3333963,3635927⟩,
  ⟨3333923,3635892⟩,
  ⟨3333883,3635857⟩,
  ⟨3333844,3635822⟩,
  ⟨3333804,3635787⟩,
  ⟨3333764,3635752⟩,
  ⟨3333724,3635717⟩,
  ⟨3333685,3635682⟩,
  ⟨3333645,3635646⟩
]

theorem screenA268900Block14656_14688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14656 screenA268900Boundary14688 screenA268900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14656 screenA268900Rows14656_14688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14688_14720 : List CellEndpoint := [
  ⟨3333605,3635611⟩,
  ⟨3333566,3635576⟩,
  ⟨3333526,3635541⟩,
  ⟨3333486,3635506⟩,
  ⟨3333447,3635471⟩,
  ⟨3333407,3635436⟩,
  ⟨3333367,3635401⟩,
  ⟨3333328,3635366⟩,
  ⟨3333288,3635331⟩,
  ⟨3333248,3635296⟩,
  ⟨3333209,3635260⟩,
  ⟨3333169,3635225⟩,
  ⟨3333129,3635190⟩,
  ⟨3333090,3635155⟩,
  ⟨3333050,3635120⟩,
  ⟨3333010,3635085⟩,
  ⟨3332971,3635050⟩,
  ⟨3332931,3635015⟩,
  ⟨3332891,3634980⟩,
  ⟨3332852,3634945⟩,
  ⟨3332812,3634910⟩,
  ⟨3332772,3634875⟩,
  ⟨3332733,3634840⟩,
  ⟨3332693,3634805⟩,
  ⟨3332653,3634770⟩,
  ⟨3332614,3634735⟩,
  ⟨3332574,3634700⟩,
  ⟨3332535,3634664⟩,
  ⟨3332495,3634629⟩,
  ⟨3332455,3634594⟩,
  ⟨3332416,3634559⟩,
  ⟨3332376,3634524⟩
]

theorem screenA268900Block14688_14720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14688 screenA268900Boundary14720 screenA268900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14688 screenA268900Rows14688_14720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14720_14752 : List CellEndpoint := [
  ⟨3332336,3634489⟩,
  ⟨3332297,3634454⟩,
  ⟨3332257,3634419⟩,
  ⟨3332218,3634384⟩,
  ⟨3332178,3634349⟩,
  ⟨3332138,3634314⟩,
  ⟨3332099,3634279⟩,
  ⟨3332059,3634244⟩,
  ⟨3332020,3634209⟩,
  ⟨3331980,3634174⟩,
  ⟨3331940,3634139⟩,
  ⟨3331901,3634104⟩,
  ⟨3331861,3634069⟩,
  ⟨3331822,3634034⟩,
  ⟨3331782,3633999⟩,
  ⟨3331742,3633964⟩,
  ⟨3331703,3633929⟩,
  ⟨3331663,3633894⟩,
  ⟨3331624,3633859⟩,
  ⟨3331584,3633824⟩,
  ⟨3331544,3633789⟩,
  ⟨3331505,3633754⟩,
  ⟨3331465,3633719⟩,
  ⟨3331426,3633684⟩,
  ⟨3331386,3633649⟩,
  ⟨3331347,3633614⟩,
  ⟨3331307,3633579⟩,
  ⟨3331267,3633544⟩,
  ⟨3331228,3633509⟩,
  ⟨3331188,3633474⟩,
  ⟨3331149,3633439⟩,
  ⟨3331109,3633404⟩
]

theorem screenA268900Block14720_14752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14720 screenA268900Boundary14752 screenA268900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14720 screenA268900Rows14720_14752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14752_14784 : List CellEndpoint := [
  ⟨3331070,3633369⟩,
  ⟨3331030,3633334⟩,
  ⟨3330991,3633299⟩,
  ⟨3330951,3633264⟩,
  ⟨3330911,3633229⟩,
  ⟨3330872,3633195⟩,
  ⟨3330832,3633160⟩,
  ⟨3330793,3633125⟩,
  ⟨3330753,3633090⟩,
  ⟨3330714,3633055⟩,
  ⟨3330674,3633020⟩,
  ⟨3330635,3632985⟩,
  ⟨3330595,3632950⟩,
  ⟨3330556,3632915⟩,
  ⟨3330516,3632880⟩,
  ⟨3330477,3632845⟩,
  ⟨3330437,3632810⟩,
  ⟨3330398,3632775⟩,
  ⟨3330358,3632740⟩,
  ⟨3330318,3632705⟩,
  ⟨3330279,3632670⟩,
  ⟨3330239,3632636⟩,
  ⟨3330200,3632601⟩,
  ⟨3330160,3632566⟩,
  ⟨3330121,3632531⟩,
  ⟨3330081,3632496⟩,
  ⟨3330042,3632461⟩,
  ⟨3330002,3632426⟩,
  ⟨3329963,3632391⟩,
  ⟨3329923,3632356⟩,
  ⟨3329884,3632321⟩,
  ⟨3329844,3632286⟩
]

theorem screenA268900Block14752_14784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14752 screenA268900Boundary14784 screenA268900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14752 screenA268900Rows14752_14784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14784_14816 : List CellEndpoint := [
  ⟨3329805,3632251⟩,
  ⟨3329765,3632217⟩,
  ⟨3329726,3632182⟩,
  ⟨3329686,3632147⟩,
  ⟨3329647,3632112⟩,
  ⟨3329608,3632077⟩,
  ⟨3329568,3632042⟩,
  ⟨3329529,3632007⟩,
  ⟨3329489,3631972⟩,
  ⟨3329450,3631937⟩,
  ⟨3329410,3631903⟩,
  ⟨3329371,3631868⟩,
  ⟨3329331,3631833⟩,
  ⟨3329292,3631798⟩,
  ⟨3329252,3631763⟩,
  ⟨3329213,3631728⟩,
  ⟨3329173,3631693⟩,
  ⟨3329134,3631658⟩,
  ⟨3329094,3631624⟩,
  ⟨3329055,3631589⟩,
  ⟨3329016,3631554⟩,
  ⟨3328976,3631519⟩,
  ⟨3328937,3631484⟩,
  ⟨3328897,3631449⟩,
  ⟨3328858,3631414⟩,
  ⟨3328818,3631380⟩,
  ⟨3328779,3631345⟩,
  ⟨3328739,3631310⟩,
  ⟨3328700,3631275⟩,
  ⟨3328661,3631240⟩,
  ⟨3328621,3631205⟩,
  ⟨3328582,3631171⟩
]

theorem screenA268900Block14784_14816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14784 screenA268900Boundary14816 screenA268900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14784 screenA268900Rows14784_14816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14816_14848 : List CellEndpoint := [
  ⟨3328542,3631136⟩,
  ⟨3328503,3631101⟩,
  ⟨3328463,3631066⟩,
  ⟨3328424,3631031⟩,
  ⟨3328385,3630996⟩,
  ⟨3328345,3630962⟩,
  ⟨3328306,3630927⟩,
  ⟨3328266,3630892⟩,
  ⟨3328227,3630857⟩,
  ⟨3328187,3630822⟩,
  ⟨3328148,3630788⟩,
  ⟨3328109,3630753⟩,
  ⟨3328069,3630718⟩,
  ⟨3328030,3630683⟩,
  ⟨3327990,3630648⟩,
  ⟨3327951,3630613⟩,
  ⟨3327912,3630579⟩,
  ⟨3327872,3630544⟩,
  ⟨3327833,3630509⟩,
  ⟨3327793,3630474⟩,
  ⟨3327754,3630439⟩,
  ⟨3327715,3630405⟩,
  ⟨3327675,3630370⟩,
  ⟨3327636,3630335⟩,
  ⟨3327597,3630300⟩,
  ⟨3327557,3630266⟩,
  ⟨3327518,3630231⟩,
  ⟨3327478,3630196⟩,
  ⟨3327439,3630161⟩,
  ⟨3327400,3630126⟩,
  ⟨3327360,3630092⟩,
  ⟨3327321,3630057⟩
]

theorem screenA268900Block14816_14848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14816 screenA268900Boundary14848 screenA268900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14816 screenA268900Rows14816_14848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14592_14656 : List CellEndpoint := screenA268900Rows14592_14624++screenA268900Rows14624_14656
theorem screenA268900Block14592_14656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14592 screenA268900Boundary14656 screenA268900Rows14592_14656 :=
  screenA268900Block14592_14624.append screenA268900Block14624_14656

def screenA268900Rows14656_14720 : List CellEndpoint := screenA268900Rows14656_14688++screenA268900Rows14688_14720
theorem screenA268900Block14656_14720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14656 screenA268900Boundary14720 screenA268900Rows14656_14720 :=
  screenA268900Block14656_14688.append screenA268900Block14688_14720

def screenA268900Rows14592_14720 : List CellEndpoint := screenA268900Rows14592_14656++screenA268900Rows14656_14720
theorem screenA268900Block14592_14720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14592 screenA268900Boundary14720 screenA268900Rows14592_14720 :=
  screenA268900Block14592_14656.append screenA268900Block14656_14720

def screenA268900Rows14720_14784 : List CellEndpoint := screenA268900Rows14720_14752++screenA268900Rows14752_14784
theorem screenA268900Block14720_14784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14720 screenA268900Boundary14784 screenA268900Rows14720_14784 :=
  screenA268900Block14720_14752.append screenA268900Block14752_14784

def screenA268900Rows14784_14848 : List CellEndpoint := screenA268900Rows14784_14816++screenA268900Rows14816_14848
theorem screenA268900Block14784_14848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14784 screenA268900Boundary14848 screenA268900Rows14784_14848 :=
  screenA268900Block14784_14816.append screenA268900Block14816_14848

def screenA268900Rows14720_14848 : List CellEndpoint := screenA268900Rows14720_14784++screenA268900Rows14784_14848
theorem screenA268900Block14720_14848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14720 screenA268900Boundary14848 screenA268900Rows14720_14848 :=
  screenA268900Block14720_14784.append screenA268900Block14784_14848

def screenA268900Rows14592_14848 : List CellEndpoint := screenA268900Rows14592_14720++screenA268900Rows14720_14848
theorem screenA268900Block14592_14848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14592 screenA268900Boundary14848 screenA268900Rows14592_14848 :=
  screenA268900Block14592_14720.append screenA268900Block14720_14848

end V8.RealModel.ScreenGrid
