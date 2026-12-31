import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows07936_07968 : List CellEndpoint := [
  ⟨3392345,3683839⟩,
  ⟨3392275,3683775⟩,
  ⟨3392205,3683711⟩,
  ⟨3392135,3683647⟩,
  ⟨3392065,3683583⟩,
  ⟨3391995,3683518⟩,
  ⟨3391925,3683454⟩,
  ⟨3391856,3683390⟩,
  ⟨3391786,3683326⟩,
  ⟨3391716,3683262⟩,
  ⟨3391646,3683198⟩,
  ⟨3391576,3683133⟩,
  ⟨3391506,3683069⟩,
  ⟨3391437,3683005⟩,
  ⟨3391367,3682941⟩,
  ⟨3391297,3682877⟩,
  ⟨3391227,3682813⟩,
  ⟨3391157,3682749⟩,
  ⟨3391088,3682685⟩,
  ⟨3391018,3682621⟩,
  ⟨3390948,3682557⟩,
  ⟨3390878,3682493⟩,
  ⟨3390809,3682428⟩,
  ⟨3390739,3682364⟩,
  ⟨3390669,3682300⟩,
  ⟨3390599,3682236⟩,
  ⟨3390530,3682172⟩,
  ⟨3390460,3682108⟩,
  ⟨3390390,3682044⟩,
  ⟨3390321,3681980⟩,
  ⟨3390251,3681916⟩,
  ⟨3390181,3681852⟩
]

theorem screenExample100000Block07936_07968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07936 screenExample100000Boundary07968 screenExample100000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7936 screenExample100000Rows07936_07968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07968_08000 : List CellEndpoint := [
  ⟨3390111,3681788⟩,
  ⟨3390042,3681724⟩,
  ⟨3389972,3681660⟩,
  ⟨3389903,3681596⟩,
  ⟨3389833,3681532⟩,
  ⟨3389763,3681469⟩,
  ⟨3389694,3681405⟩,
  ⟨3389624,3681341⟩,
  ⟨3389554,3681277⟩,
  ⟨3389485,3681213⟩,
  ⟨3389415,3681149⟩,
  ⟨3389346,3681085⟩,
  ⟨3389276,3681021⟩,
  ⟨3389206,3680957⟩,
  ⟨3389137,3680893⟩,
  ⟨3389067,3680829⟩,
  ⟨3388998,3680766⟩,
  ⟨3388928,3680702⟩,
  ⟨3388859,3680638⟩,
  ⟨3388789,3680574⟩,
  ⟨3388719,3680510⟩,
  ⟨3388650,3680446⟩,
  ⟨3388580,3680382⟩,
  ⟨3388511,3680319⟩,
  ⟨3388441,3680255⟩,
  ⟨3388372,3680191⟩,
  ⟨3388302,3680127⟩,
  ⟨3388233,3680063⟩,
  ⟨3388163,3680000⟩,
  ⟨3388094,3679936⟩,
  ⟨3388024,3679872⟩,
  ⟨3387955,3679808⟩
]

theorem screenExample100000Block07968_08000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07968 screenExample100000Boundary08000 screenExample100000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7968 screenExample100000Rows07968_08000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08000_08032 : List CellEndpoint := [
  ⟨3387886,3679745⟩,
  ⟨3387816,3679681⟩,
  ⟨3387747,3679617⟩,
  ⟨3387677,3679553⟩,
  ⟨3387608,3679490⟩,
  ⟨3387538,3679426⟩,
  ⟨3387469,3679362⟩,
  ⟨3387400,3679298⟩,
  ⟨3387330,3679235⟩,
  ⟨3387261,3679171⟩,
  ⟨3387191,3679107⟩,
  ⟨3387122,3679044⟩,
  ⟨3387053,3678980⟩,
  ⟨3386983,3678916⟩,
  ⟨3386914,3678853⟩,
  ⟨3386845,3678789⟩,
  ⟨3386775,3678725⟩,
  ⟨3386706,3678662⟩,
  ⟨3386637,3678598⟩,
  ⟨3386567,3678535⟩,
  ⟨3386498,3678471⟩,
  ⟨3386429,3678407⟩,
  ⟨3386359,3678344⟩,
  ⟨3386290,3678280⟩,
  ⟨3386221,3678216⟩,
  ⟨3386152,3678153⟩,
  ⟨3386082,3678089⟩,
  ⟨3386013,3678026⟩,
  ⟨3385944,3677962⟩,
  ⟨3385875,3677899⟩,
  ⟨3385805,3677835⟩,
  ⟨3385736,3677772⟩
]

theorem screenExample100000Block08000_08032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08000 screenExample100000Boundary08032 screenExample100000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8000 screenExample100000Rows08000_08032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08032_08064 : List CellEndpoint := [
  ⟨3385667,3677708⟩,
  ⟨3385598,3677644⟩,
  ⟨3385528,3677581⟩,
  ⟨3385459,3677517⟩,
  ⟨3385390,3677454⟩,
  ⟨3385321,3677390⟩,
  ⟨3385252,3677327⟩,
  ⟨3385182,3677263⟩,
  ⟨3385113,3677200⟩,
  ⟨3385044,3677137⟩,
  ⟨3384975,3677073⟩,
  ⟨3384906,3677010⟩,
  ⟨3384837,3676946⟩,
  ⟨3384767,3676883⟩,
  ⟨3384698,3676819⟩,
  ⟨3384629,3676756⟩,
  ⟨3384560,3676692⟩,
  ⟨3384491,3676629⟩,
  ⟨3384422,3676566⟩,
  ⟨3384353,3676502⟩,
  ⟨3384284,3676439⟩,
  ⟨3384215,3676375⟩,
  ⟨3384146,3676312⟩,
  ⟨3384077,3676249⟩,
  ⟨3384007,3676185⟩,
  ⟨3383938,3676122⟩,
  ⟨3383869,3676059⟩,
  ⟨3383800,3675995⟩,
  ⟨3383731,3675932⟩,
  ⟨3383662,3675868⟩,
  ⟨3383593,3675805⟩,
  ⟨3383524,3675742⟩
]

theorem screenExample100000Block08032_08064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08032 screenExample100000Boundary08064 screenExample100000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8032 screenExample100000Rows08032_08064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08064_08096 : List CellEndpoint := [
  ⟨3383455,3675679⟩,
  ⟨3383386,3675615⟩,
  ⟨3383317,3675552⟩,
  ⟨3383248,3675489⟩,
  ⟨3383179,3675425⟩,
  ⟨3383110,3675362⟩,
  ⟨3383041,3675299⟩,
  ⟨3382972,3675236⟩,
  ⟨3382903,3675172⟩,
  ⟨3382835,3675109⟩,
  ⟨3382766,3675046⟩,
  ⟨3382697,3674983⟩,
  ⟨3382628,3674919⟩,
  ⟨3382559,3674856⟩,
  ⟨3382490,3674793⟩,
  ⟨3382421,3674730⟩,
  ⟨3382352,3674666⟩,
  ⟨3382283,3674603⟩,
  ⟨3382214,3674540⟩,
  ⟨3382145,3674477⟩,
  ⟨3382077,3674414⟩,
  ⟨3382008,3674351⟩,
  ⟨3381939,3674287⟩,
  ⟨3381870,3674224⟩,
  ⟨3381801,3674161⟩,
  ⟨3381732,3674098⟩,
  ⟨3381663,3674035⟩,
  ⟨3381595,3673972⟩,
  ⟨3381526,3673909⟩,
  ⟨3381457,3673845⟩,
  ⟨3381388,3673782⟩,
  ⟨3381319,3673719⟩
]

theorem screenExample100000Block08064_08096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08064 screenExample100000Boundary08096 screenExample100000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8064 screenExample100000Rows08064_08096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08096_08128 : List CellEndpoint := [
  ⟨3381251,3673656⟩,
  ⟨3381182,3673593⟩,
  ⟨3381113,3673530⟩,
  ⟨3381044,3673467⟩,
  ⟨3380976,3673404⟩,
  ⟨3380907,3673341⟩,
  ⟨3380838,3673278⟩,
  ⟨3380769,3673215⟩,
  ⟨3380701,3673152⟩,
  ⟨3380632,3673089⟩,
  ⟨3380563,3673026⟩,
  ⟨3380494,3672962⟩,
  ⟨3380426,3672899⟩,
  ⟨3380357,3672836⟩,
  ⟨3380288,3672773⟩,
  ⟨3380220,3672710⟩,
  ⟨3380151,3672647⟩,
  ⟨3380082,3672585⟩,
  ⟨3380014,3672522⟩,
  ⟨3379945,3672459⟩,
  ⟨3379876,3672396⟩,
  ⟨3379808,3672333⟩,
  ⟨3379739,3672270⟩,
  ⟨3379670,3672207⟩,
  ⟨3379602,3672144⟩,
  ⟨3379533,3672081⟩,
  ⟨3379464,3672018⟩,
  ⟨3379396,3671955⟩,
  ⟨3379327,3671892⟩,
  ⟨3379259,3671829⟩,
  ⟨3379190,3671766⟩,
  ⟨3379122,3671704⟩
]

theorem screenExample100000Block08096_08128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08096 screenExample100000Boundary08128 screenExample100000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8096 screenExample100000Rows08096_08128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08128_08160 : List CellEndpoint := [
  ⟨3379053,3671641⟩,
  ⟨3378984,3671578⟩,
  ⟨3378916,3671515⟩,
  ⟨3378847,3671452⟩,
  ⟨3378779,3671389⟩,
  ⟨3378710,3671326⟩,
  ⟨3378642,3671264⟩,
  ⟨3378573,3671201⟩,
  ⟨3378505,3671138⟩,
  ⟨3378436,3671075⟩,
  ⟨3378368,3671012⟩,
  ⟨3378299,3670949⟩,
  ⟨3378231,3670887⟩,
  ⟨3378162,3670824⟩,
  ⟨3378094,3670761⟩,
  ⟨3378025,3670698⟩,
  ⟨3377957,3670636⟩,
  ⟨3377888,3670573⟩,
  ⟨3377820,3670510⟩,
  ⟨3377751,3670447⟩,
  ⟨3377683,3670385⟩,
  ⟨3377615,3670322⟩,
  ⟨3377546,3670259⟩,
  ⟨3377478,3670196⟩,
  ⟨3377409,3670134⟩,
  ⟨3377341,3670071⟩,
  ⟨3377273,3670008⟩,
  ⟨3377204,3669946⟩,
  ⟨3377136,3669883⟩,
  ⟨3377067,3669820⟩,
  ⟨3376999,3669757⟩,
  ⟨3376931,3669695⟩
]

theorem screenExample100000Block08128_08160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08128 screenExample100000Boundary08160 screenExample100000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8128 screenExample100000Rows08128_08160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08160_08192 : List CellEndpoint := [
  ⟨3376862,3669632⟩,
  ⟨3376794,3669569⟩,
  ⟨3376726,3669507⟩,
  ⟨3376657,3669444⟩,
  ⟨3376589,3669382⟩,
  ⟨3376521,3669319⟩,
  ⟨3376452,3669256⟩,
  ⟨3376384,3669194⟩,
  ⟨3376316,3669131⟩,
  ⟨3376247,3669068⟩,
  ⟨3376179,3669006⟩,
  ⟨3376111,3668943⟩,
  ⟨3376043,3668881⟩,
  ⟨3375974,3668818⟩,
  ⟨3375906,3668756⟩,
  ⟨3375838,3668693⟩,
  ⟨3375770,3668630⟩,
  ⟨3375701,3668568⟩,
  ⟨3375633,3668505⟩,
  ⟨3375565,3668443⟩,
  ⟨3375497,3668380⟩,
  ⟨3375429,3668318⟩,
  ⟨3375360,3668255⟩,
  ⟨3375292,3668193⟩,
  ⟨3375224,3668130⟩,
  ⟨3375156,3668068⟩,
  ⟨3375088,3668005⟩,
  ⟨3375019,3667943⟩,
  ⟨3374951,3667880⟩,
  ⟨3374883,3667818⟩,
  ⟨3374815,3667755⟩,
  ⟨3374747,3667693⟩
]

theorem screenExample100000Block08160_08192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08160 screenExample100000Boundary08192 screenExample100000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8160 screenExample100000Rows08160_08192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07936_08000 : List CellEndpoint := screenExample100000Rows07936_07968++screenExample100000Rows07968_08000
theorem screenExample100000Block07936_08000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07936 screenExample100000Boundary08000 screenExample100000Rows07936_08000 :=
  screenExample100000Block07936_07968.append screenExample100000Block07968_08000

def screenExample100000Rows08000_08064 : List CellEndpoint := screenExample100000Rows08000_08032++screenExample100000Rows08032_08064
theorem screenExample100000Block08000_08064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08000 screenExample100000Boundary08064 screenExample100000Rows08000_08064 :=
  screenExample100000Block08000_08032.append screenExample100000Block08032_08064

def screenExample100000Rows07936_08064 : List CellEndpoint := screenExample100000Rows07936_08000++screenExample100000Rows08000_08064
theorem screenExample100000Block07936_08064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07936 screenExample100000Boundary08064 screenExample100000Rows07936_08064 :=
  screenExample100000Block07936_08000.append screenExample100000Block08000_08064

def screenExample100000Rows08064_08128 : List CellEndpoint := screenExample100000Rows08064_08096++screenExample100000Rows08096_08128
theorem screenExample100000Block08064_08128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08064 screenExample100000Boundary08128 screenExample100000Rows08064_08128 :=
  screenExample100000Block08064_08096.append screenExample100000Block08096_08128

def screenExample100000Rows08128_08192 : List CellEndpoint := screenExample100000Rows08128_08160++screenExample100000Rows08160_08192
theorem screenExample100000Block08128_08192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08128 screenExample100000Boundary08192 screenExample100000Rows08128_08192 :=
  screenExample100000Block08128_08160.append screenExample100000Block08160_08192

def screenExample100000Rows08064_08192 : List CellEndpoint := screenExample100000Rows08064_08128++screenExample100000Rows08128_08192
theorem screenExample100000Block08064_08192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08064 screenExample100000Boundary08192 screenExample100000Rows08064_08192 :=
  screenExample100000Block08064_08128.append screenExample100000Block08128_08192

def screenExample100000Rows07936_08192 : List CellEndpoint := screenExample100000Rows07936_08064++screenExample100000Rows08064_08192
theorem screenExample100000Block07936_08192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07936 screenExample100000Boundary08192 screenExample100000Rows07936_08192 :=
  screenExample100000Block07936_08064.append screenExample100000Block08064_08192

end V8.RealModel.ScreenGrid
