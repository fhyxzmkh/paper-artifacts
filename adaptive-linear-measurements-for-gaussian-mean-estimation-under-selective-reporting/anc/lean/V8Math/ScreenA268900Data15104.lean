import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows15104_15136 : List CellEndpoint := [
  ⟨3317269,3621188⟩,
  ⟨3317231,3621154⟩,
  ⟨3317192,3621119⟩,
  ⟨3317153,3621085⟩,
  ⟨3317114,3621051⟩,
  ⟨3317075,3621017⟩,
  ⟨3317036,3620982⟩,
  ⟨3316997,3620948⟩,
  ⟨3316959,3620914⟩,
  ⟨3316920,3620880⟩,
  ⟨3316881,3620845⟩,
  ⟨3316842,3620811⟩,
  ⟨3316803,3620777⟩,
  ⟨3316764,3620743⟩,
  ⟨3316725,3620709⟩,
  ⟨3316687,3620674⟩,
  ⟨3316648,3620640⟩,
  ⟨3316609,3620606⟩,
  ⟨3316570,3620572⟩,
  ⟨3316531,3620537⟩,
  ⟨3316493,3620503⟩,
  ⟨3316454,3620469⟩,
  ⟨3316415,3620435⟩,
  ⟨3316376,3620401⟩,
  ⟨3316337,3620366⟩,
  ⟨3316298,3620332⟩,
  ⟨3316260,3620298⟩,
  ⟨3316221,3620264⟩,
  ⟨3316182,3620230⟩,
  ⟨3316143,3620195⟩,
  ⟨3316104,3620161⟩,
  ⟨3316066,3620127⟩
]

theorem screenA268900Block15104_15136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15104 screenA268900Boundary15136 screenA268900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15104 screenA268900Rows15104_15136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15136_15168 : List CellEndpoint := [
  ⟨3316027,3620093⟩,
  ⟨3315988,3620059⟩,
  ⟨3315949,3620024⟩,
  ⟨3315910,3619990⟩,
  ⟨3315872,3619956⟩,
  ⟨3315833,3619922⟩,
  ⟨3315794,3619888⟩,
  ⟨3315755,3619854⟩,
  ⟨3315716,3619819⟩,
  ⟨3315678,3619785⟩,
  ⟨3315639,3619751⟩,
  ⟨3315600,3619717⟩,
  ⟨3315561,3619683⟩,
  ⟨3315523,3619648⟩,
  ⟨3315484,3619614⟩,
  ⟨3315445,3619580⟩,
  ⟨3315406,3619546⟩,
  ⟨3315367,3619512⟩,
  ⟨3315329,3619478⟩,
  ⟨3315290,3619444⟩,
  ⟨3315251,3619409⟩,
  ⟨3315212,3619375⟩,
  ⟨3315174,3619341⟩,
  ⟨3315135,3619307⟩,
  ⟨3315096,3619273⟩,
  ⟨3315057,3619239⟩,
  ⟨3315019,3619205⟩,
  ⟨3314980,3619170⟩,
  ⟨3314941,3619136⟩,
  ⟨3314902,3619102⟩,
  ⟨3314864,3619068⟩,
  ⟨3314825,3619034⟩
]

theorem screenA268900Block15136_15168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15136 screenA268900Boundary15168 screenA268900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15136 screenA268900Rows15136_15168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15168_15200 : List CellEndpoint := [
  ⟨3314786,3619000⟩,
  ⟨3314747,3618966⟩,
  ⟨3314709,3618931⟩,
  ⟨3314670,3618897⟩,
  ⟨3314631,3618863⟩,
  ⟨3314592,3618829⟩,
  ⟨3314554,3618795⟩,
  ⟨3314515,3618761⟩,
  ⟨3314476,3618727⟩,
  ⟨3314438,3618693⟩,
  ⟨3314399,3618659⟩,
  ⟨3314360,3618624⟩,
  ⟨3314321,3618590⟩,
  ⟨3314283,3618556⟩,
  ⟨3314244,3618522⟩,
  ⟨3314205,3618488⟩,
  ⟨3314167,3618454⟩,
  ⟨3314128,3618420⟩,
  ⟨3314089,3618386⟩,
  ⟨3314050,3618352⟩,
  ⟨3314012,3618318⟩,
  ⟨3313973,3618284⟩,
  ⟨3313934,3618249⟩,
  ⟨3313896,3618215⟩,
  ⟨3313857,3618181⟩,
  ⟨3313818,3618147⟩,
  ⟨3313780,3618113⟩,
  ⟨3313741,3618079⟩,
  ⟨3313702,3618045⟩,
  ⟨3313664,3618011⟩,
  ⟨3313625,3617977⟩,
  ⟨3313586,3617943⟩
]

theorem screenA268900Block15168_15200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15168 screenA268900Boundary15200 screenA268900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15168 screenA268900Rows15168_15200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15200_15232 : List CellEndpoint := [
  ⟨3313547,3617909⟩,
  ⟨3313509,3617875⟩,
  ⟨3313470,3617841⟩,
  ⟨3313431,3617807⟩,
  ⟨3313393,3617772⟩,
  ⟨3313354,3617738⟩,
  ⟨3313315,3617704⟩,
  ⟨3313277,3617670⟩,
  ⟨3313238,3617636⟩,
  ⟨3313199,3617602⟩,
  ⟨3313161,3617568⟩,
  ⟨3313122,3617534⟩,
  ⟨3313084,3617500⟩,
  ⟨3313045,3617466⟩,
  ⟨3313006,3617432⟩,
  ⟨3312968,3617398⟩,
  ⟨3312929,3617364⟩,
  ⟨3312890,3617330⟩,
  ⟨3312852,3617296⟩,
  ⟨3312813,3617262⟩,
  ⟨3312774,3617228⟩,
  ⟨3312736,3617194⟩,
  ⟨3312697,3617160⟩,
  ⟨3312658,3617126⟩,
  ⟨3312620,3617092⟩,
  ⟨3312581,3617058⟩,
  ⟨3312543,3617024⟩,
  ⟨3312504,3616990⟩,
  ⟨3312465,3616956⟩,
  ⟨3312427,3616922⟩,
  ⟨3312388,3616888⟩,
  ⟨3312349,3616854⟩
]

theorem screenA268900Block15200_15232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15200 screenA268900Boundary15232 screenA268900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15200 screenA268900Rows15200_15232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15232_15264 : List CellEndpoint := [
  ⟨3312311,3616820⟩,
  ⟨3312272,3616786⟩,
  ⟨3312234,3616752⟩,
  ⟨3312195,3616718⟩,
  ⟨3312156,3616684⟩,
  ⟨3312118,3616650⟩,
  ⟨3312079,3616616⟩,
  ⟨3312041,3616582⟩,
  ⟨3312002,3616548⟩,
  ⟨3311963,3616514⟩,
  ⟨3311925,3616480⟩,
  ⟨3311886,3616446⟩,
  ⟨3311848,3616412⟩,
  ⟨3311809,3616378⟩,
  ⟨3311771,3616344⟩,
  ⟨3311732,3616310⟩,
  ⟨3311693,3616276⟩,
  ⟨3311655,3616242⟩,
  ⟨3311616,3616208⟩,
  ⟨3311578,3616174⟩,
  ⟨3311539,3616140⟩,
  ⟨3311500,3616106⟩,
  ⟨3311462,3616072⟩,
  ⟨3311423,3616038⟩,
  ⟨3311385,3616004⟩,
  ⟨3311346,3615970⟩,
  ⟨3311308,3615936⟩,
  ⟨3311269,3615902⟩,
  ⟨3311230,3615868⟩,
  ⟨3311192,3615834⟩,
  ⟨3311153,3615801⟩,
  ⟨3311115,3615767⟩
]

theorem screenA268900Block15232_15264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15232 screenA268900Boundary15264 screenA268900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15232 screenA268900Rows15232_15264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15264_15296 : List CellEndpoint := [
  ⟨3311076,3615733⟩,
  ⟨3311038,3615699⟩,
  ⟨3310999,3615665⟩,
  ⟨3310961,3615631⟩,
  ⟨3310922,3615597⟩,
  ⟨3310883,3615563⟩,
  ⟨3310845,3615529⟩,
  ⟨3310806,3615495⟩,
  ⟨3310768,3615461⟩,
  ⟨3310729,3615427⟩,
  ⟨3310691,3615393⟩,
  ⟨3310652,3615359⟩,
  ⟨3310614,3615325⟩,
  ⟨3310575,3615292⟩,
  ⟨3310537,3615258⟩,
  ⟨3310498,3615224⟩,
  ⟨3310460,3615190⟩,
  ⟨3310421,3615156⟩,
  ⟨3310383,3615122⟩,
  ⟨3310344,3615088⟩,
  ⟨3310305,3615054⟩,
  ⟨3310267,3615020⟩,
  ⟨3310228,3614986⟩,
  ⟨3310190,3614953⟩,
  ⟨3310151,3614919⟩,
  ⟨3310113,3614885⟩,
  ⟨3310074,3614851⟩,
  ⟨3310036,3614817⟩,
  ⟨3309997,3614783⟩,
  ⟨3309959,3614749⟩,
  ⟨3309920,3614715⟩,
  ⟨3309882,3614681⟩
]

theorem screenA268900Block15264_15296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15264 screenA268900Boundary15296 screenA268900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15264 screenA268900Rows15264_15296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15296_15328 : List CellEndpoint := [
  ⟨3309843,3614648⟩,
  ⟨3309805,3614614⟩,
  ⟨3309766,3614580⟩,
  ⟨3309728,3614546⟩,
  ⟨3309689,3614512⟩,
  ⟨3309651,3614478⟩,
  ⟨3309612,3614444⟩,
  ⟨3309574,3614410⟩,
  ⟨3309535,3614377⟩,
  ⟨3309497,3614343⟩,
  ⟨3309458,3614309⟩,
  ⟨3309420,3614275⟩,
  ⟨3309381,3614241⟩,
  ⟨3309343,3614207⟩,
  ⟨3309305,3614173⟩,
  ⟨3309266,3614140⟩,
  ⟨3309228,3614106⟩,
  ⟨3309189,3614072⟩,
  ⟨3309151,3614038⟩,
  ⟨3309112,3614004⟩,
  ⟨3309074,3613970⟩,
  ⟨3309035,3613937⟩,
  ⟨3308997,3613903⟩,
  ⟨3308958,3613869⟩,
  ⟨3308920,3613835⟩,
  ⟨3308881,3613801⟩,
  ⟨3308843,3613767⟩,
  ⟨3308805,3613734⟩,
  ⟨3308766,3613700⟩,
  ⟨3308728,3613666⟩,
  ⟨3308689,3613632⟩,
  ⟨3308651,3613598⟩
]

theorem screenA268900Block15296_15328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15296 screenA268900Boundary15328 screenA268900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15296 screenA268900Rows15296_15328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15328_15360 : List CellEndpoint := [
  ⟨3308612,3613565⟩,
  ⟨3308574,3613531⟩,
  ⟨3308535,3613497⟩,
  ⟨3308497,3613463⟩,
  ⟨3308459,3613429⟩,
  ⟨3308420,3613395⟩,
  ⟨3308382,3613362⟩,
  ⟨3308343,3613328⟩,
  ⟨3308305,3613294⟩,
  ⟨3308267,3613260⟩,
  ⟨3308228,3613226⟩,
  ⟨3308190,3613193⟩,
  ⟨3308151,3613159⟩,
  ⟨3308113,3613125⟩,
  ⟨3308074,3613091⟩,
  ⟨3308036,3613057⟩,
  ⟨3307998,3613024⟩,
  ⟨3307959,3612990⟩,
  ⟨3307921,3612956⟩,
  ⟨3307882,3612922⟩,
  ⟨3307844,3612889⟩,
  ⟨3307806,3612855⟩,
  ⟨3307767,3612821⟩,
  ⟨3307729,3612787⟩,
  ⟨3307690,3612753⟩,
  ⟨3307652,3612720⟩,
  ⟨3307614,3612686⟩,
  ⟨3307575,3612652⟩,
  ⟨3307537,3612618⟩,
  ⟨3307499,3612585⟩,
  ⟨3307460,3612551⟩,
  ⟨3307422,3612517⟩
]

theorem screenA268900Block15328_15360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15328 screenA268900Boundary15360 screenA268900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15328 screenA268900Rows15328_15360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15104_15168 : List CellEndpoint := screenA268900Rows15104_15136++screenA268900Rows15136_15168
theorem screenA268900Block15104_15168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15104 screenA268900Boundary15168 screenA268900Rows15104_15168 :=
  screenA268900Block15104_15136.append screenA268900Block15136_15168

def screenA268900Rows15168_15232 : List CellEndpoint := screenA268900Rows15168_15200++screenA268900Rows15200_15232
theorem screenA268900Block15168_15232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15168 screenA268900Boundary15232 screenA268900Rows15168_15232 :=
  screenA268900Block15168_15200.append screenA268900Block15200_15232

def screenA268900Rows15104_15232 : List CellEndpoint := screenA268900Rows15104_15168++screenA268900Rows15168_15232
theorem screenA268900Block15104_15232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15104 screenA268900Boundary15232 screenA268900Rows15104_15232 :=
  screenA268900Block15104_15168.append screenA268900Block15168_15232

def screenA268900Rows15232_15296 : List CellEndpoint := screenA268900Rows15232_15264++screenA268900Rows15264_15296
theorem screenA268900Block15232_15296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15232 screenA268900Boundary15296 screenA268900Rows15232_15296 :=
  screenA268900Block15232_15264.append screenA268900Block15264_15296

def screenA268900Rows15296_15360 : List CellEndpoint := screenA268900Rows15296_15328++screenA268900Rows15328_15360
theorem screenA268900Block15296_15360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15296 screenA268900Boundary15360 screenA268900Rows15296_15360 :=
  screenA268900Block15296_15328.append screenA268900Block15328_15360

def screenA268900Rows15232_15360 : List CellEndpoint := screenA268900Rows15232_15296++screenA268900Rows15296_15360
theorem screenA268900Block15232_15360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15232 screenA268900Boundary15360 screenA268900Rows15232_15360 :=
  screenA268900Block15232_15296.append screenA268900Block15296_15360

def screenA268900Rows15104_15360 : List CellEndpoint := screenA268900Rows15104_15232++screenA268900Rows15232_15360
theorem screenA268900Block15104_15360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15104 screenA268900Boundary15360 screenA268900Rows15104_15360 :=
  screenA268900Block15104_15232.append screenA268900Block15232_15360

end V8.RealModel.ScreenGrid
