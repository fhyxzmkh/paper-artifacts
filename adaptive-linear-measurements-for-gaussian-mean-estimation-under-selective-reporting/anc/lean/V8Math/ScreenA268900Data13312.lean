import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows13312_13344 : List CellEndpoint := [
  ⟨3390261,3686012⟩,
  ⟨3390218,3685973⟩,
  ⟨3390176,3685935⟩,
  ⟨3390133,3685897⟩,
  ⟨3390090,3685859⟩,
  ⟨3390047,3685820⟩,
  ⟨3390005,3685782⟩,
  ⟨3389962,3685744⟩,
  ⟨3389919,3685706⟩,
  ⟨3389877,3685668⟩,
  ⟨3389834,3685629⟩,
  ⟨3389791,3685591⟩,
  ⟨3389748,3685553⟩,
  ⟨3389706,3685515⟩,
  ⟨3389663,3685476⟩,
  ⟨3389620,3685438⟩,
  ⟨3389577,3685400⟩,
  ⟨3389535,3685362⟩,
  ⟨3389492,3685324⟩,
  ⟨3389449,3685285⟩,
  ⟨3389407,3685247⟩,
  ⟨3389364,3685209⟩,
  ⟨3389321,3685171⟩,
  ⟨3389278,3685133⟩,
  ⟨3389236,3685094⟩,
  ⟨3389193,3685056⟩,
  ⟨3389150,3685018⟩,
  ⟨3389108,3684980⟩,
  ⟨3389065,3684942⟩,
  ⟨3389022,3684903⟩,
  ⟨3388980,3684865⟩,
  ⟨3388937,3684827⟩
]

theorem screenA268900Block13312_13344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13312 screenA268900Boundary13344 screenA268900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13312 screenA268900Rows13312_13344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13344_13376 : List CellEndpoint := [
  ⟨3388894,3684789⟩,
  ⟨3388851,3684751⟩,
  ⟨3388809,3684712⟩,
  ⟨3388766,3684674⟩,
  ⟨3388723,3684636⟩,
  ⟨3388681,3684598⟩,
  ⟨3388638,3684560⟩,
  ⟨3388595,3684522⟩,
  ⟨3388553,3684484⟩,
  ⟨3388510,3684445⟩,
  ⟨3388467,3684407⟩,
  ⟨3388425,3684369⟩,
  ⟨3388382,3684331⟩,
  ⟨3388339,3684293⟩,
  ⟨3388297,3684255⟩,
  ⟨3388254,3684216⟩,
  ⟨3388212,3684178⟩,
  ⟨3388169,3684140⟩,
  ⟨3388126,3684102⟩,
  ⟨3388084,3684064⟩,
  ⟨3388041,3684026⟩,
  ⟨3387998,3683988⟩,
  ⟨3387956,3683950⟩,
  ⟨3387913,3683911⟩,
  ⟨3387870,3683873⟩,
  ⟨3387828,3683835⟩,
  ⟨3387785,3683797⟩,
  ⟨3387743,3683759⟩,
  ⟨3387700,3683721⟩,
  ⟨3387657,3683683⟩,
  ⟨3387615,3683645⟩,
  ⟨3387572,3683607⟩
]

theorem screenA268900Block13344_13376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13344 screenA268900Boundary13376 screenA268900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13344 screenA268900Rows13344_13376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13376_13408 : List CellEndpoint := [
  ⟨3387530,3683568⟩,
  ⟨3387487,3683530⟩,
  ⟨3387444,3683492⟩,
  ⟨3387402,3683454⟩,
  ⟨3387359,3683416⟩,
  ⟨3387317,3683378⟩,
  ⟨3387274,3683340⟩,
  ⟨3387231,3683302⟩,
  ⟨3387189,3683264⟩,
  ⟨3387146,3683226⟩,
  ⟨3387104,3683188⟩,
  ⟨3387061,3683150⟩,
  ⟨3387018,3683112⟩,
  ⟨3386976,3683073⟩,
  ⟨3386933,3683035⟩,
  ⟨3386891,3682997⟩,
  ⟨3386848,3682959⟩,
  ⟨3386806,3682921⟩,
  ⟨3386763,3682883⟩,
  ⟨3386721,3682845⟩,
  ⟨3386678,3682807⟩,
  ⟨3386635,3682769⟩,
  ⟨3386593,3682731⟩,
  ⟨3386550,3682693⟩,
  ⟨3386508,3682655⟩,
  ⟨3386465,3682617⟩,
  ⟨3386423,3682579⟩,
  ⟨3386380,3682541⟩,
  ⟨3386338,3682503⟩,
  ⟨3386295,3682465⟩,
  ⟨3386253,3682427⟩,
  ⟨3386210,3682389⟩
]

theorem screenA268900Block13376_13408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13376 screenA268900Boundary13408 screenA268900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13376 screenA268900Rows13376_13408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13408_13440 : List CellEndpoint := [
  ⟨3386168,3682351⟩,
  ⟨3386125,3682313⟩,
  ⟨3386083,3682275⟩,
  ⟨3386040,3682237⟩,
  ⟨3385997,3682199⟩,
  ⟨3385955,3682161⟩,
  ⟨3385912,3682123⟩,
  ⟨3385870,3682085⟩,
  ⟨3385827,3682047⟩,
  ⟨3385785,3682009⟩,
  ⟨3385742,3681971⟩,
  ⟨3385700,3681933⟩,
  ⟨3385657,3681895⟩,
  ⟨3385615,3681857⟩,
  ⟨3385572,3681819⟩,
  ⟨3385530,3681781⟩,
  ⟨3385488,3681743⟩,
  ⟨3385445,3681705⟩,
  ⟨3385403,3681667⟩,
  ⟨3385360,3681629⟩,
  ⟨3385318,3681591⟩,
  ⟨3385275,3681553⟩,
  ⟨3385233,3681515⟩,
  ⟨3385190,3681477⟩,
  ⟨3385148,3681439⟩,
  ⟨3385105,3681401⟩,
  ⟨3385063,3681363⟩,
  ⟨3385020,3681325⟩,
  ⟨3384978,3681287⟩,
  ⟨3384935,3681249⟩,
  ⟨3384893,3681211⟩,
  ⟨3384851,3681173⟩
]

theorem screenA268900Block13408_13440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13408 screenA268900Boundary13440 screenA268900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13408 screenA268900Rows13408_13440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13440_13472 : List CellEndpoint := [
  ⟨3384808,3681135⟩,
  ⟨3384766,3681098⟩,
  ⟨3384723,3681060⟩,
  ⟨3384681,3681022⟩,
  ⟨3384638,3680984⟩,
  ⟨3384596,3680946⟩,
  ⟨3384553,3680908⟩,
  ⟨3384511,3680870⟩,
  ⟨3384469,3680832⟩,
  ⟨3384426,3680794⟩,
  ⟨3384384,3680756⟩,
  ⟨3384341,3680718⟩,
  ⟨3384299,3680680⟩,
  ⟨3384256,3680642⟩,
  ⟨3384214,3680605⟩,
  ⟨3384172,3680567⟩,
  ⟨3384129,3680529⟩,
  ⟨3384087,3680491⟩,
  ⟨3384044,3680453⟩,
  ⟨3384002,3680415⟩,
  ⟨3383960,3680377⟩,
  ⟨3383917,3680339⟩,
  ⟨3383875,3680301⟩,
  ⟨3383832,3680264⟩,
  ⟨3383790,3680226⟩,
  ⟨3383748,3680188⟩,
  ⟨3383705,3680150⟩,
  ⟨3383663,3680112⟩,
  ⟨3383620,3680074⟩,
  ⟨3383578,3680036⟩,
  ⟨3383536,3679998⟩,
  ⟨3383493,3679961⟩
]

theorem screenA268900Block13440_13472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13440 screenA268900Boundary13472 screenA268900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13440 screenA268900Rows13440_13472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13472_13504 : List CellEndpoint := [
  ⟨3383451,3679923⟩,
  ⟨3383409,3679885⟩,
  ⟨3383366,3679847⟩,
  ⟨3383324,3679809⟩,
  ⟨3383281,3679771⟩,
  ⟨3383239,3679733⟩,
  ⟨3383197,3679696⟩,
  ⟨3383154,3679658⟩,
  ⟨3383112,3679620⟩,
  ⟨3383070,3679582⟩,
  ⟨3383027,3679544⟩,
  ⟨3382985,3679506⟩,
  ⟨3382943,3679469⟩,
  ⟨3382900,3679431⟩,
  ⟨3382858,3679393⟩,
  ⟨3382816,3679355⟩,
  ⟨3382773,3679317⟩,
  ⟨3382731,3679280⟩,
  ⟨3382688,3679242⟩,
  ⟨3382646,3679204⟩,
  ⟨3382604,3679166⟩,
  ⟨3382562,3679128⟩,
  ⟨3382519,3679090⟩,
  ⟨3382477,3679053⟩,
  ⟨3382435,3679015⟩,
  ⟨3382392,3678977⟩,
  ⟨3382350,3678939⟩,
  ⟨3382308,3678901⟩,
  ⟨3382265,3678864⟩,
  ⟨3382223,3678826⟩,
  ⟨3382181,3678788⟩,
  ⟨3382138,3678750⟩
]

theorem screenA268900Block13472_13504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13472 screenA268900Boundary13504 screenA268900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13472 screenA268900Rows13472_13504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13504_13536 : List CellEndpoint := [
  ⟨3382096,3678713⟩,
  ⟨3382054,3678675⟩,
  ⟨3382011,3678637⟩,
  ⟨3381969,3678599⟩,
  ⟨3381927,3678561⟩,
  ⟨3381885,3678524⟩,
  ⟨3381842,3678486⟩,
  ⟨3381800,3678448⟩,
  ⟨3381758,3678410⟩,
  ⟨3381716,3678373⟩,
  ⟨3381673,3678335⟩,
  ⟨3381631,3678297⟩,
  ⟨3381589,3678259⟩,
  ⟨3381546,3678222⟩,
  ⟨3381504,3678184⟩,
  ⟨3381462,3678146⟩,
  ⟨3381420,3678108⟩,
  ⟨3381377,3678071⟩,
  ⟨3381335,3678033⟩,
  ⟨3381293,3677995⟩,
  ⟨3381251,3677957⟩,
  ⟨3381208,3677920⟩,
  ⟨3381166,3677882⟩,
  ⟨3381124,3677844⟩,
  ⟨3381082,3677807⟩,
  ⟨3381039,3677769⟩,
  ⟨3380997,3677731⟩,
  ⟨3380955,3677693⟩,
  ⟨3380913,3677656⟩,
  ⟨3380871,3677618⟩,
  ⟨3380828,3677580⟩,
  ⟨3380786,3677543⟩
]

theorem screenA268900Block13504_13536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13504 screenA268900Boundary13536 screenA268900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13504 screenA268900Rows13504_13536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13536_13568 : List CellEndpoint := [
  ⟨3380744,3677505⟩,
  ⟨3380702,3677467⟩,
  ⟨3380659,3677430⟩,
  ⟨3380617,3677392⟩,
  ⟨3380575,3677354⟩,
  ⟨3380533,3677316⟩,
  ⟨3380491,3677279⟩,
  ⟨3380448,3677241⟩,
  ⟨3380406,3677203⟩,
  ⟨3380364,3677166⟩,
  ⟨3380322,3677128⟩,
  ⟨3380280,3677090⟩,
  ⟨3380237,3677053⟩,
  ⟨3380195,3677015⟩,
  ⟨3380153,3676977⟩,
  ⟨3380111,3676940⟩,
  ⟨3380069,3676902⟩,
  ⟨3380027,3676864⟩,
  ⟨3379984,3676827⟩,
  ⟨3379942,3676789⟩,
  ⟨3379900,3676751⟩,
  ⟨3379858,3676714⟩,
  ⟨3379816,3676676⟩,
  ⟨3379774,3676638⟩,
  ⟨3379731,3676601⟩,
  ⟨3379689,3676563⟩,
  ⟨3379647,3676526⟩,
  ⟨3379605,3676488⟩,
  ⟨3379563,3676450⟩,
  ⟨3379521,3676413⟩,
  ⟨3379478,3676375⟩,
  ⟨3379436,3676337⟩
]

theorem screenA268900Block13536_13568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13536 screenA268900Boundary13568 screenA268900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13536 screenA268900Rows13536_13568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13312_13376 : List CellEndpoint := screenA268900Rows13312_13344++screenA268900Rows13344_13376
theorem screenA268900Block13312_13376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13312 screenA268900Boundary13376 screenA268900Rows13312_13376 :=
  screenA268900Block13312_13344.append screenA268900Block13344_13376

def screenA268900Rows13376_13440 : List CellEndpoint := screenA268900Rows13376_13408++screenA268900Rows13408_13440
theorem screenA268900Block13376_13440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13376 screenA268900Boundary13440 screenA268900Rows13376_13440 :=
  screenA268900Block13376_13408.append screenA268900Block13408_13440

def screenA268900Rows13312_13440 : List CellEndpoint := screenA268900Rows13312_13376++screenA268900Rows13376_13440
theorem screenA268900Block13312_13440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13312 screenA268900Boundary13440 screenA268900Rows13312_13440 :=
  screenA268900Block13312_13376.append screenA268900Block13376_13440

def screenA268900Rows13440_13504 : List CellEndpoint := screenA268900Rows13440_13472++screenA268900Rows13472_13504
theorem screenA268900Block13440_13504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13440 screenA268900Boundary13504 screenA268900Rows13440_13504 :=
  screenA268900Block13440_13472.append screenA268900Block13472_13504

def screenA268900Rows13504_13568 : List CellEndpoint := screenA268900Rows13504_13536++screenA268900Rows13536_13568
theorem screenA268900Block13504_13568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13504 screenA268900Boundary13568 screenA268900Rows13504_13568 :=
  screenA268900Block13504_13536.append screenA268900Block13536_13568

def screenA268900Rows13440_13568 : List CellEndpoint := screenA268900Rows13440_13504++screenA268900Rows13504_13568
theorem screenA268900Block13440_13568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13440 screenA268900Boundary13568 screenA268900Rows13440_13568 :=
  screenA268900Block13440_13504.append screenA268900Block13504_13568

def screenA268900Rows13312_13568 : List CellEndpoint := screenA268900Rows13312_13440++screenA268900Rows13440_13568
theorem screenA268900Block13312_13568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13312 screenA268900Boundary13568 screenA268900Rows13312_13568 :=
  screenA268900Block13312_13440.append screenA268900Block13440_13568

end V8.RealModel.ScreenGrid
