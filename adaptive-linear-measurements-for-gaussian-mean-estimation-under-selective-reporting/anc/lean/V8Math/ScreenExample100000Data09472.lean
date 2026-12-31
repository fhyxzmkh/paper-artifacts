import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows09472_09504 : List CellEndpoint := [
  ⟨3292411,3592685⟩,
  ⟨3292350,3592630⟩,
  ⟨3292290,3592575⟩,
  ⟨3292229,3592520⟩,
  ⟨3292168,3592465⟩,
  ⟨3292107,3592410⟩,
  ⟨3292047,3592355⟩,
  ⟨3291986,3592300⟩,
  ⟨3291925,3592245⟩,
  ⟨3291865,3592190⟩,
  ⟨3291804,3592135⟩,
  ⟨3291743,3592080⟩,
  ⟨3291682,3592025⟩,
  ⟨3291622,3591970⟩,
  ⟨3291561,3591916⟩,
  ⟨3291500,3591861⟩,
  ⟨3291440,3591806⟩,
  ⟨3291379,3591751⟩,
  ⟨3291318,3591696⟩,
  ⟨3291258,3591641⟩,
  ⟨3291197,3591586⟩,
  ⟨3291136,3591531⟩,
  ⟨3291076,3591476⟩,
  ⟨3291015,3591421⟩,
  ⟨3290954,3591366⟩,
  ⟨3290894,3591312⟩,
  ⟨3290833,3591257⟩,
  ⟨3290772,3591202⟩,
  ⟨3290712,3591147⟩,
  ⟨3290651,3591092⟩,
  ⟨3290590,3591037⟩,
  ⟨3290530,3590982⟩
]

theorem screenExample100000Block09472_09504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09472 screenExample100000Boundary09504 screenExample100000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9472 screenExample100000Rows09472_09504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09504_09536 : List CellEndpoint := [
  ⟨3290469,3590928⟩,
  ⟨3290409,3590873⟩,
  ⟨3290348,3590818⟩,
  ⟨3290287,3590763⟩,
  ⟨3290227,3590708⟩,
  ⟨3290166,3590653⟩,
  ⟨3290106,3590599⟩,
  ⟨3290045,3590544⟩,
  ⟨3289984,3590489⟩,
  ⟨3289924,3590434⟩,
  ⟨3289863,3590379⟩,
  ⟨3289803,3590325⟩,
  ⟨3289742,3590270⟩,
  ⟨3289682,3590215⟩,
  ⟨3289621,3590160⟩,
  ⟨3289560,3590106⟩,
  ⟨3289500,3590051⟩,
  ⟨3289439,3589996⟩,
  ⟨3289379,3589941⟩,
  ⟨3289318,3589886⟩,
  ⟨3289258,3589832⟩,
  ⟨3289197,3589777⟩,
  ⟨3289137,3589722⟩,
  ⟨3289076,3589668⟩,
  ⟨3289016,3589613⟩,
  ⟨3288955,3589558⟩,
  ⟨3288895,3589503⟩,
  ⟨3288834,3589449⟩,
  ⟨3288774,3589394⟩,
  ⟨3288713,3589339⟩,
  ⟨3288653,3589285⟩,
  ⟨3288593,3589230⟩
]

theorem screenExample100000Block09504_09536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09504 screenExample100000Boundary09536 screenExample100000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9504 screenExample100000Rows09504_09536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09536_09568 : List CellEndpoint := [
  ⟨3288532,3589175⟩,
  ⟨3288472,3589121⟩,
  ⟨3288411,3589066⟩,
  ⟨3288351,3589011⟩,
  ⟨3288290,3588957⟩,
  ⟨3288230,3588902⟩,
  ⟨3288169,3588847⟩,
  ⟨3288109,3588793⟩,
  ⟨3288049,3588738⟩,
  ⟨3287988,3588683⟩,
  ⟨3287928,3588629⟩,
  ⟨3287867,3588574⟩,
  ⟨3287807,3588519⟩,
  ⟨3287747,3588465⟩,
  ⟨3287686,3588410⟩,
  ⟨3287626,3588356⟩,
  ⟨3287566,3588301⟩,
  ⟨3287505,3588246⟩,
  ⟨3287445,3588192⟩,
  ⟨3287384,3588137⟩,
  ⟨3287324,3588083⟩,
  ⟨3287264,3588028⟩,
  ⟨3287203,3587973⟩,
  ⟨3287143,3587919⟩,
  ⟨3287083,3587864⟩,
  ⟨3287022,3587810⟩,
  ⟨3286962,3587755⟩,
  ⟨3286902,3587701⟩,
  ⟨3286841,3587646⟩,
  ⟨3286781,3587592⟩,
  ⟨3286721,3587537⟩,
  ⟨3286660,3587483⟩
]

theorem screenExample100000Block09536_09568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09536 screenExample100000Boundary09568 screenExample100000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9536 screenExample100000Rows09536_09568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09568_09600 : List CellEndpoint := [
  ⟨3286600,3587428⟩,
  ⟨3286540,3587373⟩,
  ⟨3286480,3587319⟩,
  ⟨3286419,3587264⟩,
  ⟨3286359,3587210⟩,
  ⟨3286299,3587155⟩,
  ⟨3286238,3587101⟩,
  ⟨3286178,3587046⟩,
  ⟨3286118,3586992⟩,
  ⟨3286058,3586937⟩,
  ⟨3285997,3586883⟩,
  ⟨3285937,3586829⟩,
  ⟨3285877,3586774⟩,
  ⟨3285817,3586720⟩,
  ⟨3285756,3586665⟩,
  ⟨3285696,3586611⟩,
  ⟨3285636,3586556⟩,
  ⟨3285576,3586502⟩,
  ⟨3285516,3586447⟩,
  ⟨3285455,3586393⟩,
  ⟨3285395,3586339⟩,
  ⟨3285335,3586284⟩,
  ⟨3285275,3586230⟩,
  ⟨3285215,3586175⟩,
  ⟨3285154,3586121⟩,
  ⟨3285094,3586067⟩,
  ⟨3285034,3586012⟩,
  ⟨3284974,3585958⟩,
  ⟨3284914,3585903⟩,
  ⟨3284854,3585849⟩,
  ⟨3284793,3585795⟩,
  ⟨3284733,3585740⟩
]

theorem screenExample100000Block09568_09600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09568 screenExample100000Boundary09600 screenExample100000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9568 screenExample100000Rows09568_09600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09600_09632 : List CellEndpoint := [
  ⟨3284673,3585686⟩,
  ⟨3284613,3585631⟩,
  ⟨3284553,3585577⟩,
  ⟨3284493,3585523⟩,
  ⟨3284433,3585468⟩,
  ⟨3284373,3585414⟩,
  ⟨3284312,3585360⟩,
  ⟨3284252,3585305⟩,
  ⟨3284192,3585251⟩,
  ⟨3284132,3585197⟩,
  ⟨3284072,3585142⟩,
  ⟨3284012,3585088⟩,
  ⟨3283952,3585034⟩,
  ⟨3283892,3584980⟩,
  ⟨3283832,3584925⟩,
  ⟨3283772,3584871⟩,
  ⟨3283712,3584817⟩,
  ⟨3283651,3584762⟩,
  ⟨3283591,3584708⟩,
  ⟨3283531,3584654⟩,
  ⟨3283471,3584600⟩,
  ⟨3283411,3584545⟩,
  ⟨3283351,3584491⟩,
  ⟨3283291,3584437⟩,
  ⟨3283231,3584383⟩,
  ⟨3283171,3584328⟩,
  ⟨3283111,3584274⟩,
  ⟨3283051,3584220⟩,
  ⟨3282991,3584166⟩,
  ⟨3282931,3584111⟩,
  ⟨3282871,3584057⟩,
  ⟨3282811,3584003⟩
]

theorem screenExample100000Block09600_09632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09600 screenExample100000Boundary09632 screenExample100000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9600 screenExample100000Rows09600_09632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09632_09664 : List CellEndpoint := [
  ⟨3282751,3583949⟩,
  ⟨3282691,3583895⟩,
  ⟨3282631,3583840⟩,
  ⟨3282571,3583786⟩,
  ⟨3282511,3583732⟩,
  ⟨3282451,3583678⟩,
  ⟨3282391,3583624⟩,
  ⟨3282331,3583569⟩,
  ⟨3282271,3583515⟩,
  ⟨3282212,3583461⟩,
  ⟨3282152,3583407⟩,
  ⟨3282092,3583353⟩,
  ⟨3282032,3583299⟩,
  ⟨3281972,3583245⟩,
  ⟨3281912,3583190⟩,
  ⟨3281852,3583136⟩,
  ⟨3281792,3583082⟩,
  ⟨3281732,3583028⟩,
  ⟨3281672,3582974⟩,
  ⟨3281612,3582920⟩,
  ⟨3281552,3582866⟩,
  ⟨3281493,3582812⟩,
  ⟨3281433,3582757⟩,
  ⟨3281373,3582703⟩,
  ⟨3281313,3582649⟩,
  ⟨3281253,3582595⟩,
  ⟨3281193,3582541⟩,
  ⟨3281133,3582487⟩,
  ⟨3281073,3582433⟩,
  ⟨3281014,3582379⟩,
  ⟨3280954,3582325⟩,
  ⟨3280894,3582271⟩
]

theorem screenExample100000Block09632_09664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09632 screenExample100000Boundary09664 screenExample100000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9632 screenExample100000Rows09632_09664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09664_09696 : List CellEndpoint := [
  ⟨3280834,3582217⟩,
  ⟨3280774,3582163⟩,
  ⟨3280714,3582109⟩,
  ⟨3280655,3582055⟩,
  ⟨3280595,3582001⟩,
  ⟨3280535,3581947⟩,
  ⟨3280475,3581892⟩,
  ⟨3280415,3581838⟩,
  ⟨3280356,3581784⟩,
  ⟨3280296,3581730⟩,
  ⟨3280236,3581676⟩,
  ⟨3280176,3581622⟩,
  ⟨3280116,3581568⟩,
  ⟨3280057,3581514⟩,
  ⟨3279997,3581460⟩,
  ⟨3279937,3581407⟩,
  ⟨3279877,3581353⟩,
  ⟨3279818,3581299⟩,
  ⟨3279758,3581245⟩,
  ⟨3279698,3581191⟩,
  ⟨3279638,3581137⟩,
  ⟨3279579,3581083⟩,
  ⟨3279519,3581029⟩,
  ⟨3279459,3580975⟩,
  ⟨3279399,3580921⟩,
  ⟨3279340,3580867⟩,
  ⟨3279280,3580813⟩,
  ⟨3279220,3580759⟩,
  ⟨3279161,3580705⟩,
  ⟨3279101,3580651⟩,
  ⟨3279041,3580597⟩,
  ⟨3278981,3580544⟩
]

theorem screenExample100000Block09664_09696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09664 screenExample100000Boundary09696 screenExample100000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9664 screenExample100000Rows09664_09696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09696_09728 : List CellEndpoint := [
  ⟨3278922,3580490⟩,
  ⟨3278862,3580436⟩,
  ⟨3278802,3580382⟩,
  ⟨3278743,3580328⟩,
  ⟨3278683,3580274⟩,
  ⟨3278623,3580220⟩,
  ⟨3278564,3580166⟩,
  ⟨3278504,3580112⟩,
  ⟨3278445,3580059⟩,
  ⟨3278385,3580005⟩,
  ⟨3278325,3579951⟩,
  ⟨3278266,3579897⟩,
  ⟨3278206,3579843⟩,
  ⟨3278146,3579789⟩,
  ⟨3278087,3579736⟩,
  ⟨3278027,3579682⟩,
  ⟨3277968,3579628⟩,
  ⟨3277908,3579574⟩,
  ⟨3277848,3579520⟩,
  ⟨3277789,3579467⟩,
  ⟨3277729,3579413⟩,
  ⟨3277670,3579359⟩,
  ⟨3277610,3579305⟩,
  ⟨3277550,3579251⟩,
  ⟨3277491,3579198⟩,
  ⟨3277431,3579144⟩,
  ⟨3277372,3579090⟩,
  ⟨3277312,3579036⟩,
  ⟨3277253,3578982⟩,
  ⟨3277193,3578929⟩,
  ⟨3277134,3578875⟩,
  ⟨3277074,3578821⟩
]

theorem screenExample100000Block09696_09728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09696 screenExample100000Boundary09728 screenExample100000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9696 screenExample100000Rows09696_09728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09472_09536 : List CellEndpoint := screenExample100000Rows09472_09504++screenExample100000Rows09504_09536
theorem screenExample100000Block09472_09536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09472 screenExample100000Boundary09536 screenExample100000Rows09472_09536 :=
  screenExample100000Block09472_09504.append screenExample100000Block09504_09536

def screenExample100000Rows09536_09600 : List CellEndpoint := screenExample100000Rows09536_09568++screenExample100000Rows09568_09600
theorem screenExample100000Block09536_09600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09536 screenExample100000Boundary09600 screenExample100000Rows09536_09600 :=
  screenExample100000Block09536_09568.append screenExample100000Block09568_09600

def screenExample100000Rows09472_09600 : List CellEndpoint := screenExample100000Rows09472_09536++screenExample100000Rows09536_09600
theorem screenExample100000Block09472_09600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09472 screenExample100000Boundary09600 screenExample100000Rows09472_09600 :=
  screenExample100000Block09472_09536.append screenExample100000Block09536_09600

def screenExample100000Rows09600_09664 : List CellEndpoint := screenExample100000Rows09600_09632++screenExample100000Rows09632_09664
theorem screenExample100000Block09600_09664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09600 screenExample100000Boundary09664 screenExample100000Rows09600_09664 :=
  screenExample100000Block09600_09632.append screenExample100000Block09632_09664

def screenExample100000Rows09664_09728 : List CellEndpoint := screenExample100000Rows09664_09696++screenExample100000Rows09696_09728
theorem screenExample100000Block09664_09728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09664 screenExample100000Boundary09728 screenExample100000Rows09664_09728 :=
  screenExample100000Block09664_09696.append screenExample100000Block09696_09728

def screenExample100000Rows09600_09728 : List CellEndpoint := screenExample100000Rows09600_09664++screenExample100000Rows09664_09728
theorem screenExample100000Block09600_09728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09600 screenExample100000Boundary09728 screenExample100000Rows09600_09728 :=
  screenExample100000Block09600_09664.append screenExample100000Block09664_09728

def screenExample100000Rows09472_09728 : List CellEndpoint := screenExample100000Rows09472_09600++screenExample100000Rows09600_09728
theorem screenExample100000Block09472_09728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09472 screenExample100000Boundary09728 screenExample100000Rows09472_09728 :=
  screenExample100000Block09472_09600.append screenExample100000Block09600_09728

end V8.RealModel.ScreenGrid
