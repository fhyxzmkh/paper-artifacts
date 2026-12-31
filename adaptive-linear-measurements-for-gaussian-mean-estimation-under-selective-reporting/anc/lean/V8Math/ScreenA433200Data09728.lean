import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows09728_09760 : List CellEndpoint := [
  ⟨3694527,3966326⟩,
  ⟨3694474,3966277⟩,
  ⟨3694420,3966228⟩,
  ⟨3694367,3966179⟩,
  ⟨3694314,3966130⟩,
  ⟨3694261,3966081⟩,
  ⟨3694208,3966032⟩,
  ⟨3694155,3965983⟩,
  ⟨3694102,3965934⟩,
  ⟨3694049,3965885⟩,
  ⟨3693996,3965836⟩,
  ⟨3693943,3965787⟩,
  ⟨3693890,3965738⟩,
  ⟨3693837,3965689⟩,
  ⟨3693784,3965640⟩,
  ⟨3693731,3965591⟩,
  ⟨3693678,3965542⟩,
  ⟨3693625,3965493⟩,
  ⟨3693572,3965444⟩,
  ⟨3693519,3965395⟩,
  ⟨3693466,3965346⟩,
  ⟨3693413,3965298⟩,
  ⟨3693360,3965249⟩,
  ⟨3693308,3965200⟩,
  ⟨3693255,3965151⟩,
  ⟨3693202,3965102⟩,
  ⟨3693149,3965053⟩,
  ⟨3693096,3965004⟩,
  ⟨3693043,3964955⟩,
  ⟨3692990,3964906⟩,
  ⟨3692937,3964857⟩,
  ⟨3692884,3964808⟩
]

theorem screenA433200Block09728_09760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09728 screenA433200Boundary09760 screenA433200Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9728 screenA433200Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09760_09792 : List CellEndpoint := [
  ⟨3692831,3964760⟩,
  ⟨3692778,3964711⟩,
  ⟨3692725,3964662⟩,
  ⟨3692672,3964613⟩,
  ⟨3692619,3964564⟩,
  ⟨3692567,3964515⟩,
  ⟨3692514,3964466⟩,
  ⟨3692461,3964417⟩,
  ⟨3692408,3964369⟩,
  ⟨3692355,3964320⟩,
  ⟨3692302,3964271⟩,
  ⟨3692249,3964222⟩,
  ⟨3692196,3964173⟩,
  ⟨3692144,3964124⟩,
  ⟨3692091,3964076⟩,
  ⟨3692038,3964027⟩,
  ⟨3691985,3963978⟩,
  ⟨3691932,3963929⟩,
  ⟨3691879,3963880⟩,
  ⟨3691826,3963832⟩,
  ⟨3691774,3963783⟩,
  ⟨3691721,3963734⟩,
  ⟨3691668,3963685⟩,
  ⟨3691615,3963636⟩,
  ⟨3691562,3963588⟩,
  ⟨3691510,3963539⟩,
  ⟨3691457,3963490⟩,
  ⟨3691404,3963441⟩,
  ⟨3691351,3963393⟩,
  ⟨3691298,3963344⟩,
  ⟨3691246,3963295⟩,
  ⟨3691193,3963246⟩
]

theorem screenA433200Block09760_09792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09760 screenA433200Boundary09792 screenA433200Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9760 screenA433200Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09792_09824 : List CellEndpoint := [
  ⟨3691140,3963198⟩,
  ⟨3691087,3963149⟩,
  ⟨3691034,3963100⟩,
  ⟨3690982,3963051⟩,
  ⟨3690929,3963003⟩,
  ⟨3690876,3962954⟩,
  ⟨3690823,3962905⟩,
  ⟨3690771,3962856⟩,
  ⟨3690718,3962808⟩,
  ⟨3690665,3962759⟩,
  ⟨3690612,3962710⟩,
  ⟨3690560,3962662⟩,
  ⟨3690507,3962613⟩,
  ⟨3690454,3962564⟩,
  ⟨3690402,3962516⟩,
  ⟨3690349,3962467⟩,
  ⟨3690296,3962418⟩,
  ⟨3690243,3962370⟩,
  ⟨3690191,3962321⟩,
  ⟨3690138,3962272⟩,
  ⟨3690085,3962224⟩,
  ⟨3690033,3962175⟩,
  ⟨3689980,3962126⟩,
  ⟨3689927,3962078⟩,
  ⟨3689875,3962029⟩,
  ⟨3689822,3961980⟩,
  ⟨3689769,3961932⟩,
  ⟨3689717,3961883⟩,
  ⟨3689664,3961835⟩,
  ⟨3689611,3961786⟩,
  ⟨3689559,3961737⟩,
  ⟨3689506,3961689⟩
]

theorem screenA433200Block09792_09824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09792 screenA433200Boundary09824 screenA433200Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9792 screenA433200Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09824_09856 : List CellEndpoint := [
  ⟨3689454,3961640⟩,
  ⟨3689401,3961592⟩,
  ⟨3689348,3961543⟩,
  ⟨3689296,3961494⟩,
  ⟨3689243,3961446⟩,
  ⟨3689190,3961397⟩,
  ⟨3689138,3961349⟩,
  ⟨3689085,3961300⟩,
  ⟨3689033,3961251⟩,
  ⟨3688980,3961203⟩,
  ⟨3688927,3961154⟩,
  ⟨3688875,3961106⟩,
  ⟨3688822,3961057⟩,
  ⟨3688770,3961009⟩,
  ⟨3688717,3960960⟩,
  ⟨3688665,3960912⟩,
  ⟨3688612,3960863⟩,
  ⟨3688559,3960815⟩,
  ⟨3688507,3960766⟩,
  ⟨3688454,3960718⟩,
  ⟨3688402,3960669⟩,
  ⟨3688349,3960621⟩,
  ⟨3688297,3960572⟩,
  ⟨3688244,3960524⟩,
  ⟨3688192,3960475⟩,
  ⟨3688139,3960427⟩,
  ⟨3688087,3960378⟩,
  ⟨3688034,3960330⟩,
  ⟨3687982,3960281⟩,
  ⟨3687929,3960233⟩,
  ⟨3687876,3960184⟩,
  ⟨3687824,3960136⟩
]

theorem screenA433200Block09824_09856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09824 screenA433200Boundary09856 screenA433200Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9824 screenA433200Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09856_09888 : List CellEndpoint := [
  ⟨3687771,3960087⟩,
  ⟨3687719,3960039⟩,
  ⟨3687667,3959990⟩,
  ⟨3687614,3959942⟩,
  ⟨3687562,3959893⟩,
  ⟨3687509,3959845⟩,
  ⟨3687457,3959797⟩,
  ⟨3687404,3959748⟩,
  ⟨3687352,3959700⟩,
  ⟨3687299,3959651⟩,
  ⟨3687247,3959603⟩,
  ⟨3687194,3959554⟩,
  ⟨3687142,3959506⟩,
  ⟨3687089,3959458⟩,
  ⟨3687037,3959409⟩,
  ⟨3686984,3959361⟩,
  ⟨3686932,3959312⟩,
  ⟨3686880,3959264⟩,
  ⟨3686827,3959216⟩,
  ⟨3686775,3959167⟩,
  ⟨3686722,3959119⟩,
  ⟨3686670,3959071⟩,
  ⟨3686618,3959022⟩,
  ⟨3686565,3958974⟩,
  ⟨3686513,3958925⟩,
  ⟨3686460,3958877⟩,
  ⟨3686408,3958829⟩,
  ⟨3686356,3958780⟩,
  ⟨3686303,3958732⟩,
  ⟨3686251,3958684⟩,
  ⟨3686198,3958635⟩,
  ⟨3686146,3958587⟩
]

theorem screenA433200Block09856_09888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09856 screenA433200Boundary09888 screenA433200Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9856 screenA433200Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09888_09920 : List CellEndpoint := [
  ⟨3686094,3958539⟩,
  ⟨3686041,3958490⟩,
  ⟨3685989,3958442⟩,
  ⟨3685937,3958394⟩,
  ⟨3685884,3958346⟩,
  ⟨3685832,3958297⟩,
  ⟨3685780,3958249⟩,
  ⟨3685727,3958201⟩,
  ⟨3685675,3958152⟩,
  ⟨3685623,3958104⟩,
  ⟨3685570,3958056⟩,
  ⟨3685518,3958008⟩,
  ⟨3685466,3957959⟩,
  ⟨3685413,3957911⟩,
  ⟨3685361,3957863⟩,
  ⟨3685309,3957815⟩,
  ⟨3685256,3957766⟩,
  ⟨3685204,3957718⟩,
  ⟨3685152,3957670⟩,
  ⟨3685100,3957622⟩,
  ⟨3685047,3957573⟩,
  ⟨3684995,3957525⟩,
  ⟨3684943,3957477⟩,
  ⟨3684891,3957429⟩,
  ⟨3684838,3957380⟩,
  ⟨3684786,3957332⟩,
  ⟨3684734,3957284⟩,
  ⟨3684682,3957236⟩,
  ⟨3684629,3957188⟩,
  ⟨3684577,3957139⟩,
  ⟨3684525,3957091⟩,
  ⟨3684473,3957043⟩
]

theorem screenA433200Block09888_09920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09888 screenA433200Boundary09920 screenA433200Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9888 screenA433200Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09920_09952 : List CellEndpoint := [
  ⟨3684420,3956995⟩,
  ⟨3684368,3956947⟩,
  ⟨3684316,3956898⟩,
  ⟨3684264,3956850⟩,
  ⟨3684212,3956802⟩,
  ⟨3684159,3956754⟩,
  ⟨3684107,3956706⟩,
  ⟨3684055,3956658⟩,
  ⟨3684003,3956610⟩,
  ⟨3683951,3956561⟩,
  ⟨3683898,3956513⟩,
  ⟨3683846,3956465⟩,
  ⟨3683794,3956417⟩,
  ⟨3683742,3956369⟩,
  ⟨3683690,3956321⟩,
  ⟨3683638,3956273⟩,
  ⟨3683585,3956225⟩,
  ⟨3683533,3956176⟩,
  ⟨3683481,3956128⟩,
  ⟨3683429,3956080⟩,
  ⟨3683377,3956032⟩,
  ⟨3683325,3955984⟩,
  ⟨3683273,3955936⟩,
  ⟨3683220,3955888⟩,
  ⟨3683168,3955840⟩,
  ⟨3683116,3955792⟩,
  ⟨3683064,3955744⟩,
  ⟨3683012,3955696⟩,
  ⟨3682960,3955647⟩,
  ⟨3682908,3955599⟩,
  ⟨3682856,3955551⟩,
  ⟨3682804,3955503⟩
]

theorem screenA433200Block09920_09952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09920 screenA433200Boundary09952 screenA433200Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9920 screenA433200Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09952_09984 : List CellEndpoint := [
  ⟨3682752,3955455⟩,
  ⟨3682700,3955407⟩,
  ⟨3682647,3955359⟩,
  ⟨3682595,3955311⟩,
  ⟨3682543,3955263⟩,
  ⟨3682491,3955215⟩,
  ⟨3682439,3955167⟩,
  ⟨3682387,3955119⟩,
  ⟨3682335,3955071⟩,
  ⟨3682283,3955023⟩,
  ⟨3682231,3954975⟩,
  ⟨3682179,3954927⟩,
  ⟨3682127,3954879⟩,
  ⟨3682075,3954831⟩,
  ⟨3682023,3954783⟩,
  ⟨3681971,3954735⟩,
  ⟨3681919,3954687⟩,
  ⟨3681867,3954639⟩,
  ⟨3681815,3954591⟩,
  ⟨3681763,3954543⟩,
  ⟨3681711,3954495⟩,
  ⟨3681659,3954447⟩,
  ⟨3681607,3954399⟩,
  ⟨3681555,3954351⟩,
  ⟨3681503,3954304⟩,
  ⟨3681451,3954256⟩,
  ⟨3681399,3954208⟩,
  ⟨3681347,3954160⟩,
  ⟨3681295,3954112⟩,
  ⟨3681243,3954064⟩,
  ⟨3681191,3954016⟩,
  ⟨3681139,3953968⟩
]

theorem screenA433200Block09952_09984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09952 screenA433200Boundary09984 screenA433200Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9952 screenA433200Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09984_10016 : List CellEndpoint := [
  ⟨3681087,3953920⟩,
  ⟨3681035,3953872⟩,
  ⟨3680983,3953824⟩,
  ⟨3680931,3953776⟩,
  ⟨3680879,3953729⟩,
  ⟨3680827,3953681⟩,
  ⟨3680775,3953633⟩,
  ⟨3680724,3953585⟩,
  ⟨3680672,3953537⟩,
  ⟨3680620,3953489⟩,
  ⟨3680568,3953441⟩,
  ⟨3680516,3953393⟩,
  ⟨3680464,3953346⟩,
  ⟨3680412,3953298⟩,
  ⟨3680360,3953250⟩,
  ⟨3680308,3953202⟩,
  ⟨3680256,3953154⟩,
  ⟨3680204,3953106⟩,
  ⟨3680153,3953059⟩,
  ⟨3680101,3953011⟩,
  ⟨3680049,3952963⟩,
  ⟨3679997,3952915⟩,
  ⟨3679945,3952867⟩,
  ⟨3679893,3952820⟩,
  ⟨3679841,3952772⟩,
  ⟨3679790,3952724⟩,
  ⟨3679738,3952676⟩,
  ⟨3679686,3952628⟩,
  ⟨3679634,3952581⟩,
  ⟨3679582,3952533⟩,
  ⟨3679530,3952485⟩,
  ⟨3679479,3952437⟩
]

theorem screenA433200Block09984_10016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09984 screenA433200Boundary10016 screenA433200Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9984 screenA433200Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10016_10048 : List CellEndpoint := [
  ⟨3679427,3952389⟩,
  ⟨3679375,3952342⟩,
  ⟨3679323,3952294⟩,
  ⟨3679271,3952246⟩,
  ⟨3679220,3952198⟩,
  ⟨3679168,3952151⟩,
  ⟨3679116,3952103⟩,
  ⟨3679064,3952055⟩,
  ⟨3679012,3952007⟩,
  ⟨3678961,3951960⟩,
  ⟨3678909,3951912⟩,
  ⟨3678857,3951864⟩,
  ⟨3678805,3951817⟩,
  ⟨3678753,3951769⟩,
  ⟨3678702,3951721⟩,
  ⟨3678650,3951673⟩,
  ⟨3678598,3951626⟩,
  ⟨3678546,3951578⟩,
  ⟨3678495,3951530⟩,
  ⟨3678443,3951483⟩,
  ⟨3678391,3951435⟩,
  ⟨3678339,3951387⟩,
  ⟨3678288,3951340⟩,
  ⟨3678236,3951292⟩,
  ⟨3678184,3951244⟩,
  ⟨3678133,3951197⟩,
  ⟨3678081,3951149⟩,
  ⟨3678029,3951101⟩,
  ⟨3677977,3951054⟩,
  ⟨3677926,3951006⟩,
  ⟨3677874,3950958⟩,
  ⟨3677822,3950911⟩
]

theorem screenA433200Block10016_10048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10016 screenA433200Boundary10048 screenA433200Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10016 screenA433200Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10048_10080 : List CellEndpoint := [
  ⟨3677771,3950863⟩,
  ⟨3677719,3950815⟩,
  ⟨3677667,3950768⟩,
  ⟨3677616,3950720⟩,
  ⟨3677564,3950673⟩,
  ⟨3677512,3950625⟩,
  ⟨3677461,3950577⟩,
  ⟨3677409,3950530⟩,
  ⟨3677357,3950482⟩,
  ⟨3677306,3950435⟩,
  ⟨3677254,3950387⟩,
  ⟨3677203,3950339⟩,
  ⟨3677151,3950292⟩,
  ⟨3677099,3950244⟩,
  ⟨3677048,3950197⟩,
  ⟨3676996,3950149⟩,
  ⟨3676944,3950101⟩,
  ⟨3676893,3950054⟩,
  ⟨3676841,3950006⟩,
  ⟨3676790,3949959⟩,
  ⟨3676738,3949911⟩,
  ⟨3676686,3949864⟩,
  ⟨3676635,3949816⟩,
  ⟨3676583,3949769⟩,
  ⟨3676532,3949721⟩,
  ⟨3676480,3949674⟩,
  ⟨3676428,3949626⟩,
  ⟨3676377,3949578⟩,
  ⟨3676325,3949531⟩,
  ⟨3676274,3949483⟩,
  ⟨3676222,3949436⟩,
  ⟨3676171,3949388⟩
]

theorem screenA433200Block10048_10080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10048 screenA433200Boundary10080 screenA433200Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10048 screenA433200Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10080_10112 : List CellEndpoint := [
  ⟨3676119,3949341⟩,
  ⟨3676068,3949293⟩,
  ⟨3676016,3949246⟩,
  ⟨3675964,3949198⟩,
  ⟨3675913,3949151⟩,
  ⟨3675861,3949104⟩,
  ⟨3675810,3949056⟩,
  ⟨3675758,3949009⟩,
  ⟨3675707,3948961⟩,
  ⟨3675655,3948914⟩,
  ⟨3675604,3948866⟩,
  ⟨3675552,3948819⟩,
  ⟨3675501,3948771⟩,
  ⟨3675449,3948724⟩,
  ⟨3675398,3948676⟩,
  ⟨3675346,3948629⟩,
  ⟨3675295,3948582⟩,
  ⟨3675243,3948534⟩,
  ⟨3675192,3948487⟩,
  ⟨3675140,3948439⟩,
  ⟨3675089,3948392⟩,
  ⟨3675037,3948344⟩,
  ⟨3674986,3948297⟩,
  ⟨3674935,3948250⟩,
  ⟨3674883,3948202⟩,
  ⟨3674832,3948155⟩,
  ⟨3674780,3948107⟩,
  ⟨3674729,3948060⟩,
  ⟨3674677,3948013⟩,
  ⟨3674626,3947965⟩,
  ⟨3674574,3947918⟩,
  ⟨3674523,3947871⟩
]

theorem screenA433200Block10080_10112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10080 screenA433200Boundary10112 screenA433200Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10080 screenA433200Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10112_10144 : List CellEndpoint := [
  ⟨3674472,3947823⟩,
  ⟨3674420,3947776⟩,
  ⟨3674369,3947728⟩,
  ⟨3674317,3947681⟩,
  ⟨3674266,3947634⟩,
  ⟨3674215,3947586⟩,
  ⟨3674163,3947539⟩,
  ⟨3674112,3947492⟩,
  ⟨3674060,3947444⟩,
  ⟨3674009,3947397⟩,
  ⟨3673958,3947350⟩,
  ⟨3673906,3947302⟩,
  ⟨3673855,3947255⟩,
  ⟨3673804,3947208⟩,
  ⟨3673752,3947161⟩,
  ⟨3673701,3947113⟩,
  ⟨3673649,3947066⟩,
  ⟨3673598,3947019⟩,
  ⟨3673547,3946971⟩,
  ⟨3673495,3946924⟩,
  ⟨3673444,3946877⟩,
  ⟨3673393,3946829⟩,
  ⟨3673341,3946782⟩,
  ⟨3673290,3946735⟩,
  ⟨3673239,3946688⟩,
  ⟨3673188,3946640⟩,
  ⟨3673136,3946593⟩,
  ⟨3673085,3946546⟩,
  ⟨3673034,3946499⟩,
  ⟨3672982,3946451⟩,
  ⟨3672931,3946404⟩,
  ⟨3672880,3946357⟩
]

theorem screenA433200Block10112_10144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10112 screenA433200Boundary10144 screenA433200Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10112 screenA433200Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10144_10176 : List CellEndpoint := [
  ⟨3672828,3946310⟩,
  ⟨3672777,3946262⟩,
  ⟨3672726,3946215⟩,
  ⟨3672675,3946168⟩,
  ⟨3672623,3946121⟩,
  ⟨3672572,3946074⟩,
  ⟨3672521,3946026⟩,
  ⟨3672469,3945979⟩,
  ⟨3672418,3945932⟩,
  ⟨3672367,3945885⟩,
  ⟨3672316,3945838⟩,
  ⟨3672264,3945790⟩,
  ⟨3672213,3945743⟩,
  ⟨3672162,3945696⟩,
  ⟨3672111,3945649⟩,
  ⟨3672060,3945602⟩,
  ⟨3672008,3945555⟩,
  ⟨3671957,3945507⟩,
  ⟨3671906,3945460⟩,
  ⟨3671855,3945413⟩,
  ⟨3671803,3945366⟩,
  ⟨3671752,3945319⟩,
  ⟨3671701,3945272⟩,
  ⟨3671650,3945224⟩,
  ⟨3671599,3945177⟩,
  ⟨3671547,3945130⟩,
  ⟨3671496,3945083⟩,
  ⟨3671445,3945036⟩,
  ⟨3671394,3944989⟩,
  ⟨3671343,3944942⟩,
  ⟨3671292,3944895⟩,
  ⟨3671240,3944848⟩
]

theorem screenA433200Block10144_10176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10144 screenA433200Boundary10176 screenA433200Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10144 screenA433200Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10176_10208 : List CellEndpoint := [
  ⟨3671189,3944800⟩,
  ⟨3671138,3944753⟩,
  ⟨3671087,3944706⟩,
  ⟨3671036,3944659⟩,
  ⟨3670985,3944612⟩,
  ⟨3670933,3944565⟩,
  ⟨3670882,3944518⟩,
  ⟨3670831,3944471⟩,
  ⟨3670780,3944424⟩,
  ⟨3670729,3944377⟩,
  ⟨3670678,3944330⟩,
  ⟨3670627,3944283⟩,
  ⟨3670576,3944236⟩,
  ⟨3670525,3944189⟩,
  ⟨3670473,3944141⟩,
  ⟨3670422,3944094⟩,
  ⟨3670371,3944047⟩,
  ⟨3670320,3944000⟩,
  ⟨3670269,3943953⟩,
  ⟨3670218,3943906⟩,
  ⟨3670167,3943859⟩,
  ⟨3670116,3943812⟩,
  ⟨3670065,3943765⟩,
  ⟨3670014,3943718⟩,
  ⟨3669963,3943671⟩,
  ⟨3669912,3943624⟩,
  ⟨3669860,3943577⟩,
  ⟨3669809,3943530⟩,
  ⟨3669758,3943483⟩,
  ⟨3669707,3943436⟩,
  ⟨3669656,3943389⟩,
  ⟨3669605,3943342⟩
]

theorem screenA433200Block10176_10208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10176 screenA433200Boundary10208 screenA433200Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10176 screenA433200Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10208_10240 : List CellEndpoint := [
  ⟨3669554,3943295⟩,
  ⟨3669503,3943248⟩,
  ⟨3669452,3943201⟩,
  ⟨3669401,3943155⟩,
  ⟨3669350,3943108⟩,
  ⟨3669299,3943061⟩,
  ⟨3669248,3943014⟩,
  ⟨3669197,3942967⟩,
  ⟨3669146,3942920⟩,
  ⟨3669095,3942873⟩,
  ⟨3669044,3942826⟩,
  ⟨3668993,3942779⟩,
  ⟨3668942,3942732⟩,
  ⟨3668891,3942685⟩,
  ⟨3668840,3942638⟩,
  ⟨3668789,3942591⟩,
  ⟨3668738,3942544⟩,
  ⟨3668687,3942498⟩,
  ⟨3668636,3942451⟩,
  ⟨3668585,3942404⟩,
  ⟨3668535,3942357⟩,
  ⟨3668484,3942310⟩,
  ⟨3668433,3942263⟩,
  ⟨3668382,3942216⟩,
  ⟨3668331,3942169⟩,
  ⟨3668280,3942123⟩,
  ⟨3668229,3942076⟩,
  ⟨3668178,3942029⟩,
  ⟨3668127,3941982⟩,
  ⟨3668076,3941935⟩,
  ⟨3668025,3941888⟩,
  ⟨3667974,3941841⟩
]

theorem screenA433200Block10208_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10208 screenA433200Boundary10240 screenA433200Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10208 screenA433200Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09728_09792 : List CellEndpoint := screenA433200Rows09728_09760++screenA433200Rows09760_09792
theorem screenA433200Block09728_09792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09728 screenA433200Boundary09792 screenA433200Rows09728_09792 :=
  screenA433200Block09728_09760.append screenA433200Block09760_09792

def screenA433200Rows09792_09856 : List CellEndpoint := screenA433200Rows09792_09824++screenA433200Rows09824_09856
theorem screenA433200Block09792_09856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09792 screenA433200Boundary09856 screenA433200Rows09792_09856 :=
  screenA433200Block09792_09824.append screenA433200Block09824_09856

def screenA433200Rows09728_09856 : List CellEndpoint := screenA433200Rows09728_09792++screenA433200Rows09792_09856
theorem screenA433200Block09728_09856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09728 screenA433200Boundary09856 screenA433200Rows09728_09856 :=
  screenA433200Block09728_09792.append screenA433200Block09792_09856

def screenA433200Rows09856_09920 : List CellEndpoint := screenA433200Rows09856_09888++screenA433200Rows09888_09920
theorem screenA433200Block09856_09920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09856 screenA433200Boundary09920 screenA433200Rows09856_09920 :=
  screenA433200Block09856_09888.append screenA433200Block09888_09920

def screenA433200Rows09920_09984 : List CellEndpoint := screenA433200Rows09920_09952++screenA433200Rows09952_09984
theorem screenA433200Block09920_09984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09920 screenA433200Boundary09984 screenA433200Rows09920_09984 :=
  screenA433200Block09920_09952.append screenA433200Block09952_09984

def screenA433200Rows09856_09984 : List CellEndpoint := screenA433200Rows09856_09920++screenA433200Rows09920_09984
theorem screenA433200Block09856_09984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09856 screenA433200Boundary09984 screenA433200Rows09856_09984 :=
  screenA433200Block09856_09920.append screenA433200Block09920_09984

def screenA433200Rows09728_09984 : List CellEndpoint := screenA433200Rows09728_09856++screenA433200Rows09856_09984
theorem screenA433200Block09728_09984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09728 screenA433200Boundary09984 screenA433200Rows09728_09984 :=
  screenA433200Block09728_09856.append screenA433200Block09856_09984

def screenA433200Rows09984_10048 : List CellEndpoint := screenA433200Rows09984_10016++screenA433200Rows10016_10048
theorem screenA433200Block09984_10048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09984 screenA433200Boundary10048 screenA433200Rows09984_10048 :=
  screenA433200Block09984_10016.append screenA433200Block10016_10048

def screenA433200Rows10048_10112 : List CellEndpoint := screenA433200Rows10048_10080++screenA433200Rows10080_10112
theorem screenA433200Block10048_10112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10048 screenA433200Boundary10112 screenA433200Rows10048_10112 :=
  screenA433200Block10048_10080.append screenA433200Block10080_10112

def screenA433200Rows09984_10112 : List CellEndpoint := screenA433200Rows09984_10048++screenA433200Rows10048_10112
theorem screenA433200Block09984_10112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09984 screenA433200Boundary10112 screenA433200Rows09984_10112 :=
  screenA433200Block09984_10048.append screenA433200Block10048_10112

def screenA433200Rows10112_10176 : List CellEndpoint := screenA433200Rows10112_10144++screenA433200Rows10144_10176
theorem screenA433200Block10112_10176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10112 screenA433200Boundary10176 screenA433200Rows10112_10176 :=
  screenA433200Block10112_10144.append screenA433200Block10144_10176

def screenA433200Rows10176_10240 : List CellEndpoint := screenA433200Rows10176_10208++screenA433200Rows10208_10240
theorem screenA433200Block10176_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10176 screenA433200Boundary10240 screenA433200Rows10176_10240 :=
  screenA433200Block10176_10208.append screenA433200Block10208_10240

def screenA433200Rows10112_10240 : List CellEndpoint := screenA433200Rows10112_10176++screenA433200Rows10176_10240
theorem screenA433200Block10112_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10112 screenA433200Boundary10240 screenA433200Rows10112_10240 :=
  screenA433200Block10112_10176.append screenA433200Block10176_10240

def screenA433200Rows09984_10240 : List CellEndpoint := screenA433200Rows09984_10112++screenA433200Rows10112_10240
theorem screenA433200Block09984_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09984 screenA433200Boundary10240 screenA433200Rows09984_10240 :=
  screenA433200Block09984_10112.append screenA433200Block10112_10240

def screenA433200Rows09728_10240 : List CellEndpoint := screenA433200Rows09728_09984++screenA433200Rows09984_10240
theorem screenA433200Block09728_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09728 screenA433200Boundary10240 screenA433200Rows09728_10240 :=
  screenA433200Block09728_09984.append screenA433200Block09984_10240

end V8.RealModel.ScreenGrid
