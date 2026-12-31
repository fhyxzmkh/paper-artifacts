import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows07680_07712 : List CellEndpoint := [
  ⟨3538185,3819358⟩,
  ⟨3538116,3819294⟩,
  ⟨3538046,3819230⟩,
  ⟨3537977,3819166⟩,
  ⟨3537908,3819101⟩,
  ⟨3537838,3819037⟩,
  ⟨3537769,3818973⟩,
  ⟨3537700,3818909⟩,
  ⟨3537630,3818845⟩,
  ⟨3537561,3818780⟩,
  ⟨3537492,3818716⟩,
  ⟨3537422,3818652⟩,
  ⟨3537353,3818588⟩,
  ⟨3537284,3818524⟩,
  ⟨3537215,3818460⟩,
  ⟨3537145,3818395⟩,
  ⟨3537076,3818331⟩,
  ⟨3537007,3818267⟩,
  ⟨3536938,3818203⟩,
  ⟨3536868,3818139⟩,
  ⟨3536799,3818075⟩,
  ⟨3536730,3818011⟩,
  ⟨3536661,3817947⟩,
  ⟨3536592,3817883⟩,
  ⟨3536522,3817819⟩,
  ⟨3536453,3817755⟩,
  ⟨3536384,3817690⟩,
  ⟨3536315,3817626⟩,
  ⟨3536246,3817562⟩,
  ⟨3536177,3817498⟩,
  ⟨3536108,3817434⟩,
  ⟨3536038,3817370⟩
]

theorem screenA156000Block07680_07712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07680 screenA156000Boundary07712 screenA156000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7680 screenA156000Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07712_07744 : List CellEndpoint := [
  ⟨3535969,3817306⟩,
  ⟨3535900,3817242⟩,
  ⟨3535831,3817178⟩,
  ⟨3535762,3817114⟩,
  ⟨3535693,3817050⟩,
  ⟨3535624,3816986⟩,
  ⟨3535555,3816922⟩,
  ⟨3535486,3816858⟩,
  ⟨3535417,3816794⟩,
  ⟨3535348,3816731⟩,
  ⟨3535279,3816667⟩,
  ⟨3535210,3816603⟩,
  ⟨3535140,3816539⟩,
  ⟨3535071,3816475⟩,
  ⟨3535002,3816411⟩,
  ⟨3534933,3816347⟩,
  ⟨3534864,3816283⟩,
  ⟨3534795,3816219⟩,
  ⟨3534727,3816155⟩,
  ⟨3534658,3816092⟩,
  ⟨3534589,3816028⟩,
  ⟨3534520,3815964⟩,
  ⟨3534451,3815900⟩,
  ⟨3534382,3815836⟩,
  ⟨3534313,3815772⟩,
  ⟨3534244,3815708⟩,
  ⟨3534175,3815645⟩,
  ⟨3534106,3815581⟩,
  ⟨3534037,3815517⟩,
  ⟨3533968,3815453⟩,
  ⟨3533899,3815389⟩,
  ⟨3533830,3815326⟩
]

theorem screenA156000Block07712_07744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07712 screenA156000Boundary07744 screenA156000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7712 screenA156000Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07744_07776 : List CellEndpoint := [
  ⟨3533762,3815262⟩,
  ⟨3533693,3815198⟩,
  ⟨3533624,3815134⟩,
  ⟨3533555,3815071⟩,
  ⟨3533486,3815007⟩,
  ⟨3533417,3814943⟩,
  ⟨3533348,3814879⟩,
  ⟨3533280,3814816⟩,
  ⟨3533211,3814752⟩,
  ⟨3533142,3814688⟩,
  ⟨3533073,3814625⟩,
  ⟨3533004,3814561⟩,
  ⟨3532936,3814497⟩,
  ⟨3532867,3814433⟩,
  ⟨3532798,3814370⟩,
  ⟨3532729,3814306⟩,
  ⟨3532661,3814242⟩,
  ⟨3532592,3814179⟩,
  ⟨3532523,3814115⟩,
  ⟨3532454,3814052⟩,
  ⟨3532386,3813988⟩,
  ⟨3532317,3813924⟩,
  ⟨3532248,3813861⟩,
  ⟨3532180,3813797⟩,
  ⟨3532111,3813733⟩,
  ⟨3532042,3813670⟩,
  ⟨3531974,3813606⟩,
  ⟨3531905,3813543⟩,
  ⟨3531836,3813479⟩,
  ⟨3531768,3813416⟩,
  ⟨3531699,3813352⟩,
  ⟨3531630,3813288⟩
]

theorem screenA156000Block07744_07776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07744 screenA156000Boundary07776 screenA156000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7744 screenA156000Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07776_07808 : List CellEndpoint := [
  ⟨3531562,3813225⟩,
  ⟨3531493,3813161⟩,
  ⟨3531424,3813098⟩,
  ⟨3531356,3813034⟩,
  ⟨3531287,3812971⟩,
  ⟨3531219,3812907⟩,
  ⟨3531150,3812844⟩,
  ⟨3531081,3812780⟩,
  ⟨3531013,3812717⟩,
  ⟨3530944,3812653⟩,
  ⟨3530876,3812590⟩,
  ⟨3530807,3812526⟩,
  ⟨3530739,3812463⟩,
  ⟨3530670,3812399⟩,
  ⟨3530601,3812336⟩,
  ⟨3530533,3812273⟩,
  ⟨3530464,3812209⟩,
  ⟨3530396,3812146⟩,
  ⟨3530327,3812082⟩,
  ⟨3530259,3812019⟩,
  ⟨3530190,3811956⟩,
  ⟨3530122,3811892⟩,
  ⟨3530053,3811829⟩,
  ⟨3529985,3811765⟩,
  ⟨3529916,3811702⟩,
  ⟨3529848,3811639⟩,
  ⟨3529779,3811575⟩,
  ⟨3529711,3811512⟩,
  ⟨3529642,3811449⟩,
  ⟨3529574,3811385⟩,
  ⟨3529506,3811322⟩,
  ⟨3529437,3811259⟩
]

theorem screenA156000Block07776_07808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07776 screenA156000Boundary07808 screenA156000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7776 screenA156000Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07808_07840 : List CellEndpoint := [
  ⟨3529369,3811195⟩,
  ⟨3529300,3811132⟩,
  ⟨3529232,3811069⟩,
  ⟨3529164,3811005⟩,
  ⟨3529095,3810942⟩,
  ⟨3529027,3810879⟩,
  ⟨3528958,3810816⟩,
  ⟨3528890,3810752⟩,
  ⟨3528822,3810689⟩,
  ⟨3528753,3810626⟩,
  ⟨3528685,3810563⟩,
  ⟨3528617,3810499⟩,
  ⟨3528548,3810436⟩,
  ⟨3528480,3810373⟩,
  ⟨3528412,3810310⟩,
  ⟨3528343,3810246⟩,
  ⟨3528275,3810183⟩,
  ⟨3528207,3810120⟩,
  ⟨3528139,3810057⟩,
  ⟨3528070,3809994⟩,
  ⟨3528002,3809931⟩,
  ⟨3527934,3809867⟩,
  ⟨3527865,3809804⟩,
  ⟨3527797,3809741⟩,
  ⟨3527729,3809678⟩,
  ⟨3527661,3809615⟩,
  ⟨3527593,3809552⟩,
  ⟨3527524,3809489⟩,
  ⟨3527456,3809425⟩,
  ⟨3527388,3809362⟩,
  ⟨3527320,3809299⟩,
  ⟨3527252,3809236⟩
]

theorem screenA156000Block07808_07840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07808 screenA156000Boundary07840 screenA156000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7808 screenA156000Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07840_07872 : List CellEndpoint := [
  ⟨3527183,3809173⟩,
  ⟨3527115,3809110⟩,
  ⟨3527047,3809047⟩,
  ⟨3526979,3808984⟩,
  ⟨3526911,3808921⟩,
  ⟨3526843,3808858⟩,
  ⟨3526774,3808795⟩,
  ⟨3526706,3808732⟩,
  ⟨3526638,3808669⟩,
  ⟨3526570,3808606⟩,
  ⟨3526502,3808543⟩,
  ⟨3526434,3808480⟩,
  ⟨3526366,3808417⟩,
  ⟨3526298,3808354⟩,
  ⟨3526230,3808291⟩,
  ⟨3526162,3808228⟩,
  ⟨3526094,3808165⟩,
  ⟨3526026,3808102⟩,
  ⟨3525957,3808039⟩,
  ⟨3525889,3807976⟩,
  ⟨3525821,3807913⟩,
  ⟨3525753,3807850⟩,
  ⟨3525685,3807787⟩,
  ⟨3525617,3807724⟩,
  ⟨3525549,3807661⟩,
  ⟨3525481,3807598⟩,
  ⟨3525413,3807535⟩,
  ⟨3525345,3807472⟩,
  ⟨3525277,3807410⟩,
  ⟨3525209,3807347⟩,
  ⟨3525141,3807284⟩,
  ⟨3525074,3807221⟩
]

theorem screenA156000Block07840_07872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07840 screenA156000Boundary07872 screenA156000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7840 screenA156000Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07872_07904 : List CellEndpoint := [
  ⟨3525006,3807158⟩,
  ⟨3524938,3807095⟩,
  ⟨3524870,3807032⟩,
  ⟨3524802,3806970⟩,
  ⟨3524734,3806907⟩,
  ⟨3524666,3806844⟩,
  ⟨3524598,3806781⟩,
  ⟨3524530,3806718⟩,
  ⟨3524462,3806655⟩,
  ⟨3524394,3806593⟩,
  ⟨3524326,3806530⟩,
  ⟨3524259,3806467⟩,
  ⟨3524191,3806404⟩,
  ⟨3524123,3806342⟩,
  ⟨3524055,3806279⟩,
  ⟨3523987,3806216⟩,
  ⟨3523919,3806153⟩,
  ⟨3523852,3806091⟩,
  ⟨3523784,3806028⟩,
  ⟨3523716,3805965⟩,
  ⟨3523648,3805902⟩,
  ⟨3523580,3805840⟩,
  ⟨3523513,3805777⟩,
  ⟨3523445,3805714⟩,
  ⟨3523377,3805652⟩,
  ⟨3523309,3805589⟩,
  ⟨3523241,3805526⟩,
  ⟨3523174,3805464⟩,
  ⟨3523106,3805401⟩,
  ⟨3523038,3805338⟩,
  ⟨3522970,3805276⟩,
  ⟨3522903,3805213⟩
]

theorem screenA156000Block07872_07904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07872 screenA156000Boundary07904 screenA156000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7872 screenA156000Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07904_07936 : List CellEndpoint := [
  ⟨3522835,3805150⟩,
  ⟨3522767,3805088⟩,
  ⟨3522700,3805025⟩,
  ⟨3522632,3804962⟩,
  ⟨3522564,3804900⟩,
  ⟨3522496,3804837⟩,
  ⟨3522429,3804775⟩,
  ⟨3522361,3804712⟩,
  ⟨3522293,3804650⟩,
  ⟨3522226,3804587⟩,
  ⟨3522158,3804524⟩,
  ⟨3522090,3804462⟩,
  ⟨3522023,3804399⟩,
  ⟨3521955,3804337⟩,
  ⟨3521888,3804274⟩,
  ⟨3521820,3804212⟩,
  ⟨3521752,3804149⟩,
  ⟨3521685,3804087⟩,
  ⟨3521617,3804024⟩,
  ⟨3521550,3803962⟩,
  ⟨3521482,3803899⟩,
  ⟨3521414,3803837⟩,
  ⟨3521347,3803774⟩,
  ⟨3521279,3803712⟩,
  ⟨3521212,3803649⟩,
  ⟨3521144,3803587⟩,
  ⟨3521077,3803524⟩,
  ⟨3521009,3803462⟩,
  ⟨3520942,3803399⟩,
  ⟨3520874,3803337⟩,
  ⟨3520807,3803275⟩,
  ⟨3520739,3803212⟩
]

theorem screenA156000Block07904_07936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07904 screenA156000Boundary07936 screenA156000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7904 screenA156000Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07936_07968 : List CellEndpoint := [
  ⟨3520672,3803150⟩,
  ⟨3520604,3803087⟩,
  ⟨3520537,3803025⟩,
  ⟨3520469,3802963⟩,
  ⟨3520402,3802900⟩,
  ⟨3520334,3802838⟩,
  ⟨3520267,3802775⟩,
  ⟨3520199,3802713⟩,
  ⟨3520132,3802651⟩,
  ⟨3520064,3802588⟩,
  ⟨3519997,3802526⟩,
  ⟨3519930,3802464⟩,
  ⟨3519862,3802401⟩,
  ⟨3519795,3802339⟩,
  ⟨3519727,3802277⟩,
  ⟨3519660,3802214⟩,
  ⟨3519593,3802152⟩,
  ⟨3519525,3802090⟩,
  ⟨3519458,3802028⟩,
  ⟨3519390,3801965⟩,
  ⟨3519323,3801903⟩,
  ⟨3519256,3801841⟩,
  ⟨3519188,3801778⟩,
  ⟨3519121,3801716⟩,
  ⟨3519054,3801654⟩,
  ⟨3518986,3801592⟩,
  ⟨3518919,3801530⟩,
  ⟨3518852,3801467⟩,
  ⟨3518784,3801405⟩,
  ⟨3518717,3801343⟩,
  ⟨3518650,3801281⟩,
  ⟨3518583,3801218⟩
]

theorem screenA156000Block07936_07968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07936 screenA156000Boundary07968 screenA156000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7936 screenA156000Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07968_08000 : List CellEndpoint := [
  ⟨3518515,3801156⟩,
  ⟨3518448,3801094⟩,
  ⟨3518381,3801032⟩,
  ⟨3518314,3800970⟩,
  ⟨3518246,3800908⟩,
  ⟨3518179,3800845⟩,
  ⟨3518112,3800783⟩,
  ⟨3518045,3800721⟩,
  ⟨3517977,3800659⟩,
  ⟨3517910,3800597⟩,
  ⟨3517843,3800535⟩,
  ⟨3517776,3800473⟩,
  ⟨3517709,3800411⟩,
  ⟨3517641,3800348⟩,
  ⟨3517574,3800286⟩,
  ⟨3517507,3800224⟩,
  ⟨3517440,3800162⟩,
  ⟨3517373,3800100⟩,
  ⟨3517306,3800038⟩,
  ⟨3517238,3799976⟩,
  ⟨3517171,3799914⟩,
  ⟨3517104,3799852⟩,
  ⟨3517037,3799790⟩,
  ⟨3516970,3799728⟩,
  ⟨3516903,3799666⟩,
  ⟨3516836,3799604⟩,
  ⟨3516769,3799542⟩,
  ⟨3516702,3799480⟩,
  ⟨3516635,3799418⟩,
  ⟨3516567,3799356⟩,
  ⟨3516500,3799294⟩,
  ⟨3516433,3799232⟩
]

theorem screenA156000Block07968_08000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07968 screenA156000Boundary08000 screenA156000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7968 screenA156000Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08000_08032 : List CellEndpoint := [
  ⟨3516366,3799170⟩,
  ⟨3516299,3799108⟩,
  ⟨3516232,3799046⟩,
  ⟨3516165,3798984⟩,
  ⟨3516098,3798922⟩,
  ⟨3516031,3798860⟩,
  ⟨3515964,3798798⟩,
  ⟨3515897,3798736⟩,
  ⟨3515830,3798674⟩,
  ⟨3515763,3798612⟩,
  ⟨3515696,3798551⟩,
  ⟨3515629,3798489⟩,
  ⟨3515562,3798427⟩,
  ⟨3515495,3798365⟩,
  ⟨3515428,3798303⟩,
  ⟨3515361,3798241⟩,
  ⟨3515294,3798179⟩,
  ⟨3515227,3798117⟩,
  ⟨3515161,3798056⟩,
  ⟨3515094,3797994⟩,
  ⟨3515027,3797932⟩,
  ⟨3514960,3797870⟩,
  ⟨3514893,3797808⟩,
  ⟨3514826,3797747⟩,
  ⟨3514759,3797685⟩,
  ⟨3514692,3797623⟩,
  ⟨3514625,3797561⟩,
  ⟨3514559,3797499⟩,
  ⟨3514492,3797438⟩,
  ⟨3514425,3797376⟩,
  ⟨3514358,3797314⟩,
  ⟨3514291,3797252⟩
]

theorem screenA156000Block08000_08032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08000 screenA156000Boundary08032 screenA156000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8000 screenA156000Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08032_08064 : List CellEndpoint := [
  ⟨3514224,3797191⟩,
  ⟨3514157,3797129⟩,
  ⟨3514091,3797067⟩,
  ⟨3514024,3797005⟩,
  ⟨3513957,3796944⟩,
  ⟨3513890,3796882⟩,
  ⟨3513823,3796820⟩,
  ⟨3513757,3796758⟩,
  ⟨3513690,3796697⟩,
  ⟨3513623,3796635⟩,
  ⟨3513556,3796573⟩,
  ⟨3513490,3796512⟩,
  ⟨3513423,3796450⟩,
  ⟨3513356,3796388⟩,
  ⟨3513289,3796327⟩,
  ⟨3513223,3796265⟩,
  ⟨3513156,3796203⟩,
  ⟨3513089,3796142⟩,
  ⟨3513022,3796080⟩,
  ⟨3512956,3796019⟩,
  ⟨3512889,3795957⟩,
  ⟨3512822,3795895⟩,
  ⟨3512756,3795834⟩,
  ⟨3512689,3795772⟩,
  ⟨3512622,3795711⟩,
  ⟨3512556,3795649⟩,
  ⟨3512489,3795587⟩,
  ⟨3512422,3795526⟩,
  ⟨3512356,3795464⟩,
  ⟨3512289,3795403⟩,
  ⟨3512223,3795341⟩,
  ⟨3512156,3795280⟩
]

theorem screenA156000Block08032_08064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08032 screenA156000Boundary08064 screenA156000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8032 screenA156000Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08064_08096 : List CellEndpoint := [
  ⟨3512089,3795218⟩,
  ⟨3512023,3795157⟩,
  ⟨3511956,3795095⟩,
  ⟨3511889,3795034⟩,
  ⟨3511823,3794972⟩,
  ⟨3511756,3794910⟩,
  ⟨3511690,3794849⟩,
  ⟨3511623,3794788⟩,
  ⟨3511557,3794726⟩,
  ⟨3511490,3794665⟩,
  ⟨3511424,3794603⟩,
  ⟨3511357,3794542⟩,
  ⟨3511290,3794480⟩,
  ⟨3511224,3794419⟩,
  ⟨3511157,3794357⟩,
  ⟨3511091,3794296⟩,
  ⟨3511024,3794234⟩,
  ⟨3510958,3794173⟩,
  ⟨3510891,3794112⟩,
  ⟨3510825,3794050⟩,
  ⟨3510758,3793989⟩,
  ⟨3510692,3793927⟩,
  ⟨3510626,3793866⟩,
  ⟨3510559,3793805⟩,
  ⟨3510493,3793743⟩,
  ⟨3510426,3793682⟩,
  ⟨3510360,3793621⟩,
  ⟨3510293,3793559⟩,
  ⟨3510227,3793498⟩,
  ⟨3510160,3793437⟩,
  ⟨3510094,3793375⟩,
  ⟨3510028,3793314⟩
]

theorem screenA156000Block08064_08096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08064 screenA156000Boundary08096 screenA156000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8064 screenA156000Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08096_08128 : List CellEndpoint := [
  ⟨3509961,3793253⟩,
  ⟨3509895,3793191⟩,
  ⟨3509828,3793130⟩,
  ⟨3509762,3793069⟩,
  ⟨3509696,3793007⟩,
  ⟨3509629,3792946⟩,
  ⟨3509563,3792885⟩,
  ⟨3509497,3792823⟩,
  ⟨3509430,3792762⟩,
  ⟨3509364,3792701⟩,
  ⟨3509298,3792640⟩,
  ⟨3509231,3792578⟩,
  ⟨3509165,3792517⟩,
  ⟨3509099,3792456⟩,
  ⟨3509032,3792395⟩,
  ⟨3508966,3792334⟩,
  ⟨3508900,3792272⟩,
  ⟨3508834,3792211⟩,
  ⟨3508767,3792150⟩,
  ⟨3508701,3792089⟩,
  ⟨3508635,3792028⟩,
  ⟨3508568,3791966⟩,
  ⟨3508502,3791905⟩,
  ⟨3508436,3791844⟩,
  ⟨3508370,3791783⟩,
  ⟨3508304,3791722⟩,
  ⟨3508237,3791661⟩,
  ⟨3508171,3791599⟩,
  ⟨3508105,3791538⟩,
  ⟨3508039,3791477⟩,
  ⟨3507972,3791416⟩,
  ⟨3507906,3791355⟩
]

theorem screenA156000Block08096_08128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08096 screenA156000Boundary08128 screenA156000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8096 screenA156000Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08128_08160 : List CellEndpoint := [
  ⟨3507840,3791294⟩,
  ⟨3507774,3791233⟩,
  ⟨3507708,3791172⟩,
  ⟨3507642,3791111⟩,
  ⟨3507575,3791049⟩,
  ⟨3507509,3790988⟩,
  ⟨3507443,3790927⟩,
  ⟨3507377,3790866⟩,
  ⟨3507311,3790805⟩,
  ⟨3507245,3790744⟩,
  ⟨3507179,3790683⟩,
  ⟨3507113,3790622⟩,
  ⟨3507046,3790561⟩,
  ⟨3506980,3790500⟩,
  ⟨3506914,3790439⟩,
  ⟨3506848,3790378⟩,
  ⟨3506782,3790317⟩,
  ⟨3506716,3790256⟩,
  ⟨3506650,3790195⟩,
  ⟨3506584,3790134⟩,
  ⟨3506518,3790073⟩,
  ⟨3506452,3790012⟩,
  ⟨3506386,3789951⟩,
  ⟨3506320,3789890⟩,
  ⟨3506254,3789829⟩,
  ⟨3506188,3789768⟩,
  ⟨3506122,3789707⟩,
  ⟨3506056,3789646⟩,
  ⟨3505990,3789586⟩,
  ⟨3505924,3789525⟩,
  ⟨3505858,3789464⟩,
  ⟨3505792,3789403⟩
]

theorem screenA156000Block08128_08160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08128 screenA156000Boundary08160 screenA156000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8128 screenA156000Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08160_08192 : List CellEndpoint := [
  ⟨3505726,3789342⟩,
  ⟨3505660,3789281⟩,
  ⟨3505594,3789220⟩,
  ⟨3505528,3789159⟩,
  ⟨3505462,3789098⟩,
  ⟨3505396,3789038⟩,
  ⟨3505330,3788977⟩,
  ⟨3505264,3788916⟩,
  ⟨3505198,3788855⟩,
  ⟨3505132,3788794⟩,
  ⟨3505066,3788733⟩,
  ⟨3505001,3788673⟩,
  ⟨3504935,3788612⟩,
  ⟨3504869,3788551⟩,
  ⟨3504803,3788490⟩,
  ⟨3504737,3788429⟩,
  ⟨3504671,3788369⟩,
  ⟨3504605,3788308⟩,
  ⟨3504539,3788247⟩,
  ⟨3504474,3788186⟩,
  ⟨3504408,3788125⟩,
  ⟨3504342,3788065⟩,
  ⟨3504276,3788004⟩,
  ⟨3504210,3787943⟩,
  ⟨3504145,3787882⟩,
  ⟨3504079,3787822⟩,
  ⟨3504013,3787761⟩,
  ⟨3503947,3787700⟩,
  ⟨3503881,3787640⟩,
  ⟨3503816,3787579⟩,
  ⟨3503750,3787518⟩,
  ⟨3503684,3787457⟩
]

theorem screenA156000Block08160_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08160 screenA156000Boundary08192 screenA156000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8160 screenA156000Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07680_07744 : List CellEndpoint := screenA156000Rows07680_07712++screenA156000Rows07712_07744
theorem screenA156000Block07680_07744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07680 screenA156000Boundary07744 screenA156000Rows07680_07744 :=
  screenA156000Block07680_07712.append screenA156000Block07712_07744

def screenA156000Rows07744_07808 : List CellEndpoint := screenA156000Rows07744_07776++screenA156000Rows07776_07808
theorem screenA156000Block07744_07808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07744 screenA156000Boundary07808 screenA156000Rows07744_07808 :=
  screenA156000Block07744_07776.append screenA156000Block07776_07808

def screenA156000Rows07680_07808 : List CellEndpoint := screenA156000Rows07680_07744++screenA156000Rows07744_07808
theorem screenA156000Block07680_07808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07680 screenA156000Boundary07808 screenA156000Rows07680_07808 :=
  screenA156000Block07680_07744.append screenA156000Block07744_07808

def screenA156000Rows07808_07872 : List CellEndpoint := screenA156000Rows07808_07840++screenA156000Rows07840_07872
theorem screenA156000Block07808_07872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07808 screenA156000Boundary07872 screenA156000Rows07808_07872 :=
  screenA156000Block07808_07840.append screenA156000Block07840_07872

def screenA156000Rows07872_07936 : List CellEndpoint := screenA156000Rows07872_07904++screenA156000Rows07904_07936
theorem screenA156000Block07872_07936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07872 screenA156000Boundary07936 screenA156000Rows07872_07936 :=
  screenA156000Block07872_07904.append screenA156000Block07904_07936

def screenA156000Rows07808_07936 : List CellEndpoint := screenA156000Rows07808_07872++screenA156000Rows07872_07936
theorem screenA156000Block07808_07936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07808 screenA156000Boundary07936 screenA156000Rows07808_07936 :=
  screenA156000Block07808_07872.append screenA156000Block07872_07936

def screenA156000Rows07680_07936 : List CellEndpoint := screenA156000Rows07680_07808++screenA156000Rows07808_07936
theorem screenA156000Block07680_07936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07680 screenA156000Boundary07936 screenA156000Rows07680_07936 :=
  screenA156000Block07680_07808.append screenA156000Block07808_07936

def screenA156000Rows07936_08000 : List CellEndpoint := screenA156000Rows07936_07968++screenA156000Rows07968_08000
theorem screenA156000Block07936_08000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07936 screenA156000Boundary08000 screenA156000Rows07936_08000 :=
  screenA156000Block07936_07968.append screenA156000Block07968_08000

def screenA156000Rows08000_08064 : List CellEndpoint := screenA156000Rows08000_08032++screenA156000Rows08032_08064
theorem screenA156000Block08000_08064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08000 screenA156000Boundary08064 screenA156000Rows08000_08064 :=
  screenA156000Block08000_08032.append screenA156000Block08032_08064

def screenA156000Rows07936_08064 : List CellEndpoint := screenA156000Rows07936_08000++screenA156000Rows08000_08064
theorem screenA156000Block07936_08064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07936 screenA156000Boundary08064 screenA156000Rows07936_08064 :=
  screenA156000Block07936_08000.append screenA156000Block08000_08064

def screenA156000Rows08064_08128 : List CellEndpoint := screenA156000Rows08064_08096++screenA156000Rows08096_08128
theorem screenA156000Block08064_08128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08064 screenA156000Boundary08128 screenA156000Rows08064_08128 :=
  screenA156000Block08064_08096.append screenA156000Block08096_08128

def screenA156000Rows08128_08192 : List CellEndpoint := screenA156000Rows08128_08160++screenA156000Rows08160_08192
theorem screenA156000Block08128_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08128 screenA156000Boundary08192 screenA156000Rows08128_08192 :=
  screenA156000Block08128_08160.append screenA156000Block08160_08192

def screenA156000Rows08064_08192 : List CellEndpoint := screenA156000Rows08064_08128++screenA156000Rows08128_08192
theorem screenA156000Block08064_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08064 screenA156000Boundary08192 screenA156000Rows08064_08192 :=
  screenA156000Block08064_08128.append screenA156000Block08128_08192

def screenA156000Rows07936_08192 : List CellEndpoint := screenA156000Rows07936_08064++screenA156000Rows08064_08192
theorem screenA156000Block07936_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07936 screenA156000Boundary08192 screenA156000Rows07936_08192 :=
  screenA156000Block07936_08064.append screenA156000Block08064_08192

def screenA156000Rows07680_08192 : List CellEndpoint := screenA156000Rows07680_07936++screenA156000Rows07936_08192
theorem screenA156000Block07680_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07680 screenA156000Boundary08192 screenA156000Rows07680_08192 :=
  screenA156000Block07680_07936.append screenA156000Block07936_08192

end V8.RealModel.ScreenGrid
