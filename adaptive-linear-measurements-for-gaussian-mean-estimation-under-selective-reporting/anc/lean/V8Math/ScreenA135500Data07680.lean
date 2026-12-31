import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows07680_07712 : List CellEndpoint := [
  ⟨3497360,3781160⟩,
  ⟨3497290,3781095⟩,
  ⟨3497220,3781031⟩,
  ⟨3497150,3780966⟩,
  ⟨3497080,3780901⟩,
  ⟨3497010,3780836⟩,
  ⟨3496940,3780771⟩,
  ⟨3496870,3780707⟩,
  ⟨3496800,3780642⟩,
  ⟨3496730,3780577⟩,
  ⟨3496660,3780512⟩,
  ⟨3496590,3780448⟩,
  ⟨3496520,3780383⟩,
  ⟨3496450,3780318⟩,
  ⟨3496381,3780253⟩,
  ⟨3496311,3780189⟩,
  ⟨3496241,3780124⟩,
  ⟨3496171,3780059⟩,
  ⟨3496101,3779995⟩,
  ⟨3496031,3779930⟩,
  ⟨3495961,3779865⟩,
  ⟨3495891,3779801⟩,
  ⟨3495822,3779736⟩,
  ⟨3495752,3779671⟩,
  ⟨3495682,3779607⟩,
  ⟨3495612,3779542⟩,
  ⟨3495542,3779477⟩,
  ⟨3495472,3779413⟩,
  ⟨3495403,3779348⟩,
  ⟨3495333,3779283⟩,
  ⟨3495263,3779219⟩,
  ⟨3495193,3779154⟩
]

theorem screenA135500Block07680_07712 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07680 screenA135500Boundary07712 screenA135500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7680 screenA135500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07712_07744 : List CellEndpoint := [
  ⟨3495123,3779090⟩,
  ⟨3495054,3779025⟩,
  ⟨3494984,3778961⟩,
  ⟨3494914,3778896⟩,
  ⟨3494844,3778831⟩,
  ⟨3494775,3778767⟩,
  ⟨3494705,3778702⟩,
  ⟨3494635,3778638⟩,
  ⟨3494565,3778573⟩,
  ⟨3494496,3778509⟩,
  ⟨3494426,3778444⟩,
  ⟨3494356,3778380⟩,
  ⟨3494287,3778315⟩,
  ⟨3494217,3778251⟩,
  ⟨3494147,3778186⟩,
  ⟨3494077,3778122⟩,
  ⟨3494008,3778057⟩,
  ⟨3493938,3777993⟩,
  ⟨3493868,3777928⟩,
  ⟨3493799,3777864⟩,
  ⟨3493729,3777799⟩,
  ⟨3493660,3777735⟩,
  ⟨3493590,3777671⟩,
  ⟨3493520,3777606⟩,
  ⟨3493451,3777542⟩,
  ⟨3493381,3777477⟩,
  ⟨3493311,3777413⟩,
  ⟨3493242,3777349⟩,
  ⟨3493172,3777284⟩,
  ⟨3493103,3777220⟩,
  ⟨3493033,3777155⟩,
  ⟨3492964,3777091⟩
]

theorem screenA135500Block07712_07744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07712 screenA135500Boundary07744 screenA135500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7712 screenA135500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07744_07776 : List CellEndpoint := [
  ⟨3492894,3777027⟩,
  ⟨3492825,3776962⟩,
  ⟨3492755,3776898⟩,
  ⟨3492686,3776834⟩,
  ⟨3492616,3776769⟩,
  ⟨3492546,3776705⟩,
  ⟨3492477,3776641⟩,
  ⟨3492407,3776576⟩,
  ⟨3492338,3776512⟩,
  ⟨3492269,3776448⟩,
  ⟨3492199,3776384⟩,
  ⟨3492130,3776319⟩,
  ⟨3492060,3776255⟩,
  ⟨3491991,3776191⟩,
  ⟨3491921,3776127⟩,
  ⟨3491852,3776062⟩,
  ⟨3491782,3775998⟩,
  ⟨3491713,3775934⟩,
  ⟨3491644,3775870⟩,
  ⟨3491574,3775805⟩,
  ⟨3491505,3775741⟩,
  ⟨3491435,3775677⟩,
  ⟨3491366,3775613⟩,
  ⟨3491297,3775549⟩,
  ⟨3491227,3775484⟩,
  ⟨3491158,3775420⟩,
  ⟨3491089,3775356⟩,
  ⟨3491019,3775292⟩,
  ⟨3490950,3775228⟩,
  ⟨3490881,3775164⟩,
  ⟨3490811,3775100⟩,
  ⟨3490742,3775035⟩
]

theorem screenA135500Block07744_07776 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07744 screenA135500Boundary07776 screenA135500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7744 screenA135500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07776_07808 : List CellEndpoint := [
  ⟨3490673,3774971⟩,
  ⟨3490603,3774907⟩,
  ⟨3490534,3774843⟩,
  ⟨3490465,3774779⟩,
  ⟨3490395,3774715⟩,
  ⟨3490326,3774651⟩,
  ⟨3490257,3774587⟩,
  ⟨3490188,3774523⟩,
  ⟨3490118,3774459⟩,
  ⟨3490049,3774395⟩,
  ⟨3489980,3774331⟩,
  ⟨3489911,3774266⟩,
  ⟨3489842,3774202⟩,
  ⟨3489772,3774138⟩,
  ⟨3489703,3774074⟩,
  ⟨3489634,3774010⟩,
  ⟨3489565,3773946⟩,
  ⟨3489496,3773882⟩,
  ⟨3489426,3773818⟩,
  ⟨3489357,3773754⟩,
  ⟨3489288,3773690⟩,
  ⟨3489219,3773626⟩,
  ⟨3489150,3773563⟩,
  ⟨3489081,3773499⟩,
  ⟨3489012,3773435⟩,
  ⟨3488942,3773371⟩,
  ⟨3488873,3773307⟩,
  ⟨3488804,3773243⟩,
  ⟨3488735,3773179⟩,
  ⟨3488666,3773115⟩,
  ⟨3488597,3773051⟩,
  ⟨3488528,3772987⟩
]

theorem screenA135500Block07776_07808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07776 screenA135500Boundary07808 screenA135500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7776 screenA135500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07808_07840 : List CellEndpoint := [
  ⟨3488459,3772923⟩,
  ⟨3488390,3772859⟩,
  ⟨3488321,3772796⟩,
  ⟨3488252,3772732⟩,
  ⟨3488183,3772668⟩,
  ⟨3488114,3772604⟩,
  ⟨3488045,3772540⟩,
  ⟨3487976,3772476⟩,
  ⟨3487906,3772413⟩,
  ⟨3487837,3772349⟩,
  ⟨3487768,3772285⟩,
  ⟨3487699,3772221⟩,
  ⟨3487630,3772157⟩,
  ⟨3487561,3772093⟩,
  ⟨3487492,3772030⟩,
  ⟨3487424,3771966⟩,
  ⟨3487355,3771902⟩,
  ⟨3487286,3771838⟩,
  ⟨3487217,3771775⟩,
  ⟨3487148,3771711⟩,
  ⟨3487079,3771647⟩,
  ⟨3487010,3771583⟩,
  ⟨3486941,3771520⟩,
  ⟨3486872,3771456⟩,
  ⟨3486803,3771392⟩,
  ⟨3486734,3771329⟩,
  ⟨3486665,3771265⟩,
  ⟨3486596,3771201⟩,
  ⟨3486528,3771137⟩,
  ⟨3486459,3771074⟩,
  ⟨3486390,3771010⟩,
  ⟨3486321,3770946⟩
]

theorem screenA135500Block07808_07840 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07808 screenA135500Boundary07840 screenA135500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7808 screenA135500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07840_07872 : List CellEndpoint := [
  ⟨3486252,3770883⟩,
  ⟨3486183,3770819⟩,
  ⟨3486114,3770755⟩,
  ⟨3486046,3770692⟩,
  ⟨3485977,3770628⟩,
  ⟨3485908,3770565⟩,
  ⟨3485839,3770501⟩,
  ⟨3485770,3770437⟩,
  ⟨3485702,3770374⟩,
  ⟨3485633,3770310⟩,
  ⟨3485564,3770247⟩,
  ⟨3485495,3770183⟩,
  ⟨3485427,3770119⟩,
  ⟨3485358,3770056⟩,
  ⟨3485289,3769992⟩,
  ⟨3485220,3769929⟩,
  ⟨3485152,3769865⟩,
  ⟨3485083,3769802⟩,
  ⟨3485014,3769738⟩,
  ⟨3484945,3769675⟩,
  ⟨3484877,3769611⟩,
  ⟨3484808,3769548⟩,
  ⟨3484739,3769484⟩,
  ⟨3484671,3769421⟩,
  ⟨3484602,3769357⟩,
  ⟨3484533,3769294⟩,
  ⟨3484465,3769230⟩,
  ⟨3484396,3769167⟩,
  ⟨3484327,3769103⟩,
  ⟨3484259,3769040⟩,
  ⟨3484190,3768976⟩,
  ⟨3484122,3768913⟩
]

theorem screenA135500Block07840_07872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07840 screenA135500Boundary07872 screenA135500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7840 screenA135500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07872_07904 : List CellEndpoint := [
  ⟨3484053,3768850⟩,
  ⟨3483984,3768786⟩,
  ⟨3483916,3768723⟩,
  ⟨3483847,3768659⟩,
  ⟨3483779,3768596⟩,
  ⟨3483710,3768532⟩,
  ⟨3483642,3768469⟩,
  ⟨3483573,3768406⟩,
  ⟨3483504,3768342⟩,
  ⟨3483436,3768279⟩,
  ⟨3483367,3768216⟩,
  ⟨3483299,3768152⟩,
  ⟨3483230,3768089⟩,
  ⟨3483162,3768026⟩,
  ⟨3483093,3767962⟩,
  ⟨3483025,3767899⟩,
  ⟨3482956,3767836⟩,
  ⟨3482888,3767772⟩,
  ⟨3482819,3767709⟩,
  ⟨3482751,3767646⟩,
  ⟨3482682,3767582⟩,
  ⟨3482614,3767519⟩,
  ⟨3482546,3767456⟩,
  ⟨3482477,3767393⟩,
  ⟨3482409,3767329⟩,
  ⟨3482340,3767266⟩,
  ⟨3482272,3767203⟩,
  ⟨3482203,3767140⟩,
  ⟨3482135,3767076⟩,
  ⟨3482067,3767013⟩,
  ⟨3481998,3766950⟩,
  ⟨3481930,3766887⟩
]

theorem screenA135500Block07872_07904 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07872 screenA135500Boundary07904 screenA135500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7872 screenA135500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07904_07936 : List CellEndpoint := [
  ⟨3481862,3766824⟩,
  ⟨3481793,3766760⟩,
  ⟨3481725,3766697⟩,
  ⟨3481656,3766634⟩,
  ⟨3481588,3766571⟩,
  ⟨3481520,3766508⟩,
  ⟨3481451,3766444⟩,
  ⟨3481383,3766381⟩,
  ⟨3481315,3766318⟩,
  ⟨3481246,3766255⟩,
  ⟨3481178,3766192⟩,
  ⟨3481110,3766129⟩,
  ⟨3481042,3766066⟩,
  ⟨3480973,3766003⟩,
  ⟨3480905,3765939⟩,
  ⟨3480837,3765876⟩,
  ⟨3480768,3765813⟩,
  ⟨3480700,3765750⟩,
  ⟨3480632,3765687⟩,
  ⟨3480564,3765624⟩,
  ⟨3480495,3765561⟩,
  ⟨3480427,3765498⟩,
  ⟨3480359,3765435⟩,
  ⟨3480291,3765372⟩,
  ⟨3480223,3765309⟩,
  ⟨3480154,3765246⟩,
  ⟨3480086,3765183⟩,
  ⟨3480018,3765120⟩,
  ⟨3479950,3765057⟩,
  ⟨3479882,3764994⟩,
  ⟨3479813,3764931⟩,
  ⟨3479745,3764868⟩
]

theorem screenA135500Block07904_07936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07904 screenA135500Boundary07936 screenA135500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7904 screenA135500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07936_07968 : List CellEndpoint := [
  ⟨3479677,3764805⟩,
  ⟨3479609,3764742⟩,
  ⟨3479541,3764679⟩,
  ⟨3479473,3764616⟩,
  ⟨3479404,3764553⟩,
  ⟨3479336,3764490⟩,
  ⟨3479268,3764427⟩,
  ⟨3479200,3764364⟩,
  ⟨3479132,3764301⟩,
  ⟨3479064,3764238⟩,
  ⟨3478996,3764175⟩,
  ⟨3478928,3764112⟩,
  ⟨3478860,3764050⟩,
  ⟨3478792,3763987⟩,
  ⟨3478724,3763924⟩,
  ⟨3478656,3763861⟩,
  ⟨3478587,3763798⟩,
  ⟨3478519,3763735⟩,
  ⟨3478451,3763672⟩,
  ⟨3478383,3763610⟩,
  ⟨3478315,3763547⟩,
  ⟨3478247,3763484⟩,
  ⟨3478179,3763421⟩,
  ⟨3478111,3763358⟩,
  ⟨3478043,3763295⟩,
  ⟨3477975,3763233⟩,
  ⟨3477907,3763170⟩,
  ⟨3477839,3763107⟩,
  ⟨3477772,3763044⟩,
  ⟨3477704,3762981⟩,
  ⟨3477636,3762919⟩,
  ⟨3477568,3762856⟩
]

theorem screenA135500Block07936_07968 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07936 screenA135500Boundary07968 screenA135500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7936 screenA135500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07968_08000 : List CellEndpoint := [
  ⟨3477500,3762793⟩,
  ⟨3477432,3762730⟩,
  ⟨3477364,3762668⟩,
  ⟨3477296,3762605⟩,
  ⟨3477228,3762542⟩,
  ⟨3477160,3762479⟩,
  ⟨3477092,3762417⟩,
  ⟨3477024,3762354⟩,
  ⟨3476957,3762291⟩,
  ⟨3476889,3762229⟩,
  ⟨3476821,3762166⟩,
  ⟨3476753,3762103⟩,
  ⟨3476685,3762041⟩,
  ⟨3476617,3761978⟩,
  ⟨3476550,3761915⟩,
  ⟨3476482,3761853⟩,
  ⟨3476414,3761790⟩,
  ⟨3476346,3761727⟩,
  ⟨3476278,3761665⟩,
  ⟨3476211,3761602⟩,
  ⟨3476143,3761540⟩,
  ⟨3476075,3761477⟩,
  ⟨3476007,3761414⟩,
  ⟨3475939,3761352⟩,
  ⟨3475872,3761289⟩,
  ⟨3475804,3761227⟩,
  ⟨3475736,3761164⟩,
  ⟨3475668,3761101⟩,
  ⟨3475601,3761039⟩,
  ⟨3475533,3760976⟩,
  ⟨3475465,3760914⟩,
  ⟨3475398,3760851⟩
]

theorem screenA135500Block07968_08000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07968 screenA135500Boundary08000 screenA135500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7968 screenA135500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08000_08032 : List CellEndpoint := [
  ⟨3475330,3760789⟩,
  ⟨3475262,3760726⟩,
  ⟨3475195,3760664⟩,
  ⟨3475127,3760601⟩,
  ⟨3475059,3760539⟩,
  ⟨3474991,3760476⟩,
  ⟨3474924,3760414⟩,
  ⟨3474856,3760351⟩,
  ⟨3474789,3760289⟩,
  ⟨3474721,3760226⟩,
  ⟨3474653,3760164⟩,
  ⟨3474586,3760101⟩,
  ⟨3474518,3760039⟩,
  ⟨3474450,3759976⟩,
  ⟨3474383,3759914⟩,
  ⟨3474315,3759852⟩,
  ⟨3474248,3759789⟩,
  ⟨3474180,3759727⟩,
  ⟨3474112,3759664⟩,
  ⟨3474045,3759602⟩,
  ⟨3473977,3759539⟩,
  ⟨3473910,3759477⟩,
  ⟨3473842,3759415⟩,
  ⟨3473775,3759352⟩,
  ⟨3473707,3759290⟩,
  ⟨3473640,3759228⟩,
  ⟨3473572,3759165⟩,
  ⟨3473505,3759103⟩,
  ⟨3473437,3759041⟩,
  ⟨3473370,3758978⟩,
  ⟨3473302,3758916⟩,
  ⟨3473235,3758854⟩
]

theorem screenA135500Block08000_08032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08000 screenA135500Boundary08032 screenA135500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8000 screenA135500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08032_08064 : List CellEndpoint := [
  ⟨3473167,3758791⟩,
  ⟨3473100,3758729⟩,
  ⟨3473032,3758667⟩,
  ⟨3472965,3758604⟩,
  ⟨3472897,3758542⟩,
  ⟨3472830,3758480⟩,
  ⟨3472762,3758418⟩,
  ⟨3472695,3758355⟩,
  ⟨3472627,3758293⟩,
  ⟨3472560,3758231⟩,
  ⟨3472493,3758168⟩,
  ⟨3472425,3758106⟩,
  ⟨3472358,3758044⟩,
  ⟨3472290,3757982⟩,
  ⟨3472223,3757920⟩,
  ⟨3472156,3757857⟩,
  ⟨3472088,3757795⟩,
  ⟨3472021,3757733⟩,
  ⟨3471954,3757671⟩,
  ⟨3471886,3757609⟩,
  ⟨3471819,3757546⟩,
  ⟨3471751,3757484⟩,
  ⟨3471684,3757422⟩,
  ⟨3471617,3757360⟩,
  ⟨3471550,3757298⟩,
  ⟨3471482,3757236⟩,
  ⟨3471415,3757173⟩,
  ⟨3471348,3757111⟩,
  ⟨3471280,3757049⟩,
  ⟨3471213,3756987⟩,
  ⟨3471146,3756925⟩,
  ⟨3471078,3756863⟩
]

theorem screenA135500Block08032_08064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08032 screenA135500Boundary08064 screenA135500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8032 screenA135500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08064_08096 : List CellEndpoint := [
  ⟨3471011,3756801⟩,
  ⟨3470944,3756739⟩,
  ⟨3470877,3756677⟩,
  ⟨3470809,3756615⟩,
  ⟨3470742,3756552⟩,
  ⟨3470675,3756490⟩,
  ⟨3470608,3756428⟩,
  ⟨3470541,3756366⟩,
  ⟨3470473,3756304⟩,
  ⟨3470406,3756242⟩,
  ⟨3470339,3756180⟩,
  ⟨3470272,3756118⟩,
  ⟨3470205,3756056⟩,
  ⟨3470137,3755994⟩,
  ⟨3470070,3755932⟩,
  ⟨3470003,3755870⟩,
  ⟨3469936,3755808⟩,
  ⟨3469869,3755746⟩,
  ⟨3469802,3755684⟩,
  ⟨3469735,3755622⟩,
  ⟨3469667,3755560⟩,
  ⟨3469600,3755498⟩,
  ⟨3469533,3755436⟩,
  ⟨3469466,3755374⟩,
  ⟨3469399,3755313⟩,
  ⟨3469332,3755251⟩,
  ⟨3469265,3755189⟩,
  ⟨3469198,3755127⟩,
  ⟨3469131,3755065⟩,
  ⟨3469064,3755003⟩,
  ⟨3468997,3754941⟩,
  ⟨3468930,3754879⟩
]

theorem screenA135500Block08064_08096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08064 screenA135500Boundary08096 screenA135500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8064 screenA135500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08096_08128 : List CellEndpoint := [
  ⟨3468862,3754817⟩,
  ⟨3468795,3754755⟩,
  ⟨3468728,3754694⟩,
  ⟨3468661,3754632⟩,
  ⟨3468594,3754570⟩,
  ⟨3468527,3754508⟩,
  ⟨3468460,3754446⟩,
  ⟨3468393,3754384⟩,
  ⟨3468326,3754323⟩,
  ⟨3468259,3754261⟩,
  ⟨3468192,3754199⟩,
  ⟨3468125,3754137⟩,
  ⟨3468058,3754075⟩,
  ⟨3467992,3754013⟩,
  ⟨3467925,3753952⟩,
  ⟨3467858,3753890⟩,
  ⟨3467791,3753828⟩,
  ⟨3467724,3753766⟩,
  ⟨3467657,3753705⟩,
  ⟨3467590,3753643⟩,
  ⟨3467523,3753581⟩,
  ⟨3467456,3753519⟩,
  ⟨3467389,3753458⟩,
  ⟨3467322,3753396⟩,
  ⟨3467255,3753334⟩,
  ⟨3467189,3753273⟩,
  ⟨3467122,3753211⟩,
  ⟨3467055,3753149⟩,
  ⟨3466988,3753087⟩,
  ⟨3466921,3753026⟩,
  ⟨3466854,3752964⟩,
  ⟨3466787,3752902⟩
]

theorem screenA135500Block08096_08128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08096 screenA135500Boundary08128 screenA135500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8096 screenA135500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08128_08160 : List CellEndpoint := [
  ⟨3466721,3752841⟩,
  ⟨3466654,3752779⟩,
  ⟨3466587,3752717⟩,
  ⟨3466520,3752656⟩,
  ⟨3466453,3752594⟩,
  ⟨3466387,3752532⟩,
  ⟨3466320,3752471⟩,
  ⟨3466253,3752409⟩,
  ⟨3466186,3752348⟩,
  ⟨3466120,3752286⟩,
  ⟨3466053,3752224⟩,
  ⟨3465986,3752163⟩,
  ⟨3465919,3752101⟩,
  ⟨3465853,3752040⟩,
  ⟨3465786,3751978⟩,
  ⟨3465719,3751917⟩,
  ⟨3465652,3751855⟩,
  ⟨3465586,3751793⟩,
  ⟨3465519,3751732⟩,
  ⟨3465452,3751670⟩,
  ⟨3465386,3751609⟩,
  ⟨3465319,3751547⟩,
  ⟨3465252,3751486⟩,
  ⟨3465185,3751424⟩,
  ⟨3465119,3751363⟩,
  ⟨3465052,3751301⟩,
  ⟨3464986,3751240⟩,
  ⟨3464919,3751178⟩,
  ⟨3464852,3751117⟩,
  ⟨3464786,3751055⟩,
  ⟨3464719,3750994⟩,
  ⟨3464652,3750932⟩
]

theorem screenA135500Block08128_08160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08128 screenA135500Boundary08160 screenA135500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8128 screenA135500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08160_08192 : List CellEndpoint := [
  ⟨3464586,3750871⟩,
  ⟨3464519,3750810⟩,
  ⟨3464453,3750748⟩,
  ⟨3464386,3750687⟩,
  ⟨3464319,3750625⟩,
  ⟨3464253,3750564⟩,
  ⟨3464186,3750502⟩,
  ⟨3464120,3750441⟩,
  ⟨3464053,3750380⟩,
  ⟨3463987,3750318⟩,
  ⟨3463920,3750257⟩,
  ⟨3463853,3750195⟩,
  ⟨3463787,3750134⟩,
  ⟨3463720,3750073⟩,
  ⟨3463654,3750011⟩,
  ⟨3463587,3749950⟩,
  ⟨3463521,3749889⟩,
  ⟨3463454,3749827⟩,
  ⟨3463388,3749766⟩,
  ⟨3463321,3749705⟩,
  ⟨3463255,3749643⟩,
  ⟨3463188,3749582⟩,
  ⟨3463122,3749521⟩,
  ⟨3463056,3749459⟩,
  ⟨3462989,3749398⟩,
  ⟨3462923,3749337⟩,
  ⟨3462856,3749276⟩,
  ⟨3462790,3749214⟩,
  ⟨3462723,3749153⟩,
  ⟨3462657,3749092⟩,
  ⟨3462590,3749030⟩,
  ⟨3462524,3748969⟩
]

theorem screenA135500Block08160_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08160 screenA135500Boundary08192 screenA135500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8160 screenA135500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07680_07744 : List CellEndpoint := screenA135500Rows07680_07712++screenA135500Rows07712_07744
theorem screenA135500Block07680_07744 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07680 screenA135500Boundary07744 screenA135500Rows07680_07744 :=
  screenA135500Block07680_07712.append screenA135500Block07712_07744

def screenA135500Rows07744_07808 : List CellEndpoint := screenA135500Rows07744_07776++screenA135500Rows07776_07808
theorem screenA135500Block07744_07808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07744 screenA135500Boundary07808 screenA135500Rows07744_07808 :=
  screenA135500Block07744_07776.append screenA135500Block07776_07808

def screenA135500Rows07680_07808 : List CellEndpoint := screenA135500Rows07680_07744++screenA135500Rows07744_07808
theorem screenA135500Block07680_07808 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07680 screenA135500Boundary07808 screenA135500Rows07680_07808 :=
  screenA135500Block07680_07744.append screenA135500Block07744_07808

def screenA135500Rows07808_07872 : List CellEndpoint := screenA135500Rows07808_07840++screenA135500Rows07840_07872
theorem screenA135500Block07808_07872 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07808 screenA135500Boundary07872 screenA135500Rows07808_07872 :=
  screenA135500Block07808_07840.append screenA135500Block07840_07872

def screenA135500Rows07872_07936 : List CellEndpoint := screenA135500Rows07872_07904++screenA135500Rows07904_07936
theorem screenA135500Block07872_07936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07872 screenA135500Boundary07936 screenA135500Rows07872_07936 :=
  screenA135500Block07872_07904.append screenA135500Block07904_07936

def screenA135500Rows07808_07936 : List CellEndpoint := screenA135500Rows07808_07872++screenA135500Rows07872_07936
theorem screenA135500Block07808_07936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07808 screenA135500Boundary07936 screenA135500Rows07808_07936 :=
  screenA135500Block07808_07872.append screenA135500Block07872_07936

def screenA135500Rows07680_07936 : List CellEndpoint := screenA135500Rows07680_07808++screenA135500Rows07808_07936
theorem screenA135500Block07680_07936 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07680 screenA135500Boundary07936 screenA135500Rows07680_07936 :=
  screenA135500Block07680_07808.append screenA135500Block07808_07936

def screenA135500Rows07936_08000 : List CellEndpoint := screenA135500Rows07936_07968++screenA135500Rows07968_08000
theorem screenA135500Block07936_08000 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07936 screenA135500Boundary08000 screenA135500Rows07936_08000 :=
  screenA135500Block07936_07968.append screenA135500Block07968_08000

def screenA135500Rows08000_08064 : List CellEndpoint := screenA135500Rows08000_08032++screenA135500Rows08032_08064
theorem screenA135500Block08000_08064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08000 screenA135500Boundary08064 screenA135500Rows08000_08064 :=
  screenA135500Block08000_08032.append screenA135500Block08032_08064

def screenA135500Rows07936_08064 : List CellEndpoint := screenA135500Rows07936_08000++screenA135500Rows08000_08064
theorem screenA135500Block07936_08064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07936 screenA135500Boundary08064 screenA135500Rows07936_08064 :=
  screenA135500Block07936_08000.append screenA135500Block08000_08064

def screenA135500Rows08064_08128 : List CellEndpoint := screenA135500Rows08064_08096++screenA135500Rows08096_08128
theorem screenA135500Block08064_08128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08064 screenA135500Boundary08128 screenA135500Rows08064_08128 :=
  screenA135500Block08064_08096.append screenA135500Block08096_08128

def screenA135500Rows08128_08192 : List CellEndpoint := screenA135500Rows08128_08160++screenA135500Rows08160_08192
theorem screenA135500Block08128_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08128 screenA135500Boundary08192 screenA135500Rows08128_08192 :=
  screenA135500Block08128_08160.append screenA135500Block08160_08192

def screenA135500Rows08064_08192 : List CellEndpoint := screenA135500Rows08064_08128++screenA135500Rows08128_08192
theorem screenA135500Block08064_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08064 screenA135500Boundary08192 screenA135500Rows08064_08192 :=
  screenA135500Block08064_08128.append screenA135500Block08128_08192

def screenA135500Rows07936_08192 : List CellEndpoint := screenA135500Rows07936_08064++screenA135500Rows08064_08192
theorem screenA135500Block07936_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07936 screenA135500Boundary08192 screenA135500Rows07936_08192 :=
  screenA135500Block07936_08064.append screenA135500Block08064_08192

def screenA135500Rows07680_08192 : List CellEndpoint := screenA135500Rows07680_07936++screenA135500Rows07936_08192
theorem screenA135500Block07680_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07680 screenA135500Boundary08192 screenA135500Rows07680_08192 :=
  screenA135500Block07680_07936.append screenA135500Block07936_08192

end V8.RealModel.ScreenGrid
