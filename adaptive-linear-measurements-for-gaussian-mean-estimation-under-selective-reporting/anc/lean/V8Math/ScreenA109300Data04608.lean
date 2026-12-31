import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows04608_04640 : List CellEndpoint := [
  ⟨3703768,3973699⟩,
  ⟨3703658,3973596⟩,
  ⟨3703548,3973492⟩,
  ⟨3703438,3973389⟩,
  ⟨3703328,3973286⟩,
  ⟨3703218,3973183⟩,
  ⟨3703108,3973079⟩,
  ⟨3702998,3972976⟩,
  ⟨3702888,3972873⟩,
  ⟨3702778,3972770⟩,
  ⟨3702669,3972667⟩,
  ⟨3702559,3972564⟩,
  ⟨3702449,3972461⟩,
  ⟨3702339,3972358⟩,
  ⟨3702229,3972254⟩,
  ⟨3702119,3972151⟩,
  ⟨3702010,3972048⟩,
  ⟨3701900,3971945⟩,
  ⟨3701790,3971842⟩,
  ⟨3701681,3971739⟩,
  ⟨3701571,3971637⟩,
  ⟨3701461,3971534⟩,
  ⟨3701352,3971431⟩,
  ⟨3701242,3971328⟩,
  ⟨3701132,3971225⟩,
  ⟨3701023,3971122⟩,
  ⟨3700913,3971019⟩,
  ⟨3700804,3970917⟩,
  ⟨3700694,3970814⟩,
  ⟨3700585,3970711⟩,
  ⟨3700475,3970608⟩,
  ⟨3700366,3970506⟩
]

theorem screenA109300Block04608_04640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04608 screenA109300Boundary04640 screenA109300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4608 screenA109300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04640_04672 : List CellEndpoint := [
  ⟨3700256,3970403⟩,
  ⟨3700147,3970300⟩,
  ⟨3700038,3970197⟩,
  ⟨3699928,3970095⟩,
  ⟨3699819,3969992⟩,
  ⟨3699710,3969890⟩,
  ⟨3699600,3969787⟩,
  ⟨3699491,3969684⟩,
  ⟨3699382,3969582⟩,
  ⟨3699272,3969479⟩,
  ⟨3699163,3969377⟩,
  ⟨3699054,3969274⟩,
  ⟨3698945,3969172⟩,
  ⟨3698836,3969070⟩,
  ⟨3698727,3968967⟩,
  ⟨3698617,3968865⟩,
  ⟨3698508,3968762⟩,
  ⟨3698399,3968660⟩,
  ⟨3698290,3968558⟩,
  ⟨3698181,3968455⟩,
  ⟨3698072,3968353⟩,
  ⟨3697963,3968251⟩,
  ⟨3697854,3968148⟩,
  ⟨3697745,3968046⟩,
  ⟨3697636,3967944⟩,
  ⟨3697527,3967842⟩,
  ⟨3697418,3967740⟩,
  ⟨3697310,3967637⟩,
  ⟨3697201,3967535⟩,
  ⟨3697092,3967433⟩,
  ⟨3696983,3967331⟩,
  ⟨3696874,3967229⟩
]

theorem screenA109300Block04640_04672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04640 screenA109300Boundary04672 screenA109300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4640 screenA109300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04672_04704 : List CellEndpoint := [
  ⟨3696766,3967127⟩,
  ⟨3696657,3967025⟩,
  ⟨3696548,3966923⟩,
  ⟨3696439,3966821⟩,
  ⟨3696331,3966719⟩,
  ⟨3696222,3966617⟩,
  ⟨3696113,3966515⟩,
  ⟨3696005,3966413⟩,
  ⟨3695896,3966311⟩,
  ⟨3695788,3966209⟩,
  ⟨3695679,3966107⟩,
  ⟨3695570,3966005⟩,
  ⟨3695462,3965903⟩,
  ⟨3695353,3965802⟩,
  ⟨3695245,3965700⟩,
  ⟨3695136,3965598⟩,
  ⟨3695028,3965496⟩,
  ⟨3694920,3965395⟩,
  ⟨3694811,3965293⟩,
  ⟨3694703,3965191⟩,
  ⟨3694594,3965089⟩,
  ⟨3694486,3964988⟩,
  ⟨3694378,3964886⟩,
  ⟨3694269,3964784⟩,
  ⟨3694161,3964683⟩,
  ⟨3694053,3964581⟩,
  ⟨3693945,3964480⟩,
  ⟨3693836,3964378⟩,
  ⟨3693728,3964277⟩,
  ⟨3693620,3964175⟩,
  ⟨3693512,3964074⟩,
  ⟨3693404,3963972⟩
]

theorem screenA109300Block04672_04704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04672 screenA109300Boundary04704 screenA109300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4672 screenA109300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04704_04736 : List CellEndpoint := [
  ⟨3693296,3963871⟩,
  ⟨3693188,3963769⟩,
  ⟨3693079,3963668⟩,
  ⟨3692971,3963566⟩,
  ⟨3692863,3963465⟩,
  ⟨3692755,3963364⟩,
  ⟨3692647,3963262⟩,
  ⟨3692539,3963161⟩,
  ⟨3692431,3963060⟩,
  ⟨3692323,3962958⟩,
  ⟨3692216,3962857⟩,
  ⟨3692108,3962756⟩,
  ⟨3692000,3962655⟩,
  ⟨3691892,3962554⟩,
  ⟨3691784,3962452⟩,
  ⟨3691676,3962351⟩,
  ⟨3691568,3962250⟩,
  ⟨3691461,3962149⟩,
  ⟨3691353,3962048⟩,
  ⟨3691245,3961947⟩,
  ⟨3691137,3961846⟩,
  ⟨3691030,3961745⟩,
  ⟨3690922,3961644⟩,
  ⟨3690814,3961543⟩,
  ⟨3690707,3961442⟩,
  ⟨3690599,3961341⟩,
  ⟨3690491,3961240⟩,
  ⟨3690384,3961139⟩,
  ⟨3690276,3961038⟩,
  ⟨3690169,3960937⟩,
  ⟨3690061,3960836⟩,
  ⟨3689954,3960735⟩
]

theorem screenA109300Block04704_04736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04704 screenA109300Boundary04736 screenA109300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4704 screenA109300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04736_04768 : List CellEndpoint := [
  ⟨3689846,3960634⟩,
  ⟨3689739,3960533⟩,
  ⟨3689631,3960433⟩,
  ⟨3689524,3960332⟩,
  ⟨3689416,3960231⟩,
  ⟨3689309,3960130⟩,
  ⟨3689202,3960030⟩,
  ⟨3689094,3959929⟩,
  ⟨3688987,3959828⟩,
  ⟨3688880,3959728⟩,
  ⟨3688772,3959627⟩,
  ⟨3688665,3959526⟩,
  ⟨3688558,3959426⟩,
  ⟨3688451,3959325⟩,
  ⟨3688344,3959224⟩,
  ⟨3688236,3959124⟩,
  ⟨3688129,3959023⟩,
  ⟨3688022,3958923⟩,
  ⟨3687915,3958822⟩,
  ⟨3687808,3958722⟩,
  ⟨3687701,3958621⟩,
  ⟨3687594,3958521⟩,
  ⟨3687487,3958421⟩,
  ⟨3687380,3958320⟩,
  ⟨3687272,3958220⟩,
  ⟨3687166,3958119⟩,
  ⟨3687059,3958019⟩,
  ⟨3686952,3957919⟩,
  ⟨3686845,3957818⟩,
  ⟨3686738,3957718⟩,
  ⟨3686631,3957618⟩,
  ⟨3686524,3957518⟩
]

theorem screenA109300Block04736_04768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04736 screenA109300Boundary04768 screenA109300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4736 screenA109300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04768_04800 : List CellEndpoint := [
  ⟨3686417,3957417⟩,
  ⟨3686310,3957317⟩,
  ⟨3686203,3957217⟩,
  ⟨3686097,3957117⟩,
  ⟨3685990,3957017⟩,
  ⟨3685883,3956916⟩,
  ⟨3685776,3956816⟩,
  ⟨3685670,3956716⟩,
  ⟨3685563,3956616⟩,
  ⟨3685456,3956516⟩,
  ⟨3685350,3956416⟩,
  ⟨3685243,3956316⟩,
  ⟨3685136,3956216⟩,
  ⟨3685030,3956116⟩,
  ⟨3684923,3956016⟩,
  ⟨3684817,3955916⟩,
  ⟨3684710,3955816⟩,
  ⟨3684604,3955716⟩,
  ⟨3684497,3955616⟩,
  ⟨3684391,3955516⟩,
  ⟨3684284,3955416⟩,
  ⟨3684178,3955317⟩,
  ⟨3684071,3955217⟩,
  ⟨3683965,3955117⟩,
  ⟨3683858,3955017⟩,
  ⟨3683752,3954917⟩,
  ⟨3683646,3954818⟩,
  ⟨3683539,3954718⟩,
  ⟨3683433,3954618⟩,
  ⟨3683327,3954518⟩,
  ⟨3683221,3954419⟩,
  ⟨3683114,3954319⟩
]

theorem screenA109300Block04768_04800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04768 screenA109300Boundary04800 screenA109300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4768 screenA109300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04800_04832 : List CellEndpoint := [
  ⟨3683008,3954220⟩,
  ⟨3682902,3954120⟩,
  ⟨3682796,3954020⟩,
  ⟨3682689,3953921⟩,
  ⟨3682583,3953821⟩,
  ⟨3682477,3953722⟩,
  ⟨3682371,3953622⟩,
  ⟨3682265,3953523⟩,
  ⟨3682159,3953423⟩,
  ⟨3682053,3953324⟩,
  ⟨3681947,3953224⟩,
  ⟨3681841,3953125⟩,
  ⟨3681735,3953025⟩,
  ⟨3681629,3952926⟩,
  ⟨3681523,3952826⟩,
  ⟨3681417,3952727⟩,
  ⟨3681311,3952628⟩,
  ⟨3681205,3952528⟩,
  ⟨3681099,3952429⟩,
  ⟨3680993,3952330⟩,
  ⟨3680887,3952231⟩,
  ⟨3680782,3952131⟩,
  ⟨3680676,3952032⟩,
  ⟨3680570,3951933⟩,
  ⟨3680464,3951834⟩,
  ⟨3680358,3951734⟩,
  ⟨3680253,3951635⟩,
  ⟨3680147,3951536⟩,
  ⟨3680041,3951437⟩,
  ⟨3679936,3951338⟩,
  ⟨3679830,3951239⟩,
  ⟨3679724,3951140⟩
]

theorem screenA109300Block04800_04832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04800 screenA109300Boundary04832 screenA109300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4800 screenA109300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04832_04864 : List CellEndpoint := [
  ⟨3679619,3951041⟩,
  ⟨3679513,3950942⟩,
  ⟨3679408,3950843⟩,
  ⟨3679302,3950744⟩,
  ⟨3679196,3950645⟩,
  ⟨3679091,3950546⟩,
  ⟨3678985,3950447⟩,
  ⟨3678880,3950348⟩,
  ⟨3678774,3950249⟩,
  ⟨3678669,3950150⟩,
  ⟨3678564,3950051⟩,
  ⟨3678458,3949952⟩,
  ⟨3678353,3949853⟩,
  ⟨3678247,3949755⟩,
  ⟨3678142,3949656⟩,
  ⟨3678037,3949557⟩,
  ⟨3677931,3949458⟩,
  ⟨3677826,3949360⟩,
  ⟨3677721,3949261⟩,
  ⟨3677616,3949162⟩,
  ⟨3677510,3949063⟩,
  ⟨3677405,3948965⟩,
  ⟨3677300,3948866⟩,
  ⟨3677195,3948767⟩,
  ⟨3677090,3948669⟩,
  ⟨3676984,3948570⟩,
  ⟨3676879,3948472⟩,
  ⟨3676774,3948373⟩,
  ⟨3676669,3948275⟩,
  ⟨3676564,3948176⟩,
  ⟨3676459,3948077⟩,
  ⟨3676354,3947979⟩
]

theorem screenA109300Block04832_04864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04832 screenA109300Boundary04864 screenA109300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4832 screenA109300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04864_04896 : List CellEndpoint := [
  ⟨3676249,3947881⟩,
  ⟨3676144,3947782⟩,
  ⟨3676039,3947684⟩,
  ⟨3675934,3947585⟩,
  ⟨3675829,3947487⟩,
  ⟨3675724,3947388⟩,
  ⟨3675619,3947290⟩,
  ⟨3675514,3947192⟩,
  ⟨3675409,3947093⟩,
  ⟨3675305,3946995⟩,
  ⟨3675200,3946897⟩,
  ⟨3675095,3946798⟩,
  ⟨3674990,3946700⟩,
  ⟨3674885,3946602⟩,
  ⟨3674781,3946504⟩,
  ⟨3674676,3946406⟩,
  ⟨3674571,3946307⟩,
  ⟨3674467,3946209⟩,
  ⟨3674362,3946111⟩,
  ⟨3674257,3946013⟩,
  ⟨3674153,3945915⟩,
  ⟨3674048,3945817⟩,
  ⟨3673943,3945719⟩,
  ⟨3673839,3945621⟩,
  ⟨3673734,3945523⟩,
  ⟨3673630,3945425⟩,
  ⟨3673525,3945326⟩,
  ⟨3673421,3945229⟩,
  ⟨3673316,3945131⟩,
  ⟨3673212,3945033⟩,
  ⟨3673107,3944935⟩,
  ⟨3673003,3944837⟩
]

theorem screenA109300Block04864_04896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04864 screenA109300Boundary04896 screenA109300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4864 screenA109300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04896_04928 : List CellEndpoint := [
  ⟨3672898,3944739⟩,
  ⟨3672794,3944641⟩,
  ⟨3672690,3944543⟩,
  ⟨3672585,3944445⟩,
  ⟨3672481,3944347⟩,
  ⟨3672377,3944250⟩,
  ⟨3672272,3944152⟩,
  ⟨3672168,3944054⟩,
  ⟨3672064,3943956⟩,
  ⟨3671959,3943859⟩,
  ⟨3671855,3943761⟩,
  ⟨3671751,3943663⟩,
  ⟨3671647,3943565⟩,
  ⟨3671543,3943468⟩,
  ⟨3671439,3943370⟩,
  ⟨3671334,3943272⟩,
  ⟨3671230,3943175⟩,
  ⟨3671126,3943077⟩,
  ⟨3671022,3942980⟩,
  ⟨3670918,3942882⟩,
  ⟨3670814,3942785⟩,
  ⟨3670710,3942687⟩,
  ⟨3670606,3942590⟩,
  ⟨3670502,3942492⟩,
  ⟨3670398,3942395⟩,
  ⟨3670294,3942297⟩,
  ⟨3670190,3942200⟩,
  ⟨3670086,3942102⟩,
  ⟨3669982,3942005⟩,
  ⟨3669878,3941907⟩,
  ⟨3669775,3941810⟩,
  ⟨3669671,3941713⟩
]

theorem screenA109300Block04896_04928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04896 screenA109300Boundary04928 screenA109300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4896 screenA109300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04928_04960 : List CellEndpoint := [
  ⟨3669567,3941615⟩,
  ⟨3669463,3941518⟩,
  ⟨3669359,3941421⟩,
  ⟨3669255,3941323⟩,
  ⟨3669152,3941226⟩,
  ⟨3669048,3941129⟩,
  ⟨3668944,3941032⟩,
  ⟨3668841,3940935⟩,
  ⟨3668737,3940837⟩,
  ⟨3668633,3940740⟩,
  ⟨3668530,3940643⟩,
  ⟨3668426,3940546⟩,
  ⟨3668322,3940449⟩,
  ⟨3668219,3940352⟩,
  ⟨3668115,3940255⟩,
  ⟨3668012,3940157⟩,
  ⟨3667908,3940060⟩,
  ⟨3667805,3939963⟩,
  ⟨3667701,3939866⟩,
  ⟨3667598,3939769⟩,
  ⟨3667494,3939672⟩,
  ⟨3667391,3939575⟩,
  ⟨3667287,3939478⟩,
  ⟨3667184,3939382⟩,
  ⟨3667081,3939285⟩,
  ⟨3666977,3939188⟩,
  ⟨3666874,3939091⟩,
  ⟨3666770,3938994⟩,
  ⟨3666667,3938897⟩,
  ⟨3666564,3938800⟩,
  ⟨3666461,3938703⟩,
  ⟨3666357,3938607⟩
]

theorem screenA109300Block04928_04960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04928 screenA109300Boundary04960 screenA109300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4928 screenA109300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04960_04992 : List CellEndpoint := [
  ⟨3666254,3938510⟩,
  ⟨3666151,3938413⟩,
  ⟨3666048,3938316⟩,
  ⟨3665944,3938220⟩,
  ⟨3665841,3938123⟩,
  ⟨3665738,3938026⟩,
  ⟨3665635,3937930⟩,
  ⟨3665532,3937833⟩,
  ⟨3665429,3937736⟩,
  ⟨3665326,3937640⟩,
  ⟨3665223,3937543⟩,
  ⟨3665120,3937447⟩,
  ⟨3665017,3937350⟩,
  ⟨3664914,3937253⟩,
  ⟨3664811,3937157⟩,
  ⟨3664708,3937060⟩,
  ⟨3664605,3936964⟩,
  ⟨3664502,3936867⟩,
  ⟨3664399,3936771⟩,
  ⟨3664296,3936675⟩,
  ⟨3664193,3936578⟩,
  ⟨3664090,3936482⟩,
  ⟨3663987,3936385⟩,
  ⟨3663885,3936289⟩,
  ⟨3663782,3936193⟩,
  ⟨3663679,3936096⟩,
  ⟨3663576,3936000⟩,
  ⟨3663473,3935904⟩,
  ⟨3663371,3935807⟩,
  ⟨3663268,3935711⟩,
  ⟨3663165,3935615⟩,
  ⟨3663063,3935518⟩
]

theorem screenA109300Block04960_04992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04960 screenA109300Boundary04992 screenA109300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4960 screenA109300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04992_05024 : List CellEndpoint := [
  ⟨3662960,3935422⟩,
  ⟨3662857,3935326⟩,
  ⟨3662755,3935230⟩,
  ⟨3662652,3935134⟩,
  ⟨3662549,3935038⟩,
  ⟨3662447,3934941⟩,
  ⟨3662344,3934845⟩,
  ⟨3662242,3934749⟩,
  ⟨3662139,3934653⟩,
  ⟨3662037,3934557⟩,
  ⟨3661934,3934461⟩,
  ⟨3661832,3934365⟩,
  ⟨3661729,3934269⟩,
  ⟨3661627,3934173⟩,
  ⟨3661525,3934077⟩,
  ⟨3661422,3933981⟩,
  ⟨3661320,3933885⟩,
  ⟨3661217,3933789⟩,
  ⟨3661115,3933693⟩,
  ⟨3661013,3933597⟩,
  ⟨3660910,3933501⟩,
  ⟨3660808,3933406⟩,
  ⟨3660706,3933310⟩,
  ⟨3660604,3933214⟩,
  ⟨3660501,3933118⟩,
  ⟨3660399,3933022⟩,
  ⟨3660297,3932927⟩,
  ⟨3660195,3932831⟩,
  ⟨3660093,3932735⟩,
  ⟨3659990,3932639⟩,
  ⟨3659888,3932544⟩,
  ⟨3659786,3932448⟩
]

theorem screenA109300Block04992_05024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04992 screenA109300Boundary05024 screenA109300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 4992 screenA109300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05024_05056 : List CellEndpoint := [
  ⟨3659684,3932352⟩,
  ⟨3659582,3932257⟩,
  ⟨3659480,3932161⟩,
  ⟨3659378,3932065⟩,
  ⟨3659276,3931970⟩,
  ⟨3659174,3931874⟩,
  ⟨3659072,3931778⟩,
  ⟨3658970,3931683⟩,
  ⟨3658868,3931587⟩,
  ⟨3658766,3931492⟩,
  ⟨3658664,3931396⟩,
  ⟨3658562,3931301⟩,
  ⟨3658460,3931205⟩,
  ⟨3658358,3931110⟩,
  ⟨3658257,3931014⟩,
  ⟨3658155,3930919⟩,
  ⟨3658053,3930824⟩,
  ⟨3657951,3930728⟩,
  ⟨3657849,3930633⟩,
  ⟨3657748,3930538⟩,
  ⟨3657646,3930442⟩,
  ⟨3657544,3930347⟩,
  ⟨3657442,3930252⟩,
  ⟨3657341,3930156⟩,
  ⟨3657239,3930061⟩,
  ⟨3657137,3929966⟩,
  ⟨3657036,3929871⟩,
  ⟨3656934,3929775⟩,
  ⟨3656832,3929680⟩,
  ⟨3656731,3929585⟩,
  ⟨3656629,3929490⟩,
  ⟨3656528,3929395⟩
]

theorem screenA109300Block05024_05056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05024 screenA109300Boundary05056 screenA109300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5024 screenA109300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05056_05088 : List CellEndpoint := [
  ⟨3656426,3929299⟩,
  ⟨3656325,3929204⟩,
  ⟨3656223,3929109⟩,
  ⟨3656122,3929014⟩,
  ⟨3656020,3928919⟩,
  ⟨3655919,3928824⟩,
  ⟨3655817,3928729⟩,
  ⟨3655716,3928634⟩,
  ⟨3655615,3928539⟩,
  ⟨3655513,3928444⟩,
  ⟨3655412,3928349⟩,
  ⟨3655311,3928254⟩,
  ⟨3655209,3928159⟩,
  ⟨3655108,3928064⟩,
  ⟨3655007,3927969⟩,
  ⟨3654905,3927874⟩,
  ⟨3654804,3927780⟩,
  ⟨3654703,3927685⟩,
  ⟨3654602,3927590⟩,
  ⟨3654500,3927495⟩,
  ⟨3654399,3927400⟩,
  ⟨3654298,3927305⟩,
  ⟨3654197,3927211⟩,
  ⟨3654096,3927116⟩,
  ⟨3653995,3927021⟩,
  ⟨3653894,3926926⟩,
  ⟨3653793,3926832⟩,
  ⟨3653691,3926737⟩,
  ⟨3653590,3926642⟩,
  ⟨3653489,3926548⟩,
  ⟨3653388,3926453⟩,
  ⟨3653287,3926358⟩
]

theorem screenA109300Block05056_05088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05056 screenA109300Boundary05088 screenA109300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5056 screenA109300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05088_05120 : List CellEndpoint := [
  ⟨3653186,3926264⟩,
  ⟨3653085,3926169⟩,
  ⟨3652985,3926075⟩,
  ⟨3652884,3925980⟩,
  ⟨3652783,3925886⟩,
  ⟨3652682,3925791⟩,
  ⟨3652581,3925697⟩,
  ⟨3652480,3925602⟩,
  ⟨3652379,3925508⟩,
  ⟨3652278,3925413⟩,
  ⟨3652178,3925319⟩,
  ⟨3652077,3925224⟩,
  ⟨3651976,3925130⟩,
  ⟨3651875,3925036⟩,
  ⟨3651775,3924941⟩,
  ⟨3651674,3924847⟩,
  ⟨3651573,3924752⟩,
  ⟨3651472,3924658⟩,
  ⟨3651372,3924564⟩,
  ⟨3651271,3924470⟩,
  ⟨3651170,3924375⟩,
  ⟨3651070,3924281⟩,
  ⟨3650969,3924187⟩,
  ⟨3650869,3924093⟩,
  ⟨3650768,3923998⟩,
  ⟨3650668,3923904⟩,
  ⟨3650567,3923810⟩,
  ⟨3650466,3923716⟩,
  ⟨3650366,3923622⟩,
  ⟨3650265,3923528⟩,
  ⟨3650165,3923433⟩,
  ⟨3650065,3923339⟩
]

theorem screenA109300Block05088_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05088 screenA109300Boundary05120 screenA109300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5088 screenA109300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows04608_04672 : List CellEndpoint := screenA109300Rows04608_04640++screenA109300Rows04640_04672
theorem screenA109300Block04608_04672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04608 screenA109300Boundary04672 screenA109300Rows04608_04672 :=
  screenA109300Block04608_04640.append screenA109300Block04640_04672

def screenA109300Rows04672_04736 : List CellEndpoint := screenA109300Rows04672_04704++screenA109300Rows04704_04736
theorem screenA109300Block04672_04736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04672 screenA109300Boundary04736 screenA109300Rows04672_04736 :=
  screenA109300Block04672_04704.append screenA109300Block04704_04736

def screenA109300Rows04608_04736 : List CellEndpoint := screenA109300Rows04608_04672++screenA109300Rows04672_04736
theorem screenA109300Block04608_04736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04608 screenA109300Boundary04736 screenA109300Rows04608_04736 :=
  screenA109300Block04608_04672.append screenA109300Block04672_04736

def screenA109300Rows04736_04800 : List CellEndpoint := screenA109300Rows04736_04768++screenA109300Rows04768_04800
theorem screenA109300Block04736_04800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04736 screenA109300Boundary04800 screenA109300Rows04736_04800 :=
  screenA109300Block04736_04768.append screenA109300Block04768_04800

def screenA109300Rows04800_04864 : List CellEndpoint := screenA109300Rows04800_04832++screenA109300Rows04832_04864
theorem screenA109300Block04800_04864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04800 screenA109300Boundary04864 screenA109300Rows04800_04864 :=
  screenA109300Block04800_04832.append screenA109300Block04832_04864

def screenA109300Rows04736_04864 : List CellEndpoint := screenA109300Rows04736_04800++screenA109300Rows04800_04864
theorem screenA109300Block04736_04864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04736 screenA109300Boundary04864 screenA109300Rows04736_04864 :=
  screenA109300Block04736_04800.append screenA109300Block04800_04864

def screenA109300Rows04608_04864 : List CellEndpoint := screenA109300Rows04608_04736++screenA109300Rows04736_04864
theorem screenA109300Block04608_04864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04608 screenA109300Boundary04864 screenA109300Rows04608_04864 :=
  screenA109300Block04608_04736.append screenA109300Block04736_04864

def screenA109300Rows04864_04928 : List CellEndpoint := screenA109300Rows04864_04896++screenA109300Rows04896_04928
theorem screenA109300Block04864_04928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04864 screenA109300Boundary04928 screenA109300Rows04864_04928 :=
  screenA109300Block04864_04896.append screenA109300Block04896_04928

def screenA109300Rows04928_04992 : List CellEndpoint := screenA109300Rows04928_04960++screenA109300Rows04960_04992
theorem screenA109300Block04928_04992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04928 screenA109300Boundary04992 screenA109300Rows04928_04992 :=
  screenA109300Block04928_04960.append screenA109300Block04960_04992

def screenA109300Rows04864_04992 : List CellEndpoint := screenA109300Rows04864_04928++screenA109300Rows04928_04992
theorem screenA109300Block04864_04992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04864 screenA109300Boundary04992 screenA109300Rows04864_04992 :=
  screenA109300Block04864_04928.append screenA109300Block04928_04992

def screenA109300Rows04992_05056 : List CellEndpoint := screenA109300Rows04992_05024++screenA109300Rows05024_05056
theorem screenA109300Block04992_05056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04992 screenA109300Boundary05056 screenA109300Rows04992_05056 :=
  screenA109300Block04992_05024.append screenA109300Block05024_05056

def screenA109300Rows05056_05120 : List CellEndpoint := screenA109300Rows05056_05088++screenA109300Rows05088_05120
theorem screenA109300Block05056_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05056 screenA109300Boundary05120 screenA109300Rows05056_05120 :=
  screenA109300Block05056_05088.append screenA109300Block05088_05120

def screenA109300Rows04992_05120 : List CellEndpoint := screenA109300Rows04992_05056++screenA109300Rows05056_05120
theorem screenA109300Block04992_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04992 screenA109300Boundary05120 screenA109300Rows04992_05120 :=
  screenA109300Block04992_05056.append screenA109300Block05056_05120

def screenA109300Rows04864_05120 : List CellEndpoint := screenA109300Rows04864_04992++screenA109300Rows04992_05120
theorem screenA109300Block04864_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04864 screenA109300Boundary05120 screenA109300Rows04864_05120 :=
  screenA109300Block04864_04992.append screenA109300Block04992_05120

def screenA109300Rows04608_05120 : List CellEndpoint := screenA109300Rows04608_04864++screenA109300Rows04864_05120
theorem screenA109300Block04608_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04608 screenA109300Boundary05120 screenA109300Rows04608_05120 :=
  screenA109300Block04608_04864.append screenA109300Block04864_05120

end V8.RealModel.ScreenGrid
