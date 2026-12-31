import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows04608_04640 : List CellEndpoint := [
  ⟨3697421,3967743⟩,
  ⟨3697311,3967640⟩,
  ⟨3697201,3967536⟩,
  ⟨3697090,3967433⟩,
  ⟨3696980,3967329⟩,
  ⟨3696870,3967226⟩,
  ⟨3696760,3967123⟩,
  ⟨3696650,3967019⟩,
  ⟨3696540,3966916⟩,
  ⟨3696430,3966813⟩,
  ⟨3696320,3966709⟩,
  ⟨3696209,3966606⟩,
  ⟨3696099,3966503⟩,
  ⟨3695989,3966400⟩,
  ⟨3695879,3966297⟩,
  ⟨3695770,3966193⟩,
  ⟨3695660,3966090⟩,
  ⟨3695550,3965987⟩,
  ⟨3695440,3965884⟩,
  ⟨3695330,3965781⟩,
  ⟨3695220,3965678⟩,
  ⟨3695110,3965575⟩,
  ⟨3695000,3965472⟩,
  ⟨3694891,3965369⟩,
  ⟨3694781,3965266⟩,
  ⟨3694671,3965163⟩,
  ⟨3694561,3965060⟩,
  ⟨3694452,3964957⟩,
  ⟨3694342,3964854⟩,
  ⟨3694232,3964751⟩,
  ⟨3694123,3964648⟩,
  ⟨3694013,3964545⟩
]

theorem screenA106600Block04608_04640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04608 screenA106600Boundary04640 screenA106600Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4608 screenA106600Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04640_04672 : List CellEndpoint := [
  ⟨3693904,3964442⟩,
  ⟨3693794,3964340⟩,
  ⟨3693684,3964237⟩,
  ⟨3693575,3964134⟩,
  ⟨3693465,3964031⟩,
  ⟨3693356,3963929⟩,
  ⟨3693246,3963826⟩,
  ⟨3693137,3963723⟩,
  ⟨3693028,3963620⟩,
  ⟨3692918,3963518⟩,
  ⟨3692809,3963415⟩,
  ⟨3692699,3963312⟩,
  ⟨3692590,3963210⟩,
  ⟨3692481,3963107⟩,
  ⟨3692371,3963005⟩,
  ⟨3692262,3962902⟩,
  ⟨3692153,3962800⟩,
  ⟨3692044,3962697⟩,
  ⟨3691934,3962595⟩,
  ⟨3691825,3962492⟩,
  ⟨3691716,3962390⟩,
  ⟨3691607,3962287⟩,
  ⟨3691498,3962185⟩,
  ⟨3691389,3962083⟩,
  ⟨3691279,3961980⟩,
  ⟨3691170,3961878⟩,
  ⟨3691061,3961776⟩,
  ⟨3690952,3961673⟩,
  ⟨3690843,3961571⟩,
  ⟨3690734,3961469⟩,
  ⟨3690625,3961366⟩,
  ⟨3690516,3961264⟩
]

theorem screenA106600Block04640_04672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04640 screenA106600Boundary04672 screenA106600Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4640 screenA106600Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04672_04704 : List CellEndpoint := [
  ⟨3690407,3961162⟩,
  ⟨3690298,3961060⟩,
  ⟨3690189,3960958⟩,
  ⟨3690081,3960855⟩,
  ⟨3689972,3960753⟩,
  ⟨3689863,3960651⟩,
  ⟨3689754,3960549⟩,
  ⟨3689645,3960447⟩,
  ⟨3689536,3960345⟩,
  ⟨3689428,3960243⟩,
  ⟨3689319,3960141⟩,
  ⟨3689210,3960039⟩,
  ⟨3689102,3959937⟩,
  ⟨3688993,3959835⟩,
  ⟨3688884,3959733⟩,
  ⟨3688776,3959631⟩,
  ⟨3688667,3959529⟩,
  ⟨3688558,3959427⟩,
  ⟨3688450,3959325⟩,
  ⟨3688341,3959224⟩,
  ⟨3688233,3959122⟩,
  ⟨3688124,3959020⟩,
  ⟨3688016,3958918⟩,
  ⟨3687907,3958816⟩,
  ⟨3687799,3958715⟩,
  ⟨3687690,3958613⟩,
  ⟨3687582,3958511⟩,
  ⟨3687474,3958410⟩,
  ⟨3687365,3958308⟩,
  ⟨3687257,3958206⟩,
  ⟨3687148,3958105⟩,
  ⟨3687040,3958003⟩
]

theorem screenA106600Block04672_04704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04672 screenA106600Boundary04704 screenA106600Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4672 screenA106600Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04704_04736 : List CellEndpoint := [
  ⟨3686932,3957901⟩,
  ⟨3686824,3957800⟩,
  ⟨3686715,3957698⟩,
  ⟨3686607,3957597⟩,
  ⟨3686499,3957495⟩,
  ⟨3686391,3957394⟩,
  ⟨3686282,3957292⟩,
  ⟨3686174,3957191⟩,
  ⟨3686066,3957089⟩,
  ⟨3685958,3956988⟩,
  ⟨3685850,3956887⟩,
  ⟨3685742,3956785⟩,
  ⟨3685634,3956684⟩,
  ⟨3685526,3956582⟩,
  ⟨3685418,3956481⟩,
  ⟨3685310,3956380⟩,
  ⟨3685202,3956279⟩,
  ⟨3685094,3956177⟩,
  ⟨3684986,3956076⟩,
  ⟨3684878,3955975⟩,
  ⟨3684770,3955874⟩,
  ⟨3684662,3955772⟩,
  ⟨3684554,3955671⟩,
  ⟨3684447,3955570⟩,
  ⟨3684339,3955469⟩,
  ⟨3684231,3955368⟩,
  ⟨3684123,3955267⟩,
  ⟨3684015,3955166⟩,
  ⟨3683908,3955065⟩,
  ⟨3683800,3954964⟩,
  ⟨3683692,3954863⟩,
  ⟨3683585,3954762⟩
]

theorem screenA106600Block04704_04736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04704 screenA106600Boundary04736 screenA106600Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4704 screenA106600Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04736_04768 : List CellEndpoint := [
  ⟨3683477,3954661⟩,
  ⟨3683369,3954560⟩,
  ⟨3683262,3954459⟩,
  ⟨3683154,3954358⟩,
  ⟨3683047,3954257⟩,
  ⟨3682939,3954156⟩,
  ⟨3682831,3954055⟩,
  ⟨3682724,3953954⟩,
  ⟨3682616,3953853⟩,
  ⟨3682509,3953753⟩,
  ⟨3682401,3953652⟩,
  ⟨3682294,3953551⟩,
  ⟨3682187,3953450⟩,
  ⟨3682079,3953350⟩,
  ⟨3681972,3953249⟩,
  ⟨3681865,3953148⟩,
  ⟨3681757,3953048⟩,
  ⟨3681650,3952947⟩,
  ⟨3681543,3952846⟩,
  ⟨3681435,3952746⟩,
  ⟨3681328,3952645⟩,
  ⟨3681221,3952544⟩,
  ⟨3681114,3952444⟩,
  ⟨3681006,3952343⟩,
  ⟨3680899,3952243⟩,
  ⟨3680792,3952142⟩,
  ⟨3680685,3952042⟩,
  ⟨3680578,3951941⟩,
  ⟨3680471,3951841⟩,
  ⟨3680364,3951740⟩,
  ⟨3680256,3951640⟩,
  ⟨3680149,3951540⟩
]

theorem screenA106600Block04736_04768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04736 screenA106600Boundary04768 screenA106600Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4736 screenA106600Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04768_04800 : List CellEndpoint := [
  ⟨3680042,3951439⟩,
  ⟨3679935,3951339⟩,
  ⟨3679828,3951239⟩,
  ⟨3679721,3951138⟩,
  ⟨3679614,3951038⟩,
  ⟨3679508,3950938⟩,
  ⟨3679401,3950837⟩,
  ⟨3679294,3950737⟩,
  ⟨3679187,3950637⟩,
  ⟨3679080,3950537⟩,
  ⟨3678973,3950437⟩,
  ⟨3678866,3950336⟩,
  ⟨3678760,3950236⟩,
  ⟨3678653,3950136⟩,
  ⟨3678546,3950036⟩,
  ⟨3678439,3949936⟩,
  ⟨3678333,3949836⟩,
  ⟨3678226,3949736⟩,
  ⟨3678119,3949636⟩,
  ⟨3678013,3949536⟩,
  ⟨3677906,3949436⟩,
  ⟨3677799,3949336⟩,
  ⟨3677693,3949236⟩,
  ⟨3677586,3949136⟩,
  ⟨3677480,3949036⟩,
  ⟨3677373,3948936⟩,
  ⟨3677267,3948836⟩,
  ⟨3677160,3948736⟩,
  ⟨3677054,3948636⟩,
  ⟨3676947,3948536⟩,
  ⟨3676841,3948437⟩,
  ⟨3676734,3948337⟩
]

theorem screenA106600Block04768_04800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04768 screenA106600Boundary04800 screenA106600Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4768 screenA106600Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04800_04832 : List CellEndpoint := [
  ⟨3676628,3948237⟩,
  ⟨3676521,3948137⟩,
  ⟨3676415,3948038⟩,
  ⟨3676309,3947938⟩,
  ⟨3676202,3947838⟩,
  ⟨3676096,3947738⟩,
  ⟨3675990,3947639⟩,
  ⟨3675884,3947539⟩,
  ⟨3675777,3947440⟩,
  ⟨3675671,3947340⟩,
  ⟨3675565,3947240⟩,
  ⟨3675459,3947141⟩,
  ⟨3675352,3947041⟩,
  ⟨3675246,3946942⟩,
  ⟨3675140,3946842⟩,
  ⟨3675034,3946743⟩,
  ⟨3674928,3946643⟩,
  ⟨3674822,3946544⟩,
  ⟨3674716,3946444⟩,
  ⟨3674610,3946345⟩,
  ⟨3674504,3946245⟩,
  ⟨3674398,3946146⟩,
  ⟨3674292,3946047⟩,
  ⟨3674186,3945947⟩,
  ⟨3674080,3945848⟩,
  ⟨3673974,3945749⟩,
  ⟨3673868,3945649⟩,
  ⟨3673762,3945550⟩,
  ⟨3673656,3945451⟩,
  ⟨3673550,3945352⟩,
  ⟨3673445,3945252⟩,
  ⟨3673339,3945153⟩
]

theorem screenA106600Block04800_04832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04800 screenA106600Boundary04832 screenA106600Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4800 screenA106600Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04832_04864 : List CellEndpoint := [
  ⟨3673233,3945054⟩,
  ⟨3673127,3944955⟩,
  ⟨3673022,3944856⟩,
  ⟨3672916,3944756⟩,
  ⟨3672810,3944657⟩,
  ⟨3672704,3944558⟩,
  ⟨3672599,3944459⟩,
  ⟨3672493,3944360⟩,
  ⟨3672387,3944261⟩,
  ⟨3672282,3944162⟩,
  ⟨3672176,3944063⟩,
  ⟨3672071,3943964⟩,
  ⟨3671965,3943865⟩,
  ⟨3671860,3943766⟩,
  ⟨3671754,3943667⟩,
  ⟨3671649,3943568⟩,
  ⟨3671543,3943469⟩,
  ⟨3671438,3943370⟩,
  ⟨3671332,3943272⟩,
  ⟨3671227,3943173⟩,
  ⟨3671121,3943074⟩,
  ⟨3671016,3942975⟩,
  ⟨3670911,3942876⟩,
  ⟨3670805,3942778⟩,
  ⟨3670700,3942679⟩,
  ⟨3670595,3942580⟩,
  ⟨3670489,3942481⟩,
  ⟨3670384,3942383⟩,
  ⟨3670279,3942284⟩,
  ⟨3670173,3942185⟩,
  ⟨3670068,3942087⟩,
  ⟨3669963,3941988⟩
]

theorem screenA106600Block04832_04864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04832 screenA106600Boundary04864 screenA106600Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4832 screenA106600Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04864_04896 : List CellEndpoint := [
  ⟨3669858,3941889⟩,
  ⟨3669753,3941791⟩,
  ⟨3669648,3941692⟩,
  ⟨3669542,3941594⟩,
  ⟨3669437,3941495⟩,
  ⟨3669332,3941397⟩,
  ⟨3669227,3941298⟩,
  ⟨3669122,3941200⟩,
  ⟨3669017,3941101⟩,
  ⟨3668912,3941003⟩,
  ⟨3668807,3940904⟩,
  ⟨3668702,3940806⟩,
  ⟨3668597,3940708⟩,
  ⟨3668492,3940609⟩,
  ⟨3668387,3940511⟩,
  ⟨3668282,3940412⟩,
  ⟨3668177,3940314⟩,
  ⟨3668073,3940216⟩,
  ⟨3667968,3940118⟩,
  ⟨3667863,3940019⟩,
  ⟨3667758,3939921⟩,
  ⟨3667653,3939823⟩,
  ⟨3667549,3939725⟩,
  ⟨3667444,3939626⟩,
  ⟨3667339,3939528⟩,
  ⟨3667234,3939430⟩,
  ⟨3667130,3939332⟩,
  ⟨3667025,3939234⟩,
  ⟨3666920,3939136⟩,
  ⟨3666816,3939038⟩,
  ⟨3666711,3938940⟩,
  ⟨3666606,3938841⟩
]

theorem screenA106600Block04864_04896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04864 screenA106600Boundary04896 screenA106600Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4864 screenA106600Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04896_04928 : List CellEndpoint := [
  ⟨3666502,3938743⟩,
  ⟨3666397,3938645⟩,
  ⟨3666293,3938547⟩,
  ⟨3666188,3938449⟩,
  ⟨3666084,3938351⟩,
  ⟨3665979,3938254⟩,
  ⟨3665875,3938156⟩,
  ⟨3665770,3938058⟩,
  ⟨3665666,3937960⟩,
  ⟨3665561,3937862⟩,
  ⟨3665457,3937764⟩,
  ⟨3665353,3937666⟩,
  ⟨3665248,3937568⟩,
  ⟨3665144,3937471⟩,
  ⟨3665040,3937373⟩,
  ⟨3664935,3937275⟩,
  ⟨3664831,3937177⟩,
  ⟨3664727,3937080⟩,
  ⟨3664623,3936982⟩,
  ⟨3664518,3936884⟩,
  ⟨3664414,3936786⟩,
  ⟨3664310,3936689⟩,
  ⟨3664206,3936591⟩,
  ⟨3664102,3936494⟩,
  ⟨3663997,3936396⟩,
  ⟨3663893,3936298⟩,
  ⟨3663789,3936201⟩,
  ⟨3663685,3936103⟩,
  ⟨3663581,3936006⟩,
  ⟨3663477,3935908⟩,
  ⟨3663373,3935811⟩,
  ⟨3663269,3935713⟩
]

theorem screenA106600Block04896_04928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04896 screenA106600Boundary04928 screenA106600Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4896 screenA106600Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04928_04960 : List CellEndpoint := [
  ⟨3663165,3935616⟩,
  ⟨3663061,3935518⟩,
  ⟨3662957,3935421⟩,
  ⟨3662853,3935323⟩,
  ⟨3662749,3935226⟩,
  ⟨3662645,3935129⟩,
  ⟨3662541,3935031⟩,
  ⟨3662438,3934934⟩,
  ⟨3662334,3934837⟩,
  ⟨3662230,3934739⟩,
  ⟨3662126,3934642⟩,
  ⟨3662022,3934545⟩,
  ⟨3661919,3934447⟩,
  ⟨3661815,3934350⟩,
  ⟨3661711,3934253⟩,
  ⟨3661607,3934156⟩,
  ⟨3661504,3934059⟩,
  ⟨3661400,3933961⟩,
  ⟨3661296,3933864⟩,
  ⟨3661193,3933767⟩,
  ⟨3661089,3933670⟩,
  ⟨3660985,3933573⟩,
  ⟨3660882,3933476⟩,
  ⟨3660778,3933379⟩,
  ⟨3660675,3933282⟩,
  ⟨3660571,3933185⟩,
  ⟨3660468,3933088⟩,
  ⟨3660364,3932991⟩,
  ⟨3660261,3932894⟩,
  ⟨3660157,3932797⟩,
  ⟨3660054,3932700⟩,
  ⟨3659950,3932603⟩
]

theorem screenA106600Block04928_04960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04928 screenA106600Boundary04960 screenA106600Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4928 screenA106600Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04960_04992 : List CellEndpoint := [
  ⟨3659847,3932506⟩,
  ⟨3659744,3932409⟩,
  ⟨3659640,3932312⟩,
  ⟨3659537,3932215⟩,
  ⟨3659433,3932119⟩,
  ⟨3659330,3932022⟩,
  ⟨3659227,3931925⟩,
  ⟨3659124,3931828⟩,
  ⟨3659020,3931731⟩,
  ⟨3658917,3931635⟩,
  ⟨3658814,3931538⟩,
  ⟨3658711,3931441⟩,
  ⟨3658607,3931344⟩,
  ⟨3658504,3931248⟩,
  ⟨3658401,3931151⟩,
  ⟨3658298,3931054⟩,
  ⟨3658195,3930958⟩,
  ⟨3658092,3930861⟩,
  ⟨3657989,3930765⟩,
  ⟨3657886,3930668⟩,
  ⟨3657782,3930571⟩,
  ⟨3657679,3930475⟩,
  ⟨3657576,3930378⟩,
  ⟨3657473,3930282⟩,
  ⟨3657370,3930185⟩,
  ⟨3657268,3930089⟩,
  ⟨3657165,3929992⟩,
  ⟨3657062,3929896⟩,
  ⟨3656959,3929800⟩,
  ⟨3656856,3929703⟩,
  ⟨3656753,3929607⟩,
  ⟨3656650,3929510⟩
]

theorem screenA106600Block04960_04992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04960 screenA106600Boundary04992 screenA106600Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4960 screenA106600Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04992_05024 : List CellEndpoint := [
  ⟨3656547,3929414⟩,
  ⟨3656445,3929318⟩,
  ⟨3656342,3929221⟩,
  ⟨3656239,3929125⟩,
  ⟨3656136,3929029⟩,
  ⟨3656033,3928933⟩,
  ⟨3655931,3928836⟩,
  ⟨3655828,3928740⟩,
  ⟨3655725,3928644⟩,
  ⟨3655623,3928548⟩,
  ⟨3655520,3928452⟩,
  ⟨3655417,3928355⟩,
  ⟨3655315,3928259⟩,
  ⟨3655212,3928163⟩,
  ⟨3655110,3928067⟩,
  ⟨3655007,3927971⟩,
  ⟨3654904,3927875⟩,
  ⟨3654802,3927779⟩,
  ⟨3654699,3927683⟩,
  ⟨3654597,3927587⟩,
  ⟨3654494,3927491⟩,
  ⟨3654392,3927395⟩,
  ⟨3654290,3927299⟩,
  ⟨3654187,3927203⟩,
  ⟨3654085,3927107⟩,
  ⟨3653982,3927011⟩,
  ⟨3653880,3926915⟩,
  ⟨3653778,3926819⟩,
  ⟨3653675,3926723⟩,
  ⟨3653573,3926627⟩,
  ⟨3653471,3926531⟩,
  ⟨3653368,3926436⟩
]

theorem screenA106600Block04992_05024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04992 screenA106600Boundary05024 screenA106600Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4992 screenA106600Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05024_05056 : List CellEndpoint := [
  ⟨3653266,3926340⟩,
  ⟨3653164,3926244⟩,
  ⟨3653062,3926148⟩,
  ⟨3652960,3926052⟩,
  ⟨3652857,3925957⟩,
  ⟨3652755,3925861⟩,
  ⟨3652653,3925765⟩,
  ⟨3652551,3925670⟩,
  ⟨3652449,3925574⟩,
  ⟨3652347,3925478⟩,
  ⟨3652245,3925383⟩,
  ⟨3652142,3925287⟩,
  ⟨3652040,3925191⟩,
  ⟨3651938,3925096⟩,
  ⟨3651836,3925000⟩,
  ⟨3651734,3924905⟩,
  ⟨3651632,3924809⟩,
  ⟨3651530,3924714⟩,
  ⟨3651428,3924618⟩,
  ⟨3651327,3924523⟩,
  ⟨3651225,3924427⟩,
  ⟨3651123,3924332⟩,
  ⟨3651021,3924236⟩,
  ⟨3650919,3924141⟩,
  ⟨3650817,3924045⟩,
  ⟨3650715,3923950⟩,
  ⟨3650614,3923855⟩,
  ⟨3650512,3923759⟩,
  ⟨3650410,3923664⟩,
  ⟨3650308,3923569⟩,
  ⟨3650206,3923473⟩,
  ⟨3650105,3923378⟩
]

theorem screenA106600Block05024_05056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05024 screenA106600Boundary05056 screenA106600Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5024 screenA106600Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05056_05088 : List CellEndpoint := [
  ⟨3650003,3923283⟩,
  ⟨3649901,3923188⟩,
  ⟨3649800,3923092⟩,
  ⟨3649698,3922997⟩,
  ⟨3649596,3922902⟩,
  ⟨3649495,3922807⟩,
  ⟨3649393,3922712⟩,
  ⟨3649292,3922616⟩,
  ⟨3649190,3922521⟩,
  ⟨3649089,3922426⟩,
  ⟨3648987,3922331⟩,
  ⟨3648885,3922236⟩,
  ⟨3648784,3922141⟩,
  ⟨3648682,3922046⟩,
  ⟨3648581,3921951⟩,
  ⟨3648480,3921856⟩,
  ⟨3648378,3921761⟩,
  ⟨3648277,3921666⟩,
  ⟨3648175,3921571⟩,
  ⟨3648074,3921476⟩,
  ⟨3647973,3921381⟩,
  ⟨3647871,3921286⟩,
  ⟨3647770,3921191⟩,
  ⟨3647669,3921096⟩,
  ⟨3647567,3921001⟩,
  ⟨3647466,3920907⟩,
  ⟨3647365,3920812⟩,
  ⟨3647264,3920717⟩,
  ⟨3647162,3920622⟩,
  ⟨3647061,3920527⟩,
  ⟨3646960,3920433⟩,
  ⟨3646859,3920338⟩
]

theorem screenA106600Block05056_05088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05056 screenA106600Boundary05088 screenA106600Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5056 screenA106600Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows05088_05120 : List CellEndpoint := [
  ⟨3646758,3920243⟩,
  ⟨3646657,3920148⟩,
  ⟨3646556,3920054⟩,
  ⟨3646454,3919959⟩,
  ⟨3646353,3919864⟩,
  ⟨3646252,3919770⟩,
  ⟨3646151,3919675⟩,
  ⟨3646050,3919580⟩,
  ⟨3645949,3919486⟩,
  ⟨3645848,3919391⟩,
  ⟨3645747,3919297⟩,
  ⟨3645646,3919202⟩,
  ⟨3645545,3919108⟩,
  ⟨3645444,3919013⟩,
  ⟨3645344,3918919⟩,
  ⟨3645243,3918824⟩,
  ⟨3645142,3918730⟩,
  ⟨3645041,3918635⟩,
  ⟨3644940,3918541⟩,
  ⟨3644839,3918446⟩,
  ⟨3644739,3918352⟩,
  ⟨3644638,3918257⟩,
  ⟨3644537,3918163⟩,
  ⟨3644436,3918069⟩,
  ⟨3644336,3917974⟩,
  ⟨3644235,3917880⟩,
  ⟨3644134,3917786⟩,
  ⟨3644033,3917691⟩,
  ⟨3643933,3917597⟩,
  ⟨3643832,3917503⟩,
  ⟨3643731,3917409⟩,
  ⟨3643631,3917314⟩
]

theorem screenA106600Block05088_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05088 screenA106600Boundary05120 screenA106600Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 5088 screenA106600Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04608_04672 : List CellEndpoint := screenA106600Rows04608_04640++screenA106600Rows04640_04672
theorem screenA106600Block04608_04672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04608 screenA106600Boundary04672 screenA106600Rows04608_04672 :=
  screenA106600Block04608_04640.append screenA106600Block04640_04672

def screenA106600Rows04672_04736 : List CellEndpoint := screenA106600Rows04672_04704++screenA106600Rows04704_04736
theorem screenA106600Block04672_04736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04672 screenA106600Boundary04736 screenA106600Rows04672_04736 :=
  screenA106600Block04672_04704.append screenA106600Block04704_04736

def screenA106600Rows04608_04736 : List CellEndpoint := screenA106600Rows04608_04672++screenA106600Rows04672_04736
theorem screenA106600Block04608_04736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04608 screenA106600Boundary04736 screenA106600Rows04608_04736 :=
  screenA106600Block04608_04672.append screenA106600Block04672_04736

def screenA106600Rows04736_04800 : List CellEndpoint := screenA106600Rows04736_04768++screenA106600Rows04768_04800
theorem screenA106600Block04736_04800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04736 screenA106600Boundary04800 screenA106600Rows04736_04800 :=
  screenA106600Block04736_04768.append screenA106600Block04768_04800

def screenA106600Rows04800_04864 : List CellEndpoint := screenA106600Rows04800_04832++screenA106600Rows04832_04864
theorem screenA106600Block04800_04864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04800 screenA106600Boundary04864 screenA106600Rows04800_04864 :=
  screenA106600Block04800_04832.append screenA106600Block04832_04864

def screenA106600Rows04736_04864 : List CellEndpoint := screenA106600Rows04736_04800++screenA106600Rows04800_04864
theorem screenA106600Block04736_04864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04736 screenA106600Boundary04864 screenA106600Rows04736_04864 :=
  screenA106600Block04736_04800.append screenA106600Block04800_04864

def screenA106600Rows04608_04864 : List CellEndpoint := screenA106600Rows04608_04736++screenA106600Rows04736_04864
theorem screenA106600Block04608_04864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04608 screenA106600Boundary04864 screenA106600Rows04608_04864 :=
  screenA106600Block04608_04736.append screenA106600Block04736_04864

def screenA106600Rows04864_04928 : List CellEndpoint := screenA106600Rows04864_04896++screenA106600Rows04896_04928
theorem screenA106600Block04864_04928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04864 screenA106600Boundary04928 screenA106600Rows04864_04928 :=
  screenA106600Block04864_04896.append screenA106600Block04896_04928

def screenA106600Rows04928_04992 : List CellEndpoint := screenA106600Rows04928_04960++screenA106600Rows04960_04992
theorem screenA106600Block04928_04992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04928 screenA106600Boundary04992 screenA106600Rows04928_04992 :=
  screenA106600Block04928_04960.append screenA106600Block04960_04992

def screenA106600Rows04864_04992 : List CellEndpoint := screenA106600Rows04864_04928++screenA106600Rows04928_04992
theorem screenA106600Block04864_04992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04864 screenA106600Boundary04992 screenA106600Rows04864_04992 :=
  screenA106600Block04864_04928.append screenA106600Block04928_04992

def screenA106600Rows04992_05056 : List CellEndpoint := screenA106600Rows04992_05024++screenA106600Rows05024_05056
theorem screenA106600Block04992_05056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04992 screenA106600Boundary05056 screenA106600Rows04992_05056 :=
  screenA106600Block04992_05024.append screenA106600Block05024_05056

def screenA106600Rows05056_05120 : List CellEndpoint := screenA106600Rows05056_05088++screenA106600Rows05088_05120
theorem screenA106600Block05056_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05056 screenA106600Boundary05120 screenA106600Rows05056_05120 :=
  screenA106600Block05056_05088.append screenA106600Block05088_05120

def screenA106600Rows04992_05120 : List CellEndpoint := screenA106600Rows04992_05056++screenA106600Rows05056_05120
theorem screenA106600Block04992_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04992 screenA106600Boundary05120 screenA106600Rows04992_05120 :=
  screenA106600Block04992_05056.append screenA106600Block05056_05120

def screenA106600Rows04864_05120 : List CellEndpoint := screenA106600Rows04864_04992++screenA106600Rows04992_05120
theorem screenA106600Block04864_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04864 screenA106600Boundary05120 screenA106600Rows04864_05120 :=
  screenA106600Block04864_04992.append screenA106600Block04992_05120

def screenA106600Rows04608_05120 : List CellEndpoint := screenA106600Rows04608_04864++screenA106600Rows04864_05120
theorem screenA106600Block04608_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04608 screenA106600Boundary05120 screenA106600Rows04608_05120 :=
  screenA106600Block04608_04864.append screenA106600Block04864_05120

end V8.RealModel.ScreenGrid
