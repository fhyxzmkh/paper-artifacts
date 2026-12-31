import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows05632_05664 : List CellEndpoint := [
  ⟨3699448,3969729⟩,
  ⟨3699358,3969645⟩,
  ⟨3699268,3969560⟩,
  ⟨3699178,3969476⟩,
  ⟨3699087,3969391⟩,
  ⟨3698997,3969307⟩,
  ⟨3698907,3969222⟩,
  ⟨3698817,3969137⟩,
  ⟨3698727,3969053⟩,
  ⟨3698636,3968968⟩,
  ⟨3698546,3968884⟩,
  ⟨3698456,3968800⟩,
  ⟨3698366,3968715⟩,
  ⟨3698276,3968631⟩,
  ⟨3698186,3968546⟩,
  ⟨3698096,3968462⟩,
  ⟨3698006,3968377⟩,
  ⟨3697916,3968293⟩,
  ⟨3697826,3968209⟩,
  ⟨3697735,3968124⟩,
  ⟨3697645,3968040⟩,
  ⟨3697555,3967955⟩,
  ⟨3697465,3967871⟩,
  ⟨3697376,3967787⟩,
  ⟨3697286,3967703⟩,
  ⟨3697196,3967618⟩,
  ⟨3697106,3967534⟩,
  ⟨3697016,3967450⟩,
  ⟨3696926,3967365⟩,
  ⟨3696836,3967281⟩,
  ⟨3696746,3967197⟩,
  ⟨3696656,3967113⟩
]

theorem screenA156000Block05632_05664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05632 screenA156000Boundary05664 screenA156000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5632 screenA156000Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05664_05696 : List CellEndpoint := [
  ⟨3696566,3967029⟩,
  ⟨3696477,3966944⟩,
  ⟨3696387,3966860⟩,
  ⟨3696297,3966776⟩,
  ⟨3696207,3966692⟩,
  ⟨3696117,3966608⟩,
  ⟨3696028,3966524⟩,
  ⟨3695938,3966440⟩,
  ⟨3695848,3966355⟩,
  ⟨3695758,3966271⟩,
  ⟨3695669,3966187⟩,
  ⟨3695579,3966103⟩,
  ⟨3695489,3966019⟩,
  ⟨3695400,3965935⟩,
  ⟨3695310,3965851⟩,
  ⟨3695220,3965767⟩,
  ⟨3695131,3965683⟩,
  ⟨3695041,3965599⟩,
  ⟨3694952,3965515⟩,
  ⟨3694862,3965431⟩,
  ⟨3694772,3965347⟩,
  ⟨3694683,3965264⟩,
  ⟨3694593,3965180⟩,
  ⟨3694504,3965096⟩,
  ⟨3694414,3965012⟩,
  ⟨3694325,3964928⟩,
  ⟨3694235,3964844⟩,
  ⟨3694146,3964760⟩,
  ⟨3694056,3964676⟩,
  ⟨3693967,3964593⟩,
  ⟨3693877,3964509⟩,
  ⟨3693788,3964425⟩
]

theorem screenA156000Block05664_05696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05664 screenA156000Boundary05696 screenA156000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5664 screenA156000Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05696_05728 : List CellEndpoint := [
  ⟨3693699,3964341⟩,
  ⟨3693609,3964258⟩,
  ⟨3693520,3964174⟩,
  ⟨3693430,3964090⟩,
  ⟨3693341,3964006⟩,
  ⟨3693252,3963923⟩,
  ⟨3693162,3963839⟩,
  ⟨3693073,3963755⟩,
  ⟨3692984,3963672⟩,
  ⟨3692895,3963588⟩,
  ⟨3692805,3963504⟩,
  ⟨3692716,3963421⟩,
  ⟨3692627,3963337⟩,
  ⟨3692538,3963253⟩,
  ⟨3692448,3963170⟩,
  ⟨3692359,3963086⟩,
  ⟨3692270,3963003⟩,
  ⟨3692181,3962919⟩,
  ⟨3692092,3962836⟩,
  ⟨3692002,3962752⟩,
  ⟨3691913,3962669⟩,
  ⟨3691824,3962585⟩,
  ⟨3691735,3962502⟩,
  ⟨3691646,3962418⟩,
  ⟨3691557,3962335⟩,
  ⟨3691468,3962251⟩,
  ⟨3691379,3962168⟩,
  ⟨3691290,3962084⟩,
  ⟨3691201,3962001⟩,
  ⟨3691112,3961918⟩,
  ⟨3691023,3961834⟩,
  ⟨3690934,3961751⟩
]

theorem screenA156000Block05696_05728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05696 screenA156000Boundary05728 screenA156000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5696 screenA156000Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05728_05760 : List CellEndpoint := [
  ⟨3690845,3961667⟩,
  ⟨3690756,3961584⟩,
  ⟨3690667,3961501⟩,
  ⟨3690578,3961417⟩,
  ⟨3690489,3961334⟩,
  ⟨3690400,3961251⟩,
  ⟨3690311,3961168⟩,
  ⟨3690222,3961084⟩,
  ⟨3690133,3961001⟩,
  ⟨3690044,3960918⟩,
  ⟨3689956,3960835⟩,
  ⟨3689867,3960751⟩,
  ⟨3689778,3960668⟩,
  ⟨3689689,3960585⟩,
  ⟨3689600,3960502⟩,
  ⟨3689512,3960419⟩,
  ⟨3689423,3960335⟩,
  ⟨3689334,3960252⟩,
  ⟨3689245,3960169⟩,
  ⟨3689157,3960086⟩,
  ⟨3689068,3960003⟩,
  ⟨3688979,3959920⟩,
  ⟨3688891,3959837⟩,
  ⟨3688802,3959754⟩,
  ⟨3688713,3959671⟩,
  ⟨3688625,3959588⟩,
  ⟨3688536,3959505⟩,
  ⟨3688447,3959422⟩,
  ⟨3688359,3959339⟩,
  ⟨3688270,3959256⟩,
  ⟨3688182,3959173⟩,
  ⟨3688093,3959090⟩
]

theorem screenA156000Block05728_05760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05728 screenA156000Boundary05760 screenA156000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5728 screenA156000Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05760_05792 : List CellEndpoint := [
  ⟨3688004,3959007⟩,
  ⟨3687916,3958924⟩,
  ⟨3687827,3958841⟩,
  ⟨3687739,3958758⟩,
  ⟨3687650,3958675⟩,
  ⟨3687562,3958592⟩,
  ⟨3687473,3958509⟩,
  ⟨3687385,3958427⟩,
  ⟨3687296,3958344⟩,
  ⟨3687208,3958261⟩,
  ⟨3687120,3958178⟩,
  ⟨3687031,3958095⟩,
  ⟨3686943,3958012⟩,
  ⟨3686854,3957930⟩,
  ⟨3686766,3957847⟩,
  ⟨3686678,3957764⟩,
  ⟨3686589,3957681⟩,
  ⟨3686501,3957599⟩,
  ⟨3686413,3957516⟩,
  ⟨3686325,3957433⟩,
  ⟨3686236,3957351⟩,
  ⟨3686148,3957268⟩,
  ⟨3686060,3957185⟩,
  ⟨3685971,3957103⟩,
  ⟨3685883,3957020⟩,
  ⟨3685795,3956937⟩,
  ⟨3685707,3956855⟩,
  ⟨3685619,3956772⟩,
  ⟨3685530,3956690⟩,
  ⟨3685442,3956607⟩,
  ⟨3685354,3956524⟩,
  ⟨3685266,3956442⟩
]

theorem screenA156000Block05760_05792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05760 screenA156000Boundary05792 screenA156000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5760 screenA156000Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05792_05824 : List CellEndpoint := [
  ⟨3685178,3956359⟩,
  ⟨3685090,3956277⟩,
  ⟨3685002,3956194⟩,
  ⟨3684914,3956112⟩,
  ⟨3684826,3956029⟩,
  ⟨3684737,3955947⟩,
  ⟨3684649,3955864⟩,
  ⟨3684561,3955782⟩,
  ⟨3684473,3955700⟩,
  ⟨3684385,3955617⟩,
  ⟨3684297,3955535⟩,
  ⟨3684209,3955452⟩,
  ⟨3684121,3955370⟩,
  ⟨3684033,3955288⟩,
  ⟨3683946,3955205⟩,
  ⟨3683858,3955123⟩,
  ⟨3683770,3955040⟩,
  ⟨3683682,3954958⟩,
  ⟨3683594,3954876⟩,
  ⟨3683506,3954794⟩,
  ⟨3683418,3954711⟩,
  ⟨3683330,3954629⟩,
  ⟨3683243,3954547⟩,
  ⟨3683155,3954465⟩,
  ⟨3683067,3954382⟩,
  ⟨3682979,3954300⟩,
  ⟨3682891,3954218⟩,
  ⟨3682804,3954136⟩,
  ⟨3682716,3954053⟩,
  ⟨3682628,3953971⟩,
  ⟨3682540,3953889⟩,
  ⟨3682453,3953807⟩
]

theorem screenA156000Block05792_05824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05792 screenA156000Boundary05824 screenA156000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5792 screenA156000Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05824_05856 : List CellEndpoint := [
  ⟨3682365,3953725⟩,
  ⟨3682277,3953643⟩,
  ⟨3682189,3953561⟩,
  ⟨3682102,3953479⟩,
  ⟨3682014,3953396⟩,
  ⟨3681927,3953314⟩,
  ⟨3681839,3953232⟩,
  ⟨3681751,3953150⟩,
  ⟨3681664,3953068⟩,
  ⟨3681576,3952986⟩,
  ⟨3681488,3952904⟩,
  ⟨3681401,3952822⟩,
  ⟨3681313,3952740⟩,
  ⟨3681226,3952658⟩,
  ⟨3681138,3952576⟩,
  ⟨3681051,3952494⟩,
  ⟨3680963,3952412⟩,
  ⟨3680876,3952331⟩,
  ⟨3680788,3952249⟩,
  ⟨3680701,3952167⟩,
  ⟨3680613,3952085⟩,
  ⟨3680526,3952003⟩,
  ⟨3680439,3951921⟩,
  ⟨3680351,3951839⟩,
  ⟨3680264,3951757⟩,
  ⟨3680176,3951676⟩,
  ⟨3680089,3951594⟩,
  ⟨3680002,3951512⟩,
  ⟨3679914,3951430⟩,
  ⟨3679827,3951349⟩,
  ⟨3679740,3951267⟩,
  ⟨3679652,3951185⟩
]

theorem screenA156000Block05824_05856 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05824 screenA156000Boundary05856 screenA156000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5824 screenA156000Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05856_05888 : List CellEndpoint := [
  ⟨3679565,3951103⟩,
  ⟨3679478,3951022⟩,
  ⟨3679390,3950940⟩,
  ⟨3679303,3950858⟩,
  ⟨3679216,3950776⟩,
  ⟨3679129,3950695⟩,
  ⟨3679042,3950613⟩,
  ⟨3678954,3950532⟩,
  ⟨3678867,3950450⟩,
  ⟨3678780,3950368⟩,
  ⟨3678693,3950287⟩,
  ⟨3678606,3950205⟩,
  ⟨3678519,3950123⟩,
  ⟨3678431,3950042⟩,
  ⟨3678344,3949960⟩,
  ⟨3678257,3949879⟩,
  ⟨3678170,3949797⟩,
  ⟨3678083,3949716⟩,
  ⟨3677996,3949634⟩,
  ⟨3677909,3949553⟩,
  ⟨3677822,3949471⟩,
  ⟨3677735,3949390⟩,
  ⟨3677648,3949308⟩,
  ⟨3677561,3949227⟩,
  ⟨3677474,3949145⟩,
  ⟨3677387,3949064⟩,
  ⟨3677300,3948983⟩,
  ⟨3677213,3948901⟩,
  ⟨3677126,3948820⟩,
  ⟨3677039,3948738⟩,
  ⟨3676952,3948657⟩,
  ⟨3676865,3948576⟩
]

theorem screenA156000Block05856_05888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05856 screenA156000Boundary05888 screenA156000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5856 screenA156000Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05888_05920 : List CellEndpoint := [
  ⟨3676778,3948494⟩,
  ⟨3676692,3948413⟩,
  ⟨3676605,3948332⟩,
  ⟨3676518,3948250⟩,
  ⟨3676431,3948169⟩,
  ⟨3676344,3948088⟩,
  ⟨3676257,3948007⟩,
  ⟨3676171,3947925⟩,
  ⟨3676084,3947844⟩,
  ⟨3675997,3947763⟩,
  ⟨3675910,3947682⟩,
  ⟨3675824,3947601⟩,
  ⟨3675737,3947519⟩,
  ⟨3675650,3947438⟩,
  ⟨3675563,3947357⟩,
  ⟨3675477,3947276⟩,
  ⟨3675390,3947195⟩,
  ⟨3675303,3947114⟩,
  ⟨3675217,3947032⟩,
  ⟨3675130,3946951⟩,
  ⟨3675044,3946870⟩,
  ⟨3674957,3946789⟩,
  ⟨3674870,3946708⟩,
  ⟨3674784,3946627⟩,
  ⟨3674697,3946546⟩,
  ⟨3674611,3946465⟩,
  ⟨3674524,3946384⟩,
  ⟨3674437,3946303⟩,
  ⟨3674351,3946222⟩,
  ⟨3674264,3946141⟩,
  ⟨3674178,3946060⟩,
  ⟨3674091,3945979⟩
]

theorem screenA156000Block05888_05920 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05888 screenA156000Boundary05920 screenA156000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5888 screenA156000Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05920_05952 : List CellEndpoint := [
  ⟨3674005,3945898⟩,
  ⟨3673918,3945817⟩,
  ⟨3673832,3945736⟩,
  ⟨3673746,3945655⟩,
  ⟨3673659,3945575⟩,
  ⟨3673573,3945494⟩,
  ⟨3673486,3945413⟩,
  ⟨3673400,3945332⟩,
  ⟨3673314,3945251⟩,
  ⟨3673227,3945170⟩,
  ⟨3673141,3945089⟩,
  ⟨3673055,3945009⟩,
  ⟨3672968,3944928⟩,
  ⟨3672882,3944847⟩,
  ⟨3672796,3944766⟩,
  ⟨3672709,3944685⟩,
  ⟨3672623,3944605⟩,
  ⟨3672537,3944524⟩,
  ⟨3672451,3944443⟩,
  ⟨3672364,3944363⟩,
  ⟨3672278,3944282⟩,
  ⟨3672192,3944201⟩,
  ⟨3672106,3944120⟩,
  ⟨3672019,3944040⟩,
  ⟨3671933,3943959⟩,
  ⟨3671847,3943879⟩,
  ⟨3671761,3943798⟩,
  ⟨3671675,3943717⟩,
  ⟨3671589,3943637⟩,
  ⟨3671503,3943556⟩,
  ⟨3671416,3943476⟩,
  ⟨3671330,3943395⟩
]

theorem screenA156000Block05920_05952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05920 screenA156000Boundary05952 screenA156000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5920 screenA156000Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05952_05984 : List CellEndpoint := [
  ⟨3671244,3943314⟩,
  ⟨3671158,3943234⟩,
  ⟨3671072,3943153⟩,
  ⟨3670986,3943073⟩,
  ⟨3670900,3942992⟩,
  ⟨3670814,3942912⟩,
  ⟨3670728,3942831⟩,
  ⟨3670642,3942751⟩,
  ⟨3670556,3942670⟩,
  ⟨3670470,3942590⟩,
  ⟨3670384,3942509⟩,
  ⟨3670298,3942429⟩,
  ⟨3670212,3942349⟩,
  ⟨3670126,3942268⟩,
  ⟨3670041,3942188⟩,
  ⟨3669955,3942107⟩,
  ⟨3669869,3942027⟩,
  ⟨3669783,3941947⟩,
  ⟨3669697,3941866⟩,
  ⟨3669611,3941786⟩,
  ⟨3669525,3941706⟩,
  ⟨3669440,3941625⟩,
  ⟨3669354,3941545⟩,
  ⟨3669268,3941465⟩,
  ⟨3669182,3941385⟩,
  ⟨3669096,3941304⟩,
  ⟨3669011,3941224⟩,
  ⟨3668925,3941144⟩,
  ⟨3668839,3941064⟩,
  ⟨3668753,3940983⟩,
  ⟨3668668,3940903⟩,
  ⟨3668582,3940823⟩
]

theorem screenA156000Block05952_05984 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05952 screenA156000Boundary05984 screenA156000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5952 screenA156000Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05984_06016 : List CellEndpoint := [
  ⟨3668496,3940743⟩,
  ⟨3668411,3940663⟩,
  ⟨3668325,3940583⟩,
  ⟨3668239,3940502⟩,
  ⟨3668154,3940422⟩,
  ⟨3668068,3940342⟩,
  ⟨3667983,3940262⟩,
  ⟨3667897,3940182⟩,
  ⟨3667811,3940102⟩,
  ⟨3667726,3940022⟩,
  ⟨3667640,3939942⟩,
  ⟨3667555,3939862⟩,
  ⟨3667469,3939782⟩,
  ⟨3667384,3939702⟩,
  ⟨3667298,3939622⟩,
  ⟨3667213,3939542⟩,
  ⟨3667127,3939462⟩,
  ⟨3667042,3939382⟩,
  ⟨3666956,3939302⟩,
  ⟨3666871,3939222⟩,
  ⟨3666785,3939142⟩,
  ⟨3666700,3939062⟩,
  ⟨3666615,3938982⟩,
  ⟨3666529,3938902⟩,
  ⟨3666444,3938822⟩,
  ⟨3666358,3938742⟩,
  ⟨3666273,3938663⟩,
  ⟨3666188,3938583⟩,
  ⟨3666102,3938503⟩,
  ⟨3666017,3938423⟩,
  ⟨3665932,3938343⟩,
  ⟨3665846,3938263⟩
]

theorem screenA156000Block05984_06016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05984 screenA156000Boundary06016 screenA156000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5984 screenA156000Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06016_06048 : List CellEndpoint := [
  ⟨3665761,3938184⟩,
  ⟨3665676,3938104⟩,
  ⟨3665591,3938024⟩,
  ⟨3665505,3937944⟩,
  ⟨3665420,3937865⟩,
  ⟨3665335,3937785⟩,
  ⟨3665250,3937705⟩,
  ⟨3665165,3937625⟩,
  ⟨3665079,3937546⟩,
  ⟨3664994,3937466⟩,
  ⟨3664909,3937386⟩,
  ⟨3664824,3937307⟩,
  ⟨3664739,3937227⟩,
  ⟨3664654,3937147⟩,
  ⟨3664568,3937068⟩,
  ⟨3664483,3936988⟩,
  ⟨3664398,3936909⟩,
  ⟨3664313,3936829⟩,
  ⟨3664228,3936749⟩,
  ⟨3664143,3936670⟩,
  ⟨3664058,3936590⟩,
  ⟨3663973,3936511⟩,
  ⟨3663888,3936431⟩,
  ⟨3663803,3936352⟩,
  ⟨3663718,3936272⟩,
  ⟨3663633,3936193⟩,
  ⟨3663548,3936113⟩,
  ⟨3663463,3936034⟩,
  ⟨3663378,3935954⟩,
  ⟨3663293,3935875⟩,
  ⟨3663208,3935795⟩,
  ⟨3663123,3935716⟩
]

theorem screenA156000Block06016_06048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06016 screenA156000Boundary06048 screenA156000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6016 screenA156000Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06048_06080 : List CellEndpoint := [
  ⟨3663038,3935637⟩,
  ⟨3662954,3935557⟩,
  ⟨3662869,3935478⟩,
  ⟨3662784,3935398⟩,
  ⟨3662699,3935319⟩,
  ⟨3662614,3935240⟩,
  ⟨3662529,3935160⟩,
  ⟨3662445,3935081⟩,
  ⟨3662360,3935002⟩,
  ⟨3662275,3934922⟩,
  ⟨3662190,3934843⟩,
  ⟨3662105,3934764⟩,
  ⟨3662021,3934684⟩,
  ⟨3661936,3934605⟩,
  ⟨3661851,3934526⟩,
  ⟨3661766,3934447⟩,
  ⟨3661682,3934367⟩,
  ⟨3661597,3934288⟩,
  ⟨3661512,3934209⟩,
  ⟨3661428,3934130⟩,
  ⟨3661343,3934051⟩,
  ⟨3661258,3933972⟩,
  ⟨3661174,3933892⟩,
  ⟨3661089,3933813⟩,
  ⟨3661005,3933734⟩,
  ⟨3660920,3933655⟩,
  ⟨3660835,3933576⟩,
  ⟨3660751,3933497⟩,
  ⟨3660666,3933418⟩,
  ⟨3660582,3933339⟩,
  ⟨3660497,3933259⟩,
  ⟨3660413,3933180⟩
]

theorem screenA156000Block06048_06080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06048 screenA156000Boundary06080 screenA156000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6048 screenA156000Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06080_06112 : List CellEndpoint := [
  ⟨3660328,3933101⟩,
  ⟨3660244,3933022⟩,
  ⟨3660159,3932943⟩,
  ⟨3660075,3932864⟩,
  ⟨3659990,3932785⟩,
  ⟨3659906,3932706⟩,
  ⟨3659821,3932627⟩,
  ⟨3659737,3932548⟩,
  ⟨3659652,3932469⟩,
  ⟨3659568,3932391⟩,
  ⟨3659484,3932312⟩,
  ⟨3659399,3932233⟩,
  ⟨3659315,3932154⟩,
  ⟨3659231,3932075⟩,
  ⟨3659146,3931996⟩,
  ⟨3659062,3931917⟩,
  ⟨3658978,3931838⟩,
  ⟨3658893,3931759⟩,
  ⟨3658809,3931681⟩,
  ⟨3658725,3931602⟩,
  ⟨3658640,3931523⟩,
  ⟨3658556,3931444⟩,
  ⟨3658472,3931365⟩,
  ⟨3658388,3931287⟩,
  ⟨3658303,3931208⟩,
  ⟨3658219,3931129⟩,
  ⟨3658135,3931050⟩,
  ⟨3658051,3930972⟩,
  ⟨3657967,3930893⟩,
  ⟨3657882,3930814⟩,
  ⟨3657798,3930735⟩,
  ⟨3657714,3930657⟩
]

theorem screenA156000Block06080_06112 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06080 screenA156000Boundary06112 screenA156000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6080 screenA156000Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows06112_06144 : List CellEndpoint := [
  ⟨3657630,3930578⟩,
  ⟨3657546,3930499⟩,
  ⟨3657462,3930421⟩,
  ⟨3657378,3930342⟩,
  ⟨3657294,3930263⟩,
  ⟨3657209,3930185⟩,
  ⟨3657125,3930106⟩,
  ⟨3657041,3930028⟩,
  ⟨3656957,3929949⟩,
  ⟨3656873,3929871⟩,
  ⟨3656789,3929792⟩,
  ⟨3656705,3929713⟩,
  ⟨3656621,3929635⟩,
  ⟨3656537,3929556⟩,
  ⟨3656453,3929478⟩,
  ⟨3656369,3929399⟩,
  ⟨3656285,3929321⟩,
  ⟨3656201,3929242⟩,
  ⟨3656118,3929164⟩,
  ⟨3656034,3929085⟩,
  ⟨3655950,3929007⟩,
  ⟨3655866,3928929⟩,
  ⟨3655782,3928850⟩,
  ⟨3655698,3928772⟩,
  ⟨3655614,3928693⟩,
  ⟨3655530,3928615⟩,
  ⟨3655447,3928537⟩,
  ⟨3655363,3928458⟩,
  ⟨3655279,3928380⟩,
  ⟨3655195,3928301⟩,
  ⟨3655111,3928223⟩,
  ⟨3655028,3928145⟩
]

theorem screenA156000Block06112_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06112 screenA156000Boundary06144 screenA156000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 6112 screenA156000Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05632_05696 : List CellEndpoint := screenA156000Rows05632_05664++screenA156000Rows05664_05696
theorem screenA156000Block05632_05696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05632 screenA156000Boundary05696 screenA156000Rows05632_05696 :=
  screenA156000Block05632_05664.append screenA156000Block05664_05696

def screenA156000Rows05696_05760 : List CellEndpoint := screenA156000Rows05696_05728++screenA156000Rows05728_05760
theorem screenA156000Block05696_05760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05696 screenA156000Boundary05760 screenA156000Rows05696_05760 :=
  screenA156000Block05696_05728.append screenA156000Block05728_05760

def screenA156000Rows05632_05760 : List CellEndpoint := screenA156000Rows05632_05696++screenA156000Rows05696_05760
theorem screenA156000Block05632_05760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05632 screenA156000Boundary05760 screenA156000Rows05632_05760 :=
  screenA156000Block05632_05696.append screenA156000Block05696_05760

def screenA156000Rows05760_05824 : List CellEndpoint := screenA156000Rows05760_05792++screenA156000Rows05792_05824
theorem screenA156000Block05760_05824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05760 screenA156000Boundary05824 screenA156000Rows05760_05824 :=
  screenA156000Block05760_05792.append screenA156000Block05792_05824

def screenA156000Rows05824_05888 : List CellEndpoint := screenA156000Rows05824_05856++screenA156000Rows05856_05888
theorem screenA156000Block05824_05888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05824 screenA156000Boundary05888 screenA156000Rows05824_05888 :=
  screenA156000Block05824_05856.append screenA156000Block05856_05888

def screenA156000Rows05760_05888 : List CellEndpoint := screenA156000Rows05760_05824++screenA156000Rows05824_05888
theorem screenA156000Block05760_05888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05760 screenA156000Boundary05888 screenA156000Rows05760_05888 :=
  screenA156000Block05760_05824.append screenA156000Block05824_05888

def screenA156000Rows05632_05888 : List CellEndpoint := screenA156000Rows05632_05760++screenA156000Rows05760_05888
theorem screenA156000Block05632_05888 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05632 screenA156000Boundary05888 screenA156000Rows05632_05888 :=
  screenA156000Block05632_05760.append screenA156000Block05760_05888

def screenA156000Rows05888_05952 : List CellEndpoint := screenA156000Rows05888_05920++screenA156000Rows05920_05952
theorem screenA156000Block05888_05952 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05888 screenA156000Boundary05952 screenA156000Rows05888_05952 :=
  screenA156000Block05888_05920.append screenA156000Block05920_05952

def screenA156000Rows05952_06016 : List CellEndpoint := screenA156000Rows05952_05984++screenA156000Rows05984_06016
theorem screenA156000Block05952_06016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05952 screenA156000Boundary06016 screenA156000Rows05952_06016 :=
  screenA156000Block05952_05984.append screenA156000Block05984_06016

def screenA156000Rows05888_06016 : List CellEndpoint := screenA156000Rows05888_05952++screenA156000Rows05952_06016
theorem screenA156000Block05888_06016 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05888 screenA156000Boundary06016 screenA156000Rows05888_06016 :=
  screenA156000Block05888_05952.append screenA156000Block05952_06016

def screenA156000Rows06016_06080 : List CellEndpoint := screenA156000Rows06016_06048++screenA156000Rows06048_06080
theorem screenA156000Block06016_06080 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06016 screenA156000Boundary06080 screenA156000Rows06016_06080 :=
  screenA156000Block06016_06048.append screenA156000Block06048_06080

def screenA156000Rows06080_06144 : List CellEndpoint := screenA156000Rows06080_06112++screenA156000Rows06112_06144
theorem screenA156000Block06080_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06080 screenA156000Boundary06144 screenA156000Rows06080_06144 :=
  screenA156000Block06080_06112.append screenA156000Block06112_06144

def screenA156000Rows06016_06144 : List CellEndpoint := screenA156000Rows06016_06080++screenA156000Rows06080_06144
theorem screenA156000Block06016_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06016 screenA156000Boundary06144 screenA156000Rows06016_06144 :=
  screenA156000Block06016_06080.append screenA156000Block06080_06144

def screenA156000Rows05888_06144 : List CellEndpoint := screenA156000Rows05888_06016++screenA156000Rows06016_06144
theorem screenA156000Block05888_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05888 screenA156000Boundary06144 screenA156000Rows05888_06144 :=
  screenA156000Block05888_06016.append screenA156000Block06016_06144

def screenA156000Rows05632_06144 : List CellEndpoint := screenA156000Rows05632_05888++screenA156000Rows05888_06144
theorem screenA156000Block05632_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05632 screenA156000Boundary06144 screenA156000Rows05632_06144 :=
  screenA156000Block05632_05888.append screenA156000Block05888_06144

end V8.RealModel.ScreenGrid
