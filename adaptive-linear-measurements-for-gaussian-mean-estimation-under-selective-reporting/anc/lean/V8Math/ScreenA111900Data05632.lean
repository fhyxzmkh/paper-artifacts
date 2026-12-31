import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows05632_05664 : List CellEndpoint := [
  ⟨3606993,3883029⟩,
  ⟨3606901,3882942⟩,
  ⟨3606808,3882856⟩,
  ⟨3606716,3882770⟩,
  ⟨3606624,3882684⟩,
  ⟨3606532,3882597⟩,
  ⟨3606439,3882511⟩,
  ⟨3606347,3882425⟩,
  ⟨3606255,3882339⟩,
  ⟨3606163,3882252⟩,
  ⟨3606071,3882166⟩,
  ⟨3605978,3882080⟩,
  ⟨3605886,3881994⟩,
  ⟨3605794,3881908⟩,
  ⟨3605702,3881822⟩,
  ⟨3605610,3881736⟩,
  ⟨3605518,3881649⟩,
  ⟨3605426,3881563⟩,
  ⟨3605334,3881477⟩,
  ⟨3605242,3881391⟩,
  ⟨3605150,3881305⟩,
  ⟨3605057,3881219⟩,
  ⟨3604965,3881133⟩,
  ⟨3604873,3881047⟩,
  ⟨3604781,3880961⟩,
  ⟨3604689,3880875⟩,
  ⟨3604598,3880789⟩,
  ⟨3604506,3880703⟩,
  ⟨3604414,3880617⟩,
  ⟨3604322,3880531⟩,
  ⟨3604230,3880445⟩,
  ⟨3604138,3880360⟩
]

theorem screenA111900Block05632_05664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05632 screenA111900Boundary05664 screenA111900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5632 screenA111900Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05664_05696 : List CellEndpoint := [
  ⟨3604046,3880274⟩,
  ⟨3603954,3880188⟩,
  ⟨3603862,3880102⟩,
  ⟨3603771,3880016⟩,
  ⟨3603679,3879930⟩,
  ⟨3603587,3879844⟩,
  ⟨3603495,3879759⟩,
  ⟨3603403,3879673⟩,
  ⟨3603312,3879587⟩,
  ⟨3603220,3879501⟩,
  ⟨3603128,3879415⟩,
  ⟨3603036,3879330⟩,
  ⟨3602945,3879244⟩,
  ⟨3602853,3879158⟩,
  ⟨3602761,3879073⟩,
  ⟨3602670,3878987⟩,
  ⟨3602578,3878901⟩,
  ⟨3602486,3878816⟩,
  ⟨3602395,3878730⟩,
  ⟨3602303,3878644⟩,
  ⟨3602211,3878559⟩,
  ⟨3602120,3878473⟩,
  ⟨3602028,3878387⟩,
  ⟨3601937,3878302⟩,
  ⟨3601845,3878216⟩,
  ⟨3601754,3878131⟩,
  ⟨3601662,3878045⟩,
  ⟨3601571,3877960⟩,
  ⟨3601479,3877874⟩,
  ⟨3601388,3877789⟩,
  ⟨3601296,3877703⟩,
  ⟨3601205,3877618⟩
]

theorem screenA111900Block05664_05696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05664 screenA111900Boundary05696 screenA111900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5664 screenA111900Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05696_05728 : List CellEndpoint := [
  ⟨3601113,3877532⟩,
  ⟨3601022,3877447⟩,
  ⟨3600931,3877361⟩,
  ⟨3600839,3877276⟩,
  ⟨3600748,3877191⟩,
  ⟨3600656,3877105⟩,
  ⟨3600565,3877020⟩,
  ⟨3600474,3876934⟩,
  ⟨3600382,3876849⟩,
  ⟨3600291,3876764⟩,
  ⟨3600200,3876678⟩,
  ⟨3600109,3876593⟩,
  ⟨3600017,3876508⟩,
  ⟨3599926,3876423⟩,
  ⟨3599835,3876337⟩,
  ⟨3599744,3876252⟩,
  ⟨3599652,3876167⟩,
  ⟨3599561,3876082⟩,
  ⟨3599470,3875996⟩,
  ⟨3599379,3875911⟩,
  ⟨3599288,3875826⟩,
  ⟨3599196,3875741⟩,
  ⟨3599105,3875656⟩,
  ⟨3599014,3875570⟩,
  ⟨3598923,3875485⟩,
  ⟨3598832,3875400⟩,
  ⟨3598741,3875315⟩,
  ⟨3598650,3875230⟩,
  ⟨3598559,3875145⟩,
  ⟨3598468,3875060⟩,
  ⟨3598377,3874975⟩,
  ⟨3598286,3874890⟩
]

theorem screenA111900Block05696_05728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05696 screenA111900Boundary05728 screenA111900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5696 screenA111900Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05728_05760 : List CellEndpoint := [
  ⟨3598195,3874805⟩,
  ⟨3598104,3874720⟩,
  ⟨3598013,3874635⟩,
  ⟨3597922,3874550⟩,
  ⟨3597831,3874465⟩,
  ⟨3597740,3874380⟩,
  ⟨3597649,3874295⟩,
  ⟨3597558,3874210⟩,
  ⟨3597467,3874125⟩,
  ⟨3597376,3874040⟩,
  ⟨3597286,3873955⟩,
  ⟨3597195,3873870⟩,
  ⟨3597104,3873785⟩,
  ⟨3597013,3873700⟩,
  ⟨3596922,3873615⟩,
  ⟨3596832,3873531⟩,
  ⟨3596741,3873446⟩,
  ⟨3596650,3873361⟩,
  ⟨3596559,3873276⟩,
  ⟨3596468,3873191⟩,
  ⟨3596378,3873107⟩,
  ⟨3596287,3873022⟩,
  ⟨3596196,3872937⟩,
  ⟨3596106,3872852⟩,
  ⟨3596015,3872768⟩,
  ⟨3595924,3872683⟩,
  ⟨3595834,3872598⟩,
  ⟨3595743,3872514⟩,
  ⟨3595653,3872429⟩,
  ⟨3595562,3872344⟩,
  ⟨3595471,3872260⟩,
  ⟨3595381,3872175⟩
]

theorem screenA111900Block05728_05760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05728 screenA111900Boundary05760 screenA111900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5728 screenA111900Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05760_05792 : List CellEndpoint := [
  ⟨3595290,3872090⟩,
  ⟨3595200,3872006⟩,
  ⟨3595109,3871921⟩,
  ⟨3595019,3871837⟩,
  ⟨3594928,3871752⟩,
  ⟨3594838,3871668⟩,
  ⟨3594747,3871583⟩,
  ⟨3594657,3871498⟩,
  ⟨3594566,3871414⟩,
  ⟨3594476,3871329⟩,
  ⟨3594385,3871245⟩,
  ⟨3594295,3871160⟩,
  ⟨3594205,3871076⟩,
  ⟨3594114,3870992⟩,
  ⟨3594024,3870907⟩,
  ⟨3593934,3870823⟩,
  ⟨3593843,3870738⟩,
  ⟨3593753,3870654⟩,
  ⟨3593663,3870570⟩,
  ⟨3593572,3870485⟩,
  ⟨3593482,3870401⟩,
  ⟨3593392,3870316⟩,
  ⟨3593301,3870232⟩,
  ⟨3593211,3870148⟩,
  ⟨3593121,3870064⟩,
  ⟨3593031,3869979⟩,
  ⟨3592940,3869895⟩,
  ⟨3592850,3869811⟩,
  ⟨3592760,3869726⟩,
  ⟨3592670,3869642⟩,
  ⟨3592580,3869558⟩,
  ⟨3592490,3869474⟩
]

theorem screenA111900Block05760_05792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05760 screenA111900Boundary05792 screenA111900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5760 screenA111900Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05792_05824 : List CellEndpoint := [
  ⟨3592400,3869390⟩,
  ⟨3592309,3869305⟩,
  ⟨3592219,3869221⟩,
  ⟨3592129,3869137⟩,
  ⟨3592039,3869053⟩,
  ⟨3591949,3868969⟩,
  ⟨3591859,3868885⟩,
  ⟨3591769,3868800⟩,
  ⟨3591679,3868716⟩,
  ⟨3591589,3868632⟩,
  ⟨3591499,3868548⟩,
  ⟨3591409,3868464⟩,
  ⟨3591319,3868380⟩,
  ⟨3591229,3868296⟩,
  ⟨3591139,3868212⟩,
  ⟨3591049,3868128⟩,
  ⟨3590959,3868044⟩,
  ⟨3590869,3867960⟩,
  ⟨3590780,3867876⟩,
  ⟨3590690,3867792⟩,
  ⟨3590600,3867708⟩,
  ⟨3590510,3867624⟩,
  ⟨3590420,3867540⟩,
  ⟨3590330,3867456⟩,
  ⟨3590240,3867373⟩,
  ⟨3590151,3867289⟩,
  ⟨3590061,3867205⟩,
  ⟨3589971,3867121⟩,
  ⟨3589881,3867037⟩,
  ⟨3589792,3866953⟩,
  ⟨3589702,3866869⟩,
  ⟨3589612,3866786⟩
]

theorem screenA111900Block05792_05824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05792 screenA111900Boundary05824 screenA111900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5792 screenA111900Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05824_05856 : List CellEndpoint := [
  ⟨3589522,3866702⟩,
  ⟨3589433,3866618⟩,
  ⟨3589343,3866534⟩,
  ⟨3589253,3866451⟩,
  ⟨3589164,3866367⟩,
  ⟨3589074,3866283⟩,
  ⟨3588985,3866199⟩,
  ⟨3588895,3866116⟩,
  ⟨3588805,3866032⟩,
  ⟨3588716,3865948⟩,
  ⟨3588626,3865865⟩,
  ⟨3588537,3865781⟩,
  ⟨3588447,3865697⟩,
  ⟨3588358,3865614⟩,
  ⟨3588268,3865530⟩,
  ⟨3588178,3865447⟩,
  ⟨3588089,3865363⟩,
  ⟨3588000,3865279⟩,
  ⟨3587910,3865196⟩,
  ⟨3587821,3865112⟩,
  ⟨3587731,3865029⟩,
  ⟨3587642,3864945⟩,
  ⟨3587552,3864862⟩,
  ⟨3587463,3864778⟩,
  ⟨3587374,3864695⟩,
  ⟨3587284,3864611⟩,
  ⟨3587195,3864528⟩,
  ⟨3587105,3864444⟩,
  ⟨3587016,3864361⟩,
  ⟨3586927,3864277⟩,
  ⟨3586838,3864194⟩,
  ⟨3586748,3864111⟩
]

theorem screenA111900Block05824_05856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05824 screenA111900Boundary05856 screenA111900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5824 screenA111900Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05856_05888 : List CellEndpoint := [
  ⟨3586659,3864027⟩,
  ⟨3586570,3863944⟩,
  ⟨3586480,3863861⟩,
  ⟨3586391,3863777⟩,
  ⟨3586302,3863694⟩,
  ⟨3586213,3863611⟩,
  ⟨3586124,3863527⟩,
  ⟨3586034,3863444⟩,
  ⟨3585945,3863361⟩,
  ⟨3585856,3863277⟩,
  ⟨3585767,3863194⟩,
  ⟨3585678,3863111⟩,
  ⟨3585589,3863028⟩,
  ⟨3585500,3862944⟩,
  ⟨3585410,3862861⟩,
  ⟨3585321,3862778⟩,
  ⟨3585232,3862695⟩,
  ⟨3585143,3862612⟩,
  ⟨3585054,3862529⟩,
  ⟨3584965,3862445⟩,
  ⟨3584876,3862362⟩,
  ⟨3584787,3862279⟩,
  ⟨3584698,3862196⟩,
  ⟨3584609,3862113⟩,
  ⟨3584520,3862030⟩,
  ⟨3584431,3861947⟩,
  ⟨3584342,3861864⟩,
  ⟨3584253,3861781⟩,
  ⟨3584164,3861698⟩,
  ⟨3584076,3861615⟩,
  ⟨3583987,3861532⟩,
  ⟨3583898,3861449⟩
]

theorem screenA111900Block05856_05888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05856 screenA111900Boundary05888 screenA111900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5856 screenA111900Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05888_05920 : List CellEndpoint := [
  ⟨3583809,3861366⟩,
  ⟨3583720,3861283⟩,
  ⟨3583631,3861200⟩,
  ⟨3583542,3861117⟩,
  ⟨3583454,3861034⟩,
  ⟨3583365,3860951⟩,
  ⟨3583276,3860868⟩,
  ⟨3583187,3860785⟩,
  ⟨3583099,3860702⟩,
  ⟨3583010,3860619⟩,
  ⟨3582921,3860536⟩,
  ⟨3582832,3860454⟩,
  ⟨3582744,3860371⟩,
  ⟨3582655,3860288⟩,
  ⟨3582566,3860205⟩,
  ⟨3582478,3860122⟩,
  ⟨3582389,3860040⟩,
  ⟨3582300,3859957⟩,
  ⟨3582212,3859874⟩,
  ⟨3582123,3859791⟩,
  ⟨3582034,3859709⟩,
  ⟨3581946,3859626⟩,
  ⟨3581857,3859543⟩,
  ⟨3581769,3859460⟩,
  ⟨3581680,3859378⟩,
  ⟨3581592,3859295⟩,
  ⟨3581503,3859212⟩,
  ⟨3581415,3859130⟩,
  ⟨3581326,3859047⟩,
  ⟨3581238,3858965⟩,
  ⟨3581149,3858882⟩,
  ⟨3581061,3858799⟩
]

theorem screenA111900Block05888_05920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05888 screenA111900Boundary05920 screenA111900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5888 screenA111900Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05920_05952 : List CellEndpoint := [
  ⟨3580972,3858717⟩,
  ⟨3580884,3858634⟩,
  ⟨3580795,3858552⟩,
  ⟨3580707,3858469⟩,
  ⟨3580618,3858387⟩,
  ⟨3580530,3858304⟩,
  ⟨3580442,3858222⟩,
  ⟨3580353,3858139⟩,
  ⟨3580265,3858057⟩,
  ⟨3580177,3857974⟩,
  ⟨3580088,3857892⟩,
  ⟨3580000,3857809⟩,
  ⟨3579912,3857727⟩,
  ⟨3579823,3857644⟩,
  ⟨3579735,3857562⟩,
  ⟨3579647,3857479⟩,
  ⟨3579559,3857397⟩,
  ⟨3579470,3857315⟩,
  ⟨3579382,3857232⟩,
  ⟨3579294,3857150⟩,
  ⟨3579206,3857068⟩,
  ⟨3579118,3856985⟩,
  ⟨3579029,3856903⟩,
  ⟨3578941,3856821⟩,
  ⟨3578853,3856738⟩,
  ⟨3578765,3856656⟩,
  ⟨3578677,3856574⟩,
  ⟨3578589,3856492⟩,
  ⟨3578501,3856409⟩,
  ⟨3578413,3856327⟩,
  ⟨3578324,3856245⟩,
  ⟨3578236,3856163⟩
]

theorem screenA111900Block05920_05952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05920 screenA111900Boundary05952 screenA111900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5920 screenA111900Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05952_05984 : List CellEndpoint := [
  ⟨3578148,3856081⟩,
  ⟨3578060,3855998⟩,
  ⟨3577972,3855916⟩,
  ⟨3577884,3855834⟩,
  ⟨3577796,3855752⟩,
  ⟨3577708,3855670⟩,
  ⟨3577620,3855588⟩,
  ⟨3577532,3855506⟩,
  ⟨3577445,3855423⟩,
  ⟨3577357,3855341⟩,
  ⟨3577269,3855259⟩,
  ⟨3577181,3855177⟩,
  ⟨3577093,3855095⟩,
  ⟨3577005,3855013⟩,
  ⟨3576917,3854931⟩,
  ⟨3576829,3854849⟩,
  ⟨3576741,3854767⟩,
  ⟨3576654,3854685⟩,
  ⟨3576566,3854603⟩,
  ⟨3576478,3854521⟩,
  ⟨3576390,3854439⟩,
  ⟨3576302,3854357⟩,
  ⟨3576215,3854275⟩,
  ⟨3576127,3854194⟩,
  ⟨3576039,3854112⟩,
  ⟨3575951,3854030⟩,
  ⟨3575864,3853948⟩,
  ⟨3575776,3853866⟩,
  ⟨3575688,3853784⟩,
  ⟨3575601,3853702⟩,
  ⟨3575513,3853620⟩,
  ⟨3575425,3853539⟩
]

theorem screenA111900Block05952_05984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05952 screenA111900Boundary05984 screenA111900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5952 screenA111900Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05984_06016 : List CellEndpoint := [
  ⟨3575338,3853457⟩,
  ⟨3575250,3853375⟩,
  ⟨3575162,3853293⟩,
  ⟨3575075,3853212⟩,
  ⟨3574987,3853130⟩,
  ⟨3574900,3853048⟩,
  ⟨3574812,3852966⟩,
  ⟨3574725,3852885⟩,
  ⟨3574637,3852803⟩,
  ⟨3574550,3852721⟩,
  ⟨3574462,3852640⟩,
  ⟨3574375,3852558⟩,
  ⟨3574287,3852476⟩,
  ⟨3574200,3852395⟩,
  ⟨3574112,3852313⟩,
  ⟨3574025,3852231⟩,
  ⟨3573937,3852150⟩,
  ⟨3573850,3852068⟩,
  ⟨3573762,3851987⟩,
  ⟨3573675,3851905⟩,
  ⟨3573588,3851823⟩,
  ⟨3573500,3851742⟩,
  ⟨3573413,3851660⟩,
  ⟨3573325,3851579⟩,
  ⟨3573238,3851497⟩,
  ⟨3573151,3851416⟩,
  ⟨3573063,3851334⟩,
  ⟨3572976,3851253⟩,
  ⟨3572889,3851171⟩,
  ⟨3572802,3851090⟩,
  ⟨3572714,3851008⟩,
  ⟨3572627,3850927⟩
]

theorem screenA111900Block05984_06016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05984 screenA111900Boundary06016 screenA111900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 5984 screenA111900Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06016_06048 : List CellEndpoint := [
  ⟨3572540,3850846⟩,
  ⟨3572453,3850764⟩,
  ⟨3572365,3850683⟩,
  ⟨3572278,3850601⟩,
  ⟨3572191,3850520⟩,
  ⟨3572104,3850439⟩,
  ⟨3572017,3850357⟩,
  ⟨3571930,3850276⟩,
  ⟨3571842,3850195⟩,
  ⟨3571755,3850113⟩,
  ⟨3571668,3850032⟩,
  ⟨3571581,3849951⟩,
  ⟨3571494,3849870⟩,
  ⟨3571407,3849788⟩,
  ⟨3571320,3849707⟩,
  ⟨3571233,3849626⟩,
  ⟨3571146,3849545⟩,
  ⟨3571059,3849463⟩,
  ⟨3570972,3849382⟩,
  ⟨3570885,3849301⟩,
  ⟨3570798,3849220⟩,
  ⟨3570711,3849139⟩,
  ⟨3570624,3849057⟩,
  ⟨3570537,3848976⟩,
  ⟨3570450,3848895⟩,
  ⟨3570363,3848814⟩,
  ⟨3570276,3848733⟩,
  ⟨3570189,3848652⟩,
  ⟨3570102,3848571⟩,
  ⟨3570015,3848490⟩,
  ⟨3569928,3848409⟩,
  ⟨3569842,3848328⟩
]

theorem screenA111900Block06016_06048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06016 screenA111900Boundary06048 screenA111900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6016 screenA111900Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06048_06080 : List CellEndpoint := [
  ⟨3569755,3848247⟩,
  ⟨3569668,3848166⟩,
  ⟨3569581,3848085⟩,
  ⟨3569494,3848004⟩,
  ⟨3569407,3847923⟩,
  ⟨3569321,3847842⟩,
  ⟨3569234,3847761⟩,
  ⟨3569147,3847680⟩,
  ⟨3569060,3847599⟩,
  ⟨3568974,3847518⟩,
  ⟨3568887,3847437⟩,
  ⟨3568800,3847356⟩,
  ⟨3568714,3847275⟩,
  ⟨3568627,3847194⟩,
  ⟨3568540,3847113⟩,
  ⟨3568454,3847033⟩,
  ⟨3568367,3846952⟩,
  ⟨3568280,3846871⟩,
  ⟨3568194,3846790⟩,
  ⟨3568107,3846709⟩,
  ⟨3568020,3846628⟩,
  ⟨3567934,3846548⟩,
  ⟨3567847,3846467⟩,
  ⟨3567761,3846386⟩,
  ⟨3567674,3846305⟩,
  ⟨3567588,3846225⟩,
  ⟨3567501,3846144⟩,
  ⟨3567415,3846063⟩,
  ⟨3567328,3845982⟩,
  ⟨3567242,3845902⟩,
  ⟨3567155,3845821⟩,
  ⟨3567069,3845740⟩
]

theorem screenA111900Block06048_06080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06048 screenA111900Boundary06080 screenA111900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6048 screenA111900Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06080_06112 : List CellEndpoint := [
  ⟨3566982,3845660⟩,
  ⟨3566896,3845579⟩,
  ⟨3566809,3845498⟩,
  ⟨3566723,3845418⟩,
  ⟨3566636,3845337⟩,
  ⟨3566550,3845257⟩,
  ⟨3566464,3845176⟩,
  ⟨3566377,3845095⟩,
  ⟨3566291,3845015⟩,
  ⟨3566205,3844934⟩,
  ⟨3566118,3844854⟩,
  ⟨3566032,3844773⟩,
  ⟨3565946,3844693⟩,
  ⟨3565859,3844612⟩,
  ⟨3565773,3844532⟩,
  ⟨3565687,3844451⟩,
  ⟨3565601,3844371⟩,
  ⟨3565514,3844290⟩,
  ⟨3565428,3844210⟩,
  ⟨3565342,3844130⟩,
  ⟨3565256,3844049⟩,
  ⟨3565169,3843969⟩,
  ⟨3565083,3843888⟩,
  ⟨3564997,3843808⟩,
  ⟨3564911,3843728⟩,
  ⟨3564825,3843647⟩,
  ⟨3564739,3843567⟩,
  ⟨3564652,3843486⟩,
  ⟨3564566,3843406⟩,
  ⟨3564480,3843326⟩,
  ⟨3564394,3843246⟩,
  ⟨3564308,3843165⟩
]

theorem screenA111900Block06080_06112 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06080 screenA111900Boundary06112 screenA111900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6080 screenA111900Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06112_06144 : List CellEndpoint := [
  ⟨3564222,3843085⟩,
  ⟨3564136,3843005⟩,
  ⟨3564050,3842924⟩,
  ⟨3563964,3842844⟩,
  ⟨3563878,3842764⟩,
  ⟨3563792,3842684⟩,
  ⟨3563706,3842603⟩,
  ⟨3563620,3842523⟩,
  ⟨3563534,3842443⟩,
  ⟨3563448,3842363⟩,
  ⟨3563362,3842283⟩,
  ⟨3563276,3842203⟩,
  ⟨3563190,3842122⟩,
  ⟨3563104,3842042⟩,
  ⟨3563018,3841962⟩,
  ⟨3562932,3841882⟩,
  ⟨3562847,3841802⟩,
  ⟨3562761,3841722⟩,
  ⟨3562675,3841642⟩,
  ⟨3562589,3841562⟩,
  ⟨3562503,3841482⟩,
  ⟨3562417,3841402⟩,
  ⟨3562332,3841322⟩,
  ⟨3562246,3841242⟩,
  ⟨3562160,3841162⟩,
  ⟨3562074,3841082⟩,
  ⟨3561988,3841002⟩,
  ⟨3561903,3840922⟩,
  ⟨3561817,3840842⟩,
  ⟨3561731,3840762⟩,
  ⟨3561646,3840682⟩,
  ⟨3561560,3840602⟩
]

theorem screenA111900Block06112_06144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06112 screenA111900Boundary06144 screenA111900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6112 screenA111900Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows05632_05696 : List CellEndpoint := screenA111900Rows05632_05664++screenA111900Rows05664_05696
theorem screenA111900Block05632_05696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05632 screenA111900Boundary05696 screenA111900Rows05632_05696 :=
  screenA111900Block05632_05664.append screenA111900Block05664_05696

def screenA111900Rows05696_05760 : List CellEndpoint := screenA111900Rows05696_05728++screenA111900Rows05728_05760
theorem screenA111900Block05696_05760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05696 screenA111900Boundary05760 screenA111900Rows05696_05760 :=
  screenA111900Block05696_05728.append screenA111900Block05728_05760

def screenA111900Rows05632_05760 : List CellEndpoint := screenA111900Rows05632_05696++screenA111900Rows05696_05760
theorem screenA111900Block05632_05760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05632 screenA111900Boundary05760 screenA111900Rows05632_05760 :=
  screenA111900Block05632_05696.append screenA111900Block05696_05760

def screenA111900Rows05760_05824 : List CellEndpoint := screenA111900Rows05760_05792++screenA111900Rows05792_05824
theorem screenA111900Block05760_05824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05760 screenA111900Boundary05824 screenA111900Rows05760_05824 :=
  screenA111900Block05760_05792.append screenA111900Block05792_05824

def screenA111900Rows05824_05888 : List CellEndpoint := screenA111900Rows05824_05856++screenA111900Rows05856_05888
theorem screenA111900Block05824_05888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05824 screenA111900Boundary05888 screenA111900Rows05824_05888 :=
  screenA111900Block05824_05856.append screenA111900Block05856_05888

def screenA111900Rows05760_05888 : List CellEndpoint := screenA111900Rows05760_05824++screenA111900Rows05824_05888
theorem screenA111900Block05760_05888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05760 screenA111900Boundary05888 screenA111900Rows05760_05888 :=
  screenA111900Block05760_05824.append screenA111900Block05824_05888

def screenA111900Rows05632_05888 : List CellEndpoint := screenA111900Rows05632_05760++screenA111900Rows05760_05888
theorem screenA111900Block05632_05888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05632 screenA111900Boundary05888 screenA111900Rows05632_05888 :=
  screenA111900Block05632_05760.append screenA111900Block05760_05888

def screenA111900Rows05888_05952 : List CellEndpoint := screenA111900Rows05888_05920++screenA111900Rows05920_05952
theorem screenA111900Block05888_05952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05888 screenA111900Boundary05952 screenA111900Rows05888_05952 :=
  screenA111900Block05888_05920.append screenA111900Block05920_05952

def screenA111900Rows05952_06016 : List CellEndpoint := screenA111900Rows05952_05984++screenA111900Rows05984_06016
theorem screenA111900Block05952_06016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05952 screenA111900Boundary06016 screenA111900Rows05952_06016 :=
  screenA111900Block05952_05984.append screenA111900Block05984_06016

def screenA111900Rows05888_06016 : List CellEndpoint := screenA111900Rows05888_05952++screenA111900Rows05952_06016
theorem screenA111900Block05888_06016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05888 screenA111900Boundary06016 screenA111900Rows05888_06016 :=
  screenA111900Block05888_05952.append screenA111900Block05952_06016

def screenA111900Rows06016_06080 : List CellEndpoint := screenA111900Rows06016_06048++screenA111900Rows06048_06080
theorem screenA111900Block06016_06080 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06016 screenA111900Boundary06080 screenA111900Rows06016_06080 :=
  screenA111900Block06016_06048.append screenA111900Block06048_06080

def screenA111900Rows06080_06144 : List CellEndpoint := screenA111900Rows06080_06112++screenA111900Rows06112_06144
theorem screenA111900Block06080_06144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06080 screenA111900Boundary06144 screenA111900Rows06080_06144 :=
  screenA111900Block06080_06112.append screenA111900Block06112_06144

def screenA111900Rows06016_06144 : List CellEndpoint := screenA111900Rows06016_06080++screenA111900Rows06080_06144
theorem screenA111900Block06016_06144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06016 screenA111900Boundary06144 screenA111900Rows06016_06144 :=
  screenA111900Block06016_06080.append screenA111900Block06080_06144

def screenA111900Rows05888_06144 : List CellEndpoint := screenA111900Rows05888_06016++screenA111900Rows06016_06144
theorem screenA111900Block05888_06144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05888 screenA111900Boundary06144 screenA111900Rows05888_06144 :=
  screenA111900Block05888_06016.append screenA111900Block06016_06144

def screenA111900Rows05632_06144 : List CellEndpoint := screenA111900Rows05632_05888++screenA111900Rows05888_06144
theorem screenA111900Block05632_06144 : GridCertificateBlock screenA111900Parameters screenA111900Boundary05632 screenA111900Boundary06144 screenA111900Rows05632_06144 :=
  screenA111900Block05632_05888.append screenA111900Block05888_06144

end V8.RealModel.ScreenGrid
