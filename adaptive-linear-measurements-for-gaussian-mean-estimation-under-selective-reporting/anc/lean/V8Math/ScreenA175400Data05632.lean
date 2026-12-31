import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows05632_05664 : List CellEndpoint := [
  ⟨3729518,3997927⟩,
  ⟨3729429,3997843⟩,
  ⟨3729339,3997759⟩,
  ⟨3729249,3997675⟩,
  ⟨3729160,3997591⟩,
  ⟨3729070,3997507⟩,
  ⟨3728981,3997423⟩,
  ⟨3728891,3997339⟩,
  ⟨3728802,3997255⟩,
  ⟨3728712,3997171⟩,
  ⟨3728623,3997087⟩,
  ⟨3728534,3997003⟩,
  ⟨3728444,3996919⟩,
  ⟨3728355,3996835⟩,
  ⟨3728265,3996751⟩,
  ⟨3728176,3996667⟩,
  ⟨3728087,3996583⟩,
  ⟨3727997,3996499⟩,
  ⟨3727908,3996416⟩,
  ⟨3727819,3996332⟩,
  ⟨3727729,3996248⟩,
  ⟨3727640,3996164⟩,
  ⟨3727551,3996080⟩,
  ⟨3727461,3995997⟩,
  ⟨3727372,3995913⟩,
  ⟨3727283,3995829⟩,
  ⟨3727194,3995745⟩,
  ⟨3727104,3995662⟩,
  ⟨3727015,3995578⟩,
  ⟨3726926,3995494⟩,
  ⟨3726837,3995410⟩,
  ⟨3726748,3995327⟩
]

theorem screenA175400Block05632_05664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05632 screenA175400Boundary05664 screenA175400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5632 screenA175400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05664_05696 : List CellEndpoint := [
  ⟨3726658,3995243⟩,
  ⟨3726569,3995160⟩,
  ⟨3726480,3995076⟩,
  ⟨3726391,3994992⟩,
  ⟨3726302,3994909⟩,
  ⟨3726213,3994825⟩,
  ⟨3726124,3994741⟩,
  ⟨3726035,3994658⟩,
  ⟨3725946,3994574⟩,
  ⟨3725857,3994491⟩,
  ⟨3725768,3994407⟩,
  ⟨3725679,3994324⟩,
  ⟨3725590,3994240⟩,
  ⟨3725501,3994157⟩,
  ⟨3725412,3994073⟩,
  ⟨3725323,3993990⟩,
  ⟨3725234,3993906⟩,
  ⟨3725145,3993823⟩,
  ⟨3725056,3993740⟩,
  ⟨3724967,3993656⟩,
  ⟨3724878,3993573⟩,
  ⟨3724789,3993489⟩,
  ⟨3724701,3993406⟩,
  ⟨3724612,3993323⟩,
  ⟨3724523,3993239⟩,
  ⟨3724434,3993156⟩,
  ⟨3724345,3993073⟩,
  ⟨3724257,3992989⟩,
  ⟨3724168,3992906⟩,
  ⟨3724079,3992823⟩,
  ⟨3723990,3992739⟩,
  ⟨3723902,3992656⟩
]

theorem screenA175400Block05664_05696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05664 screenA175400Boundary05696 screenA175400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5664 screenA175400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05696_05728 : List CellEndpoint := [
  ⟨3723813,3992573⟩,
  ⟨3723724,3992490⟩,
  ⟨3723635,3992407⟩,
  ⟨3723547,3992323⟩,
  ⟨3723458,3992240⟩,
  ⟨3723370,3992157⟩,
  ⟨3723281,3992074⟩,
  ⟨3723192,3991991⟩,
  ⟨3723104,3991908⟩,
  ⟨3723015,3991824⟩,
  ⟨3722926,3991741⟩,
  ⟨3722838,3991658⟩,
  ⟨3722749,3991575⟩,
  ⟨3722661,3991492⟩,
  ⟨3722572,3991409⟩,
  ⟨3722484,3991326⟩,
  ⟨3722395,3991243⟩,
  ⟨3722307,3991160⟩,
  ⟨3722218,3991077⟩,
  ⟨3722130,3990994⟩,
  ⟨3722041,3990911⟩,
  ⟨3721953,3990828⟩,
  ⟨3721865,3990745⟩,
  ⟨3721776,3990662⟩,
  ⟨3721688,3990579⟩,
  ⟨3721599,3990496⟩,
  ⟨3721511,3990413⟩,
  ⟨3721423,3990330⟩,
  ⟨3721334,3990248⟩,
  ⟨3721246,3990165⟩,
  ⟨3721158,3990082⟩,
  ⟨3721069,3989999⟩
]

theorem screenA175400Block05696_05728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05696 screenA175400Boundary05728 screenA175400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5696 screenA175400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05728_05760 : List CellEndpoint := [
  ⟨3720981,3989916⟩,
  ⟨3720893,3989833⟩,
  ⟨3720805,3989751⟩,
  ⟨3720716,3989668⟩,
  ⟨3720628,3989585⟩,
  ⟨3720540,3989502⟩,
  ⟨3720452,3989419⟩,
  ⟨3720364,3989337⟩,
  ⟨3720275,3989254⟩,
  ⟨3720187,3989171⟩,
  ⟨3720099,3989089⟩,
  ⟨3720011,3989006⟩,
  ⟨3719923,3988923⟩,
  ⟨3719835,3988841⟩,
  ⟨3719747,3988758⟩,
  ⟨3719659,3988675⟩,
  ⟨3719570,3988593⟩,
  ⟨3719482,3988510⟩,
  ⟨3719394,3988427⟩,
  ⟨3719306,3988345⟩,
  ⟨3719218,3988262⟩,
  ⟨3719130,3988180⟩,
  ⟨3719042,3988097⟩,
  ⟨3718954,3988015⟩,
  ⟨3718866,3987932⟩,
  ⟨3718778,3987850⟩,
  ⟨3718690,3987767⟩,
  ⟨3718603,3987685⟩,
  ⟨3718515,3987602⟩,
  ⟨3718427,3987520⟩,
  ⟨3718339,3987437⟩,
  ⟨3718251,3987355⟩
]

theorem screenA175400Block05728_05760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05728 screenA175400Boundary05760 screenA175400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5728 screenA175400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05760_05792 : List CellEndpoint := [
  ⟨3718163,3987273⟩,
  ⟨3718075,3987190⟩,
  ⟨3717987,3987108⟩,
  ⟨3717900,3987025⟩,
  ⟨3717812,3986943⟩,
  ⟨3717724,3986861⟩,
  ⟨3717636,3986778⟩,
  ⟨3717549,3986696⟩,
  ⟨3717461,3986614⟩,
  ⟨3717373,3986531⟩,
  ⟨3717285,3986449⟩,
  ⟨3717198,3986367⟩,
  ⟨3717110,3986285⟩,
  ⟨3717022,3986202⟩,
  ⟨3716935,3986120⟩,
  ⟨3716847,3986038⟩,
  ⟨3716759,3985956⟩,
  ⟨3716672,3985873⟩,
  ⟨3716584,3985791⟩,
  ⟨3716496,3985709⟩,
  ⟨3716409,3985627⟩,
  ⟨3716321,3985545⟩,
  ⟨3716234,3985463⟩,
  ⟨3716146,3985381⟩,
  ⟨3716059,3985298⟩,
  ⟨3715971,3985216⟩,
  ⟨3715884,3985134⟩,
  ⟨3715796,3985052⟩,
  ⟨3715709,3984970⟩,
  ⟨3715621,3984888⟩,
  ⟨3715534,3984806⟩,
  ⟨3715446,3984724⟩
]

theorem screenA175400Block05760_05792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05760 screenA175400Boundary05792 screenA175400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5760 screenA175400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05792_05824 : List CellEndpoint := [
  ⟨3715359,3984642⟩,
  ⟨3715271,3984560⟩,
  ⟨3715184,3984478⟩,
  ⟨3715097,3984396⟩,
  ⟨3715009,3984314⟩,
  ⟨3714922,3984232⟩,
  ⟨3714834,3984150⟩,
  ⟨3714747,3984068⟩,
  ⟨3714660,3983986⟩,
  ⟨3714572,3983905⟩,
  ⟨3714485,3983823⟩,
  ⟨3714398,3983741⟩,
  ⟨3714311,3983659⟩,
  ⟨3714223,3983577⟩,
  ⟨3714136,3983495⟩,
  ⟨3714049,3983413⟩,
  ⟨3713962,3983332⟩,
  ⟨3713874,3983250⟩,
  ⟨3713787,3983168⟩,
  ⟨3713700,3983086⟩,
  ⟨3713613,3983005⟩,
  ⟨3713526,3982923⟩,
  ⟨3713439,3982841⟩,
  ⟨3713351,3982759⟩,
  ⟨3713264,3982678⟩,
  ⟨3713177,3982596⟩,
  ⟨3713090,3982514⟩,
  ⟨3713003,3982433⟩,
  ⟨3712916,3982351⟩,
  ⟨3712829,3982269⟩,
  ⟨3712742,3982188⟩,
  ⟨3712655,3982106⟩
]

theorem screenA175400Block05792_05824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05792 screenA175400Boundary05824 screenA175400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5792 screenA175400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05824_05856 : List CellEndpoint := [
  ⟨3712568,3982024⟩,
  ⟨3712481,3981943⟩,
  ⟨3712394,3981861⟩,
  ⟨3712307,3981780⟩,
  ⟨3712220,3981698⟩,
  ⟨3712133,3981617⟩,
  ⟨3712046,3981535⟩,
  ⟨3711959,3981454⟩,
  ⟨3711872,3981372⟩,
  ⟨3711785,3981291⟩,
  ⟨3711698,3981209⟩,
  ⟨3711611,3981128⟩,
  ⟨3711525,3981046⟩,
  ⟨3711438,3980965⟩,
  ⟨3711351,3980883⟩,
  ⟨3711264,3980802⟩,
  ⟨3711177,3980720⟩,
  ⟨3711091,3980639⟩,
  ⟨3711004,3980558⟩,
  ⟨3710917,3980476⟩,
  ⟨3710830,3980395⟩,
  ⟨3710743,3980314⟩,
  ⟨3710657,3980232⟩,
  ⟨3710570,3980151⟩,
  ⟨3710483,3980070⟩,
  ⟨3710397,3979988⟩,
  ⟨3710310,3979907⟩,
  ⟨3710223,3979826⟩,
  ⟨3710137,3979745⟩,
  ⟨3710050,3979663⟩,
  ⟨3709963,3979582⟩,
  ⟨3709877,3979501⟩
]

theorem screenA175400Block05824_05856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05824 screenA175400Boundary05856 screenA175400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5824 screenA175400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05856_05888 : List CellEndpoint := [
  ⟨3709790,3979420⟩,
  ⟨3709704,3979338⟩,
  ⟨3709617,3979257⟩,
  ⟨3709530,3979176⟩,
  ⟨3709444,3979095⟩,
  ⟨3709357,3979014⟩,
  ⟨3709271,3978933⟩,
  ⟨3709184,3978852⟩,
  ⟨3709098,3978770⟩,
  ⟨3709011,3978689⟩,
  ⟨3708925,3978608⟩,
  ⟨3708838,3978527⟩,
  ⟨3708752,3978446⟩,
  ⟨3708665,3978365⟩,
  ⟨3708579,3978284⟩,
  ⟨3708493,3978203⟩,
  ⟨3708406,3978122⟩,
  ⟨3708320,3978041⟩,
  ⟨3708233,3977960⟩,
  ⟨3708147,3977879⟩,
  ⟨3708061,3977798⟩,
  ⟨3707974,3977717⟩,
  ⟨3707888,3977636⟩,
  ⟨3707802,3977555⟩,
  ⟨3707716,3977474⟩,
  ⟨3707629,3977393⟩,
  ⟨3707543,3977313⟩,
  ⟨3707457,3977232⟩,
  ⟨3707370,3977151⟩,
  ⟨3707284,3977070⟩,
  ⟨3707198,3976989⟩,
  ⟨3707112,3976908⟩
]

theorem screenA175400Block05856_05888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05856 screenA175400Boundary05888 screenA175400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5856 screenA175400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05888_05920 : List CellEndpoint := [
  ⟨3707026,3976828⟩,
  ⟨3706939,3976747⟩,
  ⟨3706853,3976666⟩,
  ⟨3706767,3976585⟩,
  ⟨3706681,3976504⟩,
  ⟨3706595,3976424⟩,
  ⟨3706509,3976343⟩,
  ⟨3706423,3976262⟩,
  ⟨3706336,3976181⟩,
  ⟨3706250,3976101⟩,
  ⟨3706164,3976020⟩,
  ⟨3706078,3975939⟩,
  ⟨3705992,3975859⟩,
  ⟨3705906,3975778⟩,
  ⟨3705820,3975697⟩,
  ⟨3705734,3975617⟩,
  ⟨3705648,3975536⟩,
  ⟨3705562,3975456⟩,
  ⟨3705476,3975375⟩,
  ⟨3705390,3975294⟩,
  ⟨3705304,3975214⟩,
  ⟨3705218,3975133⟩,
  ⟨3705133,3975053⟩,
  ⟨3705047,3974972⟩,
  ⟨3704961,3974892⟩,
  ⟨3704875,3974811⟩,
  ⟨3704789,3974731⟩,
  ⟨3704703,3974650⟩,
  ⟨3704617,3974570⟩,
  ⟨3704531,3974489⟩,
  ⟨3704446,3974409⟩,
  ⟨3704360,3974328⟩
]

theorem screenA175400Block05888_05920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05888 screenA175400Boundary05920 screenA175400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5888 screenA175400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05920_05952 : List CellEndpoint := [
  ⟨3704274,3974248⟩,
  ⟨3704188,3974168⟩,
  ⟨3704103,3974087⟩,
  ⟨3704017,3974007⟩,
  ⟨3703931,3973926⟩,
  ⟨3703845,3973846⟩,
  ⟨3703760,3973766⟩,
  ⟨3703674,3973685⟩,
  ⟨3703588,3973605⟩,
  ⟨3703503,3973525⟩,
  ⟨3703417,3973444⟩,
  ⟨3703331,3973364⟩,
  ⟨3703246,3973284⟩,
  ⟨3703160,3973204⟩,
  ⟨3703074,3973123⟩,
  ⟨3702989,3973043⟩,
  ⟨3702903,3972963⟩,
  ⟨3702818,3972883⟩,
  ⟨3702732,3972802⟩,
  ⟨3702646,3972722⟩,
  ⟨3702561,3972642⟩,
  ⟨3702475,3972562⟩,
  ⟨3702390,3972482⟩,
  ⟨3702304,3972402⟩,
  ⟨3702219,3972321⟩,
  ⟨3702133,3972241⟩,
  ⟨3702048,3972161⟩,
  ⟨3701963,3972081⟩,
  ⟨3701877,3972001⟩,
  ⟨3701792,3971921⟩,
  ⟨3701706,3971841⟩,
  ⟨3701621,3971761⟩
]

theorem screenA175400Block05920_05952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05920 screenA175400Boundary05952 screenA175400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5920 screenA175400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05952_05984 : List CellEndpoint := [
  ⟨3701535,3971681⟩,
  ⟨3701450,3971601⟩,
  ⟨3701365,3971521⟩,
  ⟨3701279,3971441⟩,
  ⟨3701194,3971361⟩,
  ⟨3701109,3971281⟩,
  ⟨3701023,3971201⟩,
  ⟨3700938,3971121⟩,
  ⟨3700853,3971041⟩,
  ⟨3700768,3970961⟩,
  ⟨3700682,3970881⟩,
  ⟨3700597,3970801⟩,
  ⟨3700512,3970721⟩,
  ⟨3700427,3970641⟩,
  ⟨3700341,3970562⟩,
  ⟨3700256,3970482⟩,
  ⟨3700171,3970402⟩,
  ⟨3700086,3970322⟩,
  ⟨3700001,3970242⟩,
  ⟨3699915,3970162⟩,
  ⟨3699830,3970083⟩,
  ⟨3699745,3970003⟩,
  ⟨3699660,3969923⟩,
  ⟨3699575,3969843⟩,
  ⟨3699490,3969763⟩,
  ⟨3699405,3969684⟩,
  ⟨3699320,3969604⟩,
  ⟨3699235,3969524⟩,
  ⟨3699150,3969445⟩,
  ⟨3699065,3969365⟩,
  ⟨3698980,3969285⟩,
  ⟨3698895,3969206⟩
]

theorem screenA175400Block05952_05984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05952 screenA175400Boundary05984 screenA175400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5952 screenA175400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05984_06016 : List CellEndpoint := [
  ⟨3698810,3969126⟩,
  ⟨3698725,3969046⟩,
  ⟨3698640,3968967⟩,
  ⟨3698555,3968887⟩,
  ⟨3698470,3968807⟩,
  ⟨3698385,3968728⟩,
  ⟨3698300,3968648⟩,
  ⟨3698215,3968569⟩,
  ⟨3698130,3968489⟩,
  ⟨3698045,3968410⟩,
  ⟨3697960,3968330⟩,
  ⟨3697875,3968250⟩,
  ⟨3697791,3968171⟩,
  ⟨3697706,3968091⟩,
  ⟨3697621,3968012⟩,
  ⟨3697536,3967932⟩,
  ⟨3697451,3967853⟩,
  ⟨3697367,3967774⟩,
  ⟨3697282,3967694⟩,
  ⟨3697197,3967615⟩,
  ⟨3697112,3967535⟩,
  ⟨3697028,3967456⟩,
  ⟨3696943,3967376⟩,
  ⟨3696858,3967297⟩,
  ⟨3696773,3967218⟩,
  ⟨3696689,3967138⟩,
  ⟨3696604,3967059⟩,
  ⟨3696519,3966980⟩,
  ⟨3696435,3966900⟩,
  ⟨3696350,3966821⟩,
  ⟨3696265,3966742⟩,
  ⟨3696181,3966662⟩
]

theorem screenA175400Block05984_06016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05984 screenA175400Boundary06016 screenA175400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 5984 screenA175400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06016_06048 : List CellEndpoint := [
  ⟨3696096,3966583⟩,
  ⟨3696012,3966504⟩,
  ⟨3695927,3966425⟩,
  ⟨3695843,3966345⟩,
  ⟨3695758,3966266⟩,
  ⟨3695673,3966187⟩,
  ⟨3695589,3966108⟩,
  ⟨3695504,3966029⟩,
  ⟨3695420,3965949⟩,
  ⟨3695335,3965870⟩,
  ⟨3695251,3965791⟩,
  ⟨3695166,3965712⟩,
  ⟨3695082,3965633⟩,
  ⟨3694998,3965554⟩,
  ⟨3694913,3965474⟩,
  ⟨3694829,3965395⟩,
  ⟨3694744,3965316⟩,
  ⟨3694660,3965237⟩,
  ⟨3694576,3965158⟩,
  ⟨3694491,3965079⟩,
  ⟨3694407,3965000⟩,
  ⟨3694322,3964921⟩,
  ⟨3694238,3964842⟩,
  ⟨3694154,3964763⟩,
  ⟨3694070,3964684⟩,
  ⟨3693985,3964605⟩,
  ⟨3693901,3964526⟩,
  ⟨3693817,3964447⟩,
  ⟨3693732,3964368⟩,
  ⟨3693648,3964289⟩,
  ⟨3693564,3964210⟩,
  ⟨3693480,3964131⟩
]

theorem screenA175400Block06016_06048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06016 screenA175400Boundary06048 screenA175400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6016 screenA175400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06048_06080 : List CellEndpoint := [
  ⟨3693395,3964052⟩,
  ⟨3693311,3963974⟩,
  ⟨3693227,3963895⟩,
  ⟨3693143,3963816⟩,
  ⟨3693059,3963737⟩,
  ⟨3692975,3963658⟩,
  ⟨3692890,3963579⟩,
  ⟨3692806,3963500⟩,
  ⟨3692722,3963422⟩,
  ⟨3692638,3963343⟩,
  ⟨3692554,3963264⟩,
  ⟨3692470,3963185⟩,
  ⟨3692386,3963107⟩,
  ⟨3692302,3963028⟩,
  ⟨3692218,3962949⟩,
  ⟨3692134,3962870⟩,
  ⟨3692050,3962792⟩,
  ⟨3691966,3962713⟩,
  ⟨3691882,3962634⟩,
  ⟨3691798,3962555⟩,
  ⟨3691714,3962477⟩,
  ⟨3691630,3962398⟩,
  ⟨3691546,3962320⟩,
  ⟨3691462,3962241⟩,
  ⟨3691378,3962162⟩,
  ⟨3691294,3962084⟩,
  ⟨3691210,3962005⟩,
  ⟨3691126,3961926⟩,
  ⟨3691042,3961848⟩,
  ⟨3690959,3961769⟩,
  ⟨3690875,3961691⟩,
  ⟨3690791,3961612⟩
]

theorem screenA175400Block06048_06080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06048 screenA175400Boundary06080 screenA175400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6048 screenA175400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06080_06112 : List CellEndpoint := [
  ⟨3690707,3961534⟩,
  ⟨3690623,3961455⟩,
  ⟨3690539,3961377⟩,
  ⟨3690456,3961298⟩,
  ⟨3690372,3961220⟩,
  ⟨3690288,3961141⟩,
  ⟨3690204,3961063⟩,
  ⟨3690121,3960984⟩,
  ⟨3690037,3960906⟩,
  ⟨3689953,3960827⟩,
  ⟨3689869,3960749⟩,
  ⟨3689786,3960671⟩,
  ⟨3689702,3960592⟩,
  ⟨3689618,3960514⟩,
  ⟨3689535,3960435⟩,
  ⟨3689451,3960357⟩,
  ⟨3689367,3960279⟩,
  ⟨3689284,3960200⟩,
  ⟨3689200,3960122⟩,
  ⟨3689116,3960044⟩,
  ⟨3689033,3959965⟩,
  ⟨3688949,3959887⟩,
  ⟨3688866,3959809⟩,
  ⟨3688782,3959731⟩,
  ⟨3688699,3959652⟩,
  ⟨3688615,3959574⟩,
  ⟨3688532,3959496⟩,
  ⟨3688448,3959418⟩,
  ⟨3688365,3959339⟩,
  ⟨3688281,3959261⟩,
  ⟨3688198,3959183⟩,
  ⟨3688114,3959105⟩
]

theorem screenA175400Block06080_06112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06080 screenA175400Boundary06112 screenA175400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6080 screenA175400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows06112_06144 : List CellEndpoint := [
  ⟨3688031,3959027⟩,
  ⟨3687947,3958948⟩,
  ⟨3687864,3958870⟩,
  ⟨3687780,3958792⟩,
  ⟨3687697,3958714⟩,
  ⟨3687614,3958636⟩,
  ⟨3687530,3958558⟩,
  ⟨3687447,3958480⟩,
  ⟨3687364,3958402⟩,
  ⟨3687280,3958324⟩,
  ⟨3687197,3958246⟩,
  ⟨3687114,3958168⟩,
  ⟨3687030,3958090⟩,
  ⟨3686947,3958012⟩,
  ⟨3686864,3957934⟩,
  ⟨3686780,3957856⟩,
  ⟨3686697,3957778⟩,
  ⟨3686614,3957700⟩,
  ⟨3686531,3957622⟩,
  ⟨3686447,3957544⟩,
  ⟨3686364,3957466⟩,
  ⟨3686281,3957388⟩,
  ⟨3686198,3957310⟩,
  ⟨3686115,3957232⟩,
  ⟨3686031,3957154⟩,
  ⟨3685948,3957076⟩,
  ⟨3685865,3956998⟩,
  ⟨3685782,3956920⟩,
  ⟨3685699,3956843⟩,
  ⟨3685616,3956765⟩,
  ⟨3685533,3956687⟩,
  ⟨3685450,3956609⟩
]

theorem screenA175400Block06112_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06112 screenA175400Boundary06144 screenA175400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 6112 screenA175400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows05632_05696 : List CellEndpoint := screenA175400Rows05632_05664++screenA175400Rows05664_05696
theorem screenA175400Block05632_05696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05632 screenA175400Boundary05696 screenA175400Rows05632_05696 :=
  screenA175400Block05632_05664.append screenA175400Block05664_05696

def screenA175400Rows05696_05760 : List CellEndpoint := screenA175400Rows05696_05728++screenA175400Rows05728_05760
theorem screenA175400Block05696_05760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05696 screenA175400Boundary05760 screenA175400Rows05696_05760 :=
  screenA175400Block05696_05728.append screenA175400Block05728_05760

def screenA175400Rows05632_05760 : List CellEndpoint := screenA175400Rows05632_05696++screenA175400Rows05696_05760
theorem screenA175400Block05632_05760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05632 screenA175400Boundary05760 screenA175400Rows05632_05760 :=
  screenA175400Block05632_05696.append screenA175400Block05696_05760

def screenA175400Rows05760_05824 : List CellEndpoint := screenA175400Rows05760_05792++screenA175400Rows05792_05824
theorem screenA175400Block05760_05824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05760 screenA175400Boundary05824 screenA175400Rows05760_05824 :=
  screenA175400Block05760_05792.append screenA175400Block05792_05824

def screenA175400Rows05824_05888 : List CellEndpoint := screenA175400Rows05824_05856++screenA175400Rows05856_05888
theorem screenA175400Block05824_05888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05824 screenA175400Boundary05888 screenA175400Rows05824_05888 :=
  screenA175400Block05824_05856.append screenA175400Block05856_05888

def screenA175400Rows05760_05888 : List CellEndpoint := screenA175400Rows05760_05824++screenA175400Rows05824_05888
theorem screenA175400Block05760_05888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05760 screenA175400Boundary05888 screenA175400Rows05760_05888 :=
  screenA175400Block05760_05824.append screenA175400Block05824_05888

def screenA175400Rows05632_05888 : List CellEndpoint := screenA175400Rows05632_05760++screenA175400Rows05760_05888
theorem screenA175400Block05632_05888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05632 screenA175400Boundary05888 screenA175400Rows05632_05888 :=
  screenA175400Block05632_05760.append screenA175400Block05760_05888

def screenA175400Rows05888_05952 : List CellEndpoint := screenA175400Rows05888_05920++screenA175400Rows05920_05952
theorem screenA175400Block05888_05952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05888 screenA175400Boundary05952 screenA175400Rows05888_05952 :=
  screenA175400Block05888_05920.append screenA175400Block05920_05952

def screenA175400Rows05952_06016 : List CellEndpoint := screenA175400Rows05952_05984++screenA175400Rows05984_06016
theorem screenA175400Block05952_06016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05952 screenA175400Boundary06016 screenA175400Rows05952_06016 :=
  screenA175400Block05952_05984.append screenA175400Block05984_06016

def screenA175400Rows05888_06016 : List CellEndpoint := screenA175400Rows05888_05952++screenA175400Rows05952_06016
theorem screenA175400Block05888_06016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05888 screenA175400Boundary06016 screenA175400Rows05888_06016 :=
  screenA175400Block05888_05952.append screenA175400Block05952_06016

def screenA175400Rows06016_06080 : List CellEndpoint := screenA175400Rows06016_06048++screenA175400Rows06048_06080
theorem screenA175400Block06016_06080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06016 screenA175400Boundary06080 screenA175400Rows06016_06080 :=
  screenA175400Block06016_06048.append screenA175400Block06048_06080

def screenA175400Rows06080_06144 : List CellEndpoint := screenA175400Rows06080_06112++screenA175400Rows06112_06144
theorem screenA175400Block06080_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06080 screenA175400Boundary06144 screenA175400Rows06080_06144 :=
  screenA175400Block06080_06112.append screenA175400Block06112_06144

def screenA175400Rows06016_06144 : List CellEndpoint := screenA175400Rows06016_06080++screenA175400Rows06080_06144
theorem screenA175400Block06016_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06016 screenA175400Boundary06144 screenA175400Rows06016_06144 :=
  screenA175400Block06016_06080.append screenA175400Block06080_06144

def screenA175400Rows05888_06144 : List CellEndpoint := screenA175400Rows05888_06016++screenA175400Rows06016_06144
theorem screenA175400Block05888_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05888 screenA175400Boundary06144 screenA175400Rows05888_06144 :=
  screenA175400Block05888_06016.append screenA175400Block06016_06144

def screenA175400Rows05632_06144 : List CellEndpoint := screenA175400Rows05632_05888++screenA175400Rows05888_06144
theorem screenA175400Block05632_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05632 screenA175400Boundary06144 screenA175400Rows05632_06144 :=
  screenA175400Block05632_05888.append screenA175400Block05888_06144

end V8.RealModel.ScreenGrid
