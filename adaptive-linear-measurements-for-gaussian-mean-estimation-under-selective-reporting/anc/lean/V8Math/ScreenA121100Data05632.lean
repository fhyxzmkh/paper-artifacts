import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows05632_05664 : List CellEndpoint := [
  ⟨3630756,3905337⟩,
  ⟨3630665,3905251⟩,
  ⟨3630573,3905166⟩,
  ⟨3630481,3905080⟩,
  ⟨3630389,3904994⟩,
  ⟨3630297,3904908⟩,
  ⟨3630206,3904822⟩,
  ⟨3630114,3904736⟩,
  ⟨3630022,3904651⟩,
  ⟨3629930,3904565⟩,
  ⟨3629839,3904479⟩,
  ⟨3629747,3904393⟩,
  ⟨3629655,3904308⟩,
  ⟨3629564,3904222⟩,
  ⟨3629472,3904136⟩,
  ⟨3629380,3904051⟩,
  ⟨3629289,3903965⟩,
  ⟨3629197,3903879⟩,
  ⟨3629105,3903794⟩,
  ⟨3629014,3903708⟩,
  ⟨3628922,3903623⟩,
  ⟨3628831,3903537⟩,
  ⟨3628739,3903451⟩,
  ⟨3628648,3903366⟩,
  ⟨3628556,3903280⟩,
  ⟨3628465,3903195⟩,
  ⟨3628373,3903109⟩,
  ⟨3628282,3903024⟩,
  ⟨3628190,3902938⟩,
  ⟨3628099,3902853⟩,
  ⟨3628007,3902767⟩,
  ⟨3627916,3902682⟩
]

theorem screenA121100Block05632_05664 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05632 screenA121100Boundary05664 screenA121100Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5632 screenA121100Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05664_05696 : List CellEndpoint := [
  ⟨3627825,3902596⟩,
  ⟨3627733,3902511⟩,
  ⟨3627642,3902425⟩,
  ⟨3627551,3902340⟩,
  ⟨3627459,3902255⟩,
  ⟨3627368,3902169⟩,
  ⟨3627277,3902084⟩,
  ⟨3627185,3901999⟩,
  ⟨3627094,3901913⟩,
  ⟨3627003,3901828⟩,
  ⟨3626911,3901743⟩,
  ⟨3626820,3901657⟩,
  ⟨3626729,3901572⟩,
  ⟨3626638,3901487⟩,
  ⟨3626547,3901401⟩,
  ⟨3626455,3901316⟩,
  ⟨3626364,3901231⟩,
  ⟨3626273,3901146⟩,
  ⟨3626182,3901061⟩,
  ⟨3626091,3900975⟩,
  ⟨3626000,3900890⟩,
  ⟨3625909,3900805⟩,
  ⟨3625817,3900720⟩,
  ⟨3625726,3900635⟩,
  ⟨3625635,3900550⟩,
  ⟨3625544,3900464⟩,
  ⟨3625453,3900379⟩,
  ⟨3625362,3900294⟩,
  ⟨3625271,3900209⟩,
  ⟨3625180,3900124⟩,
  ⟨3625089,3900039⟩,
  ⟨3624998,3899954⟩
]

theorem screenA121100Block05664_05696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05664 screenA121100Boundary05696 screenA121100Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5664 screenA121100Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05696_05728 : List CellEndpoint := [
  ⟨3624907,3899869⟩,
  ⟨3624816,3899784⟩,
  ⟨3624725,3899699⟩,
  ⟨3624635,3899614⟩,
  ⟨3624544,3899529⟩,
  ⟨3624453,3899444⟩,
  ⟨3624362,3899359⟩,
  ⟨3624271,3899274⟩,
  ⟨3624180,3899189⟩,
  ⟨3624089,3899104⟩,
  ⟨3623999,3899020⟩,
  ⟨3623908,3898935⟩,
  ⟨3623817,3898850⟩,
  ⟨3623726,3898765⟩,
  ⟨3623635,3898680⟩,
  ⟨3623545,3898595⟩,
  ⟨3623454,3898511⟩,
  ⟨3623363,3898426⟩,
  ⟨3623272,3898341⟩,
  ⟨3623182,3898256⟩,
  ⟨3623091,3898171⟩,
  ⟨3623000,3898087⟩,
  ⟨3622910,3898002⟩,
  ⟨3622819,3897917⟩,
  ⟨3622728,3897833⟩,
  ⟨3622638,3897748⟩,
  ⟨3622547,3897663⟩,
  ⟨3622457,3897579⟩,
  ⟨3622366,3897494⟩,
  ⟨3622276,3897409⟩,
  ⟨3622185,3897325⟩,
  ⟨3622094,3897240⟩
]

theorem screenA121100Block05696_05728 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05696 screenA121100Boundary05728 screenA121100Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5696 screenA121100Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05728_05760 : List CellEndpoint := [
  ⟨3622004,3897155⟩,
  ⟨3621913,3897071⟩,
  ⟨3621823,3896986⟩,
  ⟨3621732,3896902⟩,
  ⟨3621642,3896817⟩,
  ⟨3621552,3896733⟩,
  ⟨3621461,3896648⟩,
  ⟨3621371,3896564⟩,
  ⟨3621280,3896479⟩,
  ⟨3621190,3896395⟩,
  ⟨3621100,3896310⟩,
  ⟨3621009,3896226⟩,
  ⟨3620919,3896141⟩,
  ⟨3620828,3896057⟩,
  ⟨3620738,3895972⟩,
  ⟨3620648,3895888⟩,
  ⟨3620557,3895804⟩,
  ⟨3620467,3895719⟩,
  ⟨3620377,3895635⟩,
  ⟨3620287,3895551⟩,
  ⟨3620196,3895466⟩,
  ⟨3620106,3895382⟩,
  ⟨3620016,3895298⟩,
  ⟨3619926,3895213⟩,
  ⟨3619836,3895129⟩,
  ⟨3619745,3895045⟩,
  ⟨3619655,3894960⟩,
  ⟨3619565,3894876⟩,
  ⟨3619475,3894792⟩,
  ⟨3619385,3894708⟩,
  ⟨3619295,3894624⟩,
  ⟨3619205,3894539⟩
]

theorem screenA121100Block05728_05760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05728 screenA121100Boundary05760 screenA121100Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5728 screenA121100Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05760_05792 : List CellEndpoint := [
  ⟨3619114,3894455⟩,
  ⟨3619024,3894371⟩,
  ⟨3618934,3894287⟩,
  ⟨3618844,3894203⟩,
  ⟨3618754,3894119⟩,
  ⟨3618664,3894035⟩,
  ⟨3618574,3893950⟩,
  ⟨3618484,3893866⟩,
  ⟨3618394,3893782⟩,
  ⟨3618304,3893698⟩,
  ⟨3618214,3893614⟩,
  ⟨3618124,3893530⟩,
  ⟨3618035,3893446⟩,
  ⟨3617945,3893362⟩,
  ⟨3617855,3893278⟩,
  ⟨3617765,3893194⟩,
  ⟨3617675,3893110⟩,
  ⟨3617585,3893026⟩,
  ⟨3617495,3892942⟩,
  ⟨3617405,3892858⟩,
  ⟨3617316,3892774⟩,
  ⟨3617226,3892690⟩,
  ⟨3617136,3892607⟩,
  ⟨3617046,3892523⟩,
  ⟨3616956,3892439⟩,
  ⟨3616867,3892355⟩,
  ⟨3616777,3892271⟩,
  ⟨3616687,3892187⟩,
  ⟨3616598,3892103⟩,
  ⟨3616508,3892020⟩,
  ⟨3616418,3891936⟩,
  ⟨3616328,3891852⟩
]

theorem screenA121100Block05760_05792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05760 screenA121100Boundary05792 screenA121100Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5760 screenA121100Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05792_05824 : List CellEndpoint := [
  ⟨3616239,3891768⟩,
  ⟨3616149,3891685⟩,
  ⟨3616060,3891601⟩,
  ⟨3615970,3891517⟩,
  ⟨3615880,3891433⟩,
  ⟨3615791,3891350⟩,
  ⟨3615701,3891266⟩,
  ⟨3615612,3891182⟩,
  ⟨3615522,3891099⟩,
  ⟨3615432,3891015⟩,
  ⟨3615343,3890931⟩,
  ⟨3615253,3890848⟩,
  ⟨3615164,3890764⟩,
  ⟨3615074,3890680⟩,
  ⟨3614985,3890597⟩,
  ⟨3614895,3890513⟩,
  ⟨3614806,3890430⟩,
  ⟨3614717,3890346⟩,
  ⟨3614627,3890263⟩,
  ⟨3614538,3890179⟩,
  ⟨3614448,3890096⟩,
  ⟨3614359,3890012⟩,
  ⟨3614270,3889929⟩,
  ⟨3614180,3889845⟩,
  ⟨3614091,3889762⟩,
  ⟨3614002,3889678⟩,
  ⟨3613912,3889595⟩,
  ⟨3613823,3889511⟩,
  ⟨3613734,3889428⟩,
  ⟨3613644,3889345⟩,
  ⟨3613555,3889261⟩,
  ⟨3613466,3889178⟩
]

theorem screenA121100Block05792_05824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05792 screenA121100Boundary05824 screenA121100Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5792 screenA121100Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05824_05856 : List CellEndpoint := [
  ⟨3613377,3889095⟩,
  ⟨3613287,3889011⟩,
  ⟨3613198,3888928⟩,
  ⟨3613109,3888845⟩,
  ⟨3613020,3888761⟩,
  ⟨3612931,3888678⟩,
  ⟨3612842,3888595⟩,
  ⟨3612752,3888511⟩,
  ⟨3612663,3888428⟩,
  ⟨3612574,3888345⟩,
  ⟨3612485,3888262⟩,
  ⟨3612396,3888178⟩,
  ⟨3612307,3888095⟩,
  ⟨3612218,3888012⟩,
  ⟨3612129,3887929⟩,
  ⟨3612040,3887846⟩,
  ⟨3611951,3887763⟩,
  ⟨3611862,3887679⟩,
  ⟨3611773,3887596⟩,
  ⟨3611684,3887513⟩,
  ⟨3611595,3887430⟩,
  ⟨3611506,3887347⟩,
  ⟨3611417,3887264⟩,
  ⟨3611328,3887181⟩,
  ⟨3611239,3887098⟩,
  ⟨3611150,3887015⟩,
  ⟨3611061,3886932⟩,
  ⟨3610972,3886849⟩,
  ⟨3610883,3886766⟩,
  ⟨3610795,3886683⟩,
  ⟨3610706,3886600⟩,
  ⟨3610617,3886517⟩
]

theorem screenA121100Block05824_05856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05824 screenA121100Boundary05856 screenA121100Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5824 screenA121100Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05856_05888 : List CellEndpoint := [
  ⟨3610528,3886434⟩,
  ⟨3610439,3886351⟩,
  ⟨3610350,3886268⟩,
  ⟨3610262,3886185⟩,
  ⟨3610173,3886102⟩,
  ⟨3610084,3886019⟩,
  ⟨3609995,3885936⟩,
  ⟨3609907,3885853⟩,
  ⟨3609818,3885771⟩,
  ⟨3609729,3885688⟩,
  ⟨3609641,3885605⟩,
  ⟨3609552,3885522⟩,
  ⟨3609463,3885439⟩,
  ⟨3609375,3885357⟩,
  ⟨3609286,3885274⟩,
  ⟨3609197,3885191⟩,
  ⟨3609109,3885108⟩,
  ⟨3609020,3885025⟩,
  ⟨3608932,3884943⟩,
  ⟨3608843,3884860⟩,
  ⟨3608754,3884777⟩,
  ⟨3608666,3884695⟩,
  ⟨3608577,3884612⟩,
  ⟨3608489,3884529⟩,
  ⟨3608400,3884447⟩,
  ⟨3608312,3884364⟩,
  ⟨3608223,3884281⟩,
  ⟨3608135,3884199⟩,
  ⟨3608046,3884116⟩,
  ⟨3607958,3884034⟩,
  ⟨3607870,3883951⟩,
  ⟨3607781,3883868⟩
]

theorem screenA121100Block05856_05888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05856 screenA121100Boundary05888 screenA121100Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5856 screenA121100Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05888_05920 : List CellEndpoint := [
  ⟨3607693,3883786⟩,
  ⟨3607604,3883703⟩,
  ⟨3607516,3883621⟩,
  ⟨3607428,3883538⟩,
  ⟨3607339,3883456⟩,
  ⟨3607251,3883373⟩,
  ⟨3607163,3883291⟩,
  ⟨3607074,3883208⟩,
  ⟨3606986,3883126⟩,
  ⟨3606898,3883043⟩,
  ⟨3606809,3882961⟩,
  ⟨3606721,3882879⟩,
  ⟨3606633,3882796⟩,
  ⟨3606545,3882714⟩,
  ⟨3606456,3882631⟩,
  ⟨3606368,3882549⟩,
  ⟨3606280,3882467⟩,
  ⟨3606192,3882384⟩,
  ⟨3606104,3882302⟩,
  ⟨3606015,3882220⟩,
  ⟨3605927,3882137⟩,
  ⟨3605839,3882055⟩,
  ⟨3605751,3881973⟩,
  ⟨3605663,3881891⟩,
  ⟨3605575,3881808⟩,
  ⟨3605487,3881726⟩,
  ⟨3605399,3881644⟩,
  ⟨3605311,3881562⟩,
  ⟨3605223,3881479⟩,
  ⟨3605135,3881397⟩,
  ⟨3605046,3881315⟩,
  ⟨3604958,3881233⟩
]

theorem screenA121100Block05888_05920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05888 screenA121100Boundary05920 screenA121100Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5888 screenA121100Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05920_05952 : List CellEndpoint := [
  ⟨3604870,3881151⟩,
  ⟨3604783,3881069⟩,
  ⟨3604695,3880986⟩,
  ⟨3604607,3880904⟩,
  ⟨3604519,3880822⟩,
  ⟨3604431,3880740⟩,
  ⟨3604343,3880658⟩,
  ⟨3604255,3880576⟩,
  ⟨3604167,3880494⟩,
  ⟨3604079,3880412⟩,
  ⟨3603991,3880330⟩,
  ⟨3603903,3880248⟩,
  ⟨3603816,3880166⟩,
  ⟨3603728,3880084⟩,
  ⟨3603640,3880002⟩,
  ⟨3603552,3879920⟩,
  ⟨3603464,3879838⟩,
  ⟨3603377,3879756⟩,
  ⟨3603289,3879674⟩,
  ⟨3603201,3879592⟩,
  ⟨3603113,3879510⟩,
  ⟨3603026,3879428⟩,
  ⟨3602938,3879346⟩,
  ⟨3602850,3879265⟩,
  ⟨3602762,3879183⟩,
  ⟨3602675,3879101⟩,
  ⟨3602587,3879019⟩,
  ⟨3602499,3878937⟩,
  ⟨3602412,3878855⟩,
  ⟨3602324,3878774⟩,
  ⟨3602237,3878692⟩,
  ⟨3602149,3878610⟩
]

theorem screenA121100Block05920_05952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05920 screenA121100Boundary05952 screenA121100Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5920 screenA121100Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05952_05984 : List CellEndpoint := [
  ⟨3602061,3878528⟩,
  ⟨3601974,3878446⟩,
  ⟨3601886,3878365⟩,
  ⟨3601799,3878283⟩,
  ⟨3601711,3878201⟩,
  ⟨3601624,3878120⟩,
  ⟨3601536,3878038⟩,
  ⟨3601449,3877956⟩,
  ⟨3601361,3877875⟩,
  ⟨3601274,3877793⟩,
  ⟨3601186,3877711⟩,
  ⟨3601099,3877630⟩,
  ⟨3601011,3877548⟩,
  ⟨3600924,3877466⟩,
  ⟨3600837,3877385⟩,
  ⟨3600749,3877303⟩,
  ⟨3600662,3877222⟩,
  ⟨3600574,3877140⟩,
  ⟨3600487,3877059⟩,
  ⟨3600400,3876977⟩,
  ⟨3600312,3876895⟩,
  ⟨3600225,3876814⟩,
  ⟨3600138,3876732⟩,
  ⟨3600050,3876651⟩,
  ⟨3599963,3876570⟩,
  ⟨3599876,3876488⟩,
  ⟨3599788,3876407⟩,
  ⟨3599701,3876325⟩,
  ⟨3599614,3876244⟩,
  ⟨3599527,3876162⟩,
  ⟨3599440,3876081⟩,
  ⟨3599352,3876000⟩
]

theorem screenA121100Block05952_05984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05952 screenA121100Boundary05984 screenA121100Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5952 screenA121100Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05984_06016 : List CellEndpoint := [
  ⟨3599265,3875918⟩,
  ⟨3599178,3875837⟩,
  ⟨3599091,3875755⟩,
  ⟨3599004,3875674⟩,
  ⟨3598916,3875593⟩,
  ⟨3598829,3875511⟩,
  ⟨3598742,3875430⟩,
  ⟨3598655,3875349⟩,
  ⟨3598568,3875268⟩,
  ⟨3598481,3875186⟩,
  ⟨3598394,3875105⟩,
  ⟨3598307,3875024⟩,
  ⟨3598220,3874943⟩,
  ⟨3598133,3874861⟩,
  ⟨3598046,3874780⟩,
  ⟨3597959,3874699⟩,
  ⟨3597872,3874618⟩,
  ⟨3597785,3874537⟩,
  ⟨3597698,3874455⟩,
  ⟨3597611,3874374⟩,
  ⟨3597524,3874293⟩,
  ⟨3597437,3874212⟩,
  ⟨3597350,3874131⟩,
  ⟨3597263,3874050⟩,
  ⟨3597176,3873969⟩,
  ⟨3597089,3873888⟩,
  ⟨3597002,3873807⟩,
  ⟨3596916,3873726⟩,
  ⟨3596829,3873645⟩,
  ⟨3596742,3873563⟩,
  ⟨3596655,3873482⟩,
  ⟨3596568,3873401⟩
]

theorem screenA121100Block05984_06016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05984 screenA121100Boundary06016 screenA121100Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5984 screenA121100Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06016_06048 : List CellEndpoint := [
  ⟨3596482,3873320⟩,
  ⟨3596395,3873239⟩,
  ⟨3596308,3873159⟩,
  ⟨3596221,3873078⟩,
  ⟨3596134,3872997⟩,
  ⟨3596048,3872916⟩,
  ⟨3595961,3872835⟩,
  ⟨3595874,3872754⟩,
  ⟨3595788,3872673⟩,
  ⟨3595701,3872592⟩,
  ⟨3595614,3872511⟩,
  ⟨3595528,3872430⟩,
  ⟨3595441,3872349⟩,
  ⟨3595354,3872269⟩,
  ⟨3595268,3872188⟩,
  ⟨3595181,3872107⟩,
  ⟨3595095,3872026⟩,
  ⟨3595008,3871945⟩,
  ⟨3594921,3871865⟩,
  ⟨3594835,3871784⟩,
  ⟨3594748,3871703⟩,
  ⟨3594662,3871622⟩,
  ⟨3594575,3871542⟩,
  ⟨3594489,3871461⟩,
  ⟨3594402,3871380⟩,
  ⟨3594316,3871300⟩,
  ⟨3594229,3871219⟩,
  ⟨3594143,3871138⟩,
  ⟨3594056,3871058⟩,
  ⟨3593970,3870977⟩,
  ⟨3593884,3870896⟩,
  ⟨3593797,3870816⟩
]

theorem screenA121100Block06016_06048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06016 screenA121100Boundary06048 screenA121100Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6016 screenA121100Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06048_06080 : List CellEndpoint := [
  ⟨3593711,3870735⟩,
  ⟨3593624,3870654⟩,
  ⟨3593538,3870574⟩,
  ⟨3593452,3870493⟩,
  ⟨3593365,3870413⟩,
  ⟨3593279,3870332⟩,
  ⟨3593193,3870252⟩,
  ⟨3593106,3870171⟩,
  ⟨3593020,3870091⟩,
  ⟨3592934,3870010⟩,
  ⟨3592847,3869930⟩,
  ⟨3592761,3869849⟩,
  ⟨3592675,3869769⟩,
  ⟨3592589,3869688⟩,
  ⟨3592502,3869608⟩,
  ⟨3592416,3869527⟩,
  ⟨3592330,3869447⟩,
  ⟨3592244,3869366⟩,
  ⟨3592158,3869286⟩,
  ⟨3592071,3869206⟩,
  ⟨3591985,3869125⟩,
  ⟨3591899,3869045⟩,
  ⟨3591813,3868965⟩,
  ⟨3591727,3868884⟩,
  ⟨3591641,3868804⟩,
  ⟨3591555,3868724⟩,
  ⟨3591469,3868643⟩,
  ⟨3591383,3868563⟩,
  ⟨3591296,3868483⟩,
  ⟨3591210,3868402⟩,
  ⟨3591124,3868322⟩,
  ⟨3591038,3868242⟩
]

theorem screenA121100Block06048_06080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06048 screenA121100Boundary06080 screenA121100Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6048 screenA121100Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06080_06112 : List CellEndpoint := [
  ⟨3590952,3868162⟩,
  ⟨3590866,3868081⟩,
  ⟨3590780,3868001⟩,
  ⟨3590694,3867921⟩,
  ⟨3590608,3867841⟩,
  ⟨3590522,3867761⟩,
  ⟨3590436,3867680⟩,
  ⟨3590351,3867600⟩,
  ⟨3590265,3867520⟩,
  ⟨3590179,3867440⟩,
  ⟨3590093,3867360⟩,
  ⟨3590007,3867280⟩,
  ⟨3589921,3867200⟩,
  ⟨3589835,3867120⟩,
  ⟨3589749,3867040⟩,
  ⟨3589664,3866960⟩,
  ⟨3589578,3866879⟩,
  ⟨3589492,3866799⟩,
  ⟨3589406,3866719⟩,
  ⟨3589320,3866639⟩,
  ⟨3589235,3866559⟩,
  ⟨3589149,3866479⟩,
  ⟨3589063,3866399⟩,
  ⟨3588977,3866319⟩,
  ⟨3588892,3866240⟩,
  ⟨3588806,3866160⟩,
  ⟨3588720,3866080⟩,
  ⟨3588634,3866000⟩,
  ⟨3588549,3865920⟩,
  ⟨3588463,3865840⟩,
  ⟨3588377,3865760⟩,
  ⟨3588292,3865680⟩
]

theorem screenA121100Block06080_06112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06080 screenA121100Boundary06112 screenA121100Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6080 screenA121100Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows06112_06144 : List CellEndpoint := [
  ⟨3588206,3865600⟩,
  ⟨3588121,3865520⟩,
  ⟨3588035,3865441⟩,
  ⟨3587949,3865361⟩,
  ⟨3587864,3865281⟩,
  ⟨3587778,3865201⟩,
  ⟨3587693,3865121⟩,
  ⟨3587607,3865042⟩,
  ⟨3587522,3864962⟩,
  ⟨3587436,3864882⟩,
  ⟨3587351,3864802⟩,
  ⟨3587265,3864723⟩,
  ⟨3587180,3864643⟩,
  ⟨3587094,3864563⟩,
  ⟨3587009,3864483⟩,
  ⟨3586923,3864404⟩,
  ⟨3586838,3864324⟩,
  ⟨3586752,3864244⟩,
  ⟨3586667,3864165⟩,
  ⟨3586582,3864085⟩,
  ⟨3586496,3864005⟩,
  ⟨3586411,3863926⟩,
  ⟨3586325,3863846⟩,
  ⟨3586240,3863767⟩,
  ⟨3586155,3863687⟩,
  ⟨3586069,3863607⟩,
  ⟨3585984,3863528⟩,
  ⟨3585899,3863448⟩,
  ⟨3585814,3863369⟩,
  ⟨3585728,3863289⟩,
  ⟨3585643,3863210⟩,
  ⟨3585558,3863130⟩
]

theorem screenA121100Block06112_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06112 screenA121100Boundary06144 screenA121100Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 6112 screenA121100Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05632_05696 : List CellEndpoint := screenA121100Rows05632_05664++screenA121100Rows05664_05696
theorem screenA121100Block05632_05696 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05632 screenA121100Boundary05696 screenA121100Rows05632_05696 :=
  screenA121100Block05632_05664.append screenA121100Block05664_05696

def screenA121100Rows05696_05760 : List CellEndpoint := screenA121100Rows05696_05728++screenA121100Rows05728_05760
theorem screenA121100Block05696_05760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05696 screenA121100Boundary05760 screenA121100Rows05696_05760 :=
  screenA121100Block05696_05728.append screenA121100Block05728_05760

def screenA121100Rows05632_05760 : List CellEndpoint := screenA121100Rows05632_05696++screenA121100Rows05696_05760
theorem screenA121100Block05632_05760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05632 screenA121100Boundary05760 screenA121100Rows05632_05760 :=
  screenA121100Block05632_05696.append screenA121100Block05696_05760

def screenA121100Rows05760_05824 : List CellEndpoint := screenA121100Rows05760_05792++screenA121100Rows05792_05824
theorem screenA121100Block05760_05824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05760 screenA121100Boundary05824 screenA121100Rows05760_05824 :=
  screenA121100Block05760_05792.append screenA121100Block05792_05824

def screenA121100Rows05824_05888 : List CellEndpoint := screenA121100Rows05824_05856++screenA121100Rows05856_05888
theorem screenA121100Block05824_05888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05824 screenA121100Boundary05888 screenA121100Rows05824_05888 :=
  screenA121100Block05824_05856.append screenA121100Block05856_05888

def screenA121100Rows05760_05888 : List CellEndpoint := screenA121100Rows05760_05824++screenA121100Rows05824_05888
theorem screenA121100Block05760_05888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05760 screenA121100Boundary05888 screenA121100Rows05760_05888 :=
  screenA121100Block05760_05824.append screenA121100Block05824_05888

def screenA121100Rows05632_05888 : List CellEndpoint := screenA121100Rows05632_05760++screenA121100Rows05760_05888
theorem screenA121100Block05632_05888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05632 screenA121100Boundary05888 screenA121100Rows05632_05888 :=
  screenA121100Block05632_05760.append screenA121100Block05760_05888

def screenA121100Rows05888_05952 : List CellEndpoint := screenA121100Rows05888_05920++screenA121100Rows05920_05952
theorem screenA121100Block05888_05952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05888 screenA121100Boundary05952 screenA121100Rows05888_05952 :=
  screenA121100Block05888_05920.append screenA121100Block05920_05952

def screenA121100Rows05952_06016 : List CellEndpoint := screenA121100Rows05952_05984++screenA121100Rows05984_06016
theorem screenA121100Block05952_06016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05952 screenA121100Boundary06016 screenA121100Rows05952_06016 :=
  screenA121100Block05952_05984.append screenA121100Block05984_06016

def screenA121100Rows05888_06016 : List CellEndpoint := screenA121100Rows05888_05952++screenA121100Rows05952_06016
theorem screenA121100Block05888_06016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05888 screenA121100Boundary06016 screenA121100Rows05888_06016 :=
  screenA121100Block05888_05952.append screenA121100Block05952_06016

def screenA121100Rows06016_06080 : List CellEndpoint := screenA121100Rows06016_06048++screenA121100Rows06048_06080
theorem screenA121100Block06016_06080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06016 screenA121100Boundary06080 screenA121100Rows06016_06080 :=
  screenA121100Block06016_06048.append screenA121100Block06048_06080

def screenA121100Rows06080_06144 : List CellEndpoint := screenA121100Rows06080_06112++screenA121100Rows06112_06144
theorem screenA121100Block06080_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06080 screenA121100Boundary06144 screenA121100Rows06080_06144 :=
  screenA121100Block06080_06112.append screenA121100Block06112_06144

def screenA121100Rows06016_06144 : List CellEndpoint := screenA121100Rows06016_06080++screenA121100Rows06080_06144
theorem screenA121100Block06016_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06016 screenA121100Boundary06144 screenA121100Rows06016_06144 :=
  screenA121100Block06016_06080.append screenA121100Block06080_06144

def screenA121100Rows05888_06144 : List CellEndpoint := screenA121100Rows05888_06016++screenA121100Rows06016_06144
theorem screenA121100Block05888_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05888 screenA121100Boundary06144 screenA121100Rows05888_06144 :=
  screenA121100Block05888_06016.append screenA121100Block06016_06144

def screenA121100Rows05632_06144 : List CellEndpoint := screenA121100Rows05632_05888++screenA121100Rows05888_06144
theorem screenA121100Block05632_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05632 screenA121100Boundary06144 screenA121100Rows05632_06144 :=
  screenA121100Block05632_05888.append screenA121100Block05888_06144

end V8.RealModel.ScreenGrid
