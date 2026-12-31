import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows07168_07200 : List CellEndpoint := [
  ⟨3699646,3970026⟩,
  ⟨3699575,3969959⟩,
  ⟨3699504,3969893⟩,
  ⟨3699433,3969826⟩,
  ⟨3699362,3969760⟩,
  ⟨3699291,3969693⟩,
  ⟨3699220,3969627⟩,
  ⟨3699149,3969560⟩,
  ⟨3699078,3969494⟩,
  ⟨3699007,3969428⟩,
  ⟨3698936,3969361⟩,
  ⟨3698865,3969295⟩,
  ⟨3698794,3969228⟩,
  ⟨3698723,3969162⟩,
  ⟨3698652,3969096⟩,
  ⟨3698581,3969029⟩,
  ⟨3698510,3968963⟩,
  ⟨3698439,3968897⟩,
  ⟨3698368,3968830⟩,
  ⟨3698297,3968764⟩,
  ⟨3698227,3968698⟩,
  ⟨3698156,3968631⟩,
  ⟨3698085,3968565⟩,
  ⟨3698014,3968499⟩,
  ⟨3697943,3968432⟩,
  ⟨3697872,3968366⟩,
  ⟨3697801,3968300⟩,
  ⟨3697730,3968234⟩,
  ⟨3697660,3968167⟩,
  ⟨3697589,3968101⟩,
  ⟨3697518,3968035⟩,
  ⟨3697447,3967969⟩
]

theorem screenA247400Block07168_07200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary07200 screenA247400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7168 screenA247400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07200_07232 : List CellEndpoint := [
  ⟨3697376,3967902⟩,
  ⟨3697305,3967836⟩,
  ⟨3697235,3967770⟩,
  ⟨3697164,3967704⟩,
  ⟨3697093,3967638⟩,
  ⟨3697022,3967571⟩,
  ⟨3696952,3967505⟩,
  ⟨3696881,3967439⟩,
  ⟨3696810,3967373⟩,
  ⟨3696739,3967307⟩,
  ⟨3696669,3967241⟩,
  ⟨3696598,3967175⟩,
  ⟨3696527,3967108⟩,
  ⟨3696457,3967042⟩,
  ⟨3696386,3966976⟩,
  ⟨3696315,3966910⟩,
  ⟨3696244,3966844⟩,
  ⟨3696174,3966778⟩,
  ⟨3696103,3966712⟩,
  ⟨3696032,3966646⟩,
  ⟨3695962,3966580⟩,
  ⟨3695891,3966514⟩,
  ⟨3695821,3966448⟩,
  ⟨3695750,3966382⟩,
  ⟨3695679,3966316⟩,
  ⟨3695609,3966250⟩,
  ⟨3695538,3966184⟩,
  ⟨3695468,3966118⟩,
  ⟨3695397,3966052⟩,
  ⟨3695326,3965986⟩,
  ⟨3695256,3965920⟩,
  ⟨3695185,3965854⟩
]

theorem screenA247400Block07200_07232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07200 screenA247400Boundary07232 screenA247400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7200 screenA247400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07232_07264 : List CellEndpoint := [
  ⟨3695115,3965788⟩,
  ⟨3695044,3965722⟩,
  ⟨3694974,3965656⟩,
  ⟨3694903,3965590⟩,
  ⟨3694833,3965524⟩,
  ⟨3694762,3965458⟩,
  ⟨3694692,3965392⟩,
  ⟨3694621,3965326⟩,
  ⟨3694551,3965260⟩,
  ⟨3694480,3965194⟩,
  ⟨3694410,3965129⟩,
  ⟨3694339,3965063⟩,
  ⟨3694269,3964997⟩,
  ⟨3694199,3964931⟩,
  ⟨3694128,3964865⟩,
  ⟨3694058,3964799⟩,
  ⟨3693987,3964733⟩,
  ⟨3693917,3964668⟩,
  ⟨3693846,3964602⟩,
  ⟨3693776,3964536⟩,
  ⟨3693706,3964470⟩,
  ⟨3693635,3964404⟩,
  ⟨3693565,3964339⟩,
  ⟨3693495,3964273⟩,
  ⟨3693424,3964207⟩,
  ⟨3693354,3964141⟩,
  ⟨3693284,3964076⟩,
  ⟨3693213,3964010⟩,
  ⟨3693143,3963944⟩,
  ⟨3693073,3963878⟩,
  ⟨3693002,3963813⟩,
  ⟨3692932,3963747⟩
]

theorem screenA247400Block07232_07264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07232 screenA247400Boundary07264 screenA247400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7232 screenA247400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07264_07296 : List CellEndpoint := [
  ⟨3692862,3963681⟩,
  ⟨3692792,3963616⟩,
  ⟨3692721,3963550⟩,
  ⟨3692651,3963484⟩,
  ⟨3692581,3963419⟩,
  ⟨3692511,3963353⟩,
  ⟨3692440,3963287⟩,
  ⟨3692370,3963222⟩,
  ⟨3692300,3963156⟩,
  ⟨3692230,3963090⟩,
  ⟨3692160,3963025⟩,
  ⟨3692089,3962959⟩,
  ⟨3692019,3962894⟩,
  ⟨3691949,3962828⟩,
  ⟨3691879,3962762⟩,
  ⟨3691809,3962697⟩,
  ⟨3691739,3962631⟩,
  ⟨3691668,3962566⟩,
  ⟨3691598,3962500⟩,
  ⟨3691528,3962435⟩,
  ⟨3691458,3962369⟩,
  ⟨3691388,3962303⟩,
  ⟨3691318,3962238⟩,
  ⟨3691248,3962172⟩,
  ⟨3691178,3962107⟩,
  ⟨3691108,3962041⟩,
  ⟨3691038,3961976⟩,
  ⟨3690967,3961910⟩,
  ⟨3690897,3961845⟩,
  ⟨3690827,3961779⟩,
  ⟨3690757,3961714⟩,
  ⟨3690687,3961649⟩
]

theorem screenA247400Block07264_07296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07264 screenA247400Boundary07296 screenA247400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7264 screenA247400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07296_07328 : List CellEndpoint := [
  ⟨3690617,3961583⟩,
  ⟨3690547,3961518⟩,
  ⟨3690477,3961452⟩,
  ⟨3690407,3961387⟩,
  ⟨3690337,3961321⟩,
  ⟨3690267,3961256⟩,
  ⟨3690197,3961191⟩,
  ⟨3690127,3961125⟩,
  ⟨3690057,3961060⟩,
  ⟨3689988,3960995⟩,
  ⟨3689918,3960929⟩,
  ⟨3689848,3960864⟩,
  ⟨3689778,3960798⟩,
  ⟨3689708,3960733⟩,
  ⟨3689638,3960668⟩,
  ⟨3689568,3960602⟩,
  ⟨3689498,3960537⟩,
  ⟨3689428,3960472⟩,
  ⟨3689358,3960407⟩,
  ⟨3689289,3960341⟩,
  ⟨3689219,3960276⟩,
  ⟨3689149,3960211⟩,
  ⟨3689079,3960145⟩,
  ⟨3689009,3960080⟩,
  ⟨3688939,3960015⟩,
  ⟨3688870,3959950⟩,
  ⟨3688800,3959884⟩,
  ⟨3688730,3959819⟩,
  ⟨3688660,3959754⟩,
  ⟨3688590,3959689⟩,
  ⟨3688521,3959624⟩,
  ⟨3688451,3959558⟩
]

theorem screenA247400Block07296_07328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07296 screenA247400Boundary07328 screenA247400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7296 screenA247400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07328_07360 : List CellEndpoint := [
  ⟨3688381,3959493⟩,
  ⟨3688311,3959428⟩,
  ⟨3688242,3959363⟩,
  ⟨3688172,3959298⟩,
  ⟨3688102,3959233⟩,
  ⟨3688033,3959167⟩,
  ⟨3687963,3959102⟩,
  ⟨3687893,3959037⟩,
  ⟨3687823,3958972⟩,
  ⟨3687754,3958907⟩,
  ⟨3687684,3958842⟩,
  ⟨3687614,3958777⟩,
  ⟨3687545,3958712⟩,
  ⟨3687475,3958646⟩,
  ⟨3687405,3958581⟩,
  ⟨3687336,3958516⟩,
  ⟨3687266,3958451⟩,
  ⟨3687197,3958386⟩,
  ⟨3687127,3958321⟩,
  ⟨3687057,3958256⟩,
  ⟨3686988,3958191⟩,
  ⟨3686918,3958126⟩,
  ⟨3686849,3958061⟩,
  ⟨3686779,3957996⟩,
  ⟨3686710,3957931⟩,
  ⟨3686640,3957866⟩,
  ⟨3686570,3957801⟩,
  ⟨3686501,3957736⟩,
  ⟨3686431,3957671⟩,
  ⟨3686362,3957606⟩,
  ⟨3686292,3957541⟩,
  ⟨3686223,3957476⟩
]

theorem screenA247400Block07328_07360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07328 screenA247400Boundary07360 screenA247400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7328 screenA247400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07360_07392 : List CellEndpoint := [
  ⟨3686153,3957411⟩,
  ⟨3686084,3957346⟩,
  ⟨3686014,3957281⟩,
  ⟨3685945,3957217⟩,
  ⟨3685875,3957152⟩,
  ⟨3685806,3957087⟩,
  ⟨3685737,3957022⟩,
  ⟨3685667,3956957⟩,
  ⟨3685598,3956892⟩,
  ⟨3685528,3956827⟩,
  ⟨3685459,3956762⟩,
  ⟨3685389,3956698⟩,
  ⟨3685320,3956633⟩,
  ⟨3685251,3956568⟩,
  ⟨3685181,3956503⟩,
  ⟨3685112,3956438⟩,
  ⟨3685043,3956373⟩,
  ⟨3684973,3956309⟩,
  ⟨3684904,3956244⟩,
  ⟨3684835,3956179⟩,
  ⟨3684765,3956114⟩,
  ⟨3684696,3956050⟩,
  ⟨3684627,3955985⟩,
  ⟨3684557,3955920⟩,
  ⟨3684488,3955855⟩,
  ⟨3684419,3955791⟩,
  ⟨3684349,3955726⟩,
  ⟨3684280,3955661⟩,
  ⟨3684211,3955596⟩,
  ⟨3684142,3955532⟩,
  ⟨3684072,3955467⟩,
  ⟨3684003,3955402⟩
]

theorem screenA247400Block07360_07392 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07360 screenA247400Boundary07392 screenA247400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7360 screenA247400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07392_07424 : List CellEndpoint := [
  ⟨3683934,3955338⟩,
  ⟨3683865,3955273⟩,
  ⟨3683795,3955208⟩,
  ⟨3683726,3955144⟩,
  ⟨3683657,3955079⟩,
  ⟨3683588,3955014⟩,
  ⟨3683518,3954950⟩,
  ⟨3683449,3954885⟩,
  ⟨3683380,3954820⟩,
  ⟨3683311,3954756⟩,
  ⟨3683242,3954691⟩,
  ⟨3683173,3954627⟩,
  ⟨3683104,3954562⟩,
  ⟨3683034,3954497⟩,
  ⟨3682965,3954433⟩,
  ⟨3682896,3954368⟩,
  ⟨3682827,3954304⟩,
  ⟨3682758,3954239⟩,
  ⟨3682689,3954175⟩,
  ⟨3682620,3954110⟩,
  ⟨3682551,3954045⟩,
  ⟨3682482,3953981⟩,
  ⟨3682412,3953916⟩,
  ⟨3682343,3953852⟩,
  ⟨3682274,3953787⟩,
  ⟨3682205,3953723⟩,
  ⟨3682136,3953658⟩,
  ⟨3682067,3953594⟩,
  ⟨3681998,3953530⟩,
  ⟨3681929,3953465⟩,
  ⟨3681860,3953401⟩,
  ⟨3681791,3953336⟩
]

theorem screenA247400Block07392_07424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07392 screenA247400Boundary07424 screenA247400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7392 screenA247400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07424_07456 : List CellEndpoint := [
  ⟨3681722,3953272⟩,
  ⟨3681653,3953207⟩,
  ⟨3681584,3953143⟩,
  ⟨3681515,3953078⟩,
  ⟨3681446,3953014⟩,
  ⟨3681377,3952950⟩,
  ⟨3681309,3952885⟩,
  ⟨3681240,3952821⟩,
  ⟨3681171,3952757⟩,
  ⟨3681102,3952692⟩,
  ⟨3681033,3952628⟩,
  ⟨3680964,3952563⟩,
  ⟨3680895,3952499⟩,
  ⟨3680826,3952435⟩,
  ⟨3680757,3952370⟩,
  ⟨3680688,3952306⟩,
  ⟨3680620,3952242⟩,
  ⟨3680551,3952178⟩,
  ⟨3680482,3952113⟩,
  ⟨3680413,3952049⟩,
  ⟨3680344,3951985⟩,
  ⟨3680275,3951920⟩,
  ⟨3680207,3951856⟩,
  ⟨3680138,3951792⟩,
  ⟨3680069,3951728⟩,
  ⟨3680000,3951663⟩,
  ⟨3679931,3951599⟩,
  ⟨3679863,3951535⟩,
  ⟨3679794,3951471⟩,
  ⟨3679725,3951406⟩,
  ⟨3679656,3951342⟩,
  ⟨3679588,3951278⟩
]

theorem screenA247400Block07424_07456 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07424 screenA247400Boundary07456 screenA247400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7424 screenA247400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07456_07488 : List CellEndpoint := [
  ⟨3679519,3951214⟩,
  ⟨3679450,3951150⟩,
  ⟨3679381,3951086⟩,
  ⟨3679313,3951021⟩,
  ⟨3679244,3950957⟩,
  ⟨3679175,3950893⟩,
  ⟨3679107,3950829⟩,
  ⟨3679038,3950765⟩,
  ⟨3678969,3950701⟩,
  ⟨3678901,3950636⟩,
  ⟨3678832,3950572⟩,
  ⟨3678763,3950508⟩,
  ⟨3678695,3950444⟩,
  ⟨3678626,3950380⟩,
  ⟨3678557,3950316⟩,
  ⟨3678489,3950252⟩,
  ⟨3678420,3950188⟩,
  ⟨3678352,3950124⟩,
  ⟨3678283,3950060⟩,
  ⟨3678214,3949996⟩,
  ⟨3678146,3949932⟩,
  ⟨3678077,3949868⟩,
  ⟨3678009,3949804⟩,
  ⟨3677940,3949740⟩,
  ⟨3677872,3949676⟩,
  ⟨3677803,3949612⟩,
  ⟨3677735,3949548⟩,
  ⟨3677666,3949484⟩,
  ⟨3677598,3949420⟩,
  ⟨3677529,3949356⟩,
  ⟨3677461,3949292⟩,
  ⟨3677392,3949228⟩
]

theorem screenA247400Block07456_07488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07456 screenA247400Boundary07488 screenA247400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7456 screenA247400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07488_07520 : List CellEndpoint := [
  ⟨3677324,3949164⟩,
  ⟨3677255,3949100⟩,
  ⟨3677187,3949036⟩,
  ⟨3677118,3948972⟩,
  ⟨3677050,3948908⟩,
  ⟨3676981,3948844⟩,
  ⟨3676913,3948780⟩,
  ⟨3676844,3948716⟩,
  ⟨3676776,3948653⟩,
  ⟨3676708,3948589⟩,
  ⟨3676639,3948525⟩,
  ⟨3676571,3948461⟩,
  ⟨3676502,3948397⟩,
  ⟨3676434,3948333⟩,
  ⟨3676366,3948269⟩,
  ⟨3676297,3948206⟩,
  ⟨3676229,3948142⟩,
  ⟨3676161,3948078⟩,
  ⟨3676092,3948014⟩,
  ⟨3676024,3947950⟩,
  ⟨3675955,3947887⟩,
  ⟨3675887,3947823⟩,
  ⟨3675819,3947759⟩,
  ⟨3675751,3947695⟩,
  ⟨3675682,3947631⟩,
  ⟨3675614,3947568⟩,
  ⟨3675546,3947504⟩,
  ⟨3675477,3947440⟩,
  ⟨3675409,3947376⟩,
  ⟨3675341,3947313⟩,
  ⟨3675273,3947249⟩,
  ⟨3675204,3947185⟩
]

theorem screenA247400Block07488_07520 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07488 screenA247400Boundary07520 screenA247400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7488 screenA247400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07520_07552 : List CellEndpoint := [
  ⟨3675136,3947122⟩,
  ⟨3675068,3947058⟩,
  ⟨3675000,3946994⟩,
  ⟨3674931,3946931⟩,
  ⟨3674863,3946867⟩,
  ⟨3674795,3946803⟩,
  ⟨3674727,3946740⟩,
  ⟨3674659,3946676⟩,
  ⟨3674591,3946612⟩,
  ⟨3674522,3946549⟩,
  ⟨3674454,3946485⟩,
  ⟨3674386,3946421⟩,
  ⟨3674318,3946358⟩,
  ⟨3674250,3946294⟩,
  ⟨3674182,3946231⟩,
  ⟨3674114,3946167⟩,
  ⟨3674045,3946103⟩,
  ⟨3673977,3946040⟩,
  ⟨3673909,3945976⟩,
  ⟨3673841,3945913⟩,
  ⟨3673773,3945849⟩,
  ⟨3673705,3945786⟩,
  ⟨3673637,3945722⟩,
  ⟨3673569,3945658⟩,
  ⟨3673501,3945595⟩,
  ⟨3673433,3945531⟩,
  ⟨3673365,3945468⟩,
  ⟨3673297,3945404⟩,
  ⟨3673229,3945341⟩,
  ⟨3673161,3945277⟩,
  ⟨3673093,3945214⟩,
  ⟨3673025,3945151⟩
]

theorem screenA247400Block07520_07552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07520 screenA247400Boundary07552 screenA247400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7520 screenA247400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07552_07584 : List CellEndpoint := [
  ⟨3672957,3945087⟩,
  ⟨3672889,3945024⟩,
  ⟨3672821,3944960⟩,
  ⟨3672753,3944897⟩,
  ⟨3672685,3944833⟩,
  ⟨3672617,3944770⟩,
  ⟨3672549,3944706⟩,
  ⟨3672481,3944643⟩,
  ⟨3672413,3944580⟩,
  ⟨3672345,3944516⟩,
  ⟨3672277,3944453⟩,
  ⟨3672209,3944389⟩,
  ⟨3672141,3944326⟩,
  ⟨3672073,3944263⟩,
  ⟨3672006,3944199⟩,
  ⟨3671938,3944136⟩,
  ⟨3671870,3944073⟩,
  ⟨3671802,3944009⟩,
  ⟨3671734,3943946⟩,
  ⟨3671666,3943883⟩,
  ⟨3671598,3943819⟩,
  ⟨3671531,3943756⟩,
  ⟨3671463,3943693⟩,
  ⟨3671395,3943629⟩,
  ⟨3671327,3943566⟩,
  ⟨3671259,3943503⟩,
  ⟨3671192,3943440⟩,
  ⟨3671124,3943376⟩,
  ⟨3671056,3943313⟩,
  ⟨3670988,3943250⟩,
  ⟨3670920,3943187⟩,
  ⟨3670853,3943123⟩
]

theorem screenA247400Block07552_07584 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07552 screenA247400Boundary07584 screenA247400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7552 screenA247400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07584_07616 : List CellEndpoint := [
  ⟨3670785,3943060⟩,
  ⟨3670717,3942997⟩,
  ⟨3670649,3942934⟩,
  ⟨3670582,3942871⟩,
  ⟨3670514,3942807⟩,
  ⟨3670446,3942744⟩,
  ⟨3670379,3942681⟩,
  ⟨3670311,3942618⟩,
  ⟨3670243,3942555⟩,
  ⟨3670175,3942492⟩,
  ⟨3670108,3942428⟩,
  ⟨3670040,3942365⟩,
  ⟨3669972,3942302⟩,
  ⟨3669905,3942239⟩,
  ⟨3669837,3942176⟩,
  ⟨3669770,3942113⟩,
  ⟨3669702,3942050⟩,
  ⟨3669634,3941987⟩,
  ⟨3669567,3941923⟩,
  ⟨3669499,3941860⟩,
  ⟨3669431,3941797⟩,
  ⟨3669364,3941734⟩,
  ⟨3669296,3941671⟩,
  ⟨3669229,3941608⟩,
  ⟨3669161,3941545⟩,
  ⟨3669094,3941482⟩,
  ⟨3669026,3941419⟩,
  ⟨3668958,3941356⟩,
  ⟨3668891,3941293⟩,
  ⟨3668823,3941230⟩,
  ⟨3668756,3941167⟩,
  ⟨3668688,3941104⟩
]

theorem screenA247400Block07584_07616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07584 screenA247400Boundary07616 screenA247400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7584 screenA247400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07616_07648 : List CellEndpoint := [
  ⟨3668621,3941041⟩,
  ⟨3668553,3940978⟩,
  ⟨3668486,3940915⟩,
  ⟨3668418,3940852⟩,
  ⟨3668351,3940789⟩,
  ⟨3668283,3940726⟩,
  ⟨3668216,3940663⟩,
  ⟨3668149,3940600⟩,
  ⟨3668081,3940537⟩,
  ⟨3668014,3940474⟩,
  ⟨3667946,3940411⟩,
  ⟨3667879,3940349⟩,
  ⟨3667811,3940286⟩,
  ⟨3667744,3940223⟩,
  ⟨3667677,3940160⟩,
  ⟨3667609,3940097⟩,
  ⟨3667542,3940034⟩,
  ⟨3667474,3939971⟩,
  ⟨3667407,3939908⟩,
  ⟨3667340,3939846⟩,
  ⟨3667272,3939783⟩,
  ⟨3667205,3939720⟩,
  ⟨3667138,3939657⟩,
  ⟨3667070,3939594⟩,
  ⟨3667003,3939531⟩,
  ⟨3666936,3939469⟩,
  ⟨3666868,3939406⟩,
  ⟨3666801,3939343⟩,
  ⟨3666734,3939280⟩,
  ⟨3666666,3939218⟩,
  ⟨3666599,3939155⟩,
  ⟨3666532,3939092⟩
]

theorem screenA247400Block07616_07648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07616 screenA247400Boundary07648 screenA247400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7616 screenA247400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07648_07680 : List CellEndpoint := [
  ⟨3666465,3939029⟩,
  ⟨3666397,3938967⟩,
  ⟨3666330,3938904⟩,
  ⟨3666263,3938841⟩,
  ⟨3666196,3938778⟩,
  ⟨3666128,3938716⟩,
  ⟨3666061,3938653⟩,
  ⟨3665994,3938590⟩,
  ⟨3665927,3938527⟩,
  ⟨3665860,3938465⟩,
  ⟨3665792,3938402⟩,
  ⟨3665725,3938339⟩,
  ⟨3665658,3938277⟩,
  ⟨3665591,3938214⟩,
  ⟨3665524,3938151⟩,
  ⟨3665457,3938089⟩,
  ⟨3665389,3938026⟩,
  ⟨3665322,3937964⟩,
  ⟨3665255,3937901⟩,
  ⟨3665188,3937838⟩,
  ⟨3665121,3937776⟩,
  ⟨3665054,3937713⟩,
  ⟨3664987,3937651⟩,
  ⟨3664920,3937588⟩,
  ⟨3664852,3937525⟩,
  ⟨3664785,3937463⟩,
  ⟨3664718,3937400⟩,
  ⟨3664651,3937338⟩,
  ⟨3664584,3937275⟩,
  ⟨3664517,3937213⟩,
  ⟨3664450,3937150⟩,
  ⟨3664383,3937088⟩
]

theorem screenA247400Block07648_07680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07648 screenA247400Boundary07680 screenA247400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7648 screenA247400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07168_07232 : List CellEndpoint := screenA247400Rows07168_07200++screenA247400Rows07200_07232
theorem screenA247400Block07168_07232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary07232 screenA247400Rows07168_07232 :=
  screenA247400Block07168_07200.append screenA247400Block07200_07232

def screenA247400Rows07232_07296 : List CellEndpoint := screenA247400Rows07232_07264++screenA247400Rows07264_07296
theorem screenA247400Block07232_07296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07232 screenA247400Boundary07296 screenA247400Rows07232_07296 :=
  screenA247400Block07232_07264.append screenA247400Block07264_07296

def screenA247400Rows07168_07296 : List CellEndpoint := screenA247400Rows07168_07232++screenA247400Rows07232_07296
theorem screenA247400Block07168_07296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary07296 screenA247400Rows07168_07296 :=
  screenA247400Block07168_07232.append screenA247400Block07232_07296

def screenA247400Rows07296_07360 : List CellEndpoint := screenA247400Rows07296_07328++screenA247400Rows07328_07360
theorem screenA247400Block07296_07360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07296 screenA247400Boundary07360 screenA247400Rows07296_07360 :=
  screenA247400Block07296_07328.append screenA247400Block07328_07360

def screenA247400Rows07360_07424 : List CellEndpoint := screenA247400Rows07360_07392++screenA247400Rows07392_07424
theorem screenA247400Block07360_07424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07360 screenA247400Boundary07424 screenA247400Rows07360_07424 :=
  screenA247400Block07360_07392.append screenA247400Block07392_07424

def screenA247400Rows07296_07424 : List CellEndpoint := screenA247400Rows07296_07360++screenA247400Rows07360_07424
theorem screenA247400Block07296_07424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07296 screenA247400Boundary07424 screenA247400Rows07296_07424 :=
  screenA247400Block07296_07360.append screenA247400Block07360_07424

def screenA247400Rows07168_07424 : List CellEndpoint := screenA247400Rows07168_07296++screenA247400Rows07296_07424
theorem screenA247400Block07168_07424 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary07424 screenA247400Rows07168_07424 :=
  screenA247400Block07168_07296.append screenA247400Block07296_07424

def screenA247400Rows07424_07488 : List CellEndpoint := screenA247400Rows07424_07456++screenA247400Rows07456_07488
theorem screenA247400Block07424_07488 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07424 screenA247400Boundary07488 screenA247400Rows07424_07488 :=
  screenA247400Block07424_07456.append screenA247400Block07456_07488

def screenA247400Rows07488_07552 : List CellEndpoint := screenA247400Rows07488_07520++screenA247400Rows07520_07552
theorem screenA247400Block07488_07552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07488 screenA247400Boundary07552 screenA247400Rows07488_07552 :=
  screenA247400Block07488_07520.append screenA247400Block07520_07552

def screenA247400Rows07424_07552 : List CellEndpoint := screenA247400Rows07424_07488++screenA247400Rows07488_07552
theorem screenA247400Block07424_07552 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07424 screenA247400Boundary07552 screenA247400Rows07424_07552 :=
  screenA247400Block07424_07488.append screenA247400Block07488_07552

def screenA247400Rows07552_07616 : List CellEndpoint := screenA247400Rows07552_07584++screenA247400Rows07584_07616
theorem screenA247400Block07552_07616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07552 screenA247400Boundary07616 screenA247400Rows07552_07616 :=
  screenA247400Block07552_07584.append screenA247400Block07584_07616

def screenA247400Rows07616_07680 : List CellEndpoint := screenA247400Rows07616_07648++screenA247400Rows07648_07680
theorem screenA247400Block07616_07680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07616 screenA247400Boundary07680 screenA247400Rows07616_07680 :=
  screenA247400Block07616_07648.append screenA247400Block07648_07680

def screenA247400Rows07552_07680 : List CellEndpoint := screenA247400Rows07552_07616++screenA247400Rows07616_07680
theorem screenA247400Block07552_07680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07552 screenA247400Boundary07680 screenA247400Rows07552_07680 :=
  screenA247400Block07552_07616.append screenA247400Block07616_07680

def screenA247400Rows07424_07680 : List CellEndpoint := screenA247400Rows07424_07552++screenA247400Rows07552_07680
theorem screenA247400Block07424_07680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07424 screenA247400Boundary07680 screenA247400Rows07424_07680 :=
  screenA247400Block07424_07552.append screenA247400Block07552_07680

def screenA247400Rows07168_07680 : List CellEndpoint := screenA247400Rows07168_07424++screenA247400Rows07424_07680
theorem screenA247400Block07168_07680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary07680 screenA247400Rows07168_07680 :=
  screenA247400Block07168_07424.append screenA247400Block07424_07680

end V8.RealModel.ScreenGrid
