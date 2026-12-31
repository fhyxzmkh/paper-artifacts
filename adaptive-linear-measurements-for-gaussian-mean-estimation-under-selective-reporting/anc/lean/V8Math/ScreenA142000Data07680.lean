import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows07680_07712 : List CellEndpoint := [
  ⟨3510203,3793056⟩,
  ⟨3510133,3792991⟩,
  ⟨3510064,3792926⟩,
  ⟨3509994,3792862⟩,
  ⟨3509924,3792797⟩,
  ⟨3509855,3792732⟩,
  ⟨3509785,3792668⟩,
  ⟨3509715,3792603⟩,
  ⟨3509646,3792539⟩,
  ⟨3509576,3792474⟩,
  ⟨3509506,3792410⟩,
  ⟨3509437,3792345⟩,
  ⟨3509367,3792280⟩,
  ⟨3509297,3792216⟩,
  ⟨3509228,3792151⟩,
  ⟨3509158,3792087⟩,
  ⟨3509088,3792022⟩,
  ⟨3509019,3791958⟩,
  ⟨3508949,3791893⟩,
  ⟨3508880,3791829⟩,
  ⟨3508810,3791764⟩,
  ⟨3508740,3791700⟩,
  ⟨3508671,3791635⟩,
  ⟨3508601,3791571⟩,
  ⟨3508532,3791506⟩,
  ⟨3508462,3791442⟩,
  ⟨3508393,3791377⟩,
  ⟨3508323,3791313⟩,
  ⟨3508254,3791249⟩,
  ⟨3508184,3791184⟩,
  ⟨3508114,3791120⟩,
  ⟨3508045,3791055⟩
]

theorem screenA142000Block07680_07712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07680 screenA142000Boundary07712 screenA142000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7680 screenA142000Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07712_07744 : List CellEndpoint := [
  ⟨3507975,3790991⟩,
  ⟨3507906,3790926⟩,
  ⟨3507836,3790862⟩,
  ⟨3507767,3790798⟩,
  ⟨3507698,3790733⟩,
  ⟨3507628,3790669⟩,
  ⟨3507559,3790605⟩,
  ⟨3507489,3790540⟩,
  ⟨3507420,3790476⟩,
  ⟨3507350,3790412⟩,
  ⟨3507281,3790347⟩,
  ⟨3507211,3790283⟩,
  ⟨3507142,3790219⟩,
  ⟨3507073,3790154⟩,
  ⟨3507003,3790090⟩,
  ⟨3506934,3790026⟩,
  ⟨3506864,3789961⟩,
  ⟨3506795,3789897⟩,
  ⟨3506726,3789833⟩,
  ⟨3506656,3789769⟩,
  ⟨3506587,3789704⟩,
  ⟨3506518,3789640⟩,
  ⟨3506448,3789576⟩,
  ⟨3506379,3789512⟩,
  ⟨3506310,3789447⟩,
  ⟨3506240,3789383⟩,
  ⟨3506171,3789319⟩,
  ⟨3506102,3789255⟩,
  ⟨3506032,3789190⟩,
  ⟨3505963,3789126⟩,
  ⟨3505894,3789062⟩,
  ⟨3505825,3788998⟩
]

theorem screenA142000Block07712_07744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07712 screenA142000Boundary07744 screenA142000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7712 screenA142000Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07744_07776 : List CellEndpoint := [
  ⟨3505755,3788934⟩,
  ⟨3505686,3788870⟩,
  ⟨3505617,3788805⟩,
  ⟨3505548,3788741⟩,
  ⟨3505478,3788677⟩,
  ⟨3505409,3788613⟩,
  ⟨3505340,3788549⟩,
  ⟨3505271,3788485⟩,
  ⟨3505201,3788421⟩,
  ⟨3505132,3788357⟩,
  ⟨3505063,3788292⟩,
  ⟨3504994,3788228⟩,
  ⟨3504925,3788164⟩,
  ⟨3504856,3788100⟩,
  ⟨3504786,3788036⟩,
  ⟨3504717,3787972⟩,
  ⟨3504648,3787908⟩,
  ⟨3504579,3787844⟩,
  ⟨3504510,3787780⟩,
  ⟨3504441,3787716⟩,
  ⟨3504372,3787652⟩,
  ⟨3504303,3787588⟩,
  ⟨3504233,3787524⟩,
  ⟨3504164,3787460⟩,
  ⟨3504095,3787396⟩,
  ⟨3504026,3787332⟩,
  ⟨3503957,3787268⟩,
  ⟨3503888,3787204⟩,
  ⟨3503819,3787140⟩,
  ⟨3503750,3787076⟩,
  ⟨3503681,3787012⟩,
  ⟨3503612,3786948⟩
]

theorem screenA142000Block07744_07776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07744 screenA142000Boundary07776 screenA142000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7744 screenA142000Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07776_07808 : List CellEndpoint := [
  ⟨3503543,3786884⟩,
  ⟨3503474,3786820⟩,
  ⟨3503405,3786756⟩,
  ⟨3503336,3786692⟩,
  ⟨3503267,3786628⟩,
  ⟨3503198,3786565⟩,
  ⟨3503129,3786501⟩,
  ⟨3503060,3786437⟩,
  ⟨3502991,3786373⟩,
  ⟨3502922,3786309⟩,
  ⟨3502853,3786245⟩,
  ⟨3502784,3786181⟩,
  ⟨3502715,3786117⟩,
  ⟨3502646,3786054⟩,
  ⟨3502577,3785990⟩,
  ⟨3502508,3785926⟩,
  ⟨3502440,3785862⟩,
  ⟨3502371,3785798⟩,
  ⟨3502302,3785734⟩,
  ⟨3502233,3785671⟩,
  ⟨3502164,3785607⟩,
  ⟨3502095,3785543⟩,
  ⟨3502026,3785479⟩,
  ⟨3501957,3785415⟩,
  ⟨3501889,3785352⟩,
  ⟨3501820,3785288⟩,
  ⟨3501751,3785224⟩,
  ⟨3501682,3785160⟩,
  ⟨3501613,3785097⟩,
  ⟨3501544,3785033⟩,
  ⟨3501476,3784969⟩,
  ⟨3501407,3784906⟩
]

theorem screenA142000Block07776_07808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07776 screenA142000Boundary07808 screenA142000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7776 screenA142000Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07808_07840 : List CellEndpoint := [
  ⟨3501338,3784842⟩,
  ⟨3501269,3784778⟩,
  ⟨3501200,3784714⟩,
  ⟨3501132,3784651⟩,
  ⟨3501063,3784587⟩,
  ⟨3500994,3784523⟩,
  ⟨3500925,3784460⟩,
  ⟨3500857,3784396⟩,
  ⟨3500788,3784332⟩,
  ⟨3500719,3784269⟩,
  ⟨3500650,3784205⟩,
  ⟨3500582,3784142⟩,
  ⟨3500513,3784078⟩,
  ⟨3500444,3784014⟩,
  ⟨3500376,3783951⟩,
  ⟨3500307,3783887⟩,
  ⟨3500238,3783824⟩,
  ⟨3500170,3783760⟩,
  ⟨3500101,3783696⟩,
  ⟨3500032,3783633⟩,
  ⟨3499964,3783569⟩,
  ⟨3499895,3783506⟩,
  ⟨3499826,3783442⟩,
  ⟨3499758,3783379⟩,
  ⟨3499689,3783315⟩,
  ⟨3499621,3783252⟩,
  ⟨3499552,3783188⟩,
  ⟨3499483,3783124⟩,
  ⟨3499415,3783061⟩,
  ⟨3499346,3782997⟩,
  ⟨3499278,3782934⟩,
  ⟨3499209,3782871⟩
]

theorem screenA142000Block07808_07840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07808 screenA142000Boundary07840 screenA142000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7808 screenA142000Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07840_07872 : List CellEndpoint := [
  ⟨3499140,3782807⟩,
  ⟨3499072,3782744⟩,
  ⟨3499003,3782680⟩,
  ⟨3498935,3782617⟩,
  ⟨3498866,3782553⟩,
  ⟨3498798,3782490⟩,
  ⟨3498729,3782426⟩,
  ⟨3498661,3782363⟩,
  ⟨3498592,3782299⟩,
  ⟨3498524,3782236⟩,
  ⟨3498455,3782173⟩,
  ⟨3498387,3782109⟩,
  ⟨3498318,3782046⟩,
  ⟨3498250,3781982⟩,
  ⟨3498181,3781919⟩,
  ⟨3498113,3781856⟩,
  ⟨3498045,3781792⟩,
  ⟨3497976,3781729⟩,
  ⟨3497908,3781666⟩,
  ⟨3497839,3781602⟩,
  ⟨3497771,3781539⟩,
  ⟨3497703,3781476⟩,
  ⟨3497634,3781412⟩,
  ⟨3497566,3781349⟩,
  ⟨3497497,3781286⟩,
  ⟨3497429,3781222⟩,
  ⟨3497361,3781159⟩,
  ⟨3497292,3781096⟩,
  ⟨3497224,3781033⟩,
  ⟨3497156,3780969⟩,
  ⟨3497087,3780906⟩,
  ⟨3497019,3780843⟩
]

theorem screenA142000Block07840_07872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07840 screenA142000Boundary07872 screenA142000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7840 screenA142000Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07872_07904 : List CellEndpoint := [
  ⟨3496951,3780780⟩,
  ⟨3496882,3780716⟩,
  ⟨3496814,3780653⟩,
  ⟨3496746,3780590⟩,
  ⟨3496677,3780527⟩,
  ⟨3496609,3780463⟩,
  ⟨3496541,3780400⟩,
  ⟨3496472,3780337⟩,
  ⟨3496404,3780274⟩,
  ⟨3496336,3780211⟩,
  ⟨3496268,3780147⟩,
  ⟨3496199,3780084⟩,
  ⟨3496131,3780021⟩,
  ⟨3496063,3779958⟩,
  ⟨3495995,3779895⟩,
  ⟨3495927,3779832⟩,
  ⟨3495858,3779768⟩,
  ⟨3495790,3779705⟩,
  ⟨3495722,3779642⟩,
  ⟨3495654,3779579⟩,
  ⟨3495586,3779516⟩,
  ⟨3495517,3779453⟩,
  ⟨3495449,3779390⟩,
  ⟨3495381,3779327⟩,
  ⟨3495313,3779264⟩,
  ⟨3495245,3779201⟩,
  ⟨3495177,3779137⟩,
  ⟨3495109,3779074⟩,
  ⟨3495040,3779011⟩,
  ⟨3494972,3778948⟩,
  ⟨3494904,3778885⟩,
  ⟨3494836,3778822⟩
]

theorem screenA142000Block07872_07904 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07872 screenA142000Boundary07904 screenA142000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7872 screenA142000Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07904_07936 : List CellEndpoint := [
  ⟨3494768,3778759⟩,
  ⟨3494700,3778696⟩,
  ⟨3494632,3778633⟩,
  ⟨3494564,3778570⟩,
  ⟨3494496,3778507⟩,
  ⟨3494428,3778444⟩,
  ⟨3494360,3778381⟩,
  ⟨3494291,3778318⟩,
  ⟨3494223,3778255⟩,
  ⟨3494155,3778192⟩,
  ⟨3494087,3778129⟩,
  ⟨3494019,3778066⟩,
  ⟨3493951,3778003⟩,
  ⟨3493883,3777941⟩,
  ⟨3493815,3777878⟩,
  ⟨3493747,3777815⟩,
  ⟨3493679,3777752⟩,
  ⟨3493611,3777689⟩,
  ⟨3493543,3777626⟩,
  ⟨3493475,3777563⟩,
  ⟨3493407,3777500⟩,
  ⟨3493340,3777437⟩,
  ⟨3493272,3777374⟩,
  ⟨3493204,3777312⟩,
  ⟨3493136,3777249⟩,
  ⟨3493068,3777186⟩,
  ⟨3493000,3777123⟩,
  ⟨3492932,3777060⟩,
  ⟨3492864,3776997⟩,
  ⟨3492796,3776935⟩,
  ⟨3492728,3776872⟩,
  ⟨3492660,3776809⟩
]

theorem screenA142000Block07904_07936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07904 screenA142000Boundary07936 screenA142000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7904 screenA142000Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07936_07968 : List CellEndpoint := [
  ⟨3492593,3776746⟩,
  ⟨3492525,3776683⟩,
  ⟨3492457,3776621⟩,
  ⟨3492389,3776558⟩,
  ⟨3492321,3776495⟩,
  ⟨3492253,3776432⟩,
  ⟨3492185,3776370⟩,
  ⟨3492118,3776307⟩,
  ⟨3492050,3776244⟩,
  ⟨3491982,3776181⟩,
  ⟨3491914,3776119⟩,
  ⟨3491846,3776056⟩,
  ⟨3491779,3775993⟩,
  ⟨3491711,3775930⟩,
  ⟨3491643,3775868⟩,
  ⟨3491575,3775805⟩,
  ⟨3491508,3775742⟩,
  ⟨3491440,3775680⟩,
  ⟨3491372,3775617⟩,
  ⟨3491304,3775554⟩,
  ⟨3491237,3775492⟩,
  ⟨3491169,3775429⟩,
  ⟨3491101,3775366⟩,
  ⟨3491034,3775304⟩,
  ⟨3490966,3775241⟩,
  ⟨3490898,3775178⟩,
  ⟨3490830,3775116⟩,
  ⟨3490763,3775053⟩,
  ⟨3490695,3774991⟩,
  ⟨3490627,3774928⟩,
  ⟨3490560,3774865⟩,
  ⟨3490492,3774803⟩
]

theorem screenA142000Block07936_07968 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07936 screenA142000Boundary07968 screenA142000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7936 screenA142000Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07968_08000 : List CellEndpoint := [
  ⟨3490425,3774740⟩,
  ⟨3490357,3774678⟩,
  ⟨3490289,3774615⟩,
  ⟨3490222,3774553⟩,
  ⟨3490154,3774490⟩,
  ⟨3490086,3774427⟩,
  ⟨3490019,3774365⟩,
  ⟨3489951,3774302⟩,
  ⟨3489884,3774240⟩,
  ⟨3489816,3774177⟩,
  ⟨3489749,3774115⟩,
  ⟨3489681,3774052⟩,
  ⟨3489613,3773990⟩,
  ⟨3489546,3773927⟩,
  ⟨3489478,3773865⟩,
  ⟨3489411,3773802⟩,
  ⟨3489343,3773740⟩,
  ⟨3489276,3773678⟩,
  ⟨3489208,3773615⟩,
  ⟨3489141,3773553⟩,
  ⟨3489073,3773490⟩,
  ⟨3489006,3773428⟩,
  ⟨3488938,3773365⟩,
  ⟨3488871,3773303⟩,
  ⟨3488803,3773240⟩,
  ⟨3488736,3773178⟩,
  ⟨3488668,3773116⟩,
  ⟨3488601,3773053⟩,
  ⟨3488533,3772991⟩,
  ⟨3488466,3772929⟩,
  ⟨3488399,3772866⟩,
  ⟨3488331,3772804⟩
]

theorem screenA142000Block07968_08000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07968 screenA142000Boundary08000 screenA142000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7968 screenA142000Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08000_08032 : List CellEndpoint := [
  ⟨3488264,3772741⟩,
  ⟨3488196,3772679⟩,
  ⟨3488129,3772617⟩,
  ⟨3488062,3772554⟩,
  ⟨3487994,3772492⟩,
  ⟨3487927,3772430⟩,
  ⟨3487859,3772367⟩,
  ⟨3487792,3772305⟩,
  ⟨3487725,3772243⟩,
  ⟨3487657,3772181⟩,
  ⟨3487590,3772118⟩,
  ⟨3487523,3772056⟩,
  ⟨3487455,3771994⟩,
  ⟨3487388,3771931⟩,
  ⟨3487321,3771869⟩,
  ⟨3487253,3771807⟩,
  ⟨3487186,3771745⟩,
  ⟨3487119,3771682⟩,
  ⟨3487051,3771620⟩,
  ⟨3486984,3771558⟩,
  ⟨3486917,3771496⟩,
  ⟨3486849,3771434⟩,
  ⟨3486782,3771371⟩,
  ⟨3486715,3771309⟩,
  ⟨3486648,3771247⟩,
  ⟨3486580,3771185⟩,
  ⟨3486513,3771123⟩,
  ⟨3486446,3771060⟩,
  ⟨3486379,3770998⟩,
  ⟨3486311,3770936⟩,
  ⟨3486244,3770874⟩,
  ⟨3486177,3770812⟩
]

theorem screenA142000Block08000_08032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08000 screenA142000Boundary08032 screenA142000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8000 screenA142000Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08032_08064 : List CellEndpoint := [
  ⟨3486110,3770750⟩,
  ⟨3486043,3770688⟩,
  ⟨3485975,3770625⟩,
  ⟨3485908,3770563⟩,
  ⟨3485841,3770501⟩,
  ⟨3485774,3770439⟩,
  ⟨3485707,3770377⟩,
  ⟨3485640,3770315⟩,
  ⟨3485572,3770253⟩,
  ⟨3485505,3770191⟩,
  ⟨3485438,3770129⟩,
  ⟨3485371,3770067⟩,
  ⟨3485304,3770005⟩,
  ⟨3485237,3769942⟩,
  ⟨3485170,3769880⟩,
  ⟨3485103,3769818⟩,
  ⟨3485036,3769756⟩,
  ⟨3484968,3769694⟩,
  ⟨3484901,3769632⟩,
  ⟨3484834,3769570⟩,
  ⟨3484767,3769508⟩,
  ⟨3484700,3769446⟩,
  ⟨3484633,3769384⟩,
  ⟨3484566,3769322⟩,
  ⟨3484499,3769260⟩,
  ⟨3484432,3769198⟩,
  ⟨3484365,3769136⟩,
  ⟨3484298,3769075⟩,
  ⟨3484231,3769013⟩,
  ⟨3484164,3768951⟩,
  ⟨3484097,3768889⟩,
  ⟨3484030,3768827⟩
]

theorem screenA142000Block08032_08064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08032 screenA142000Boundary08064 screenA142000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8032 screenA142000Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08064_08096 : List CellEndpoint := [
  ⟨3483963,3768765⟩,
  ⟨3483896,3768703⟩,
  ⟨3483829,3768641⟩,
  ⟨3483762,3768579⟩,
  ⟨3483695,3768517⟩,
  ⟨3483628,3768455⟩,
  ⟨3483561,3768393⟩,
  ⟨3483494,3768332⟩,
  ⟨3483428,3768270⟩,
  ⟨3483361,3768208⟩,
  ⟨3483294,3768146⟩,
  ⟨3483227,3768084⟩,
  ⟨3483160,3768022⟩,
  ⟨3483093,3767961⟩,
  ⟨3483026,3767899⟩,
  ⟨3482959,3767837⟩,
  ⟨3482892,3767775⟩,
  ⟨3482826,3767713⟩,
  ⟨3482759,3767651⟩,
  ⟨3482692,3767590⟩,
  ⟨3482625,3767528⟩,
  ⟨3482558,3767466⟩,
  ⟨3482491,3767404⟩,
  ⟨3482425,3767343⟩,
  ⟨3482358,3767281⟩,
  ⟨3482291,3767219⟩,
  ⟨3482224,3767157⟩,
  ⟨3482157,3767096⟩,
  ⟨3482091,3767034⟩,
  ⟨3482024,3766972⟩,
  ⟨3481957,3766910⟩,
  ⟨3481890,3766849⟩
]

theorem screenA142000Block08064_08096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08064 screenA142000Boundary08096 screenA142000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8064 screenA142000Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08096_08128 : List CellEndpoint := [
  ⟨3481824,3766787⟩,
  ⟨3481757,3766725⟩,
  ⟨3481690,3766664⟩,
  ⟨3481623,3766602⟩,
  ⟨3481557,3766540⟩,
  ⟨3481490,3766479⟩,
  ⟨3481423,3766417⟩,
  ⟨3481357,3766355⟩,
  ⟨3481290,3766294⟩,
  ⟨3481223,3766232⟩,
  ⟨3481156,3766170⟩,
  ⟨3481090,3766109⟩,
  ⟨3481023,3766047⟩,
  ⟨3480956,3765985⟩,
  ⟨3480890,3765924⟩,
  ⟨3480823,3765862⟩,
  ⟨3480756,3765801⟩,
  ⟨3480690,3765739⟩,
  ⟨3480623,3765677⟩,
  ⟨3480557,3765616⟩,
  ⟨3480490,3765554⟩,
  ⟨3480423,3765493⟩,
  ⟨3480357,3765431⟩,
  ⟨3480290,3765370⟩,
  ⟨3480223,3765308⟩,
  ⟨3480157,3765247⟩,
  ⟨3480090,3765185⟩,
  ⟨3480024,3765124⟩,
  ⟨3479957,3765062⟩,
  ⟨3479890,3765000⟩,
  ⟨3479824,3764939⟩,
  ⟨3479757,3764877⟩
]

theorem screenA142000Block08096_08128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08096 screenA142000Boundary08128 screenA142000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8096 screenA142000Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08128_08160 : List CellEndpoint := [
  ⟨3479691,3764816⟩,
  ⟨3479624,3764755⟩,
  ⟨3479558,3764693⟩,
  ⟨3479491,3764632⟩,
  ⟨3479425,3764570⟩,
  ⟨3479358,3764509⟩,
  ⟨3479292,3764447⟩,
  ⟨3479225,3764386⟩,
  ⟨3479159,3764324⟩,
  ⟨3479092,3764263⟩,
  ⟨3479026,3764201⟩,
  ⟨3478959,3764140⟩,
  ⟨3478893,3764079⟩,
  ⟨3478826,3764017⟩,
  ⟨3478760,3763956⟩,
  ⟨3478693,3763894⟩,
  ⟨3478627,3763833⟩,
  ⟨3478561,3763772⟩,
  ⟨3478494,3763710⟩,
  ⟨3478428,3763649⟩,
  ⟨3478361,3763588⟩,
  ⟨3478295,3763526⟩,
  ⟨3478228,3763465⟩,
  ⟨3478162,3763404⟩,
  ⟨3478096,3763342⟩,
  ⟨3478029,3763281⟩,
  ⟨3477963,3763220⟩,
  ⟨3477897,3763158⟩,
  ⟨3477830,3763097⟩,
  ⟨3477764,3763036⟩,
  ⟨3477698,3762974⟩,
  ⟨3477631,3762913⟩
]

theorem screenA142000Block08128_08160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08128 screenA142000Boundary08160 screenA142000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8128 screenA142000Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08160_08192 : List CellEndpoint := [
  ⟨3477565,3762852⟩,
  ⟨3477499,3762791⟩,
  ⟨3477432,3762729⟩,
  ⟨3477366,3762668⟩,
  ⟨3477300,3762607⟩,
  ⟨3477233,3762546⟩,
  ⟨3477167,3762484⟩,
  ⟨3477101,3762423⟩,
  ⟨3477035,3762362⟩,
  ⟨3476968,3762301⟩,
  ⟨3476902,3762239⟩,
  ⟨3476836,3762178⟩,
  ⟨3476769,3762117⟩,
  ⟨3476703,3762056⟩,
  ⟨3476637,3761995⟩,
  ⟨3476571,3761933⟩,
  ⟨3476505,3761872⟩,
  ⟨3476438,3761811⟩,
  ⟨3476372,3761750⟩,
  ⟨3476306,3761689⟩,
  ⟨3476240,3761628⟩,
  ⟨3476174,3761567⟩,
  ⟨3476107,3761505⟩,
  ⟨3476041,3761444⟩,
  ⟨3475975,3761383⟩,
  ⟨3475909,3761322⟩,
  ⟨3475843,3761261⟩,
  ⟨3475777,3761200⟩,
  ⟨3475711,3761139⟩,
  ⟨3475644,3761078⟩,
  ⟨3475578,3761017⟩,
  ⟨3475512,3760956⟩
]

theorem screenA142000Block08160_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08160 screenA142000Boundary08192 screenA142000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8160 screenA142000Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07680_07744 : List CellEndpoint := screenA142000Rows07680_07712++screenA142000Rows07712_07744
theorem screenA142000Block07680_07744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07680 screenA142000Boundary07744 screenA142000Rows07680_07744 :=
  screenA142000Block07680_07712.append screenA142000Block07712_07744

def screenA142000Rows07744_07808 : List CellEndpoint := screenA142000Rows07744_07776++screenA142000Rows07776_07808
theorem screenA142000Block07744_07808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07744 screenA142000Boundary07808 screenA142000Rows07744_07808 :=
  screenA142000Block07744_07776.append screenA142000Block07776_07808

def screenA142000Rows07680_07808 : List CellEndpoint := screenA142000Rows07680_07744++screenA142000Rows07744_07808
theorem screenA142000Block07680_07808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07680 screenA142000Boundary07808 screenA142000Rows07680_07808 :=
  screenA142000Block07680_07744.append screenA142000Block07744_07808

def screenA142000Rows07808_07872 : List CellEndpoint := screenA142000Rows07808_07840++screenA142000Rows07840_07872
theorem screenA142000Block07808_07872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07808 screenA142000Boundary07872 screenA142000Rows07808_07872 :=
  screenA142000Block07808_07840.append screenA142000Block07840_07872

def screenA142000Rows07872_07936 : List CellEndpoint := screenA142000Rows07872_07904++screenA142000Rows07904_07936
theorem screenA142000Block07872_07936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07872 screenA142000Boundary07936 screenA142000Rows07872_07936 :=
  screenA142000Block07872_07904.append screenA142000Block07904_07936

def screenA142000Rows07808_07936 : List CellEndpoint := screenA142000Rows07808_07872++screenA142000Rows07872_07936
theorem screenA142000Block07808_07936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07808 screenA142000Boundary07936 screenA142000Rows07808_07936 :=
  screenA142000Block07808_07872.append screenA142000Block07872_07936

def screenA142000Rows07680_07936 : List CellEndpoint := screenA142000Rows07680_07808++screenA142000Rows07808_07936
theorem screenA142000Block07680_07936 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07680 screenA142000Boundary07936 screenA142000Rows07680_07936 :=
  screenA142000Block07680_07808.append screenA142000Block07808_07936

def screenA142000Rows07936_08000 : List CellEndpoint := screenA142000Rows07936_07968++screenA142000Rows07968_08000
theorem screenA142000Block07936_08000 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07936 screenA142000Boundary08000 screenA142000Rows07936_08000 :=
  screenA142000Block07936_07968.append screenA142000Block07968_08000

def screenA142000Rows08000_08064 : List CellEndpoint := screenA142000Rows08000_08032++screenA142000Rows08032_08064
theorem screenA142000Block08000_08064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08000 screenA142000Boundary08064 screenA142000Rows08000_08064 :=
  screenA142000Block08000_08032.append screenA142000Block08032_08064

def screenA142000Rows07936_08064 : List CellEndpoint := screenA142000Rows07936_08000++screenA142000Rows08000_08064
theorem screenA142000Block07936_08064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07936 screenA142000Boundary08064 screenA142000Rows07936_08064 :=
  screenA142000Block07936_08000.append screenA142000Block08000_08064

def screenA142000Rows08064_08128 : List CellEndpoint := screenA142000Rows08064_08096++screenA142000Rows08096_08128
theorem screenA142000Block08064_08128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08064 screenA142000Boundary08128 screenA142000Rows08064_08128 :=
  screenA142000Block08064_08096.append screenA142000Block08096_08128

def screenA142000Rows08128_08192 : List CellEndpoint := screenA142000Rows08128_08160++screenA142000Rows08160_08192
theorem screenA142000Block08128_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08128 screenA142000Boundary08192 screenA142000Rows08128_08192 :=
  screenA142000Block08128_08160.append screenA142000Block08160_08192

def screenA142000Rows08064_08192 : List CellEndpoint := screenA142000Rows08064_08128++screenA142000Rows08128_08192
theorem screenA142000Block08064_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08064 screenA142000Boundary08192 screenA142000Rows08064_08192 :=
  screenA142000Block08064_08128.append screenA142000Block08128_08192

def screenA142000Rows07936_08192 : List CellEndpoint := screenA142000Rows07936_08064++screenA142000Rows08064_08192
theorem screenA142000Block07936_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07936 screenA142000Boundary08192 screenA142000Rows07936_08192 :=
  screenA142000Block07936_08064.append screenA142000Block08064_08192

def screenA142000Rows07680_08192 : List CellEndpoint := screenA142000Rows07680_07936++screenA142000Rows07936_08192
theorem screenA142000Block07680_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07680 screenA142000Boundary08192 screenA142000Rows07680_08192 :=
  screenA142000Block07680_07936.append screenA142000Block07936_08192

end V8.RealModel.ScreenGrid
