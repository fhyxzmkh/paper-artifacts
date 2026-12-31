import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows12288_12320 : List CellEndpoint := [
  ⟨3208073,3518726⟩,
  ⟨3208024,3518683⟩,
  ⟨3207975,3518640⟩,
  ⟨3207927,3518597⟩,
  ⟨3207878,3518554⟩,
  ⟨3207829,3518510⟩,
  ⟨3207780,3518467⟩,
  ⟨3207731,3518424⟩,
  ⟨3207682,3518381⟩,
  ⟨3207634,3518338⟩,
  ⟨3207585,3518295⟩,
  ⟨3207536,3518251⟩,
  ⟨3207487,3518208⟩,
  ⟨3207438,3518165⟩,
  ⟨3207389,3518122⟩,
  ⟨3207341,3518079⟩,
  ⟨3207292,3518036⟩,
  ⟨3207243,3517993⟩,
  ⟨3207194,3517949⟩,
  ⟨3207145,3517906⟩,
  ⟨3207097,3517863⟩,
  ⟨3207048,3517820⟩,
  ⟨3206999,3517777⟩,
  ⟨3206950,3517734⟩,
  ⟨3206902,3517691⟩,
  ⟨3206853,3517648⟩,
  ⟨3206804,3517605⟩,
  ⟨3206755,3517561⟩,
  ⟨3206706,3517518⟩,
  ⟨3206658,3517475⟩,
  ⟨3206609,3517432⟩,
  ⟨3206560,3517389⟩
]

theorem screenA125000Block12288_12320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary12320 screenA125000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12288 screenA125000Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12320_12352 : List CellEndpoint := [
  ⟨3206511,3517346⟩,
  ⟨3206463,3517303⟩,
  ⟨3206414,3517260⟩,
  ⟨3206365,3517217⟩,
  ⟨3206316,3517174⟩,
  ⟨3206268,3517131⟩,
  ⟨3206219,3517088⟩,
  ⟨3206170,3517044⟩,
  ⟨3206121,3517001⟩,
  ⟨3206073,3516958⟩,
  ⟨3206024,3516915⟩,
  ⟨3205975,3516872⟩,
  ⟨3205926,3516829⟩,
  ⟨3205878,3516786⟩,
  ⟨3205829,3516743⟩,
  ⟨3205780,3516700⟩,
  ⟨3205732,3516657⟩,
  ⟨3205683,3516614⟩,
  ⟨3205634,3516571⟩,
  ⟨3205586,3516528⟩,
  ⟨3205537,3516485⟩,
  ⟨3205488,3516442⟩,
  ⟨3205439,3516399⟩,
  ⟨3205391,3516356⟩,
  ⟨3205342,3516313⟩,
  ⟨3205293,3516270⟩,
  ⟨3205245,3516227⟩,
  ⟨3205196,3516184⟩,
  ⟨3205147,3516141⟩,
  ⟨3205099,3516098⟩,
  ⟨3205050,3516055⟩,
  ⟨3205001,3516012⟩
]

theorem screenA125000Block12320_12352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12320 screenA125000Boundary12352 screenA125000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12320 screenA125000Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12352_12384 : List CellEndpoint := [
  ⟨3204953,3515969⟩,
  ⟨3204904,3515926⟩,
  ⟨3204855,3515883⟩,
  ⟨3204807,3515840⟩,
  ⟨3204758,3515797⟩,
  ⟨3204709,3515754⟩,
  ⟨3204661,3515711⟩,
  ⟨3204612,3515668⟩,
  ⟨3204563,3515625⟩,
  ⟨3204515,3515582⟩,
  ⟨3204466,3515539⟩,
  ⟨3204418,3515496⟩,
  ⟨3204369,3515453⟩,
  ⟨3204320,3515410⟩,
  ⟨3204272,3515367⟩,
  ⟨3204223,3515324⟩,
  ⟨3204174,3515281⟩,
  ⟨3204126,3515238⟩,
  ⟨3204077,3515195⟩,
  ⟨3204029,3515153⟩,
  ⟨3203980,3515110⟩,
  ⟨3203931,3515067⟩,
  ⟨3203883,3515024⟩,
  ⟨3203834,3514981⟩,
  ⟨3203786,3514938⟩,
  ⟨3203737,3514895⟩,
  ⟨3203688,3514852⟩,
  ⟨3203640,3514809⟩,
  ⟨3203591,3514766⟩,
  ⟨3203543,3514723⟩,
  ⟨3203494,3514680⟩,
  ⟨3203446,3514638⟩
]

theorem screenA125000Block12352_12384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12352 screenA125000Boundary12384 screenA125000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12352 screenA125000Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12384_12416 : List CellEndpoint := [
  ⟨3203397,3514595⟩,
  ⟨3203349,3514552⟩,
  ⟨3203300,3514509⟩,
  ⟨3203251,3514466⟩,
  ⟨3203203,3514423⟩,
  ⟨3203154,3514380⟩,
  ⟨3203106,3514337⟩,
  ⟨3203057,3514294⟩,
  ⟨3203009,3514252⟩,
  ⟨3202960,3514209⟩,
  ⟨3202912,3514166⟩,
  ⟨3202863,3514123⟩,
  ⟨3202814,3514080⟩,
  ⟨3202766,3514037⟩,
  ⟨3202717,3513994⟩,
  ⟨3202669,3513952⟩,
  ⟨3202620,3513909⟩,
  ⟨3202572,3513866⟩,
  ⟨3202523,3513823⟩,
  ⟨3202475,3513780⟩,
  ⟨3202426,3513737⟩,
  ⟨3202378,3513695⟩,
  ⟨3202329,3513652⟩,
  ⟨3202281,3513609⟩,
  ⟨3202232,3513566⟩,
  ⟨3202184,3513523⟩,
  ⟨3202135,3513480⟩,
  ⟨3202087,3513438⟩,
  ⟨3202038,3513395⟩,
  ⟨3201990,3513352⟩,
  ⟨3201941,3513309⟩,
  ⟨3201893,3513266⟩
]

theorem screenA125000Block12384_12416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12384 screenA125000Boundary12416 screenA125000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12384 screenA125000Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12416_12448 : List CellEndpoint := [
  ⟨3201844,3513224⟩,
  ⟨3201796,3513181⟩,
  ⟨3201747,3513138⟩,
  ⟨3201699,3513095⟩,
  ⟨3201651,3513052⟩,
  ⟨3201602,3513010⟩,
  ⟨3201554,3512967⟩,
  ⟨3201505,3512924⟩,
  ⟨3201457,3512881⟩,
  ⟨3201408,3512839⟩,
  ⟨3201360,3512796⟩,
  ⟨3201311,3512753⟩,
  ⟨3201263,3512710⟩,
  ⟨3201214,3512668⟩,
  ⟨3201166,3512625⟩,
  ⟨3201118,3512582⟩,
  ⟨3201069,3512539⟩,
  ⟨3201021,3512497⟩,
  ⟨3200972,3512454⟩,
  ⟨3200924,3512411⟩,
  ⟨3200875,3512368⟩,
  ⟨3200827,3512326⟩,
  ⟨3200779,3512283⟩,
  ⟨3200730,3512240⟩,
  ⟨3200682,3512197⟩,
  ⟨3200633,3512155⟩,
  ⟨3200585,3512112⟩,
  ⟨3200537,3512069⟩,
  ⟨3200488,3512026⟩,
  ⟨3200440,3511984⟩,
  ⟨3200391,3511941⟩,
  ⟨3200343,3511898⟩
]

theorem screenA125000Block12416_12448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12416 screenA125000Boundary12448 screenA125000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12416 screenA125000Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12448_12480 : List CellEndpoint := [
  ⟨3200295,3511856⟩,
  ⟨3200246,3511813⟩,
  ⟨3200198,3511770⟩,
  ⟨3200149,3511728⟩,
  ⟨3200101,3511685⟩,
  ⟨3200053,3511642⟩,
  ⟨3200004,3511599⟩,
  ⟨3199956,3511557⟩,
  ⟨3199908,3511514⟩,
  ⟨3199859,3511471⟩,
  ⟨3199811,3511429⟩,
  ⟨3199763,3511386⟩,
  ⟨3199714,3511343⟩,
  ⟨3199666,3511301⟩,
  ⟨3199617,3511258⟩,
  ⟨3199569,3511215⟩,
  ⟨3199521,3511173⟩,
  ⟨3199472,3511130⟩,
  ⟨3199424,3511087⟩,
  ⟨3199376,3511045⟩,
  ⟨3199327,3511002⟩,
  ⟨3199279,3510960⟩,
  ⟨3199231,3510917⟩,
  ⟨3199182,3510874⟩,
  ⟨3199134,3510832⟩,
  ⟨3199086,3510789⟩,
  ⟨3199038,3510746⟩,
  ⟨3198989,3510704⟩,
  ⟨3198941,3510661⟩,
  ⟨3198893,3510619⟩,
  ⟨3198844,3510576⟩,
  ⟨3198796,3510533⟩
]

theorem screenA125000Block12448_12480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12448 screenA125000Boundary12480 screenA125000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12448 screenA125000Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12480_12512 : List CellEndpoint := [
  ⟨3198748,3510491⟩,
  ⟨3198699,3510448⟩,
  ⟨3198651,3510406⟩,
  ⟨3198603,3510363⟩,
  ⟨3198555,3510320⟩,
  ⟨3198506,3510278⟩,
  ⟨3198458,3510235⟩,
  ⟨3198410,3510193⟩,
  ⟨3198362,3510150⟩,
  ⟨3198313,3510107⟩,
  ⟨3198265,3510065⟩,
  ⟨3198217,3510022⟩,
  ⟨3198168,3509980⟩,
  ⟨3198120,3509937⟩,
  ⟨3198072,3509895⟩,
  ⟨3198024,3509852⟩,
  ⟨3197975,3509809⟩,
  ⟨3197927,3509767⟩,
  ⟨3197879,3509724⟩,
  ⟨3197831,3509682⟩,
  ⟨3197783,3509639⟩,
  ⟨3197734,3509597⟩,
  ⟨3197686,3509554⟩,
  ⟨3197638,3509512⟩,
  ⟨3197590,3509469⟩,
  ⟨3197541,3509426⟩,
  ⟨3197493,3509384⟩,
  ⟨3197445,3509341⟩,
  ⟨3197397,3509299⟩,
  ⟨3197349,3509256⟩,
  ⟨3197300,3509214⟩,
  ⟨3197252,3509171⟩
]

theorem screenA125000Block12480_12512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12480 screenA125000Boundary12512 screenA125000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12480 screenA125000Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12512_12544 : List CellEndpoint := [
  ⟨3197204,3509129⟩,
  ⟨3197156,3509086⟩,
  ⟨3197108,3509044⟩,
  ⟨3197059,3509001⟩,
  ⟨3197011,3508959⟩,
  ⟨3196963,3508916⟩,
  ⟨3196915,3508874⟩,
  ⟨3196867,3508831⟩,
  ⟨3196818,3508789⟩,
  ⟨3196770,3508746⟩,
  ⟨3196722,3508704⟩,
  ⟨3196674,3508661⟩,
  ⟨3196626,3508619⟩,
  ⟨3196578,3508576⟩,
  ⟨3196529,3508534⟩,
  ⟨3196481,3508491⟩,
  ⟨3196433,3508449⟩,
  ⟨3196385,3508407⟩,
  ⟨3196337,3508364⟩,
  ⟨3196289,3508322⟩,
  ⟨3196241,3508279⟩,
  ⟨3196192,3508237⟩,
  ⟨3196144,3508194⟩,
  ⟨3196096,3508152⟩,
  ⟨3196048,3508109⟩,
  ⟨3196000,3508067⟩,
  ⟨3195952,3508024⟩,
  ⟨3195904,3507982⟩,
  ⟨3195855,3507940⟩,
  ⟨3195807,3507897⟩,
  ⟨3195759,3507855⟩,
  ⟨3195711,3507812⟩
]

theorem screenA125000Block12512_12544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12512 screenA125000Boundary12544 screenA125000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12512 screenA125000Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12544_12576 : List CellEndpoint := [
  ⟨3195663,3507770⟩,
  ⟨3195615,3507727⟩,
  ⟨3195567,3507685⟩,
  ⟨3195519,3507643⟩,
  ⟨3195470,3507600⟩,
  ⟨3195422,3507558⟩,
  ⟨3195374,3507515⟩,
  ⟨3195326,3507473⟩,
  ⟨3195278,3507431⟩,
  ⟨3195230,3507388⟩,
  ⟨3195182,3507346⟩,
  ⟨3195134,3507303⟩,
  ⟨3195086,3507261⟩,
  ⟨3195038,3507219⟩,
  ⟨3194990,3507176⟩,
  ⟨3194942,3507134⟩,
  ⟨3194894,3507092⟩,
  ⟨3194845,3507049⟩,
  ⟨3194797,3507007⟩,
  ⟨3194749,3506964⟩,
  ⟨3194701,3506922⟩,
  ⟨3194653,3506880⟩,
  ⟨3194605,3506837⟩,
  ⟨3194557,3506795⟩,
  ⟨3194509,3506753⟩,
  ⟨3194461,3506710⟩,
  ⟨3194413,3506668⟩,
  ⟨3194365,3506626⟩,
  ⟨3194317,3506583⟩,
  ⟨3194269,3506541⟩,
  ⟨3194221,3506499⟩,
  ⟨3194173,3506456⟩
]

theorem screenA125000Block12544_12576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12544 screenA125000Boundary12576 screenA125000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12544 screenA125000Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12576_12608 : List CellEndpoint := [
  ⟨3194125,3506414⟩,
  ⟨3194077,3506372⟩,
  ⟨3194029,3506329⟩,
  ⟨3193981,3506287⟩,
  ⟨3193933,3506245⟩,
  ⟨3193885,3506202⟩,
  ⟨3193837,3506160⟩,
  ⟨3193789,3506118⟩,
  ⟨3193741,3506076⟩,
  ⟨3193693,3506033⟩,
  ⟨3193645,3505991⟩,
  ⟨3193597,3505949⟩,
  ⟨3193549,3505906⟩,
  ⟨3193501,3505864⟩,
  ⟨3193453,3505822⟩,
  ⟨3193405,3505779⟩,
  ⟨3193357,3505737⟩,
  ⟨3193309,3505695⟩,
  ⟨3193261,3505653⟩,
  ⟨3193213,3505610⟩,
  ⟨3193165,3505568⟩,
  ⟨3193117,3505526⟩,
  ⟨3193069,3505484⟩,
  ⟨3193021,3505441⟩,
  ⟨3192973,3505399⟩,
  ⟨3192925,3505357⟩,
  ⟨3192877,3505315⟩,
  ⟨3192829,3505272⟩,
  ⟨3192782,3505230⟩,
  ⟨3192734,3505188⟩,
  ⟨3192686,3505146⟩,
  ⟨3192638,3505103⟩
]

theorem screenA125000Block12576_12608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12576 screenA125000Boundary12608 screenA125000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12576 screenA125000Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12608_12640 : List CellEndpoint := [
  ⟨3192590,3505061⟩,
  ⟨3192542,3505019⟩,
  ⟨3192494,3504977⟩,
  ⟨3192446,3504934⟩,
  ⟨3192398,3504892⟩,
  ⟨3192350,3504850⟩,
  ⟨3192302,3504808⟩,
  ⟨3192254,3504766⟩,
  ⟨3192206,3504723⟩,
  ⟨3192159,3504681⟩,
  ⟨3192111,3504639⟩,
  ⟨3192063,3504597⟩,
  ⟨3192015,3504555⟩,
  ⟨3191967,3504512⟩,
  ⟨3191919,3504470⟩,
  ⟨3191871,3504428⟩,
  ⟨3191823,3504386⟩,
  ⟨3191775,3504344⟩,
  ⟨3191728,3504301⟩,
  ⟨3191680,3504259⟩,
  ⟨3191632,3504217⟩,
  ⟨3191584,3504175⟩,
  ⟨3191536,3504133⟩,
  ⟨3191488,3504091⟩,
  ⟨3191440,3504048⟩,
  ⟨3191392,3504006⟩,
  ⟨3191345,3503964⟩,
  ⟨3191297,3503922⟩,
  ⟨3191249,3503880⟩,
  ⟨3191201,3503838⟩,
  ⟨3191153,3503795⟩,
  ⟨3191105,3503753⟩
]

theorem screenA125000Block12608_12640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12608 screenA125000Boundary12640 screenA125000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12608 screenA125000Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12640_12672 : List CellEndpoint := [
  ⟨3191058,3503711⟩,
  ⟨3191010,3503669⟩,
  ⟨3190962,3503627⟩,
  ⟨3190914,3503585⟩,
  ⟨3190866,3503543⟩,
  ⟨3190818,3503501⟩,
  ⟨3190770,3503458⟩,
  ⟨3190723,3503416⟩,
  ⟨3190675,3503374⟩,
  ⟨3190627,3503332⟩,
  ⟨3190579,3503290⟩,
  ⟨3190531,3503248⟩,
  ⟨3190484,3503206⟩,
  ⟨3190436,3503164⟩,
  ⟨3190388,3503122⟩,
  ⟨3190340,3503079⟩,
  ⟨3190292,3503037⟩,
  ⟨3190245,3502995⟩,
  ⟨3190197,3502953⟩,
  ⟨3190149,3502911⟩,
  ⟨3190101,3502869⟩,
  ⟨3190053,3502827⟩,
  ⟨3190006,3502785⟩,
  ⟨3189958,3502743⟩,
  ⟨3189910,3502701⟩,
  ⟨3189862,3502659⟩,
  ⟨3189814,3502617⟩,
  ⟨3189767,3502574⟩,
  ⟨3189719,3502532⟩,
  ⟨3189671,3502490⟩,
  ⟨3189623,3502448⟩,
  ⟨3189576,3502406⟩
]

theorem screenA125000Block12640_12672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12640 screenA125000Boundary12672 screenA125000Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12640 screenA125000Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12672_12704 : List CellEndpoint := [
  ⟨3189528,3502364⟩,
  ⟨3189480,3502322⟩,
  ⟨3189432,3502280⟩,
  ⟨3189385,3502238⟩,
  ⟨3189337,3502196⟩,
  ⟨3189289,3502154⟩,
  ⟨3189241,3502112⟩,
  ⟨3189194,3502070⟩,
  ⟨3189146,3502028⟩,
  ⟨3189098,3501986⟩,
  ⟨3189051,3501944⟩,
  ⟨3189003,3501902⟩,
  ⟨3188955,3501860⟩,
  ⟨3188907,3501818⟩,
  ⟨3188860,3501776⟩,
  ⟨3188812,3501734⟩,
  ⟨3188764,3501692⟩,
  ⟨3188717,3501650⟩,
  ⟨3188669,3501608⟩,
  ⟨3188621,3501566⟩,
  ⟨3188573,3501524⟩,
  ⟨3188526,3501482⟩,
  ⟨3188478,3501440⟩,
  ⟨3188430,3501398⟩,
  ⟨3188383,3501356⟩,
  ⟨3188335,3501314⟩,
  ⟨3188287,3501272⟩,
  ⟨3188240,3501230⟩,
  ⟨3188192,3501188⟩,
  ⟨3188144,3501146⟩,
  ⟨3188097,3501104⟩,
  ⟨3188049,3501062⟩
]

theorem screenA125000Block12672_12704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12672 screenA125000Boundary12704 screenA125000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12672 screenA125000Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12704_12736 : List CellEndpoint := [
  ⟨3188001,3501020⟩,
  ⟨3187954,3500978⟩,
  ⟨3187906,3500936⟩,
  ⟨3187858,3500894⟩,
  ⟨3187811,3500852⟩,
  ⟨3187763,3500810⟩,
  ⟨3187715,3500768⟩,
  ⟨3187668,3500727⟩,
  ⟨3187620,3500685⟩,
  ⟨3187572,3500643⟩,
  ⟨3187525,3500601⟩,
  ⟨3187477,3500559⟩,
  ⟨3187430,3500517⟩,
  ⟨3187382,3500475⟩,
  ⟨3187334,3500433⟩,
  ⟨3187287,3500391⟩,
  ⟨3187239,3500349⟩,
  ⟨3187191,3500307⟩,
  ⟨3187144,3500265⟩,
  ⟨3187096,3500224⟩,
  ⟨3187049,3500182⟩,
  ⟨3187001,3500140⟩,
  ⟨3186953,3500098⟩,
  ⟨3186906,3500056⟩,
  ⟨3186858,3500014⟩,
  ⟨3186811,3499972⟩,
  ⟨3186763,3499930⟩,
  ⟨3186715,3499888⟩,
  ⟨3186668,3499847⟩,
  ⟨3186620,3499805⟩,
  ⟨3186573,3499763⟩,
  ⟨3186525,3499721⟩
]

theorem screenA125000Block12704_12736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12704 screenA125000Boundary12736 screenA125000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12704 screenA125000Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12736_12768 : List CellEndpoint := [
  ⟨3186478,3499679⟩,
  ⟨3186430,3499637⟩,
  ⟨3186382,3499595⟩,
  ⟨3186335,3499553⟩,
  ⟨3186287,3499512⟩,
  ⟨3186240,3499470⟩,
  ⟨3186192,3499428⟩,
  ⟨3186145,3499386⟩,
  ⟨3186097,3499344⟩,
  ⟨3186050,3499302⟩,
  ⟨3186002,3499261⟩,
  ⟨3185954,3499219⟩,
  ⟨3185907,3499177⟩,
  ⟨3185859,3499135⟩,
  ⟨3185812,3499093⟩,
  ⟨3185764,3499051⟩,
  ⟨3185717,3499010⟩,
  ⟨3185669,3498968⟩,
  ⟨3185622,3498926⟩,
  ⟨3185574,3498884⟩,
  ⟨3185527,3498842⟩,
  ⟨3185479,3498801⟩,
  ⟨3185432,3498759⟩,
  ⟨3185384,3498717⟩,
  ⟨3185337,3498675⟩,
  ⟨3185289,3498633⟩,
  ⟨3185242,3498592⟩,
  ⟨3185194,3498550⟩,
  ⟨3185147,3498508⟩,
  ⟨3185099,3498466⟩,
  ⟨3185052,3498424⟩,
  ⟨3185004,3498383⟩
]

theorem screenA125000Block12736_12768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12736 screenA125000Boundary12768 screenA125000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12736 screenA125000Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12768_12800 : List CellEndpoint := [
  ⟨3184957,3498341⟩,
  ⟨3184909,3498299⟩,
  ⟨3184862,3498257⟩,
  ⟨3184814,3498216⟩,
  ⟨3184767,3498174⟩,
  ⟨3184719,3498132⟩,
  ⟨3184672,3498090⟩,
  ⟨3184624,3498049⟩,
  ⟨3184577,3498007⟩,
  ⟨3184529,3497965⟩,
  ⟨3184482,3497923⟩,
  ⟨3184435,3497882⟩,
  ⟨3184387,3497840⟩,
  ⟨3184340,3497798⟩,
  ⟨3184292,3497756⟩,
  ⟨3184245,3497715⟩,
  ⟨3184197,3497673⟩,
  ⟨3184150,3497631⟩,
  ⟨3184102,3497589⟩,
  ⟨3184055,3497548⟩,
  ⟨3184007,3497506⟩,
  ⟨3183960,3497464⟩,
  ⟨3183913,3497423⟩,
  ⟨3183865,3497381⟩,
  ⟨3183818,3497339⟩,
  ⟨3183770,3497297⟩,
  ⟨3183723,3497256⟩,
  ⟨3183675,3497214⟩,
  ⟨3183628,3497172⟩,
  ⟨3183581,3497131⟩,
  ⟨3183533,3497089⟩,
  ⟨3183486,3497047⟩
]

theorem screenA125000Block12768_12800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12768 screenA125000Boundary12800 screenA125000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12768 screenA125000Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12288_12352 : List CellEndpoint := screenA125000Rows12288_12320++screenA125000Rows12320_12352
theorem screenA125000Block12288_12352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary12352 screenA125000Rows12288_12352 :=
  screenA125000Block12288_12320.append screenA125000Block12320_12352

def screenA125000Rows12352_12416 : List CellEndpoint := screenA125000Rows12352_12384++screenA125000Rows12384_12416
theorem screenA125000Block12352_12416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12352 screenA125000Boundary12416 screenA125000Rows12352_12416 :=
  screenA125000Block12352_12384.append screenA125000Block12384_12416

def screenA125000Rows12288_12416 : List CellEndpoint := screenA125000Rows12288_12352++screenA125000Rows12352_12416
theorem screenA125000Block12288_12416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary12416 screenA125000Rows12288_12416 :=
  screenA125000Block12288_12352.append screenA125000Block12352_12416

def screenA125000Rows12416_12480 : List CellEndpoint := screenA125000Rows12416_12448++screenA125000Rows12448_12480
theorem screenA125000Block12416_12480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12416 screenA125000Boundary12480 screenA125000Rows12416_12480 :=
  screenA125000Block12416_12448.append screenA125000Block12448_12480

def screenA125000Rows12480_12544 : List CellEndpoint := screenA125000Rows12480_12512++screenA125000Rows12512_12544
theorem screenA125000Block12480_12544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12480 screenA125000Boundary12544 screenA125000Rows12480_12544 :=
  screenA125000Block12480_12512.append screenA125000Block12512_12544

def screenA125000Rows12416_12544 : List CellEndpoint := screenA125000Rows12416_12480++screenA125000Rows12480_12544
theorem screenA125000Block12416_12544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12416 screenA125000Boundary12544 screenA125000Rows12416_12544 :=
  screenA125000Block12416_12480.append screenA125000Block12480_12544

def screenA125000Rows12288_12544 : List CellEndpoint := screenA125000Rows12288_12416++screenA125000Rows12416_12544
theorem screenA125000Block12288_12544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary12544 screenA125000Rows12288_12544 :=
  screenA125000Block12288_12416.append screenA125000Block12416_12544

def screenA125000Rows12544_12608 : List CellEndpoint := screenA125000Rows12544_12576++screenA125000Rows12576_12608
theorem screenA125000Block12544_12608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12544 screenA125000Boundary12608 screenA125000Rows12544_12608 :=
  screenA125000Block12544_12576.append screenA125000Block12576_12608

def screenA125000Rows12608_12672 : List CellEndpoint := screenA125000Rows12608_12640++screenA125000Rows12640_12672
theorem screenA125000Block12608_12672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12608 screenA125000Boundary12672 screenA125000Rows12608_12672 :=
  screenA125000Block12608_12640.append screenA125000Block12640_12672

def screenA125000Rows12544_12672 : List CellEndpoint := screenA125000Rows12544_12608++screenA125000Rows12608_12672
theorem screenA125000Block12544_12672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12544 screenA125000Boundary12672 screenA125000Rows12544_12672 :=
  screenA125000Block12544_12608.append screenA125000Block12608_12672

def screenA125000Rows12672_12736 : List CellEndpoint := screenA125000Rows12672_12704++screenA125000Rows12704_12736
theorem screenA125000Block12672_12736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12672 screenA125000Boundary12736 screenA125000Rows12672_12736 :=
  screenA125000Block12672_12704.append screenA125000Block12704_12736

def screenA125000Rows12736_12800 : List CellEndpoint := screenA125000Rows12736_12768++screenA125000Rows12768_12800
theorem screenA125000Block12736_12800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12736 screenA125000Boundary12800 screenA125000Rows12736_12800 :=
  screenA125000Block12736_12768.append screenA125000Block12768_12800

def screenA125000Rows12672_12800 : List CellEndpoint := screenA125000Rows12672_12736++screenA125000Rows12736_12800
theorem screenA125000Block12672_12800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12672 screenA125000Boundary12800 screenA125000Rows12672_12800 :=
  screenA125000Block12672_12736.append screenA125000Block12736_12800

def screenA125000Rows12544_12800 : List CellEndpoint := screenA125000Rows12544_12672++screenA125000Rows12672_12800
theorem screenA125000Block12544_12800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12544 screenA125000Boundary12800 screenA125000Rows12544_12800 :=
  screenA125000Block12544_12672.append screenA125000Block12672_12800

def screenA125000Rows12288_12800 : List CellEndpoint := screenA125000Rows12288_12544++screenA125000Rows12544_12800
theorem screenA125000Block12288_12800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary12800 screenA125000Rows12288_12800 :=
  screenA125000Block12288_12544.append screenA125000Block12544_12800

end V8.RealModel.ScreenGrid
