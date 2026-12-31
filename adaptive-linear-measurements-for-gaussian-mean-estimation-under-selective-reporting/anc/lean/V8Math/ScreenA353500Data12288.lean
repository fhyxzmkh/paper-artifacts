import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows12288_12320 : List CellEndpoint := [
  ⟨3513343,3798501⟩,
  ⟨3513298,3798461⟩,
  ⟨3513254,3798421⟩,
  ⟨3513210,3798380⟩,
  ⟨3513165,3798340⟩,
  ⟨3513121,3798300⟩,
  ⟨3513077,3798259⟩,
  ⟨3513032,3798219⟩,
  ⟨3512988,3798179⟩,
  ⟨3512943,3798138⟩,
  ⟨3512899,3798098⟩,
  ⟨3512855,3798058⟩,
  ⟨3512810,3798017⟩,
  ⟨3512766,3797977⟩,
  ⟨3512722,3797937⟩,
  ⟨3512677,3797896⟩,
  ⟨3512633,3797856⟩,
  ⟨3512589,3797816⟩,
  ⟨3512544,3797776⟩,
  ⟨3512500,3797735⟩,
  ⟨3512455,3797695⟩,
  ⟨3512411,3797655⟩,
  ⟨3512367,3797614⟩,
  ⟨3512322,3797574⟩,
  ⟨3512278,3797534⟩,
  ⟨3512234,3797494⟩,
  ⟨3512189,3797453⟩,
  ⟨3512145,3797413⟩,
  ⟨3512101,3797373⟩,
  ⟨3512057,3797332⟩,
  ⟨3512012,3797292⟩,
  ⟨3511968,3797252⟩
]

theorem screenA353500Block12288_12320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary12320 screenA353500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12288 screenA353500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12320_12352 : List CellEndpoint := [
  ⟨3511924,3797212⟩,
  ⟨3511879,3797171⟩,
  ⟨3511835,3797131⟩,
  ⟨3511791,3797091⟩,
  ⟨3511746,3797051⟩,
  ⟨3511702,3797010⟩,
  ⟨3511658,3796970⟩,
  ⟨3511614,3796930⟩,
  ⟨3511569,3796890⟩,
  ⟨3511525,3796849⟩,
  ⟨3511481,3796809⟩,
  ⟨3511436,3796769⟩,
  ⟨3511392,3796729⟩,
  ⟨3511348,3796689⟩,
  ⟨3511304,3796648⟩,
  ⟨3511259,3796608⟩,
  ⟨3511215,3796568⟩,
  ⟨3511171,3796528⟩,
  ⟨3511127,3796488⟩,
  ⟨3511082,3796447⟩,
  ⟨3511038,3796407⟩,
  ⟨3510994,3796367⟩,
  ⟨3510950,3796327⟩,
  ⟨3510905,3796287⟩,
  ⟨3510861,3796246⟩,
  ⟨3510817,3796206⟩,
  ⟨3510773,3796166⟩,
  ⟨3510728,3796126⟩,
  ⟨3510684,3796086⟩,
  ⟨3510640,3796045⟩,
  ⟨3510596,3796005⟩,
  ⟨3510552,3795965⟩
]

theorem screenA353500Block12320_12352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12320 screenA353500Boundary12352 screenA353500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12320 screenA353500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12352_12384 : List CellEndpoint := [
  ⟨3510507,3795925⟩,
  ⟨3510463,3795885⟩,
  ⟨3510419,3795845⟩,
  ⟨3510375,3795804⟩,
  ⟨3510330,3795764⟩,
  ⟨3510286,3795724⟩,
  ⟨3510242,3795684⟩,
  ⟨3510198,3795644⟩,
  ⟨3510154,3795604⟩,
  ⟨3510109,3795564⟩,
  ⟨3510065,3795523⟩,
  ⟨3510021,3795483⟩,
  ⟨3509977,3795443⟩,
  ⟨3509933,3795403⟩,
  ⟨3509888,3795363⟩,
  ⟨3509844,3795323⟩,
  ⟨3509800,3795283⟩,
  ⟨3509756,3795243⟩,
  ⟨3509712,3795202⟩,
  ⟨3509668,3795162⟩,
  ⟨3509623,3795122⟩,
  ⟨3509579,3795082⟩,
  ⟨3509535,3795042⟩,
  ⟨3509491,3795002⟩,
  ⟨3509447,3794962⟩,
  ⟨3509403,3794922⟩,
  ⟨3509359,3794882⟩,
  ⟨3509314,3794842⟩,
  ⟨3509270,3794801⟩,
  ⟨3509226,3794761⟩,
  ⟨3509182,3794721⟩,
  ⟨3509138,3794681⟩
]

theorem screenA353500Block12352_12384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12352 screenA353500Boundary12384 screenA353500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12352 screenA353500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12384_12416 : List CellEndpoint := [
  ⟨3509094,3794641⟩,
  ⟨3509049,3794601⟩,
  ⟨3509005,3794561⟩,
  ⟨3508961,3794521⟩,
  ⟨3508917,3794481⟩,
  ⟨3508873,3794441⟩,
  ⟨3508829,3794401⟩,
  ⟨3508785,3794361⟩,
  ⟨3508741,3794321⟩,
  ⟨3508697,3794281⟩,
  ⟨3508652,3794241⟩,
  ⟨3508608,3794201⟩,
  ⟨3508564,3794161⟩,
  ⟨3508520,3794120⟩,
  ⟨3508476,3794080⟩,
  ⟨3508432,3794040⟩,
  ⟨3508388,3794000⟩,
  ⟨3508344,3793960⟩,
  ⟨3508300,3793920⟩,
  ⟨3508256,3793880⟩,
  ⟨3508211,3793840⟩,
  ⟨3508167,3793800⟩,
  ⟨3508123,3793760⟩,
  ⟨3508079,3793720⟩,
  ⟨3508035,3793680⟩,
  ⟨3507991,3793640⟩,
  ⟨3507947,3793600⟩,
  ⟨3507903,3793560⟩,
  ⟨3507859,3793520⟩,
  ⟨3507815,3793480⟩,
  ⟨3507771,3793440⟩,
  ⟨3507727,3793400⟩
]

theorem screenA353500Block12384_12416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12384 screenA353500Boundary12416 screenA353500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12384 screenA353500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12416_12448 : List CellEndpoint := [
  ⟨3507683,3793360⟩,
  ⟨3507639,3793320⟩,
  ⟨3507595,3793280⟩,
  ⟨3507551,3793240⟩,
  ⟨3507507,3793200⟩,
  ⟨3507463,3793160⟩,
  ⟨3507419,3793121⟩,
  ⟨3507374,3793081⟩,
  ⟨3507330,3793041⟩,
  ⟨3507286,3793001⟩,
  ⟨3507242,3792961⟩,
  ⟨3507198,3792921⟩,
  ⟨3507154,3792881⟩,
  ⟨3507110,3792841⟩,
  ⟨3507066,3792801⟩,
  ⟨3507022,3792761⟩,
  ⟨3506978,3792721⟩,
  ⟨3506934,3792681⟩,
  ⟨3506890,3792641⟩,
  ⟨3506846,3792601⟩,
  ⟨3506802,3792561⟩,
  ⟨3506758,3792521⟩,
  ⟨3506714,3792481⟩,
  ⟨3506671,3792442⟩,
  ⟨3506627,3792402⟩,
  ⟨3506583,3792362⟩,
  ⟨3506539,3792322⟩,
  ⟨3506495,3792282⟩,
  ⟨3506451,3792242⟩,
  ⟨3506407,3792202⟩,
  ⟨3506363,3792162⟩,
  ⟨3506319,3792122⟩
]

theorem screenA353500Block12416_12448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12416 screenA353500Boundary12448 screenA353500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12416 screenA353500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12448_12480 : List CellEndpoint := [
  ⟨3506275,3792082⟩,
  ⟨3506231,3792043⟩,
  ⟨3506187,3792003⟩,
  ⟨3506143,3791963⟩,
  ⟨3506099,3791923⟩,
  ⟨3506055,3791883⟩,
  ⟨3506011,3791843⟩,
  ⟨3505967,3791803⟩,
  ⟨3505923,3791763⟩,
  ⟨3505879,3791724⟩,
  ⟨3505835,3791684⟩,
  ⟨3505792,3791644⟩,
  ⟨3505748,3791604⟩,
  ⟨3505704,3791564⟩,
  ⟨3505660,3791524⟩,
  ⟨3505616,3791484⟩,
  ⟨3505572,3791445⟩,
  ⟨3505528,3791405⟩,
  ⟨3505484,3791365⟩,
  ⟨3505440,3791325⟩,
  ⟨3505396,3791285⟩,
  ⟨3505352,3791245⟩,
  ⟨3505309,3791206⟩,
  ⟨3505265,3791166⟩,
  ⟨3505221,3791126⟩,
  ⟨3505177,3791086⟩,
  ⟨3505133,3791046⟩,
  ⟨3505089,3791006⟩,
  ⟨3505045,3790967⟩,
  ⟨3505001,3790927⟩,
  ⟨3504958,3790887⟩,
  ⟨3504914,3790847⟩
]

theorem screenA353500Block12448_12480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12448 screenA353500Boundary12480 screenA353500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12448 screenA353500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12480_12512 : List CellEndpoint := [
  ⟨3504870,3790807⟩,
  ⟨3504826,3790768⟩,
  ⟨3504782,3790728⟩,
  ⟨3504738,3790688⟩,
  ⟨3504694,3790648⟩,
  ⟨3504651,3790608⟩,
  ⟨3504607,3790569⟩,
  ⟨3504563,3790529⟩,
  ⟨3504519,3790489⟩,
  ⟨3504475,3790449⟩,
  ⟨3504431,3790410⟩,
  ⟨3504388,3790370⟩,
  ⟨3504344,3790330⟩,
  ⟨3504300,3790290⟩,
  ⟨3504256,3790250⟩,
  ⟨3504212,3790211⟩,
  ⟨3504168,3790171⟩,
  ⟨3504125,3790131⟩,
  ⟨3504081,3790091⟩,
  ⟨3504037,3790052⟩,
  ⟨3503993,3790012⟩,
  ⟨3503949,3789972⟩,
  ⟨3503906,3789932⟩,
  ⟨3503862,3789893⟩,
  ⟨3503818,3789853⟩,
  ⟨3503774,3789813⟩,
  ⟨3503730,3789774⟩,
  ⟨3503687,3789734⟩,
  ⟨3503643,3789694⟩,
  ⟨3503599,3789654⟩,
  ⟨3503555,3789615⟩,
  ⟨3503512,3789575⟩
]

theorem screenA353500Block12480_12512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12480 screenA353500Boundary12512 screenA353500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12480 screenA353500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12512_12544 : List CellEndpoint := [
  ⟨3503468,3789535⟩,
  ⟨3503424,3789496⟩,
  ⟨3503380,3789456⟩,
  ⟨3503336,3789416⟩,
  ⟨3503293,3789376⟩,
  ⟨3503249,3789337⟩,
  ⟨3503205,3789297⟩,
  ⟨3503161,3789257⟩,
  ⟨3503118,3789218⟩,
  ⟨3503074,3789178⟩,
  ⟨3503030,3789138⟩,
  ⟨3502986,3789099⟩,
  ⟨3502943,3789059⟩,
  ⟨3502899,3789019⟩,
  ⟨3502855,3788980⟩,
  ⟨3502811,3788940⟩,
  ⟨3502768,3788900⟩,
  ⟨3502724,3788861⟩,
  ⟨3502680,3788821⟩,
  ⟨3502636,3788781⟩,
  ⟨3502593,3788742⟩,
  ⟨3502549,3788702⟩,
  ⟨3502505,3788662⟩,
  ⟨3502462,3788623⟩,
  ⟨3502418,3788583⟩,
  ⟨3502374,3788543⟩,
  ⟨3502330,3788504⟩,
  ⟨3502287,3788464⟩,
  ⟨3502243,3788424⟩,
  ⟨3502199,3788385⟩,
  ⟨3502156,3788345⟩,
  ⟨3502112,3788306⟩
]

theorem screenA353500Block12512_12544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12512 screenA353500Boundary12544 screenA353500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12512 screenA353500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12544_12576 : List CellEndpoint := [
  ⟨3502068,3788266⟩,
  ⟨3502025,3788226⟩,
  ⟨3501981,3788187⟩,
  ⟨3501937,3788147⟩,
  ⟨3501893,3788107⟩,
  ⟨3501850,3788068⟩,
  ⟨3501806,3788028⟩,
  ⟨3501762,3787989⟩,
  ⟨3501719,3787949⟩,
  ⟨3501675,3787909⟩,
  ⟨3501631,3787870⟩,
  ⟨3501588,3787830⟩,
  ⟨3501544,3787791⟩,
  ⟨3501500,3787751⟩,
  ⟨3501457,3787712⟩,
  ⟨3501413,3787672⟩,
  ⟨3501370,3787632⟩,
  ⟨3501326,3787593⟩,
  ⟨3501282,3787553⟩,
  ⟨3501239,3787514⟩,
  ⟨3501195,3787474⟩,
  ⟨3501151,3787435⟩,
  ⟨3501108,3787395⟩,
  ⟨3501064,3787355⟩,
  ⟨3501020,3787316⟩,
  ⟨3500977,3787276⟩,
  ⟨3500933,3787237⟩,
  ⟨3500890,3787197⟩,
  ⟨3500846,3787158⟩,
  ⟨3500802,3787118⟩,
  ⟨3500759,3787079⟩,
  ⟨3500715,3787039⟩
]

theorem screenA353500Block12544_12576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12544 screenA353500Boundary12576 screenA353500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12544 screenA353500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12576_12608 : List CellEndpoint := [
  ⟨3500672,3787000⟩,
  ⟨3500628,3786960⟩,
  ⟨3500584,3786920⟩,
  ⟨3500541,3786881⟩,
  ⟨3500497,3786841⟩,
  ⟨3500454,3786802⟩,
  ⟨3500410,3786762⟩,
  ⟨3500366,3786723⟩,
  ⟨3500323,3786683⟩,
  ⟨3500279,3786644⟩,
  ⟨3500236,3786604⟩,
  ⟨3500192,3786565⟩,
  ⟨3500148,3786525⟩,
  ⟨3500105,3786486⟩,
  ⟨3500061,3786446⟩,
  ⟨3500018,3786407⟩,
  ⟨3499974,3786367⟩,
  ⟨3499931,3786328⟩,
  ⟨3499887,3786288⟩,
  ⟨3499844,3786249⟩,
  ⟨3499800,3786209⟩,
  ⟨3499756,3786170⟩,
  ⟨3499713,3786131⟩,
  ⟨3499669,3786091⟩,
  ⟨3499626,3786052⟩,
  ⟨3499582,3786012⟩,
  ⟨3499539,3785973⟩,
  ⟨3499495,3785933⟩,
  ⟨3499452,3785894⟩,
  ⟨3499408,3785854⟩,
  ⟨3499365,3785815⟩,
  ⟨3499321,3785775⟩
]

theorem screenA353500Block12576_12608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12576 screenA353500Boundary12608 screenA353500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12576 screenA353500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12608_12640 : List CellEndpoint := [
  ⟨3499278,3785736⟩,
  ⟨3499234,3785697⟩,
  ⟨3499191,3785657⟩,
  ⟨3499147,3785618⟩,
  ⟨3499104,3785578⟩,
  ⟨3499060,3785539⟩,
  ⟨3499017,3785499⟩,
  ⟨3498973,3785460⟩,
  ⟨3498930,3785420⟩,
  ⟨3498886,3785381⟩,
  ⟨3498843,3785342⟩,
  ⟨3498799,3785302⟩,
  ⟨3498756,3785263⟩,
  ⟨3498712,3785223⟩,
  ⟨3498669,3785184⟩,
  ⟨3498625,3785145⟩,
  ⟨3498582,3785105⟩,
  ⟨3498538,3785066⟩,
  ⟨3498495,3785026⟩,
  ⟨3498451,3784987⟩,
  ⟨3498408,3784948⟩,
  ⟨3498365,3784908⟩,
  ⟨3498321,3784869⟩,
  ⟨3498278,3784829⟩,
  ⟨3498234,3784790⟩,
  ⟨3498191,3784751⟩,
  ⟨3498147,3784711⟩,
  ⟨3498104,3784672⟩,
  ⟨3498060,3784633⟩,
  ⟨3498017,3784593⟩,
  ⟨3497974,3784554⟩,
  ⟨3497930,3784515⟩
]

theorem screenA353500Block12608_12640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12608 screenA353500Boundary12640 screenA353500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12608 screenA353500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12640_12672 : List CellEndpoint := [
  ⟨3497887,3784475⟩,
  ⟨3497843,3784436⟩,
  ⟨3497800,3784396⟩,
  ⟨3497756,3784357⟩,
  ⟨3497713,3784318⟩,
  ⟨3497670,3784278⟩,
  ⟨3497626,3784239⟩,
  ⟨3497583,3784200⟩,
  ⟨3497539,3784160⟩,
  ⟨3497496,3784121⟩,
  ⟨3497453,3784082⟩,
  ⟨3497409,3784042⟩,
  ⟨3497366,3784003⟩,
  ⟨3497322,3783964⟩,
  ⟨3497279,3783924⟩,
  ⟨3497236,3783885⟩,
  ⟨3497192,3783846⟩,
  ⟨3497149,3783807⟩,
  ⟨3497105,3783767⟩,
  ⟨3497062,3783728⟩,
  ⟨3497019,3783689⟩,
  ⟨3496975,3783649⟩,
  ⟨3496932,3783610⟩,
  ⟨3496889,3783571⟩,
  ⟨3496845,3783531⟩,
  ⟨3496802,3783492⟩,
  ⟨3496759,3783453⟩,
  ⟨3496715,3783414⟩,
  ⟨3496672,3783374⟩,
  ⟨3496628,3783335⟩,
  ⟨3496585,3783296⟩,
  ⟨3496542,3783257⟩
]

theorem screenA353500Block12640_12672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12640 screenA353500Boundary12672 screenA353500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12640 screenA353500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12672_12704 : List CellEndpoint := [
  ⟨3496498,3783217⟩,
  ⟨3496455,3783178⟩,
  ⟨3496412,3783139⟩,
  ⟨3496368,3783099⟩,
  ⟨3496325,3783060⟩,
  ⟨3496282,3783021⟩,
  ⟨3496238,3782982⟩,
  ⟨3496195,3782942⟩,
  ⟨3496152,3782903⟩,
  ⟨3496108,3782864⟩,
  ⟨3496065,3782825⟩,
  ⟨3496022,3782785⟩,
  ⟨3495978,3782746⟩,
  ⟨3495935,3782707⟩,
  ⟨3495892,3782668⟩,
  ⟨3495849,3782629⟩,
  ⟨3495805,3782589⟩,
  ⟨3495762,3782550⟩,
  ⟨3495719,3782511⟩,
  ⟨3495675,3782472⟩,
  ⟨3495632,3782432⟩,
  ⟨3495589,3782393⟩,
  ⟨3495545,3782354⟩,
  ⟨3495502,3782315⟩,
  ⟨3495459,3782276⟩,
  ⟨3495416,3782236⟩,
  ⟨3495372,3782197⟩,
  ⟨3495329,3782158⟩,
  ⟨3495286,3782119⟩,
  ⟨3495242,3782080⟩,
  ⟨3495199,3782040⟩,
  ⟨3495156,3782001⟩
]

theorem screenA353500Block12672_12704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12672 screenA353500Boundary12704 screenA353500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12672 screenA353500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12704_12736 : List CellEndpoint := [
  ⟨3495113,3781962⟩,
  ⟨3495069,3781923⟩,
  ⟨3495026,3781884⟩,
  ⟨3494983,3781845⟩,
  ⟨3494940,3781805⟩,
  ⟨3494896,3781766⟩,
  ⟨3494853,3781727⟩,
  ⟨3494810,3781688⟩,
  ⟨3494767,3781649⟩,
  ⟨3494723,3781610⟩,
  ⟨3494680,3781570⟩,
  ⟨3494637,3781531⟩,
  ⟨3494594,3781492⟩,
  ⟨3494551,3781453⟩,
  ⟨3494507,3781414⟩,
  ⟨3494464,3781375⟩,
  ⟨3494421,3781336⟩,
  ⟨3494378,3781296⟩,
  ⟨3494334,3781257⟩,
  ⟨3494291,3781218⟩,
  ⟨3494248,3781179⟩,
  ⟨3494205,3781140⟩,
  ⟨3494162,3781101⟩,
  ⟨3494118,3781062⟩,
  ⟨3494075,3781023⟩,
  ⟨3494032,3780983⟩,
  ⟨3493989,3780944⟩,
  ⟨3493946,3780905⟩,
  ⟨3493902,3780866⟩,
  ⟨3493859,3780827⟩,
  ⟨3493816,3780788⟩,
  ⟨3493773,3780749⟩
]

theorem screenA353500Block12704_12736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12704 screenA353500Boundary12736 screenA353500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12704 screenA353500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12736_12768 : List CellEndpoint := [
  ⟨3493730,3780710⟩,
  ⟨3493687,3780671⟩,
  ⟨3493643,3780632⟩,
  ⟨3493600,3780592⟩,
  ⟨3493557,3780553⟩,
  ⟨3493514,3780514⟩,
  ⟨3493471,3780475⟩,
  ⟨3493428,3780436⟩,
  ⟨3493384,3780397⟩,
  ⟨3493341,3780358⟩,
  ⟨3493298,3780319⟩,
  ⟨3493255,3780280⟩,
  ⟨3493212,3780241⟩,
  ⟨3493169,3780202⟩,
  ⟨3493126,3780163⟩,
  ⟨3493083,3780124⟩,
  ⟨3493039,3780085⟩,
  ⟨3492996,3780046⟩,
  ⟨3492953,3780007⟩,
  ⟨3492910,3779967⟩,
  ⟨3492867,3779928⟩,
  ⟨3492824,3779889⟩,
  ⟨3492781,3779850⟩,
  ⟨3492738,3779811⟩,
  ⟨3492694,3779772⟩,
  ⟨3492651,3779733⟩,
  ⟨3492608,3779694⟩,
  ⟨3492565,3779655⟩,
  ⟨3492522,3779616⟩,
  ⟨3492479,3779577⟩,
  ⟨3492436,3779538⟩,
  ⟨3492393,3779499⟩
]

theorem screenA353500Block12736_12768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12736 screenA353500Boundary12768 screenA353500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12736 screenA353500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12768_12800 : List CellEndpoint := [
  ⟨3492350,3779460⟩,
  ⟨3492307,3779421⟩,
  ⟨3492264,3779382⟩,
  ⟨3492220,3779343⟩,
  ⟨3492177,3779304⟩,
  ⟨3492134,3779265⟩,
  ⟨3492091,3779226⟩,
  ⟨3492048,3779187⟩,
  ⟨3492005,3779148⟩,
  ⟨3491962,3779109⟩,
  ⟨3491919,3779070⟩,
  ⟨3491876,3779031⟩,
  ⟨3491833,3778992⟩,
  ⟨3491790,3778953⟩,
  ⟨3491747,3778914⟩,
  ⟨3491704,3778875⟩,
  ⟨3491661,3778836⟩,
  ⟨3491618,3778797⟩,
  ⟨3491575,3778758⟩,
  ⟨3491532,3778720⟩,
  ⟨3491489,3778681⟩,
  ⟨3491445,3778642⟩,
  ⟨3491402,3778603⟩,
  ⟨3491359,3778564⟩,
  ⟨3491316,3778525⟩,
  ⟨3491273,3778486⟩,
  ⟨3491230,3778447⟩,
  ⟨3491187,3778408⟩,
  ⟨3491144,3778369⟩,
  ⟨3491101,3778330⟩,
  ⟨3491058,3778291⟩,
  ⟨3491015,3778252⟩
]

theorem screenA353500Block12768_12800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12768 screenA353500Boundary12800 screenA353500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12768 screenA353500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12288_12352 : List CellEndpoint := screenA353500Rows12288_12320++screenA353500Rows12320_12352
theorem screenA353500Block12288_12352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary12352 screenA353500Rows12288_12352 :=
  screenA353500Block12288_12320.append screenA353500Block12320_12352

def screenA353500Rows12352_12416 : List CellEndpoint := screenA353500Rows12352_12384++screenA353500Rows12384_12416
theorem screenA353500Block12352_12416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12352 screenA353500Boundary12416 screenA353500Rows12352_12416 :=
  screenA353500Block12352_12384.append screenA353500Block12384_12416

def screenA353500Rows12288_12416 : List CellEndpoint := screenA353500Rows12288_12352++screenA353500Rows12352_12416
theorem screenA353500Block12288_12416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary12416 screenA353500Rows12288_12416 :=
  screenA353500Block12288_12352.append screenA353500Block12352_12416

def screenA353500Rows12416_12480 : List CellEndpoint := screenA353500Rows12416_12448++screenA353500Rows12448_12480
theorem screenA353500Block12416_12480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12416 screenA353500Boundary12480 screenA353500Rows12416_12480 :=
  screenA353500Block12416_12448.append screenA353500Block12448_12480

def screenA353500Rows12480_12544 : List CellEndpoint := screenA353500Rows12480_12512++screenA353500Rows12512_12544
theorem screenA353500Block12480_12544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12480 screenA353500Boundary12544 screenA353500Rows12480_12544 :=
  screenA353500Block12480_12512.append screenA353500Block12512_12544

def screenA353500Rows12416_12544 : List CellEndpoint := screenA353500Rows12416_12480++screenA353500Rows12480_12544
theorem screenA353500Block12416_12544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12416 screenA353500Boundary12544 screenA353500Rows12416_12544 :=
  screenA353500Block12416_12480.append screenA353500Block12480_12544

def screenA353500Rows12288_12544 : List CellEndpoint := screenA353500Rows12288_12416++screenA353500Rows12416_12544
theorem screenA353500Block12288_12544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary12544 screenA353500Rows12288_12544 :=
  screenA353500Block12288_12416.append screenA353500Block12416_12544

def screenA353500Rows12544_12608 : List CellEndpoint := screenA353500Rows12544_12576++screenA353500Rows12576_12608
theorem screenA353500Block12544_12608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12544 screenA353500Boundary12608 screenA353500Rows12544_12608 :=
  screenA353500Block12544_12576.append screenA353500Block12576_12608

def screenA353500Rows12608_12672 : List CellEndpoint := screenA353500Rows12608_12640++screenA353500Rows12640_12672
theorem screenA353500Block12608_12672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12608 screenA353500Boundary12672 screenA353500Rows12608_12672 :=
  screenA353500Block12608_12640.append screenA353500Block12640_12672

def screenA353500Rows12544_12672 : List CellEndpoint := screenA353500Rows12544_12608++screenA353500Rows12608_12672
theorem screenA353500Block12544_12672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12544 screenA353500Boundary12672 screenA353500Rows12544_12672 :=
  screenA353500Block12544_12608.append screenA353500Block12608_12672

def screenA353500Rows12672_12736 : List CellEndpoint := screenA353500Rows12672_12704++screenA353500Rows12704_12736
theorem screenA353500Block12672_12736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12672 screenA353500Boundary12736 screenA353500Rows12672_12736 :=
  screenA353500Block12672_12704.append screenA353500Block12704_12736

def screenA353500Rows12736_12800 : List CellEndpoint := screenA353500Rows12736_12768++screenA353500Rows12768_12800
theorem screenA353500Block12736_12800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12736 screenA353500Boundary12800 screenA353500Rows12736_12800 :=
  screenA353500Block12736_12768.append screenA353500Block12768_12800

def screenA353500Rows12672_12800 : List CellEndpoint := screenA353500Rows12672_12736++screenA353500Rows12736_12800
theorem screenA353500Block12672_12800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12672 screenA353500Boundary12800 screenA353500Rows12672_12800 :=
  screenA353500Block12672_12736.append screenA353500Block12736_12800

def screenA353500Rows12544_12800 : List CellEndpoint := screenA353500Rows12544_12672++screenA353500Rows12672_12800
theorem screenA353500Block12544_12800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12544 screenA353500Boundary12800 screenA353500Rows12544_12800 :=
  screenA353500Block12544_12672.append screenA353500Block12672_12800

def screenA353500Rows12288_12800 : List CellEndpoint := screenA353500Rows12288_12544++screenA353500Rows12544_12800
theorem screenA353500Block12288_12800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary12800 screenA353500Rows12288_12800 :=
  screenA353500Block12288_12544.append screenA353500Block12544_12800

end V8.RealModel.ScreenGrid
