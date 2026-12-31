import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows04608_04640 : List CellEndpoint := [
  ⟨3862029,4122589⟩,
  ⟨3861923,4122489⟩,
  ⟨3861817,4122389⟩,
  ⟨3861711,4122289⟩,
  ⟨3861605,4122189⟩,
  ⟨3861499,4122089⟩,
  ⟨3861393,4121990⟩,
  ⟨3861287,4121890⟩,
  ⟨3861182,4121790⟩,
  ⟨3861076,4121690⟩,
  ⟨3860970,4121590⟩,
  ⟨3860864,4121491⟩,
  ⟨3860758,4121391⟩,
  ⟨3860653,4121291⟩,
  ⟨3860547,4121192⟩,
  ⟨3860441,4121092⟩,
  ⟨3860335,4120992⟩,
  ⟨3860230,4120893⟩,
  ⟨3860124,4120793⟩,
  ⟨3860018,4120693⟩,
  ⟨3859913,4120594⟩,
  ⟨3859807,4120494⟩,
  ⟨3859702,4120395⟩,
  ⟨3859596,4120295⟩,
  ⟨3859491,4120196⟩,
  ⟨3859385,4120096⟩,
  ⟨3859279,4119997⟩,
  ⟨3859174,4119897⟩,
  ⟨3859069,4119798⟩,
  ⟨3858963,4119699⟩,
  ⟨3858858,4119599⟩,
  ⟨3858752,4119500⟩
]

theorem screenA198400Block04608_04640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04608 screenA198400Boundary04640 screenA198400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4608 screenA198400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04640_04672 : List CellEndpoint := [
  ⟨3858647,4119401⟩,
  ⟨3858542,4119301⟩,
  ⟨3858436,4119202⟩,
  ⟨3858331,4119103⟩,
  ⟨3858226,4119003⟩,
  ⟨3858120,4118904⟩,
  ⟨3858015,4118805⟩,
  ⟨3857910,4118706⟩,
  ⟨3857805,4118607⟩,
  ⟨3857699,4118507⟩,
  ⟨3857594,4118408⟩,
  ⟨3857489,4118309⟩,
  ⟨3857384,4118210⟩,
  ⟨3857279,4118111⟩,
  ⟨3857174,4118012⟩,
  ⟨3857069,4117913⟩,
  ⟨3856964,4117814⟩,
  ⟨3856859,4117715⟩,
  ⟨3856754,4117616⟩,
  ⟨3856649,4117517⟩,
  ⟨3856544,4117418⟩,
  ⟨3856439,4117319⟩,
  ⟨3856334,4117220⟩,
  ⟨3856229,4117121⟩,
  ⟨3856124,4117022⟩,
  ⟨3856019,4116923⟩,
  ⟨3855914,4116825⟩,
  ⟨3855809,4116726⟩,
  ⟨3855704,4116627⟩,
  ⟨3855600,4116528⟩,
  ⟨3855495,4116429⟩,
  ⟨3855390,4116331⟩
]

theorem screenA198400Block04640_04672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04640 screenA198400Boundary04672 screenA198400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4640 screenA198400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04672_04704 : List CellEndpoint := [
  ⟨3855285,4116232⟩,
  ⟨3855181,4116133⟩,
  ⟨3855076,4116035⟩,
  ⟨3854971,4115936⟩,
  ⟨3854867,4115837⟩,
  ⟨3854762,4115739⟩,
  ⟨3854657,4115640⟩,
  ⟨3854553,4115541⟩,
  ⟨3854448,4115443⟩,
  ⟨3854344,4115344⟩,
  ⟨3854239,4115246⟩,
  ⟨3854135,4115147⟩,
  ⟨3854030,4115049⟩,
  ⟨3853926,4114950⟩,
  ⟨3853821,4114852⟩,
  ⟨3853717,4114753⟩,
  ⟨3853612,4114655⟩,
  ⟨3853508,4114557⟩,
  ⟨3853403,4114458⟩,
  ⟨3853299,4114360⟩,
  ⟨3853195,4114261⟩,
  ⟨3853090,4114163⟩,
  ⟨3852986,4114065⟩,
  ⟨3852882,4113966⟩,
  ⟨3852778,4113868⟩,
  ⟨3852673,4113770⟩,
  ⟨3852569,4113672⟩,
  ⟨3852465,4113574⟩,
  ⟨3852361,4113475⟩,
  ⟨3852257,4113377⟩,
  ⟨3852152,4113279⟩,
  ⟨3852048,4113181⟩
]

theorem screenA198400Block04672_04704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04672 screenA198400Boundary04704 screenA198400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4672 screenA198400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04704_04736 : List CellEndpoint := [
  ⟨3851944,4113083⟩,
  ⟨3851840,4112985⟩,
  ⟨3851736,4112887⟩,
  ⟨3851632,4112788⟩,
  ⟨3851528,4112690⟩,
  ⟨3851424,4112592⟩,
  ⟨3851320,4112494⟩,
  ⟨3851216,4112396⟩,
  ⟨3851112,4112298⟩,
  ⟨3851008,4112200⟩,
  ⟨3850904,4112103⟩,
  ⟨3850800,4112005⟩,
  ⟨3850696,4111907⟩,
  ⟨3850593,4111809⟩,
  ⟨3850489,4111711⟩,
  ⟨3850385,4111613⟩,
  ⟨3850281,4111515⟩,
  ⟨3850177,4111418⟩,
  ⟨3850074,4111320⟩,
  ⟨3849970,4111222⟩,
  ⟨3849866,4111124⟩,
  ⟨3849762,4111026⟩,
  ⟨3849659,4110929⟩,
  ⟨3849555,4110831⟩,
  ⟨3849451,4110733⟩,
  ⟨3849348,4110636⟩,
  ⟨3849244,4110538⟩,
  ⟨3849141,4110440⟩,
  ⟨3849037,4110343⟩,
  ⟨3848933,4110245⟩,
  ⟨3848830,4110148⟩,
  ⟨3848726,4110050⟩
]

theorem screenA198400Block04704_04736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04704 screenA198400Boundary04736 screenA198400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4704 screenA198400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04736_04768 : List CellEndpoint := [
  ⟨3848623,4109953⟩,
  ⟨3848519,4109855⟩,
  ⟨3848416,4109758⟩,
  ⟨3848313,4109660⟩,
  ⟨3848209,4109563⟩,
  ⟨3848106,4109465⟩,
  ⟨3848002,4109368⟩,
  ⟨3847899,4109271⟩,
  ⟨3847796,4109173⟩,
  ⟨3847692,4109076⟩,
  ⟨3847589,4108978⟩,
  ⟨3847486,4108881⟩,
  ⟨3847383,4108784⟩,
  ⟨3847279,4108687⟩,
  ⟨3847176,4108589⟩,
  ⟨3847073,4108492⟩,
  ⟨3846970,4108395⟩,
  ⟨3846867,4108298⟩,
  ⟨3846763,4108200⟩,
  ⟨3846660,4108103⟩,
  ⟨3846557,4108006⟩,
  ⟨3846454,4107909⟩,
  ⟨3846351,4107812⟩,
  ⟨3846248,4107715⟩,
  ⟨3846145,4107618⟩,
  ⟨3846042,4107521⟩,
  ⟨3845939,4107423⟩,
  ⟨3845836,4107326⟩,
  ⟨3845733,4107229⟩,
  ⟨3845630,4107132⟩,
  ⟨3845527,4107035⟩,
  ⟨3845424,4106939⟩
]

theorem screenA198400Block04736_04768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04736 screenA198400Boundary04768 screenA198400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4736 screenA198400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04768_04800 : List CellEndpoint := [
  ⟨3845321,4106842⟩,
  ⟨3845219,4106745⟩,
  ⟨3845116,4106648⟩,
  ⟨3845013,4106551⟩,
  ⟨3844910,4106454⟩,
  ⟨3844807,4106357⟩,
  ⟨3844705,4106260⟩,
  ⟨3844602,4106164⟩,
  ⟨3844499,4106067⟩,
  ⟨3844396,4105970⟩,
  ⟨3844294,4105873⟩,
  ⟨3844191,4105776⟩,
  ⟨3844088,4105680⟩,
  ⟨3843986,4105583⟩,
  ⟨3843883,4105486⟩,
  ⟨3843781,4105390⟩,
  ⟨3843678,4105293⟩,
  ⟨3843576,4105196⟩,
  ⟨3843473,4105100⟩,
  ⟨3843370,4105003⟩,
  ⟨3843268,4104907⟩,
  ⟨3843166,4104810⟩,
  ⟨3843063,4104714⟩,
  ⟨3842961,4104617⟩,
  ⟨3842858,4104521⟩,
  ⟨3842756,4104424⟩,
  ⟨3842653,4104328⟩,
  ⟨3842551,4104231⟩,
  ⟨3842449,4104135⟩,
  ⟨3842346,4104038⟩,
  ⟨3842244,4103942⟩,
  ⟨3842142,4103846⟩
]

theorem screenA198400Block04768_04800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04768 screenA198400Boundary04800 screenA198400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4768 screenA198400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04800_04832 : List CellEndpoint := [
  ⟨3842040,4103749⟩,
  ⟨3841937,4103653⟩,
  ⟨3841835,4103557⟩,
  ⟨3841733,4103460⟩,
  ⟨3841631,4103364⟩,
  ⟨3841528,4103268⟩,
  ⟨3841426,4103171⟩,
  ⟨3841324,4103075⟩,
  ⟨3841222,4102979⟩,
  ⟨3841120,4102883⟩,
  ⟨3841018,4102787⟩,
  ⟨3840916,4102690⟩,
  ⟨3840814,4102594⟩,
  ⟨3840712,4102498⟩,
  ⟨3840610,4102402⟩,
  ⟨3840508,4102306⟩,
  ⟨3840406,4102210⟩,
  ⟨3840304,4102114⟩,
  ⟨3840202,4102018⟩,
  ⟨3840100,4101922⟩,
  ⟨3839998,4101826⟩,
  ⟨3839896,4101730⟩,
  ⟨3839794,4101634⟩,
  ⟨3839693,4101538⟩,
  ⟨3839591,4101442⟩,
  ⟨3839489,4101346⟩,
  ⟨3839387,4101250⟩,
  ⟨3839285,4101154⟩,
  ⟨3839184,4101058⟩,
  ⟨3839082,4100963⟩,
  ⟨3838980,4100867⟩,
  ⟨3838878,4100771⟩
]

theorem screenA198400Block04800_04832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04800 screenA198400Boundary04832 screenA198400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4800 screenA198400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04832_04864 : List CellEndpoint := [
  ⟨3838777,4100675⟩,
  ⟨3838675,4100579⟩,
  ⟨3838574,4100484⟩,
  ⟨3838472,4100388⟩,
  ⟨3838370,4100292⟩,
  ⟨3838269,4100197⟩,
  ⟨3838167,4100101⟩,
  ⟨3838066,4100005⟩,
  ⟨3837964,4099910⟩,
  ⟨3837863,4099814⟩,
  ⟨3837761,4099718⟩,
  ⟨3837660,4099623⟩,
  ⟨3837558,4099527⟩,
  ⟨3837457,4099432⟩,
  ⟨3837355,4099336⟩,
  ⟨3837254,4099241⟩,
  ⟨3837153,4099145⟩,
  ⟨3837051,4099050⟩,
  ⟨3836950,4098954⟩,
  ⟨3836849,4098859⟩,
  ⟨3836747,4098763⟩,
  ⟨3836646,4098668⟩,
  ⟨3836545,4098572⟩,
  ⟨3836443,4098477⟩,
  ⟨3836342,4098382⟩,
  ⟨3836241,4098286⟩,
  ⟨3836140,4098191⟩,
  ⟨3836039,4098096⟩,
  ⟨3835938,4098001⟩,
  ⟨3835836,4097905⟩,
  ⟨3835735,4097810⟩,
  ⟨3835634,4097715⟩
]

theorem screenA198400Block04832_04864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04832 screenA198400Boundary04864 screenA198400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4832 screenA198400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04864_04896 : List CellEndpoint := [
  ⟨3835533,4097620⟩,
  ⟨3835432,4097524⟩,
  ⟨3835331,4097429⟩,
  ⟨3835230,4097334⟩,
  ⟨3835129,4097239⟩,
  ⟨3835028,4097144⟩,
  ⟨3834927,4097049⟩,
  ⟨3834826,4096953⟩,
  ⟨3834725,4096858⟩,
  ⟨3834624,4096763⟩,
  ⟨3834523,4096668⟩,
  ⟨3834422,4096573⟩,
  ⟨3834322,4096478⟩,
  ⟨3834221,4096383⟩,
  ⟨3834120,4096288⟩,
  ⟨3834019,4096193⟩,
  ⟨3833918,4096098⟩,
  ⟨3833818,4096004⟩,
  ⟨3833717,4095909⟩,
  ⟨3833616,4095814⟩,
  ⟨3833515,4095719⟩,
  ⟨3833415,4095624⟩,
  ⟨3833314,4095529⟩,
  ⟨3833213,4095434⟩,
  ⟨3833113,4095340⟩,
  ⟨3833012,4095245⟩,
  ⟨3832911,4095150⟩,
  ⟨3832811,4095055⟩,
  ⟨3832710,4094961⟩,
  ⟨3832610,4094866⟩,
  ⟨3832509,4094771⟩,
  ⟨3832409,4094676⟩
]

theorem screenA198400Block04864_04896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04864 screenA198400Boundary04896 screenA198400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4864 screenA198400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04896_04928 : List CellEndpoint := [
  ⟨3832308,4094582⟩,
  ⟨3832208,4094487⟩,
  ⟨3832107,4094393⟩,
  ⟨3832007,4094298⟩,
  ⟨3831906,4094203⟩,
  ⟨3831806,4094109⟩,
  ⟨3831706,4094014⟩,
  ⟨3831605,4093920⟩,
  ⟨3831505,4093825⟩,
  ⟨3831405,4093731⟩,
  ⟨3831304,4093636⟩,
  ⟨3831204,4093542⟩,
  ⟨3831104,4093447⟩,
  ⟨3831003,4093353⟩,
  ⟨3830903,4093258⟩,
  ⟨3830803,4093164⟩,
  ⟨3830703,4093070⟩,
  ⟨3830603,4092975⟩,
  ⟨3830502,4092881⟩,
  ⟨3830402,4092787⟩,
  ⟨3830302,4092692⟩,
  ⟨3830202,4092598⟩,
  ⟨3830102,4092504⟩,
  ⟨3830002,4092409⟩,
  ⟨3829902,4092315⟩,
  ⟨3829802,4092221⟩,
  ⟨3829702,4092127⟩,
  ⟨3829602,4092033⟩,
  ⟨3829502,4091938⟩,
  ⟨3829402,4091844⟩,
  ⟨3829302,4091750⟩,
  ⟨3829202,4091656⟩
]

theorem screenA198400Block04896_04928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04896 screenA198400Boundary04928 screenA198400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4896 screenA198400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04928_04960 : List CellEndpoint := [
  ⟨3829102,4091562⟩,
  ⟨3829002,4091468⟩,
  ⟨3828902,4091374⟩,
  ⟨3828802,4091280⟩,
  ⟨3828702,4091186⟩,
  ⟨3828602,4091092⟩,
  ⟨3828503,4090998⟩,
  ⟨3828403,4090904⟩,
  ⟨3828303,4090810⟩,
  ⟨3828203,4090716⟩,
  ⟨3828104,4090622⟩,
  ⟨3828004,4090528⟩,
  ⟨3827904,4090434⟩,
  ⟨3827804,4090340⟩,
  ⟨3827705,4090246⟩,
  ⟨3827605,4090152⟩,
  ⟨3827505,4090058⟩,
  ⟨3827406,4089965⟩,
  ⟨3827306,4089871⟩,
  ⟨3827207,4089777⟩,
  ⟨3827107,4089683⟩,
  ⟨3827008,4089590⟩,
  ⟨3826908,4089496⟩,
  ⟨3826808,4089402⟩,
  ⟨3826709,4089308⟩,
  ⟨3826610,4089215⟩,
  ⟨3826510,4089121⟩,
  ⟨3826411,4089027⟩,
  ⟨3826311,4088934⟩,
  ⟨3826212,4088840⟩,
  ⟨3826112,4088747⟩,
  ⟨3826013,4088653⟩
]

theorem screenA198400Block04928_04960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04928 screenA198400Boundary04960 screenA198400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4928 screenA198400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04960_04992 : List CellEndpoint := [
  ⟨3825914,4088559⟩,
  ⟨3825814,4088466⟩,
  ⟨3825715,4088372⟩,
  ⟨3825616,4088279⟩,
  ⟨3825516,4088185⟩,
  ⟨3825417,4088092⟩,
  ⟨3825318,4087998⟩,
  ⟨3825219,4087905⟩,
  ⟨3825119,4087812⟩,
  ⟨3825020,4087718⟩,
  ⟨3824921,4087625⟩,
  ⟨3824822,4087531⟩,
  ⟨3824723,4087438⟩,
  ⟨3824624,4087345⟩,
  ⟨3824525,4087251⟩,
  ⟨3824425,4087158⟩,
  ⟨3824326,4087065⟩,
  ⟨3824227,4086971⟩,
  ⟨3824128,4086878⟩,
  ⟨3824029,4086785⟩,
  ⟨3823930,4086692⟩,
  ⟨3823831,4086599⟩,
  ⟨3823732,4086505⟩,
  ⟨3823633,4086412⟩,
  ⟨3823534,4086319⟩,
  ⟨3823436,4086226⟩,
  ⟨3823337,4086133⟩,
  ⟨3823238,4086040⟩,
  ⟨3823139,4085947⟩,
  ⟨3823040,4085853⟩,
  ⟨3822941,4085760⟩,
  ⟨3822842,4085667⟩
]

theorem screenA198400Block04960_04992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04960 screenA198400Boundary04992 screenA198400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4960 screenA198400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04992_05024 : List CellEndpoint := [
  ⟨3822744,4085574⟩,
  ⟨3822645,4085481⟩,
  ⟨3822546,4085388⟩,
  ⟨3822447,4085295⟩,
  ⟨3822349,4085202⟩,
  ⟨3822250,4085109⟩,
  ⟨3822151,4085017⟩,
  ⟨3822053,4084924⟩,
  ⟨3821954,4084831⟩,
  ⟨3821855,4084738⟩,
  ⟨3821757,4084645⟩,
  ⟨3821658,4084552⟩,
  ⟨3821560,4084459⟩,
  ⟨3821461,4084367⟩,
  ⟨3821362,4084274⟩,
  ⟨3821264,4084181⟩,
  ⟨3821165,4084088⟩,
  ⟨3821067,4083995⟩,
  ⟨3820968,4083903⟩,
  ⟨3820870,4083810⟩,
  ⟨3820771,4083717⟩,
  ⟨3820673,4083625⟩,
  ⟨3820575,4083532⟩,
  ⟨3820476,4083439⟩,
  ⟨3820378,4083347⟩,
  ⟨3820280,4083254⟩,
  ⟨3820181,4083162⟩,
  ⟨3820083,4083069⟩,
  ⟨3819985,4082976⟩,
  ⟨3819886,4082884⟩,
  ⟨3819788,4082791⟩,
  ⟨3819690,4082699⟩
]

theorem screenA198400Block04992_05024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04992 screenA198400Boundary05024 screenA198400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4992 screenA198400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05024_05056 : List CellEndpoint := [
  ⟨3819591,4082606⟩,
  ⟨3819493,4082514⟩,
  ⟨3819395,4082421⟩,
  ⟨3819297,4082329⟩,
  ⟨3819199,4082237⟩,
  ⟨3819101,4082144⟩,
  ⟨3819002,4082052⟩,
  ⟨3818904,4081959⟩,
  ⟨3818806,4081867⟩,
  ⟨3818708,4081775⟩,
  ⟨3818610,4081682⟩,
  ⟨3818512,4081590⟩,
  ⟨3818414,4081498⟩,
  ⟨3818316,4081405⟩,
  ⟨3818218,4081313⟩,
  ⟨3818120,4081221⟩,
  ⟨3818022,4081129⟩,
  ⟨3817924,4081037⟩,
  ⟨3817826,4080944⟩,
  ⟨3817728,4080852⟩,
  ⟨3817630,4080760⟩,
  ⟨3817532,4080668⟩,
  ⟨3817435,4080576⟩,
  ⟨3817337,4080484⟩,
  ⟨3817239,4080391⟩,
  ⟨3817141,4080299⟩,
  ⟨3817043,4080207⟩,
  ⟨3816946,4080115⟩,
  ⟨3816848,4080023⟩,
  ⟨3816750,4079931⟩,
  ⟨3816652,4079839⟩,
  ⟨3816555,4079747⟩
]

theorem screenA198400Block05024_05056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05024 screenA198400Boundary05056 screenA198400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5024 screenA198400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05056_05088 : List CellEndpoint := [
  ⟨3816457,4079655⟩,
  ⟨3816359,4079563⟩,
  ⟨3816262,4079471⟩,
  ⟨3816164,4079379⟩,
  ⟨3816066,4079288⟩,
  ⟨3815969,4079196⟩,
  ⟨3815871,4079104⟩,
  ⟨3815774,4079012⟩,
  ⟨3815676,4078920⟩,
  ⟨3815578,4078828⟩,
  ⟨3815481,4078737⟩,
  ⟨3815383,4078645⟩,
  ⟨3815286,4078553⟩,
  ⟨3815188,4078461⟩,
  ⟨3815091,4078369⟩,
  ⟨3814994,4078278⟩,
  ⟨3814896,4078186⟩,
  ⟨3814799,4078094⟩,
  ⟨3814701,4078003⟩,
  ⟨3814604,4077911⟩,
  ⟨3814507,4077819⟩,
  ⟨3814409,4077728⟩,
  ⟨3814312,4077636⟩,
  ⟨3814215,4077545⟩,
  ⟨3814117,4077453⟩,
  ⟨3814020,4077361⟩,
  ⟨3813923,4077270⟩,
  ⟨3813826,4077178⟩,
  ⟨3813728,4077087⟩,
  ⟨3813631,4076995⟩,
  ⟨3813534,4076904⟩,
  ⟨3813437,4076812⟩
]

theorem screenA198400Block05056_05088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05056 screenA198400Boundary05088 screenA198400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5056 screenA198400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05088_05120 : List CellEndpoint := [
  ⟨3813340,4076721⟩,
  ⟨3813243,4076629⟩,
  ⟨3813146,4076538⟩,
  ⟨3813048,4076447⟩,
  ⟨3812951,4076355⟩,
  ⟨3812854,4076264⟩,
  ⟨3812757,4076173⟩,
  ⟨3812660,4076081⟩,
  ⟨3812563,4075990⟩,
  ⟨3812466,4075899⟩,
  ⟨3812369,4075807⟩,
  ⟨3812272,4075716⟩,
  ⟨3812175,4075625⟩,
  ⟨3812078,4075534⟩,
  ⟨3811981,4075442⟩,
  ⟨3811885,4075351⟩,
  ⟨3811788,4075260⟩,
  ⟨3811691,4075169⟩,
  ⟨3811594,4075078⟩,
  ⟨3811497,4074986⟩,
  ⟨3811400,4074895⟩,
  ⟨3811304,4074804⟩,
  ⟨3811207,4074713⟩,
  ⟨3811110,4074622⟩,
  ⟨3811013,4074531⟩,
  ⟨3810916,4074440⟩,
  ⟨3810820,4074349⟩,
  ⟨3810723,4074258⟩,
  ⟨3810626,4074167⟩,
  ⟨3810530,4074076⟩,
  ⟨3810433,4073985⟩,
  ⟨3810336,4073894⟩
]

theorem screenA198400Block05088_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05088 screenA198400Boundary05120 screenA198400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5088 screenA198400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04608_04672 : List CellEndpoint := screenA198400Rows04608_04640++screenA198400Rows04640_04672
theorem screenA198400Block04608_04672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04608 screenA198400Boundary04672 screenA198400Rows04608_04672 :=
  screenA198400Block04608_04640.append screenA198400Block04640_04672

def screenA198400Rows04672_04736 : List CellEndpoint := screenA198400Rows04672_04704++screenA198400Rows04704_04736
theorem screenA198400Block04672_04736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04672 screenA198400Boundary04736 screenA198400Rows04672_04736 :=
  screenA198400Block04672_04704.append screenA198400Block04704_04736

def screenA198400Rows04608_04736 : List CellEndpoint := screenA198400Rows04608_04672++screenA198400Rows04672_04736
theorem screenA198400Block04608_04736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04608 screenA198400Boundary04736 screenA198400Rows04608_04736 :=
  screenA198400Block04608_04672.append screenA198400Block04672_04736

def screenA198400Rows04736_04800 : List CellEndpoint := screenA198400Rows04736_04768++screenA198400Rows04768_04800
theorem screenA198400Block04736_04800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04736 screenA198400Boundary04800 screenA198400Rows04736_04800 :=
  screenA198400Block04736_04768.append screenA198400Block04768_04800

def screenA198400Rows04800_04864 : List CellEndpoint := screenA198400Rows04800_04832++screenA198400Rows04832_04864
theorem screenA198400Block04800_04864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04800 screenA198400Boundary04864 screenA198400Rows04800_04864 :=
  screenA198400Block04800_04832.append screenA198400Block04832_04864

def screenA198400Rows04736_04864 : List CellEndpoint := screenA198400Rows04736_04800++screenA198400Rows04800_04864
theorem screenA198400Block04736_04864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04736 screenA198400Boundary04864 screenA198400Rows04736_04864 :=
  screenA198400Block04736_04800.append screenA198400Block04800_04864

def screenA198400Rows04608_04864 : List CellEndpoint := screenA198400Rows04608_04736++screenA198400Rows04736_04864
theorem screenA198400Block04608_04864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04608 screenA198400Boundary04864 screenA198400Rows04608_04864 :=
  screenA198400Block04608_04736.append screenA198400Block04736_04864

def screenA198400Rows04864_04928 : List CellEndpoint := screenA198400Rows04864_04896++screenA198400Rows04896_04928
theorem screenA198400Block04864_04928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04864 screenA198400Boundary04928 screenA198400Rows04864_04928 :=
  screenA198400Block04864_04896.append screenA198400Block04896_04928

def screenA198400Rows04928_04992 : List CellEndpoint := screenA198400Rows04928_04960++screenA198400Rows04960_04992
theorem screenA198400Block04928_04992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04928 screenA198400Boundary04992 screenA198400Rows04928_04992 :=
  screenA198400Block04928_04960.append screenA198400Block04960_04992

def screenA198400Rows04864_04992 : List CellEndpoint := screenA198400Rows04864_04928++screenA198400Rows04928_04992
theorem screenA198400Block04864_04992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04864 screenA198400Boundary04992 screenA198400Rows04864_04992 :=
  screenA198400Block04864_04928.append screenA198400Block04928_04992

def screenA198400Rows04992_05056 : List CellEndpoint := screenA198400Rows04992_05024++screenA198400Rows05024_05056
theorem screenA198400Block04992_05056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04992 screenA198400Boundary05056 screenA198400Rows04992_05056 :=
  screenA198400Block04992_05024.append screenA198400Block05024_05056

def screenA198400Rows05056_05120 : List CellEndpoint := screenA198400Rows05056_05088++screenA198400Rows05088_05120
theorem screenA198400Block05056_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05056 screenA198400Boundary05120 screenA198400Rows05056_05120 :=
  screenA198400Block05056_05088.append screenA198400Block05088_05120

def screenA198400Rows04992_05120 : List CellEndpoint := screenA198400Rows04992_05056++screenA198400Rows05056_05120
theorem screenA198400Block04992_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04992 screenA198400Boundary05120 screenA198400Rows04992_05120 :=
  screenA198400Block04992_05056.append screenA198400Block05056_05120

def screenA198400Rows04864_05120 : List CellEndpoint := screenA198400Rows04864_04992++screenA198400Rows04992_05120
theorem screenA198400Block04864_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04864 screenA198400Boundary05120 screenA198400Rows04864_05120 :=
  screenA198400Block04864_04992.append screenA198400Block04992_05120

def screenA198400Rows04608_05120 : List CellEndpoint := screenA198400Rows04608_04864++screenA198400Rows04864_05120
theorem screenA198400Block04608_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04608 screenA198400Boundary05120 screenA198400Rows04608_05120 :=
  screenA198400Block04608_04864.append screenA198400Block04864_05120

end V8.RealModel.ScreenGrid
