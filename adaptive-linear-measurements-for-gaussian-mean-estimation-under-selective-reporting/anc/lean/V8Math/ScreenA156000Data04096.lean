import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows04096_04128 : List CellEndpoint := [
  ⟨3858168,4118961⟩,
  ⟨3858048,4118848⟩,
  ⟨3857929,4118736⟩,
  ⟨3857810,4118624⟩,
  ⟨3857690,4118511⟩,
  ⟨3857571,4118399⟩,
  ⟨3857452,4118286⟩,
  ⟨3857333,4118174⟩,
  ⟨3857213,4118062⟩,
  ⟨3857094,4117949⟩,
  ⟨3856975,4117837⟩,
  ⟨3856856,4117725⟩,
  ⟨3856737,4117612⟩,
  ⟨3856618,4117500⟩,
  ⟨3856499,4117388⟩,
  ⟨3856380,4117276⟩,
  ⟨3856261,4117164⟩,
  ⟨3856142,4117052⟩,
  ⟨3856023,4116939⟩,
  ⟨3855904,4116827⟩,
  ⟨3855785,4116715⟩,
  ⟨3855667,4116603⟩,
  ⟨3855548,4116491⟩,
  ⟨3855429,4116379⟩,
  ⟨3855310,4116267⟩,
  ⟨3855191,4116155⟩,
  ⟨3855073,4116044⟩,
  ⟨3854954,4115932⟩,
  ⟨3854835,4115820⟩,
  ⟨3854717,4115708⟩,
  ⟨3854598,4115596⟩,
  ⟨3854480,4115484⟩
]

theorem screenA156000Block04096_04128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary04128 screenA156000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4096 screenA156000Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04128_04160 : List CellEndpoint := [
  ⟨3854361,4115373⟩,
  ⟨3854242,4115261⟩,
  ⟨3854124,4115149⟩,
  ⟨3854005,4115038⟩,
  ⟨3853887,4114926⟩,
  ⟨3853769,4114814⟩,
  ⟨3853650,4114703⟩,
  ⟨3853532,4114591⟩,
  ⟨3853413,4114479⟩,
  ⟨3853295,4114368⟩,
  ⟨3853177,4114256⟩,
  ⟨3853058,4114145⟩,
  ⟨3852940,4114033⟩,
  ⟨3852822,4113922⟩,
  ⟨3852704,4113811⟩,
  ⟨3852586,4113699⟩,
  ⟨3852467,4113588⟩,
  ⟨3852349,4113476⟩,
  ⟨3852231,4113365⟩,
  ⟨3852113,4113254⟩,
  ⟨3851995,4113143⟩,
  ⟨3851877,4113031⟩,
  ⟨3851759,4112920⟩,
  ⟨3851641,4112809⟩,
  ⟨3851523,4112698⟩,
  ⟨3851405,4112587⟩,
  ⟨3851287,4112475⟩,
  ⟨3851169,4112364⟩,
  ⟨3851052,4112253⟩,
  ⟨3850934,4112142⟩,
  ⟨3850816,4112031⟩,
  ⟨3850698,4111920⟩
]

theorem screenA156000Block04128_04160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04128 screenA156000Boundary04160 screenA156000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4128 screenA156000Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04160_04192 : List CellEndpoint := [
  ⟨3850580,4111809⟩,
  ⟨3850463,4111698⟩,
  ⟨3850345,4111587⟩,
  ⟨3850227,4111476⟩,
  ⟨3850110,4111365⟩,
  ⟨3849992,4111255⟩,
  ⟨3849874,4111144⟩,
  ⟨3849757,4111033⟩,
  ⟨3849639,4110922⟩,
  ⟨3849522,4110811⟩,
  ⟨3849404,4110701⟩,
  ⟨3849287,4110590⟩,
  ⟨3849169,4110479⟩,
  ⟨3849052,4110369⟩,
  ⟨3848934,4110258⟩,
  ⟨3848817,4110147⟩,
  ⟨3848700,4110037⟩,
  ⟨3848582,4109926⟩,
  ⟨3848465,4109816⟩,
  ⟨3848348,4109705⟩,
  ⟨3848231,4109594⟩,
  ⟨3848113,4109484⟩,
  ⟨3847996,4109374⟩,
  ⟨3847879,4109263⟩,
  ⟨3847762,4109153⟩,
  ⟨3847645,4109042⟩,
  ⟨3847528,4108932⟩,
  ⟨3847410,4108822⟩,
  ⟨3847293,4108711⟩,
  ⟨3847176,4108601⟩,
  ⟨3847059,4108491⟩,
  ⟨3846942,4108380⟩
]

theorem screenA156000Block04160_04192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04160 screenA156000Boundary04192 screenA156000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4160 screenA156000Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04192_04224 : List CellEndpoint := [
  ⟨3846825,4108270⟩,
  ⟨3846708,4108160⟩,
  ⟨3846592,4108050⟩,
  ⟨3846475,4107940⟩,
  ⟨3846358,4107830⟩,
  ⟨3846241,4107719⟩,
  ⟨3846124,4107609⟩,
  ⟨3846007,4107499⟩,
  ⟨3845891,4107389⟩,
  ⟨3845774,4107279⟩,
  ⟨3845657,4107169⟩,
  ⟨3845540,4107059⟩,
  ⟨3845424,4106949⟩,
  ⟨3845307,4106839⟩,
  ⟨3845191,4106730⟩,
  ⟨3845074,4106620⟩,
  ⟨3844957,4106510⟩,
  ⟨3844841,4106400⟩,
  ⟨3844724,4106290⟩,
  ⟨3844608,4106180⟩,
  ⟨3844491,4106071⟩,
  ⟨3844375,4105961⟩,
  ⟨3844258,4105851⟩,
  ⟨3844142,4105742⟩,
  ⟨3844026,4105632⟩,
  ⟨3843909,4105522⟩,
  ⟨3843793,4105413⟩,
  ⟨3843677,4105303⟩,
  ⟨3843560,4105194⟩,
  ⟨3843444,4105084⟩,
  ⟨3843328,4104974⟩,
  ⟨3843212,4104865⟩
]

theorem screenA156000Block04192_04224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04192 screenA156000Boundary04224 screenA156000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4192 screenA156000Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04224_04256 : List CellEndpoint := [
  ⟨3843096,4104755⟩,
  ⟨3842980,4104646⟩,
  ⟨3842863,4104537⟩,
  ⟨3842747,4104427⟩,
  ⟨3842631,4104318⟩,
  ⟨3842515,4104208⟩,
  ⟨3842399,4104099⟩,
  ⟨3842283,4103990⟩,
  ⟨3842167,4103881⟩,
  ⟨3842051,4103771⟩,
  ⟨3841935,4103662⟩,
  ⟨3841819,4103553⟩,
  ⟨3841703,4103444⟩,
  ⟨3841588,4103334⟩,
  ⟨3841472,4103225⟩,
  ⟨3841356,4103116⟩,
  ⟨3841240,4103007⟩,
  ⟨3841124,4102898⟩,
  ⟨3841009,4102789⟩,
  ⟨3840893,4102680⟩,
  ⟨3840777,4102571⟩,
  ⟨3840662,4102462⟩,
  ⟨3840546,4102353⟩,
  ⟨3840430,4102244⟩,
  ⟨3840315,4102135⟩,
  ⟨3840199,4102026⟩,
  ⟨3840084,4101917⟩,
  ⟨3839968,4101808⟩,
  ⟨3839853,4101700⟩,
  ⟨3839737,4101591⟩,
  ⟨3839622,4101482⟩,
  ⟨3839506,4101373⟩
]

theorem screenA156000Block04224_04256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04224 screenA156000Boundary04256 screenA156000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4224 screenA156000Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04256_04288 : List CellEndpoint := [
  ⟨3839391,4101265⟩,
  ⟨3839275,4101156⟩,
  ⟨3839160,4101047⟩,
  ⟨3839045,4100938⟩,
  ⟨3838929,4100830⟩,
  ⟨3838814,4100721⟩,
  ⟨3838699,4100613⟩,
  ⟨3838584,4100504⟩,
  ⟨3838468,4100396⟩,
  ⟨3838353,4100287⟩,
  ⟨3838238,4100178⟩,
  ⟨3838123,4100070⟩,
  ⟨3838008,4099962⟩,
  ⟨3837893,4099853⟩,
  ⟨3837778,4099745⟩,
  ⟨3837663,4099636⟩,
  ⟨3837548,4099528⟩,
  ⟨3837433,4099420⟩,
  ⟨3837318,4099311⟩,
  ⟨3837203,4099203⟩,
  ⟨3837088,4099095⟩,
  ⟨3836973,4098986⟩,
  ⟨3836858,4098878⟩,
  ⟨3836743,4098770⟩,
  ⟨3836628,4098662⟩,
  ⟨3836513,4098554⟩,
  ⟨3836399,4098445⟩,
  ⟨3836284,4098337⟩,
  ⟨3836169,4098229⟩,
  ⟨3836054,4098121⟩,
  ⟨3835940,4098013⟩,
  ⟨3835825,4097905⟩
]

theorem screenA156000Block04256_04288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04256 screenA156000Boundary04288 screenA156000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4256 screenA156000Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04288_04320 : List CellEndpoint := [
  ⟨3835710,4097797⟩,
  ⟨3835596,4097689⟩,
  ⟨3835481,4097581⟩,
  ⟨3835367,4097473⟩,
  ⟨3835252,4097365⟩,
  ⟨3835138,4097257⟩,
  ⟨3835023,4097150⟩,
  ⟨3834909,4097042⟩,
  ⟨3834794,4096934⟩,
  ⟨3834680,4096826⟩,
  ⟨3834565,4096718⟩,
  ⟨3834451,4096611⟩,
  ⟨3834337,4096503⟩,
  ⟨3834222,4096395⟩,
  ⟨3834108,4096287⟩,
  ⟨3833994,4096180⟩,
  ⟨3833879,4096072⟩,
  ⟨3833765,4095964⟩,
  ⟨3833651,4095857⟩,
  ⟨3833537,4095749⟩,
  ⟨3833423,4095642⟩,
  ⟨3833308,4095534⟩,
  ⟨3833194,4095427⟩,
  ⟨3833080,4095319⟩,
  ⟨3832966,4095212⟩,
  ⟨3832852,4095104⟩,
  ⟨3832738,4094997⟩,
  ⟨3832624,4094889⟩,
  ⟨3832510,4094782⟩,
  ⟨3832396,4094675⟩,
  ⟨3832282,4094567⟩,
  ⟨3832168,4094460⟩
]

theorem screenA156000Block04288_04320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04288 screenA156000Boundary04320 screenA156000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4288 screenA156000Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04320_04352 : List CellEndpoint := [
  ⟨3832054,4094353⟩,
  ⟨3831940,4094246⟩,
  ⟨3831827,4094138⟩,
  ⟨3831713,4094031⟩,
  ⟨3831599,4093924⟩,
  ⟨3831485,4093817⟩,
  ⟨3831371,4093710⟩,
  ⟨3831258,4093602⟩,
  ⟨3831144,4093495⟩,
  ⟨3831030,4093388⟩,
  ⟨3830917,4093281⟩,
  ⟨3830803,4093174⟩,
  ⟨3830689,4093067⟩,
  ⟨3830576,4092960⟩,
  ⟨3830462,4092853⟩,
  ⟨3830349,4092746⟩,
  ⟨3830235,4092639⟩,
  ⟨3830122,4092532⟩,
  ⟨3830008,4092425⟩,
  ⟨3829895,4092319⟩,
  ⟨3829781,4092212⟩,
  ⟨3829668,4092105⟩,
  ⟨3829554,4091998⟩,
  ⟨3829441,4091891⟩,
  ⟨3829328,4091785⟩,
  ⟨3829214,4091678⟩,
  ⟨3829101,4091571⟩,
  ⟨3828988,4091464⟩,
  ⟨3828875,4091358⟩,
  ⟨3828761,4091251⟩,
  ⟨3828648,4091145⟩,
  ⟨3828535,4091038⟩
]

theorem screenA156000Block04320_04352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04320 screenA156000Boundary04352 screenA156000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4320 screenA156000Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04352_04384 : List CellEndpoint := [
  ⟨3828422,4090931⟩,
  ⟨3828309,4090825⟩,
  ⟨3828196,4090718⟩,
  ⟨3828083,4090612⟩,
  ⟨3827969,4090505⟩,
  ⟨3827856,4090399⟩,
  ⟨3827743,4090292⟩,
  ⟨3827630,4090186⟩,
  ⟨3827517,4090080⟩,
  ⟨3827405,4089973⟩,
  ⟨3827292,4089867⟩,
  ⟨3827179,4089760⟩,
  ⟨3827066,4089654⟩,
  ⟨3826953,4089548⟩,
  ⟨3826840,4089442⟩,
  ⟨3826727,4089335⟩,
  ⟨3826615,4089229⟩,
  ⟨3826502,4089123⟩,
  ⟨3826389,4089017⟩,
  ⟨3826276,4088911⟩,
  ⟨3826164,4088804⟩,
  ⟨3826051,4088698⟩,
  ⟨3825938,4088592⟩,
  ⟨3825826,4088486⟩,
  ⟨3825713,4088380⟩,
  ⟨3825600,4088274⟩,
  ⟨3825488,4088168⟩,
  ⟨3825375,4088062⟩,
  ⟨3825263,4087956⟩,
  ⟨3825150,4087850⟩,
  ⟨3825038,4087744⟩,
  ⟨3824925,4087638⟩
]

theorem screenA156000Block04352_04384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04352 screenA156000Boundary04384 screenA156000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4352 screenA156000Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04384_04416 : List CellEndpoint := [
  ⟨3824813,4087532⟩,
  ⟨3824701,4087427⟩,
  ⟨3824588,4087321⟩,
  ⟨3824476,4087215⟩,
  ⟨3824364,4087109⟩,
  ⟨3824251,4087003⟩,
  ⟨3824139,4086898⟩,
  ⟨3824027,4086792⟩,
  ⟨3823914,4086686⟩,
  ⟨3823802,4086580⟩,
  ⟨3823690,4086475⟩,
  ⟨3823578,4086369⟩,
  ⟨3823466,4086264⟩,
  ⟨3823354,4086158⟩,
  ⟨3823241,4086052⟩,
  ⟨3823129,4085947⟩,
  ⟨3823017,4085841⟩,
  ⟨3822905,4085736⟩,
  ⟨3822793,4085630⟩,
  ⟨3822681,4085525⟩,
  ⟨3822569,4085419⟩,
  ⟨3822457,4085314⟩,
  ⟨3822345,4085208⟩,
  ⟨3822233,4085103⟩,
  ⟨3822122,4084998⟩,
  ⟨3822010,4084892⟩,
  ⟨3821898,4084787⟩,
  ⟨3821786,4084682⟩,
  ⟨3821674,4084577⟩,
  ⟨3821562,4084471⟩,
  ⟨3821451,4084366⟩,
  ⟨3821339,4084261⟩
]

theorem screenA156000Block04384_04416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04384 screenA156000Boundary04416 screenA156000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4384 screenA156000Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04416_04448 : List CellEndpoint := [
  ⟨3821227,4084156⟩,
  ⟨3821116,4084050⟩,
  ⟨3821004,4083945⟩,
  ⟨3820892,4083840⟩,
  ⟨3820781,4083735⟩,
  ⟨3820669,4083630⟩,
  ⟨3820558,4083525⟩,
  ⟨3820446,4083420⟩,
  ⟨3820334,4083315⟩,
  ⟨3820223,4083210⟩,
  ⟨3820111,4083105⟩,
  ⟨3820000,4083000⟩,
  ⟨3819889,4082895⟩,
  ⟨3819777,4082790⟩,
  ⟨3819666,4082685⟩,
  ⟨3819554,4082580⟩,
  ⟨3819443,4082475⟩,
  ⟨3819332,4082371⟩,
  ⟨3819220,4082266⟩,
  ⟨3819109,4082161⟩,
  ⟨3818998,4082056⟩,
  ⟨3818887,4081952⟩,
  ⟨3818775,4081847⟩,
  ⟨3818664,4081742⟩,
  ⟨3818553,4081637⟩,
  ⟨3818442,4081533⟩,
  ⟨3818331,4081428⟩,
  ⟨3818220,4081323⟩,
  ⟨3818108,4081219⟩,
  ⟨3817997,4081114⟩,
  ⟨3817886,4081010⟩,
  ⟨3817775,4080905⟩
]

theorem screenA156000Block04416_04448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04416 screenA156000Boundary04448 screenA156000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4416 screenA156000Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04448_04480 : List CellEndpoint := [
  ⟨3817664,4080801⟩,
  ⟨3817553,4080696⟩,
  ⟨3817442,4080592⟩,
  ⟨3817332,4080487⟩,
  ⟨3817221,4080383⟩,
  ⟨3817110,4080278⟩,
  ⟨3816999,4080174⟩,
  ⟨3816888,4080070⟩,
  ⟨3816777,4079965⟩,
  ⟨3816666,4079861⟩,
  ⟨3816556,4079757⟩,
  ⟨3816445,4079652⟩,
  ⟨3816334,4079548⟩,
  ⟨3816223,4079444⟩,
  ⟨3816113,4079340⟩,
  ⟨3816002,4079236⟩,
  ⟨3815891,4079131⟩,
  ⟨3815781,4079027⟩,
  ⟨3815670,4078923⟩,
  ⟨3815560,4078819⟩,
  ⟨3815449,4078715⟩,
  ⟨3815338,4078611⟩,
  ⟨3815228,4078507⟩,
  ⟨3815117,4078403⟩,
  ⟨3815007,4078299⟩,
  ⟨3814897,4078195⟩,
  ⟨3814786,4078091⟩,
  ⟨3814676,4077987⟩,
  ⟨3814565,4077883⟩,
  ⟨3814455,4077779⟩,
  ⟨3814345,4077675⟩,
  ⟨3814234,4077571⟩
]

theorem screenA156000Block04448_04480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04448 screenA156000Boundary04480 screenA156000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4448 screenA156000Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04480_04512 : List CellEndpoint := [
  ⟨3814124,4077467⟩,
  ⟨3814014,4077364⟩,
  ⟨3813903,4077260⟩,
  ⟨3813793,4077156⟩,
  ⟨3813683,4077052⟩,
  ⟨3813573,4076948⟩,
  ⟨3813463,4076845⟩,
  ⟨3813353,4076741⟩,
  ⟨3813242,4076637⟩,
  ⟨3813132,4076534⟩,
  ⟨3813022,4076430⟩,
  ⟨3812912,4076326⟩,
  ⟨3812802,4076223⟩,
  ⟨3812692,4076119⟩,
  ⟨3812582,4076016⟩,
  ⟨3812472,4075912⟩,
  ⟨3812362,4075809⟩,
  ⟨3812252,4075705⟩,
  ⟨3812142,4075602⟩,
  ⟨3812032,4075498⟩,
  ⟨3811923,4075395⟩,
  ⟨3811813,4075291⟩,
  ⟨3811703,4075188⟩,
  ⟨3811593,4075085⟩,
  ⟨3811483,4074981⟩,
  ⟨3811374,4074878⟩,
  ⟨3811264,4074775⟩,
  ⟨3811154,4074671⟩,
  ⟨3811044,4074568⟩,
  ⟨3810935,4074465⟩,
  ⟨3810825,4074362⟩,
  ⟨3810715,4074259⟩
]

theorem screenA156000Block04480_04512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04480 screenA156000Boundary04512 screenA156000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4480 screenA156000Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04512_04544 : List CellEndpoint := [
  ⟨3810606,4074155⟩,
  ⟨3810496,4074052⟩,
  ⟨3810387,4073949⟩,
  ⟨3810277,4073846⟩,
  ⟨3810168,4073743⟩,
  ⟨3810058,4073640⟩,
  ⟨3809949,4073537⟩,
  ⟨3809839,4073434⟩,
  ⟨3809730,4073331⟩,
  ⟨3809620,4073228⟩,
  ⟨3809511,4073125⟩,
  ⟨3809402,4073022⟩,
  ⟨3809292,4072919⟩,
  ⟨3809183,4072816⟩,
  ⟨3809074,4072713⟩,
  ⟨3808964,4072610⟩,
  ⟨3808855,4072507⟩,
  ⟨3808746,4072404⟩,
  ⟨3808637,4072302⟩,
  ⟨3808527,4072199⟩,
  ⟨3808418,4072096⟩,
  ⟨3808309,4071993⟩,
  ⟨3808200,4071890⟩,
  ⟨3808091,4071788⟩,
  ⟨3807982,4071685⟩,
  ⟨3807873,4071582⟩,
  ⟨3807763,4071480⟩,
  ⟨3807654,4071377⟩,
  ⟨3807545,4071275⟩,
  ⟨3807436,4071172⟩,
  ⟨3807327,4071069⟩,
  ⟨3807218,4070967⟩
]

theorem screenA156000Block04512_04544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04512 screenA156000Boundary04544 screenA156000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4512 screenA156000Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04544_04576 : List CellEndpoint := [
  ⟨3807110,4070864⟩,
  ⟨3807001,4070762⟩,
  ⟨3806892,4070659⟩,
  ⟨3806783,4070557⟩,
  ⟨3806674,4070454⟩,
  ⟨3806565,4070352⟩,
  ⟨3806456,4070250⟩,
  ⟨3806348,4070147⟩,
  ⟨3806239,4070045⟩,
  ⟨3806130,4069942⟩,
  ⟨3806021,4069840⟩,
  ⟨3805913,4069738⟩,
  ⟨3805804,4069635⟩,
  ⟨3805695,4069533⟩,
  ⟨3805587,4069431⟩,
  ⟨3805478,4069329⟩,
  ⟨3805370,4069227⟩,
  ⟨3805261,4069124⟩,
  ⟨3805152,4069022⟩,
  ⟨3805044,4068920⟩,
  ⟨3804935,4068818⟩,
  ⟨3804827,4068716⟩,
  ⟨3804718,4068614⟩,
  ⟨3804610,4068512⟩,
  ⟨3804502,4068410⟩,
  ⟨3804393,4068308⟩,
  ⟨3804285,4068206⟩,
  ⟨3804176,4068104⟩,
  ⟨3804068,4068002⟩,
  ⟨3803960,4067900⟩,
  ⟨3803851,4067798⟩,
  ⟨3803743,4067696⟩
]

theorem screenA156000Block04544_04576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04544 screenA156000Boundary04576 screenA156000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4544 screenA156000Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04576_04608 : List CellEndpoint := [
  ⟨3803635,4067594⟩,
  ⟨3803527,4067492⟩,
  ⟨3803418,4067390⟩,
  ⟨3803310,4067288⟩,
  ⟨3803202,4067187⟩,
  ⟨3803094,4067085⟩,
  ⟨3802986,4066983⟩,
  ⟨3802878,4066881⟩,
  ⟨3802770,4066780⟩,
  ⟨3802662,4066678⟩,
  ⟨3802553,4066576⟩,
  ⟨3802445,4066474⟩,
  ⟨3802337,4066373⟩,
  ⟨3802229,4066271⟩,
  ⟨3802121,4066170⟩,
  ⟨3802014,4066068⟩,
  ⟨3801906,4065966⟩,
  ⟨3801798,4065865⟩,
  ⟨3801690,4065763⟩,
  ⟨3801582,4065662⟩,
  ⟨3801474,4065560⟩,
  ⟨3801366,4065459⟩,
  ⟨3801258,4065357⟩,
  ⟨3801151,4065256⟩,
  ⟨3801043,4065155⟩,
  ⟨3800935,4065053⟩,
  ⟨3800827,4064952⟩,
  ⟨3800720,4064850⟩,
  ⟨3800612,4064749⟩,
  ⟨3800504,4064648⟩,
  ⟨3800397,4064547⟩,
  ⟨3800289,4064445⟩
]

theorem screenA156000Block04576_04608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04576 screenA156000Boundary04608 screenA156000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4576 screenA156000Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04096_04160 : List CellEndpoint := screenA156000Rows04096_04128++screenA156000Rows04128_04160
theorem screenA156000Block04096_04160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary04160 screenA156000Rows04096_04160 :=
  screenA156000Block04096_04128.append screenA156000Block04128_04160

def screenA156000Rows04160_04224 : List CellEndpoint := screenA156000Rows04160_04192++screenA156000Rows04192_04224
theorem screenA156000Block04160_04224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04160 screenA156000Boundary04224 screenA156000Rows04160_04224 :=
  screenA156000Block04160_04192.append screenA156000Block04192_04224

def screenA156000Rows04096_04224 : List CellEndpoint := screenA156000Rows04096_04160++screenA156000Rows04160_04224
theorem screenA156000Block04096_04224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary04224 screenA156000Rows04096_04224 :=
  screenA156000Block04096_04160.append screenA156000Block04160_04224

def screenA156000Rows04224_04288 : List CellEndpoint := screenA156000Rows04224_04256++screenA156000Rows04256_04288
theorem screenA156000Block04224_04288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04224 screenA156000Boundary04288 screenA156000Rows04224_04288 :=
  screenA156000Block04224_04256.append screenA156000Block04256_04288

def screenA156000Rows04288_04352 : List CellEndpoint := screenA156000Rows04288_04320++screenA156000Rows04320_04352
theorem screenA156000Block04288_04352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04288 screenA156000Boundary04352 screenA156000Rows04288_04352 :=
  screenA156000Block04288_04320.append screenA156000Block04320_04352

def screenA156000Rows04224_04352 : List CellEndpoint := screenA156000Rows04224_04288++screenA156000Rows04288_04352
theorem screenA156000Block04224_04352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04224 screenA156000Boundary04352 screenA156000Rows04224_04352 :=
  screenA156000Block04224_04288.append screenA156000Block04288_04352

def screenA156000Rows04096_04352 : List CellEndpoint := screenA156000Rows04096_04224++screenA156000Rows04224_04352
theorem screenA156000Block04096_04352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary04352 screenA156000Rows04096_04352 :=
  screenA156000Block04096_04224.append screenA156000Block04224_04352

def screenA156000Rows04352_04416 : List CellEndpoint := screenA156000Rows04352_04384++screenA156000Rows04384_04416
theorem screenA156000Block04352_04416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04352 screenA156000Boundary04416 screenA156000Rows04352_04416 :=
  screenA156000Block04352_04384.append screenA156000Block04384_04416

def screenA156000Rows04416_04480 : List CellEndpoint := screenA156000Rows04416_04448++screenA156000Rows04448_04480
theorem screenA156000Block04416_04480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04416 screenA156000Boundary04480 screenA156000Rows04416_04480 :=
  screenA156000Block04416_04448.append screenA156000Block04448_04480

def screenA156000Rows04352_04480 : List CellEndpoint := screenA156000Rows04352_04416++screenA156000Rows04416_04480
theorem screenA156000Block04352_04480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04352 screenA156000Boundary04480 screenA156000Rows04352_04480 :=
  screenA156000Block04352_04416.append screenA156000Block04416_04480

def screenA156000Rows04480_04544 : List CellEndpoint := screenA156000Rows04480_04512++screenA156000Rows04512_04544
theorem screenA156000Block04480_04544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04480 screenA156000Boundary04544 screenA156000Rows04480_04544 :=
  screenA156000Block04480_04512.append screenA156000Block04512_04544

def screenA156000Rows04544_04608 : List CellEndpoint := screenA156000Rows04544_04576++screenA156000Rows04576_04608
theorem screenA156000Block04544_04608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04544 screenA156000Boundary04608 screenA156000Rows04544_04608 :=
  screenA156000Block04544_04576.append screenA156000Block04576_04608

def screenA156000Rows04480_04608 : List CellEndpoint := screenA156000Rows04480_04544++screenA156000Rows04544_04608
theorem screenA156000Block04480_04608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04480 screenA156000Boundary04608 screenA156000Rows04480_04608 :=
  screenA156000Block04480_04544.append screenA156000Block04544_04608

def screenA156000Rows04352_04608 : List CellEndpoint := screenA156000Rows04352_04480++screenA156000Rows04480_04608
theorem screenA156000Block04352_04608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04352 screenA156000Boundary04608 screenA156000Rows04352_04608 :=
  screenA156000Block04352_04480.append screenA156000Block04480_04608

def screenA156000Rows04096_04608 : List CellEndpoint := screenA156000Rows04096_04352++screenA156000Rows04352_04608
theorem screenA156000Block04096_04608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary04608 screenA156000Rows04096_04608 :=
  screenA156000Block04096_04352.append screenA156000Block04352_04608

end V8.RealModel.ScreenGrid
