import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows02560_02592 : List CellEndpoint := [
  ⟨4140094,4385671⟩,
  ⟨4139914,4385501⟩,
  ⟨4139735,4385331⟩,
  ⟨4139556,4385161⟩,
  ⟨4139378,4384991⟩,
  ⟨4139199,4384821⟩,
  ⟨4139020,4384652⟩,
  ⟨4138841,4384482⟩,
  ⟨4138662,4384312⟩,
  ⟨4138484,4384143⟩,
  ⟨4138305,4383973⟩,
  ⟨4138127,4383804⟩,
  ⟨4137948,4383635⟩,
  ⟨4137770,4383465⟩,
  ⟨4137592,4383296⟩,
  ⟨4137414,4383127⟩,
  ⟨4137235,4382958⟩,
  ⟨4137057,4382789⟩,
  ⟨4136879,4382620⟩,
  ⟨4136701,4382451⟩,
  ⟨4136523,4382282⟩,
  ⟨4136345,4382113⟩,
  ⟨4136168,4381944⟩,
  ⟨4135990,4381776⟩,
  ⟨4135812,4381607⟩,
  ⟨4135635,4381438⟩,
  ⟨4135457,4381270⟩,
  ⟨4135280,4381101⟩,
  ⟨4135102,4380933⟩,
  ⟨4134925,4380765⟩,
  ⟨4134747,4380596⟩,
  ⟨4134570,4380428⟩
]

theorem screenA198400Block02560_02592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02560 screenA198400Boundary02592 screenA198400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2560 screenA198400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02592_02624 : List CellEndpoint := [
  ⟨4134393,4380260⟩,
  ⟨4134216,4380092⟩,
  ⟨4134039,4379924⟩,
  ⟨4133862,4379756⟩,
  ⟨4133685,4379588⟩,
  ⟨4133508,4379420⟩,
  ⟨4133331,4379252⟩,
  ⟨4133154,4379085⟩,
  ⟨4132978,4378917⟩,
  ⟨4132801,4378749⟩,
  ⟨4132624,4378582⟩,
  ⟨4132448,4378414⟩,
  ⟨4132272,4378247⟩,
  ⟨4132095,4378079⟩,
  ⟨4131919,4377912⟩,
  ⟨4131743,4377745⟩,
  ⟨4131566,4377578⟩,
  ⟨4131390,4377410⟩,
  ⟨4131214,4377243⟩,
  ⟨4131038,4377076⟩,
  ⟨4130862,4376909⟩,
  ⟨4130686,4376742⟩,
  ⟨4130510,4376575⟩,
  ⟨4130335,4376409⟩,
  ⟨4130159,4376242⟩,
  ⟨4129983,4376075⟩,
  ⟨4129808,4375909⟩,
  ⟨4129632,4375742⟩,
  ⟨4129457,4375575⟩,
  ⟨4129281,4375409⟩,
  ⟨4129106,4375243⟩,
  ⟨4128930,4375076⟩
]

theorem screenA198400Block02592_02624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02592 screenA198400Boundary02624 screenA198400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2592 screenA198400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02624_02656 : List CellEndpoint := [
  ⟨4128755,4374910⟩,
  ⟨4128580,4374744⟩,
  ⟨4128405,4374577⟩,
  ⟨4128230,4374411⟩,
  ⟨4128055,4374245⟩,
  ⟨4127880,4374079⟩,
  ⟨4127705,4373913⟩,
  ⟨4127530,4373747⟩,
  ⟨4127355,4373582⟩,
  ⟨4127181,4373416⟩,
  ⟨4127006,4373250⟩,
  ⟨4126832,4373084⟩,
  ⟨4126657,4372919⟩,
  ⟨4126483,4372753⟩,
  ⟨4126308,4372588⟩,
  ⟨4126134,4372422⟩,
  ⟨4125960,4372257⟩,
  ⟨4125785,4372092⟩,
  ⟨4125611,4371926⟩,
  ⟨4125437,4371761⟩,
  ⟨4125263,4371596⟩,
  ⟨4125089,4371431⟩,
  ⟨4124915,4371266⟩,
  ⟨4124741,4371101⟩,
  ⟨4124567,4370936⟩,
  ⟨4124394,4370771⟩,
  ⟨4124220,4370606⟩,
  ⟨4124046,4370442⟩,
  ⟨4123873,4370277⟩,
  ⟨4123699,4370112⟩,
  ⟨4123526,4369948⟩,
  ⟨4123352,4369783⟩
]

theorem screenA198400Block02624_02656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02624 screenA198400Boundary02656 screenA198400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2624 screenA198400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02656_02688 : List CellEndpoint := [
  ⟨4123179,4369619⟩,
  ⟨4123006,4369454⟩,
  ⟨4122832,4369290⟩,
  ⟨4122659,4369126⟩,
  ⟨4122486,4368961⟩,
  ⟨4122313,4368797⟩,
  ⟨4122140,4368633⟩,
  ⟨4121967,4368469⟩,
  ⟨4121794,4368305⟩,
  ⟨4121622,4368141⟩,
  ⟨4121449,4367977⟩,
  ⟨4121276,4367813⟩,
  ⟨4121103,4367649⟩,
  ⟨4120931,4367486⟩,
  ⟨4120758,4367322⟩,
  ⟨4120586,4367158⟩,
  ⟨4120413,4366995⟩,
  ⟨4120241,4366831⟩,
  ⟨4120069,4366668⟩,
  ⟨4119897,4366504⟩,
  ⟨4119724,4366341⟩,
  ⟨4119552,4366178⟩,
  ⟨4119380,4366014⟩,
  ⟨4119208,4365851⟩,
  ⟨4119036,4365688⟩,
  ⟨4118864,4365525⟩,
  ⟨4118693,4365362⟩,
  ⟨4118521,4365199⟩,
  ⟨4118349,4365036⟩,
  ⟨4118177,4364873⟩,
  ⟨4118006,4364710⟩,
  ⟨4117834,4364548⟩
]

theorem screenA198400Block02656_02688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02656 screenA198400Boundary02688 screenA198400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2656 screenA198400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02688_02720 : List CellEndpoint := [
  ⟨4117663,4364385⟩,
  ⟨4117491,4364222⟩,
  ⟨4117320,4364060⟩,
  ⟨4117149,4363897⟩,
  ⟨4116977,4363735⟩,
  ⟨4116806,4363572⟩,
  ⟨4116635,4363410⟩,
  ⟨4116464,4363248⟩,
  ⟨4116293,4363085⟩,
  ⟨4116122,4362923⟩,
  ⟨4115951,4362761⟩,
  ⟨4115780,4362599⟩,
  ⟨4115609,4362437⟩,
  ⟨4115439,4362275⟩,
  ⟨4115268,4362113⟩,
  ⟨4115097,4361951⟩,
  ⟨4114927,4361789⟩,
  ⟨4114756,4361628⟩,
  ⟨4114586,4361466⟩,
  ⟨4114415,4361304⟩,
  ⟨4114245,4361143⟩,
  ⟨4114075,4360981⟩,
  ⟨4113904,4360820⟩,
  ⟨4113734,4360658⟩,
  ⟨4113564,4360497⟩,
  ⟨4113394,4360335⟩,
  ⟨4113224,4360174⟩,
  ⟨4113054,4360013⟩,
  ⟨4112884,4359852⟩,
  ⟨4112714,4359691⟩,
  ⟨4112545,4359530⟩,
  ⟨4112375,4359369⟩
]

theorem screenA198400Block02688_02720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02688 screenA198400Boundary02720 screenA198400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2688 screenA198400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02720_02752 : List CellEndpoint := [
  ⟨4112205,4359208⟩,
  ⟨4112036,4359047⟩,
  ⟨4111866,4358886⟩,
  ⟨4111696,4358725⟩,
  ⟨4111527,4358564⟩,
  ⟨4111358,4358404⟩,
  ⟨4111188,4358243⟩,
  ⟨4111019,4358082⟩,
  ⟨4110850,4357922⟩,
  ⟨4110681,4357761⟩,
  ⟨4110511,4357601⟩,
  ⟨4110342,4357441⟩,
  ⟨4110173,4357280⟩,
  ⟨4110004,4357120⟩,
  ⟨4109836,4356960⟩,
  ⟨4109667,4356800⟩,
  ⟨4109498,4356640⟩,
  ⟨4109329,4356480⟩,
  ⟨4109161,4356320⟩,
  ⟨4108992,4356160⟩,
  ⟨4108823,4356000⟩,
  ⟨4108655,4355840⟩,
  ⟨4108486,4355680⟩,
  ⟨4108318,4355520⟩,
  ⟨4108150,4355361⟩,
  ⟨4107981,4355201⟩,
  ⟨4107813,4355042⟩,
  ⟨4107645,4354882⟩,
  ⟨4107477,4354723⟩,
  ⟨4107309,4354563⟩,
  ⟨4107141,4354404⟩,
  ⟨4106973,4354245⟩
]

theorem screenA198400Block02720_02752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02720 screenA198400Boundary02752 screenA198400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2720 screenA198400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02752_02784 : List CellEndpoint := [
  ⟨4106805,4354085⟩,
  ⟨4106637,4353926⟩,
  ⟨4106469,4353767⟩,
  ⟨4106302,4353608⟩,
  ⟨4106134,4353449⟩,
  ⟨4105966,4353290⟩,
  ⟨4105799,4353131⟩,
  ⟨4105631,4352972⟩,
  ⟨4105464,4352813⟩,
  ⟨4105296,4352654⟩,
  ⟨4105129,4352496⟩,
  ⟨4104962,4352337⟩,
  ⟨4104794,4352178⟩,
  ⟨4104627,4352020⟩,
  ⟨4104460,4351861⟩,
  ⟨4104293,4351703⟩,
  ⟨4104126,4351544⟩,
  ⟨4103959,4351386⟩,
  ⟨4103792,4351228⟩,
  ⟨4103625,4351069⟩,
  ⟨4103458,4350911⟩,
  ⟨4103292,4350753⟩,
  ⟨4103125,4350595⟩,
  ⟨4102958,4350437⟩,
  ⟨4102792,4350279⟩,
  ⟨4102625,4350121⟩,
  ⟨4102459,4349963⟩,
  ⟨4102292,4349805⟩,
  ⟨4102126,4349647⟩,
  ⟨4101959,4349490⟩,
  ⟨4101793,4349332⟩,
  ⟨4101627,4349174⟩
]

theorem screenA198400Block02752_02784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02752 screenA198400Boundary02784 screenA198400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2752 screenA198400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02784_02816 : List CellEndpoint := [
  ⟨4101461,4349017⟩,
  ⟨4101295,4348859⟩,
  ⟨4101129,4348702⟩,
  ⟨4100963,4348544⟩,
  ⟨4100797,4348387⟩,
  ⟨4100631,4348230⟩,
  ⟨4100465,4348072⟩,
  ⟨4100299,4347915⟩,
  ⟨4100133,4347758⟩,
  ⟨4099968,4347601⟩,
  ⟨4099802,4347444⟩,
  ⟨4099636,4347287⟩,
  ⟨4099471,4347130⟩,
  ⟨4099305,4346973⟩,
  ⟨4099140,4346816⟩,
  ⟨4098975,4346659⟩,
  ⟨4098809,4346502⟩,
  ⟨4098644,4346346⟩,
  ⟨4098479,4346189⟩,
  ⟨4098314,4346032⟩,
  ⟨4098149,4345876⟩,
  ⟨4097984,4345719⟩,
  ⟨4097819,4345563⟩,
  ⟨4097654,4345406⟩,
  ⟨4097489,4345250⟩,
  ⟨4097324,4345094⟩,
  ⟨4097159,4344937⟩,
  ⟨4096994,4344781⟩,
  ⟨4096830,4344625⟩,
  ⟨4096665,4344469⟩,
  ⟨4096500,4344313⟩,
  ⟨4096336,4344157⟩
]

theorem screenA198400Block02784_02816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02784 screenA198400Boundary02816 screenA198400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2784 screenA198400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02816_02848 : List CellEndpoint := [
  ⟨4096171,4344001⟩,
  ⟨4096007,4343845⟩,
  ⟨4095843,4343689⟩,
  ⟨4095678,4343533⟩,
  ⟨4095514,4343377⟩,
  ⟨4095350,4343222⟩,
  ⟨4095186,4343066⟩,
  ⟨4095022,4342910⟩,
  ⟨4094858,4342755⟩,
  ⟨4094694,4342599⟩,
  ⟨4094530,4342444⟩,
  ⟨4094366,4342288⟩,
  ⟨4094202,4342133⟩,
  ⟨4094038,4341978⟩,
  ⟨4093874,4341823⟩,
  ⟨4093711,4341667⟩,
  ⟨4093547,4341512⟩,
  ⟨4093383,4341357⟩,
  ⟨4093220,4341202⟩,
  ⟨4093056,4341047⟩,
  ⟨4092893,4340892⟩,
  ⟨4092730,4340737⟩,
  ⟨4092566,4340582⟩,
  ⟨4092403,4340427⟩,
  ⟨4092240,4340273⟩,
  ⟨4092077,4340118⟩,
  ⟨4091913,4339963⟩,
  ⟨4091750,4339809⟩,
  ⟨4091587,4339654⟩,
  ⟨4091424,4339500⟩,
  ⟨4091261,4339345⟩,
  ⟨4091099,4339191⟩
]

theorem screenA198400Block02816_02848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02816 screenA198400Boundary02848 screenA198400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2816 screenA198400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02848_02880 : List CellEndpoint := [
  ⟨4090936,4339036⟩,
  ⟨4090773,4338882⟩,
  ⟨4090610,4338728⟩,
  ⟨4090448,4338573⟩,
  ⟨4090285,4338419⟩,
  ⟨4090122,4338265⟩,
  ⟨4089960,4338111⟩,
  ⟨4089798,4337957⟩,
  ⟨4089635,4337803⟩,
  ⟨4089473,4337649⟩,
  ⟨4089310,4337495⟩,
  ⟨4089148,4337341⟩,
  ⟨4088986,4337188⟩,
  ⟨4088824,4337034⟩,
  ⟨4088662,4336880⟩,
  ⟨4088500,4336727⟩,
  ⟨4088338,4336573⟩,
  ⟨4088176,4336419⟩,
  ⟨4088014,4336266⟩,
  ⟨4087852,4336113⟩,
  ⟨4087690,4335959⟩,
  ⟨4087528,4335806⟩,
  ⟨4087367,4335652⟩,
  ⟨4087205,4335499⟩,
  ⟨4087044,4335346⟩,
  ⟨4086882,4335193⟩,
  ⟨4086721,4335040⟩,
  ⟨4086559,4334887⟩,
  ⟨4086398,4334734⟩,
  ⟨4086236,4334581⟩,
  ⟨4086075,4334428⟩,
  ⟨4085914,4334275⟩
]

theorem screenA198400Block02848_02880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02848 screenA198400Boundary02880 screenA198400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2848 screenA198400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02880_02912 : List CellEndpoint := [
  ⟨4085753,4334122⟩,
  ⟨4085591,4333969⟩,
  ⟨4085430,4333817⟩,
  ⟨4085269,4333664⟩,
  ⟨4085108,4333511⟩,
  ⟨4084947,4333359⟩,
  ⟨4084787,4333206⟩,
  ⟨4084626,4333054⟩,
  ⟨4084465,4332901⟩,
  ⟨4084304,4332749⟩,
  ⟨4084143,4332597⟩,
  ⟨4083983,4332444⟩,
  ⟨4083822,4332292⟩,
  ⟨4083662,4332140⟩,
  ⟨4083501,4331988⟩,
  ⟨4083341,4331836⟩,
  ⟨4083180,4331684⟩,
  ⟨4083020,4331532⟩,
  ⟨4082860,4331380⟩,
  ⟨4082700,4331228⟩,
  ⟨4082539,4331076⟩,
  ⟨4082379,4330924⟩,
  ⟨4082219,4330772⟩,
  ⟨4082059,4330621⟩,
  ⟨4081899,4330469⟩,
  ⟨4081739,4330317⟩,
  ⟨4081579,4330166⟩,
  ⟨4081419,4330014⟩,
  ⟨4081260,4329863⟩,
  ⟨4081100,4329711⟩,
  ⟨4080940,4329560⟩,
  ⟨4080780,4329409⟩
]

theorem screenA198400Block02880_02912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02880 screenA198400Boundary02912 screenA198400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2880 screenA198400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02912_02944 : List CellEndpoint := [
  ⟨4080621,4329257⟩,
  ⟨4080461,4329106⟩,
  ⟨4080302,4328955⟩,
  ⟨4080142,4328804⟩,
  ⟨4079983,4328653⟩,
  ⟨4079824,4328502⟩,
  ⟨4079664,4328351⟩,
  ⟨4079505,4328200⟩,
  ⟨4079346,4328049⟩,
  ⟨4079187,4327898⟩,
  ⟨4079028,4327747⟩,
  ⟨4078868,4327596⟩,
  ⟨4078709,4327446⟩,
  ⟨4078551,4327295⟩,
  ⟨4078392,4327144⟩,
  ⟨4078233,4326994⟩,
  ⟨4078074,4326843⟩,
  ⟨4077915,4326693⟩,
  ⟨4077756,4326542⟩,
  ⟨4077598,4326392⟩,
  ⟨4077439,4326241⟩,
  ⟨4077281,4326091⟩,
  ⟨4077122,4325941⟩,
  ⟨4076964,4325791⟩,
  ⟨4076805,4325640⟩,
  ⟨4076647,4325490⟩,
  ⟨4076488,4325340⟩,
  ⟨4076330,4325190⟩,
  ⟨4076172,4325040⟩,
  ⟨4076014,4324890⟩,
  ⟨4075856,4324740⟩,
  ⟨4075697,4324591⟩
]

theorem screenA198400Block02912_02944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02912 screenA198400Boundary02944 screenA198400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2912 screenA198400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02944_02976 : List CellEndpoint := [
  ⟨4075539,4324441⟩,
  ⟨4075381,4324291⟩,
  ⟨4075223,4324141⟩,
  ⟨4075066,4323992⟩,
  ⟨4074908,4323842⟩,
  ⟨4074750,4323692⟩,
  ⟨4074592,4323543⟩,
  ⟨4074434,4323393⟩,
  ⟨4074277,4323244⟩,
  ⟨4074119,4323095⟩,
  ⟨4073962,4322945⟩,
  ⟨4073804,4322796⟩,
  ⟨4073647,4322647⟩,
  ⟨4073489,4322498⟩,
  ⟨4073332,4322348⟩,
  ⟨4073174,4322199⟩,
  ⟨4073017,4322050⟩,
  ⟨4072860,4321901⟩,
  ⟨4072703,4321752⟩,
  ⟨4072546,4321603⟩,
  ⟨4072389,4321454⟩,
  ⟨4072232,4321306⟩,
  ⟨4072075,4321157⟩,
  ⟨4071918,4321008⟩,
  ⟨4071761,4320859⟩,
  ⟨4071604,4320711⟩,
  ⟨4071447,4320562⟩,
  ⟨4071290,4320414⟩,
  ⟨4071134,4320265⟩,
  ⟨4070977,4320117⟩,
  ⟨4070820,4319968⟩,
  ⟨4070664,4319820⟩
]

theorem screenA198400Block02944_02976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02944 screenA198400Boundary02976 screenA198400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2944 screenA198400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02976_03008 : List CellEndpoint := [
  ⟨4070507,4319671⟩,
  ⟨4070351,4319523⟩,
  ⟨4070194,4319375⟩,
  ⟨4070038,4319227⟩,
  ⟨4069882,4319079⟩,
  ⟨4069725,4318930⟩,
  ⟨4069569,4318782⟩,
  ⟨4069413,4318634⟩,
  ⟨4069257,4318486⟩,
  ⟨4069101,4318338⟩,
  ⟨4068945,4318191⟩,
  ⟨4068789,4318043⟩,
  ⟨4068633,4317895⟩,
  ⟨4068477,4317747⟩,
  ⟨4068321,4317599⟩,
  ⟨4068165,4317452⟩,
  ⟨4068009,4317304⟩,
  ⟨4067854,4317157⟩,
  ⟨4067698,4317009⟩,
  ⟨4067542,4316862⟩,
  ⟨4067387,4316714⟩,
  ⟨4067231,4316567⟩,
  ⟨4067076,4316419⟩,
  ⟨4066920,4316272⟩,
  ⟨4066765,4316125⟩,
  ⟨4066609,4315978⟩,
  ⟨4066454,4315830⟩,
  ⟨4066299,4315683⟩,
  ⟨4066144,4315536⟩,
  ⟨4065988,4315389⟩,
  ⟨4065833,4315242⟩,
  ⟨4065678,4315095⟩
]

theorem screenA198400Block02976_03008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02976 screenA198400Boundary03008 screenA198400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2976 screenA198400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03008_03040 : List CellEndpoint := [
  ⟨4065523,4314948⟩,
  ⟨4065368,4314801⟩,
  ⟨4065213,4314655⟩,
  ⟨4065058,4314508⟩,
  ⟨4064904,4314361⟩,
  ⟨4064749,4314214⟩,
  ⟨4064594,4314068⟩,
  ⟨4064439,4313921⟩,
  ⟨4064285,4313775⟩,
  ⟨4064130,4313628⟩,
  ⟨4063976,4313482⟩,
  ⟨4063821,4313335⟩,
  ⟨4063667,4313189⟩,
  ⟨4063512,4313043⟩,
  ⟨4063358,4312896⟩,
  ⟨4063203,4312750⟩,
  ⟨4063049,4312604⟩,
  ⟨4062895,4312458⟩,
  ⟨4062741,4312312⟩,
  ⟨4062586,4312166⟩,
  ⟨4062432,4312020⟩,
  ⟨4062278,4311874⟩,
  ⟨4062124,4311728⟩,
  ⟨4061970,4311582⟩,
  ⟨4061816,4311436⟩,
  ⟨4061663,4311290⟩,
  ⟨4061509,4311144⟩,
  ⟨4061355,4310999⟩,
  ⟨4061201,4310853⟩,
  ⟨4061047,4310707⟩,
  ⟨4060894,4310562⟩,
  ⟨4060740,4310416⟩
]

theorem screenA198400Block03008_03040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03008 screenA198400Boundary03040 screenA198400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3008 screenA198400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03040_03072 : List CellEndpoint := [
  ⟨4060587,4310271⟩,
  ⟨4060433,4310125⟩,
  ⟨4060280,4309980⟩,
  ⟨4060126,4309834⟩,
  ⟨4059973,4309689⟩,
  ⟨4059819,4309544⟩,
  ⟨4059666,4309399⟩,
  ⟨4059513,4309253⟩,
  ⟨4059360,4309108⟩,
  ⟨4059207,4308963⟩,
  ⟨4059053,4308818⟩,
  ⟨4058900,4308673⟩,
  ⟨4058747,4308528⟩,
  ⟨4058594,4308383⟩,
  ⟨4058441,4308238⟩,
  ⟨4058289,4308093⟩,
  ⟨4058136,4307948⟩,
  ⟨4057983,4307804⟩,
  ⟨4057830,4307659⟩,
  ⟨4057677,4307514⟩,
  ⟨4057525,4307370⟩,
  ⟨4057372,4307225⟩,
  ⟨4057220,4307080⟩,
  ⟨4057067,4306936⟩,
  ⟨4056915,4306791⟩,
  ⟨4056762,4306647⟩,
  ⟨4056610,4306503⟩,
  ⟨4056457,4306358⟩,
  ⟨4056305,4306214⟩,
  ⟨4056153,4306070⟩,
  ⟨4056001,4305926⟩,
  ⟨4055848,4305781⟩
]

theorem screenA198400Block03040_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03040 screenA198400Boundary03072 screenA198400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3040 screenA198400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02560_02624 : List CellEndpoint := screenA198400Rows02560_02592++screenA198400Rows02592_02624
theorem screenA198400Block02560_02624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02560 screenA198400Boundary02624 screenA198400Rows02560_02624 :=
  screenA198400Block02560_02592.append screenA198400Block02592_02624

def screenA198400Rows02624_02688 : List CellEndpoint := screenA198400Rows02624_02656++screenA198400Rows02656_02688
theorem screenA198400Block02624_02688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02624 screenA198400Boundary02688 screenA198400Rows02624_02688 :=
  screenA198400Block02624_02656.append screenA198400Block02656_02688

def screenA198400Rows02560_02688 : List CellEndpoint := screenA198400Rows02560_02624++screenA198400Rows02624_02688
theorem screenA198400Block02560_02688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02560 screenA198400Boundary02688 screenA198400Rows02560_02688 :=
  screenA198400Block02560_02624.append screenA198400Block02624_02688

def screenA198400Rows02688_02752 : List CellEndpoint := screenA198400Rows02688_02720++screenA198400Rows02720_02752
theorem screenA198400Block02688_02752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02688 screenA198400Boundary02752 screenA198400Rows02688_02752 :=
  screenA198400Block02688_02720.append screenA198400Block02720_02752

def screenA198400Rows02752_02816 : List CellEndpoint := screenA198400Rows02752_02784++screenA198400Rows02784_02816
theorem screenA198400Block02752_02816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02752 screenA198400Boundary02816 screenA198400Rows02752_02816 :=
  screenA198400Block02752_02784.append screenA198400Block02784_02816

def screenA198400Rows02688_02816 : List CellEndpoint := screenA198400Rows02688_02752++screenA198400Rows02752_02816
theorem screenA198400Block02688_02816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02688 screenA198400Boundary02816 screenA198400Rows02688_02816 :=
  screenA198400Block02688_02752.append screenA198400Block02752_02816

def screenA198400Rows02560_02816 : List CellEndpoint := screenA198400Rows02560_02688++screenA198400Rows02688_02816
theorem screenA198400Block02560_02816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02560 screenA198400Boundary02816 screenA198400Rows02560_02816 :=
  screenA198400Block02560_02688.append screenA198400Block02688_02816

def screenA198400Rows02816_02880 : List CellEndpoint := screenA198400Rows02816_02848++screenA198400Rows02848_02880
theorem screenA198400Block02816_02880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02816 screenA198400Boundary02880 screenA198400Rows02816_02880 :=
  screenA198400Block02816_02848.append screenA198400Block02848_02880

def screenA198400Rows02880_02944 : List CellEndpoint := screenA198400Rows02880_02912++screenA198400Rows02912_02944
theorem screenA198400Block02880_02944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02880 screenA198400Boundary02944 screenA198400Rows02880_02944 :=
  screenA198400Block02880_02912.append screenA198400Block02912_02944

def screenA198400Rows02816_02944 : List CellEndpoint := screenA198400Rows02816_02880++screenA198400Rows02880_02944
theorem screenA198400Block02816_02944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02816 screenA198400Boundary02944 screenA198400Rows02816_02944 :=
  screenA198400Block02816_02880.append screenA198400Block02880_02944

def screenA198400Rows02944_03008 : List CellEndpoint := screenA198400Rows02944_02976++screenA198400Rows02976_03008
theorem screenA198400Block02944_03008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02944 screenA198400Boundary03008 screenA198400Rows02944_03008 :=
  screenA198400Block02944_02976.append screenA198400Block02976_03008

def screenA198400Rows03008_03072 : List CellEndpoint := screenA198400Rows03008_03040++screenA198400Rows03040_03072
theorem screenA198400Block03008_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03008 screenA198400Boundary03072 screenA198400Rows03008_03072 :=
  screenA198400Block03008_03040.append screenA198400Block03040_03072

def screenA198400Rows02944_03072 : List CellEndpoint := screenA198400Rows02944_03008++screenA198400Rows03008_03072
theorem screenA198400Block02944_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02944 screenA198400Boundary03072 screenA198400Rows02944_03072 :=
  screenA198400Block02944_03008.append screenA198400Block03008_03072

def screenA198400Rows02816_03072 : List CellEndpoint := screenA198400Rows02816_02944++screenA198400Rows02944_03072
theorem screenA198400Block02816_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02816 screenA198400Boundary03072 screenA198400Rows02816_03072 :=
  screenA198400Block02816_02944.append screenA198400Block02944_03072

def screenA198400Rows02560_03072 : List CellEndpoint := screenA198400Rows02560_02816++screenA198400Rows02816_03072
theorem screenA198400Block02560_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02560 screenA198400Boundary03072 screenA198400Rows02560_03072 :=
  screenA198400Block02560_02816.append screenA198400Block02816_03072

end V8.RealModel.ScreenGrid
