import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows07168_07200 : List CellEndpoint := [
  ⟨3930385,4187147⟩,
  ⟨3930318,4187083⟩,
  ⟨3930251,4187020⟩,
  ⟨3930184,4186957⟩,
  ⟨3930117,4186893⟩,
  ⟨3930050,4186830⟩,
  ⟨3929982,4186767⟩,
  ⟨3929915,4186703⟩,
  ⟨3929848,4186640⟩,
  ⟨3929781,4186577⟩,
  ⟨3929714,4186514⟩,
  ⟨3929647,4186450⟩,
  ⟨3929580,4186387⟩,
  ⟨3929513,4186324⟩,
  ⟨3929445,4186261⟩,
  ⟨3929378,4186197⟩,
  ⟨3929311,4186134⟩,
  ⟨3929244,4186071⟩,
  ⟨3929177,4186008⟩,
  ⟨3929110,4185944⟩,
  ⟨3929043,4185881⟩,
  ⟨3928976,4185818⟩,
  ⟨3928909,4185755⟩,
  ⟨3928842,4185692⟩,
  ⟨3928775,4185629⟩,
  ⟨3928708,4185565⟩,
  ⟨3928641,4185502⟩,
  ⟨3928574,4185439⟩,
  ⟨3928507,4185376⟩,
  ⟨3928440,4185313⟩,
  ⟨3928373,4185250⟩,
  ⟨3928306,4185187⟩
]

theorem screenB599700Block07168_07200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary07200 screenB599700Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7168 screenB599700Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07200_07232 : List CellEndpoint := [
  ⟨3928239,4185124⟩,
  ⟨3928172,4185060⟩,
  ⟨3928105,4184997⟩,
  ⟨3928038,4184934⟩,
  ⟨3927972,4184871⟩,
  ⟨3927905,4184808⟩,
  ⟨3927838,4184745⟩,
  ⟨3927771,4184682⟩,
  ⟨3927704,4184619⟩,
  ⟨3927637,4184556⟩,
  ⟨3927570,4184493⟩,
  ⟨3927503,4184430⟩,
  ⟨3927437,4184367⟩,
  ⟨3927370,4184304⟩,
  ⟨3927303,4184241⟩,
  ⟨3927236,4184178⟩,
  ⟨3927169,4184115⟩,
  ⟨3927102,4184052⟩,
  ⟨3927036,4183989⟩,
  ⟨3926969,4183926⟩,
  ⟨3926902,4183863⟩,
  ⟨3926835,4183800⟩,
  ⟨3926769,4183737⟩,
  ⟨3926702,4183674⟩,
  ⟨3926635,4183611⟩,
  ⟨3926568,4183549⟩,
  ⟨3926502,4183486⟩,
  ⟨3926435,4183423⟩,
  ⟨3926368,4183360⟩,
  ⟨3926301,4183297⟩,
  ⟨3926235,4183234⟩,
  ⟨3926168,4183171⟩
]

theorem screenB599700Block07200_07232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07200 screenB599700Boundary07232 screenB599700Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7200 screenB599700Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07232_07264 : List CellEndpoint := [
  ⟨3926101,4183108⟩,
  ⟨3926035,4183046⟩,
  ⟨3925968,4182983⟩,
  ⟨3925901,4182920⟩,
  ⟨3925835,4182857⟩,
  ⟨3925768,4182794⟩,
  ⟨3925701,4182732⟩,
  ⟨3925635,4182669⟩,
  ⟨3925568,4182606⟩,
  ⟨3925501,4182543⟩,
  ⟨3925435,4182480⟩,
  ⟨3925368,4182418⟩,
  ⟨3925302,4182355⟩,
  ⟨3925235,4182292⟩,
  ⟨3925168,4182229⟩,
  ⟨3925102,4182167⟩,
  ⟨3925035,4182104⟩,
  ⟨3924969,4182041⟩,
  ⟨3924902,4181979⟩,
  ⟨3924836,4181916⟩,
  ⟨3924769,4181853⟩,
  ⟨3924703,4181790⟩,
  ⟨3924636,4181728⟩,
  ⟨3924570,4181665⟩,
  ⟨3924503,4181602⟩,
  ⟨3924437,4181540⟩,
  ⟨3924370,4181477⟩,
  ⟨3924304,4181415⟩,
  ⟨3924237,4181352⟩,
  ⟨3924171,4181289⟩,
  ⟨3924104,4181227⟩,
  ⟨3924038,4181164⟩
]

theorem screenB599700Block07232_07264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07232 screenB599700Boundary07264 screenB599700Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7232 screenB599700Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07264_07296 : List CellEndpoint := [
  ⟨3923971,4181101⟩,
  ⟨3923905,4181039⟩,
  ⟨3923839,4180976⟩,
  ⟨3923772,4180914⟩,
  ⟨3923706,4180851⟩,
  ⟨3923639,4180789⟩,
  ⟨3923573,4180726⟩,
  ⟨3923507,4180663⟩,
  ⟨3923440,4180601⟩,
  ⟨3923374,4180538⟩,
  ⟨3923308,4180476⟩,
  ⟨3923241,4180413⟩,
  ⟨3923175,4180351⟩,
  ⟨3923109,4180288⟩,
  ⟨3923042,4180226⟩,
  ⟨3922976,4180163⟩,
  ⟨3922910,4180101⟩,
  ⟨3922843,4180038⟩,
  ⟨3922777,4179976⟩,
  ⟨3922711,4179914⟩,
  ⟨3922645,4179851⟩,
  ⟨3922578,4179789⟩,
  ⟨3922512,4179726⟩,
  ⟨3922446,4179664⟩,
  ⟨3922380,4179601⟩,
  ⟨3922313,4179539⟩,
  ⟨3922247,4179477⟩,
  ⟨3922181,4179414⟩,
  ⟨3922115,4179352⟩,
  ⟨3922048,4179289⟩,
  ⟨3921982,4179227⟩,
  ⟨3921916,4179165⟩
]

theorem screenB599700Block07264_07296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07264 screenB599700Boundary07296 screenB599700Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7264 screenB599700Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07296_07328 : List CellEndpoint := [
  ⟨3921850,4179102⟩,
  ⟨3921784,4179040⟩,
  ⟨3921718,4178978⟩,
  ⟨3921651,4178915⟩,
  ⟨3921585,4178853⟩,
  ⟨3921519,4178791⟩,
  ⟨3921453,4178728⟩,
  ⟨3921387,4178666⟩,
  ⟨3921321,4178604⟩,
  ⟨3921255,4178541⟩,
  ⟨3921189,4178479⟩,
  ⟨3921123,4178417⟩,
  ⟨3921057,4178355⟩,
  ⟨3920990,4178292⟩,
  ⟨3920924,4178230⟩,
  ⟨3920858,4178168⟩,
  ⟨3920792,4178106⟩,
  ⟨3920726,4178044⟩,
  ⟨3920660,4177981⟩,
  ⟨3920594,4177919⟩,
  ⟨3920528,4177857⟩,
  ⟨3920462,4177795⟩,
  ⟨3920396,4177733⟩,
  ⟨3920330,4177670⟩,
  ⟨3920264,4177608⟩,
  ⟨3920198,4177546⟩,
  ⟨3920132,4177484⟩,
  ⟨3920066,4177422⟩,
  ⟨3920000,4177360⟩,
  ⟨3919934,4177297⟩,
  ⟨3919868,4177235⟩,
  ⟨3919803,4177173⟩
]

theorem screenB599700Block07296_07328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07296 screenB599700Boundary07328 screenB599700Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7296 screenB599700Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07328_07360 : List CellEndpoint := [
  ⟨3919737,4177111⟩,
  ⟨3919671,4177049⟩,
  ⟨3919605,4176987⟩,
  ⟨3919539,4176925⟩,
  ⟨3919473,4176863⟩,
  ⟨3919407,4176801⟩,
  ⟨3919341,4176739⟩,
  ⟨3919275,4176677⟩,
  ⟨3919209,4176615⟩,
  ⟨3919144,4176552⟩,
  ⟨3919078,4176490⟩,
  ⟨3919012,4176428⟩,
  ⟨3918946,4176366⟩,
  ⟨3918880,4176304⟩,
  ⟨3918814,4176242⟩,
  ⟨3918749,4176180⟩,
  ⟨3918683,4176118⟩,
  ⟨3918617,4176056⟩,
  ⟨3918551,4175994⟩,
  ⟨3918486,4175933⟩,
  ⟨3918420,4175871⟩,
  ⟨3918354,4175809⟩,
  ⟨3918288,4175747⟩,
  ⟨3918223,4175685⟩,
  ⟨3918157,4175623⟩,
  ⟨3918091,4175561⟩,
  ⟨3918025,4175499⟩,
  ⟨3917960,4175437⟩,
  ⟨3917894,4175375⟩,
  ⟨3917828,4175313⟩,
  ⟨3917763,4175251⟩,
  ⟨3917697,4175190⟩
]

theorem screenB599700Block07328_07360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07328 screenB599700Boundary07360 screenB599700Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7328 screenB599700Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07360_07392 : List CellEndpoint := [
  ⟨3917631,4175128⟩,
  ⟨3917566,4175066⟩,
  ⟨3917500,4175004⟩,
  ⟨3917434,4174942⟩,
  ⟨3917369,4174880⟩,
  ⟨3917303,4174819⟩,
  ⟨3917237,4174757⟩,
  ⟨3917172,4174695⟩,
  ⟨3917106,4174633⟩,
  ⟨3917040,4174571⟩,
  ⟨3916975,4174509⟩,
  ⟨3916909,4174448⟩,
  ⟨3916844,4174386⟩,
  ⟨3916778,4174324⟩,
  ⟨3916713,4174262⟩,
  ⟨3916647,4174201⟩,
  ⟨3916581,4174139⟩,
  ⟨3916516,4174077⟩,
  ⟨3916450,4174015⟩,
  ⟨3916385,4173954⟩,
  ⟨3916319,4173892⟩,
  ⟨3916254,4173830⟩,
  ⟨3916188,4173769⟩,
  ⟨3916123,4173707⟩,
  ⟨3916057,4173645⟩,
  ⟨3915992,4173584⟩,
  ⟨3915926,4173522⟩,
  ⟨3915861,4173460⟩,
  ⟨3915795,4173399⟩,
  ⟨3915730,4173337⟩,
  ⟨3915665,4173275⟩,
  ⟨3915599,4173214⟩
]

theorem screenB599700Block07360_07392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07360 screenB599700Boundary07392 screenB599700Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7360 screenB599700Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07392_07424 : List CellEndpoint := [
  ⟨3915534,4173152⟩,
  ⟨3915468,4173090⟩,
  ⟨3915403,4173029⟩,
  ⟨3915337,4172967⟩,
  ⟨3915272,4172906⟩,
  ⟨3915207,4172844⟩,
  ⟨3915141,4172782⟩,
  ⟨3915076,4172721⟩,
  ⟨3915011,4172659⟩,
  ⟨3914945,4172598⟩,
  ⟨3914880,4172536⟩,
  ⟨3914815,4172475⟩,
  ⟨3914749,4172413⟩,
  ⟨3914684,4172352⟩,
  ⟨3914619,4172290⟩,
  ⟨3914553,4172229⟩,
  ⟨3914488,4172167⟩,
  ⟨3914423,4172106⟩,
  ⟨3914357,4172044⟩,
  ⟨3914292,4171983⟩,
  ⟨3914227,4171921⟩,
  ⟨3914162,4171860⟩,
  ⟨3914096,4171798⟩,
  ⟨3914031,4171737⟩,
  ⟨3913966,4171675⟩,
  ⟨3913901,4171614⟩,
  ⟨3913835,4171553⟩,
  ⟨3913770,4171491⟩,
  ⟨3913705,4171430⟩,
  ⟨3913640,4171368⟩,
  ⟨3913575,4171307⟩,
  ⟨3913509,4171245⟩
]

theorem screenB599700Block07392_07424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07392 screenB599700Boundary07424 screenB599700Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7392 screenB599700Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07424_07456 : List CellEndpoint := [
  ⟨3913444,4171184⟩,
  ⟨3913379,4171123⟩,
  ⟨3913314,4171061⟩,
  ⟨3913249,4171000⟩,
  ⟨3913184,4170939⟩,
  ⟨3913119,4170877⟩,
  ⟨3913053,4170816⟩,
  ⟨3912988,4170755⟩,
  ⟨3912923,4170693⟩,
  ⟨3912858,4170632⟩,
  ⟨3912793,4170571⟩,
  ⟨3912728,4170509⟩,
  ⟨3912663,4170448⟩,
  ⟨3912598,4170387⟩,
  ⟨3912533,4170326⟩,
  ⟨3912468,4170264⟩,
  ⟨3912402,4170203⟩,
  ⟨3912337,4170142⟩,
  ⟨3912272,4170080⟩,
  ⟨3912207,4170019⟩,
  ⟨3912142,4169958⟩,
  ⟨3912077,4169897⟩,
  ⟨3912012,4169836⟩,
  ⟨3911947,4169774⟩,
  ⟨3911882,4169713⟩,
  ⟨3911817,4169652⟩,
  ⟨3911752,4169591⟩,
  ⟨3911687,4169530⟩,
  ⟨3911622,4169468⟩,
  ⟨3911557,4169407⟩,
  ⟨3911492,4169346⟩,
  ⟨3911428,4169285⟩
]

theorem screenB599700Block07424_07456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07424 screenB599700Boundary07456 screenB599700Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7424 screenB599700Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07456_07488 : List CellEndpoint := [
  ⟨3911363,4169224⟩,
  ⟨3911298,4169163⟩,
  ⟨3911233,4169102⟩,
  ⟨3911168,4169040⟩,
  ⟨3911103,4168979⟩,
  ⟨3911038,4168918⟩,
  ⟨3910973,4168857⟩,
  ⟨3910908,4168796⟩,
  ⟨3910843,4168735⟩,
  ⟨3910779,4168674⟩,
  ⟨3910714,4168613⟩,
  ⟨3910649,4168552⟩,
  ⟨3910584,4168491⟩,
  ⟨3910519,4168430⟩,
  ⟨3910454,4168369⟩,
  ⟨3910390,4168307⟩,
  ⟨3910325,4168246⟩,
  ⟨3910260,4168185⟩,
  ⟨3910195,4168124⟩,
  ⟨3910130,4168063⟩,
  ⟨3910066,4168002⟩,
  ⟨3910001,4167941⟩,
  ⟨3909936,4167880⟩,
  ⟨3909871,4167819⟩,
  ⟨3909806,4167758⟩,
  ⟨3909742,4167698⟩,
  ⟨3909677,4167637⟩,
  ⟨3909612,4167576⟩,
  ⟨3909548,4167515⟩,
  ⟨3909483,4167454⟩,
  ⟨3909418,4167393⟩,
  ⟨3909353,4167332⟩
]

theorem screenB599700Block07456_07488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07456 screenB599700Boundary07488 screenB599700Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7456 screenB599700Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07488_07520 : List CellEndpoint := [
  ⟨3909289,4167271⟩,
  ⟨3909224,4167210⟩,
  ⟨3909159,4167149⟩,
  ⟨3909095,4167088⟩,
  ⟨3909030,4167027⟩,
  ⟨3908965,4166967⟩,
  ⟨3908901,4166906⟩,
  ⟨3908836,4166845⟩,
  ⟨3908771,4166784⟩,
  ⟨3908707,4166723⟩,
  ⟨3908642,4166662⟩,
  ⟨3908578,4166601⟩,
  ⟨3908513,4166541⟩,
  ⟨3908448,4166480⟩,
  ⟨3908384,4166419⟩,
  ⟨3908319,4166358⟩,
  ⟨3908255,4166297⟩,
  ⟨3908190,4166237⟩,
  ⟨3908125,4166176⟩,
  ⟨3908061,4166115⟩,
  ⟨3907996,4166054⟩,
  ⟨3907932,4165994⟩,
  ⟨3907867,4165933⟩,
  ⟨3907803,4165872⟩,
  ⟨3907738,4165811⟩,
  ⟨3907674,4165751⟩,
  ⟨3907609,4165690⟩,
  ⟨3907545,4165629⟩,
  ⟨3907480,4165568⟩,
  ⟨3907416,4165508⟩,
  ⟨3907351,4165447⟩,
  ⟨3907287,4165386⟩
]

theorem screenB599700Block07488_07520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07488 screenB599700Boundary07520 screenB599700Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7488 screenB599700Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07520_07552 : List CellEndpoint := [
  ⟨3907222,4165326⟩,
  ⟨3907158,4165265⟩,
  ⟨3907094,4165204⟩,
  ⟨3907029,4165144⟩,
  ⟨3906965,4165083⟩,
  ⟨3906900,4165022⟩,
  ⟨3906836,4164962⟩,
  ⟨3906772,4164901⟩,
  ⟨3906707,4164841⟩,
  ⟨3906643,4164780⟩,
  ⟨3906578,4164719⟩,
  ⟨3906514,4164659⟩,
  ⟨3906450,4164598⟩,
  ⟨3906385,4164538⟩,
  ⟨3906321,4164477⟩,
  ⟨3906257,4164416⟩,
  ⟨3906192,4164356⟩,
  ⟨3906128,4164295⟩,
  ⟨3906064,4164235⟩,
  ⟨3905999,4164174⟩,
  ⟨3905935,4164114⟩,
  ⟨3905871,4164053⟩,
  ⟨3905806,4163993⟩,
  ⟨3905742,4163932⟩,
  ⟨3905678,4163872⟩,
  ⟨3905614,4163811⟩,
  ⟨3905549,4163751⟩,
  ⟨3905485,4163690⟩,
  ⟨3905421,4163630⟩,
  ⟨3905357,4163569⟩,
  ⟨3905292,4163509⟩,
  ⟨3905228,4163448⟩
]

theorem screenB599700Block07520_07552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07520 screenB599700Boundary07552 screenB599700Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7520 screenB599700Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07552_07584 : List CellEndpoint := [
  ⟨3905164,4163388⟩,
  ⟨3905100,4163327⟩,
  ⟨3905036,4163267⟩,
  ⟨3904971,4163207⟩,
  ⟨3904907,4163146⟩,
  ⟨3904843,4163086⟩,
  ⟨3904779,4163025⟩,
  ⟨3904715,4162965⟩,
  ⟨3904650,4162905⟩,
  ⟨3904586,4162844⟩,
  ⟨3904522,4162784⟩,
  ⟨3904458,4162723⟩,
  ⟨3904394,4162663⟩,
  ⟨3904330,4162603⟩,
  ⟨3904266,4162542⟩,
  ⟨3904202,4162482⟩,
  ⟨3904137,4162422⟩,
  ⟨3904073,4162361⟩,
  ⟨3904009,4162301⟩,
  ⟨3903945,4162241⟩,
  ⟨3903881,4162181⟩,
  ⟨3903817,4162120⟩,
  ⟨3903753,4162060⟩,
  ⟨3903689,4162000⟩,
  ⟨3903625,4161939⟩,
  ⟨3903561,4161879⟩,
  ⟨3903497,4161819⟩,
  ⟨3903433,4161759⟩,
  ⟨3903369,4161698⟩,
  ⟨3903305,4161638⟩,
  ⟨3903241,4161578⟩,
  ⟨3903177,4161518⟩
]

theorem screenB599700Block07552_07584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07552 screenB599700Boundary07584 screenB599700Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7552 screenB599700Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07584_07616 : List CellEndpoint := [
  ⟨3903113,4161457⟩,
  ⟨3903049,4161397⟩,
  ⟨3902985,4161337⟩,
  ⟨3902921,4161277⟩,
  ⟨3902857,4161217⟩,
  ⟨3902793,4161156⟩,
  ⟨3902729,4161096⟩,
  ⟨3902665,4161036⟩,
  ⟨3902601,4160976⟩,
  ⟨3902537,4160916⟩,
  ⟨3902474,4160856⟩,
  ⟨3902410,4160796⟩,
  ⟨3902346,4160735⟩,
  ⟨3902282,4160675⟩,
  ⟨3902218,4160615⟩,
  ⟨3902154,4160555⟩,
  ⟨3902090,4160495⟩,
  ⟨3902026,4160435⟩,
  ⟨3901963,4160375⟩,
  ⟨3901899,4160315⟩,
  ⟨3901835,4160255⟩,
  ⟨3901771,4160195⟩,
  ⟨3901707,4160135⟩,
  ⟨3901643,4160074⟩,
  ⟨3901580,4160014⟩,
  ⟨3901516,4159954⟩,
  ⟨3901452,4159894⟩,
  ⟨3901388,4159834⟩,
  ⟨3901325,4159774⟩,
  ⟨3901261,4159714⟩,
  ⟨3901197,4159654⟩,
  ⟨3901133,4159594⟩
]

theorem screenB599700Block07584_07616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07584 screenB599700Boundary07616 screenB599700Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7584 screenB599700Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07616_07648 : List CellEndpoint := [
  ⟨3901069,4159534⟩,
  ⟨3901006,4159474⟩,
  ⟨3900942,4159414⟩,
  ⟨3900878,4159354⟩,
  ⟨3900815,4159294⟩,
  ⟨3900751,4159234⟩,
  ⟨3900687,4159175⟩,
  ⟨3900623,4159115⟩,
  ⟨3900560,4159055⟩,
  ⟨3900496,4158995⟩,
  ⟨3900432,4158935⟩,
  ⟨3900369,4158875⟩,
  ⟨3900305,4158815⟩,
  ⟨3900241,4158755⟩,
  ⟨3900178,4158695⟩,
  ⟨3900114,4158635⟩,
  ⟨3900051,4158575⟩,
  ⟨3899987,4158516⟩,
  ⟨3899923,4158456⟩,
  ⟨3899860,4158396⟩,
  ⟨3899796,4158336⟩,
  ⟨3899732,4158276⟩,
  ⟨3899669,4158216⟩,
  ⟨3899605,4158157⟩,
  ⟨3899542,4158097⟩,
  ⟨3899478,4158037⟩,
  ⟨3899415,4157977⟩,
  ⟨3899351,4157917⟩,
  ⟨3899288,4157858⟩,
  ⟨3899224,4157798⟩,
  ⟨3899160,4157738⟩,
  ⟨3899097,4157678⟩
]

theorem screenB599700Block07616_07648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07616 screenB599700Boundary07648 screenB599700Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7616 screenB599700Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07648_07680 : List CellEndpoint := [
  ⟨3899033,4157618⟩,
  ⟨3898970,4157559⟩,
  ⟨3898906,4157499⟩,
  ⟨3898843,4157439⟩,
  ⟨3898779,4157379⟩,
  ⟨3898716,4157320⟩,
  ⟨3898653,4157260⟩,
  ⟨3898589,4157200⟩,
  ⟨3898526,4157141⟩,
  ⟨3898462,4157081⟩,
  ⟨3898399,4157021⟩,
  ⟨3898335,4156962⟩,
  ⟨3898272,4156902⟩,
  ⟨3898208,4156842⟩,
  ⟨3898145,4156783⟩,
  ⟨3898082,4156723⟩,
  ⟨3898018,4156663⟩,
  ⟨3897955,4156604⟩,
  ⟨3897891,4156544⟩,
  ⟨3897828,4156484⟩,
  ⟨3897765,4156425⟩,
  ⟨3897701,4156365⟩,
  ⟨3897638,4156305⟩,
  ⟨3897575,4156246⟩,
  ⟨3897511,4156186⟩,
  ⟨3897448,4156127⟩,
  ⟨3897385,4156067⟩,
  ⟨3897321,4156008⟩,
  ⟨3897258,4155948⟩,
  ⟨3897195,4155888⟩,
  ⟨3897131,4155829⟩,
  ⟨3897068,4155769⟩
]

theorem screenB599700Block07648_07680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07648 screenB599700Boundary07680 screenB599700Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7648 screenB599700Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07680_07712 : List CellEndpoint := [
  ⟨3897005,4155710⟩,
  ⟨3896941,4155650⟩,
  ⟨3896878,4155591⟩,
  ⟨3896815,4155531⟩,
  ⟨3896752,4155472⟩,
  ⟨3896688,4155412⟩,
  ⟨3896625,4155353⟩,
  ⟨3896562,4155293⟩,
  ⟨3896499,4155234⟩,
  ⟨3896435,4155174⟩,
  ⟨3896372,4155115⟩,
  ⟨3896309,4155055⟩,
  ⟨3896246,4154996⟩,
  ⟨3896183,4154936⟩,
  ⟨3896120,4154877⟩,
  ⟨3896056,4154818⟩,
  ⟨3895993,4154758⟩,
  ⟨3895930,4154699⟩,
  ⟨3895867,4154639⟩,
  ⟨3895804,4154580⟩,
  ⟨3895741,4154521⟩,
  ⟨3895677,4154461⟩,
  ⟨3895614,4154402⟩,
  ⟨3895551,4154342⟩,
  ⟨3895488,4154283⟩,
  ⟨3895425,4154224⟩,
  ⟨3895362,4154164⟩,
  ⟨3895299,4154105⟩,
  ⟨3895236,4154046⟩,
  ⟨3895173,4153986⟩,
  ⟨3895110,4153927⟩,
  ⟨3895046,4153868⟩
]

theorem screenB599700Block07680_07712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07680 screenB599700Boundary07712 screenB599700Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7680 screenB599700Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07712_07744 : List CellEndpoint := [
  ⟨3894983,4153808⟩,
  ⟨3894920,4153749⟩,
  ⟨3894857,4153690⟩,
  ⟨3894794,4153630⟩,
  ⟨3894731,4153571⟩,
  ⟨3894668,4153512⟩,
  ⟨3894605,4153453⟩,
  ⟨3894542,4153393⟩,
  ⟨3894479,4153334⟩,
  ⟨3894416,4153275⟩,
  ⟨3894353,4153215⟩,
  ⟨3894290,4153156⟩,
  ⟨3894227,4153097⟩,
  ⟨3894164,4153038⟩,
  ⟨3894101,4152979⟩,
  ⟨3894038,4152919⟩,
  ⟨3893975,4152860⟩,
  ⟨3893913,4152801⟩,
  ⟨3893850,4152742⟩,
  ⟨3893787,4152683⟩,
  ⟨3893724,4152623⟩,
  ⟨3893661,4152564⟩,
  ⟨3893598,4152505⟩,
  ⟨3893535,4152446⟩,
  ⟨3893472,4152387⟩,
  ⟨3893409,4152328⟩,
  ⟨3893346,4152269⟩,
  ⟨3893284,4152209⟩,
  ⟨3893221,4152150⟩,
  ⟨3893158,4152091⟩,
  ⟨3893095,4152032⟩,
  ⟨3893032,4151973⟩
]

theorem screenB599700Block07712_07744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07712 screenB599700Boundary07744 screenB599700Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7712 screenB599700Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07744_07776 : List CellEndpoint := [
  ⟨3892969,4151914⟩,
  ⟨3892907,4151855⟩,
  ⟨3892844,4151796⟩,
  ⟨3892781,4151737⟩,
  ⟨3892718,4151678⟩,
  ⟨3892655,4151618⟩,
  ⟨3892593,4151559⟩,
  ⟨3892530,4151500⟩,
  ⟨3892467,4151441⟩,
  ⟨3892404,4151382⟩,
  ⟨3892341,4151323⟩,
  ⟨3892279,4151264⟩,
  ⟨3892216,4151205⟩,
  ⟨3892153,4151146⟩,
  ⟨3892091,4151087⟩,
  ⟨3892028,4151028⟩,
  ⟨3891965,4150969⟩,
  ⟨3891902,4150910⟩,
  ⟨3891840,4150851⟩,
  ⟨3891777,4150792⟩,
  ⟨3891714,4150733⟩,
  ⟨3891652,4150674⟩,
  ⟨3891589,4150615⟩,
  ⟨3891526,4150557⟩,
  ⟨3891464,4150498⟩,
  ⟨3891401,4150439⟩,
  ⟨3891338,4150380⟩,
  ⟨3891276,4150321⟩,
  ⟨3891213,4150262⟩,
  ⟨3891150,4150203⟩,
  ⟨3891088,4150144⟩,
  ⟨3891025,4150085⟩
]

theorem screenB599700Block07744_07776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07744 screenB599700Boundary07776 screenB599700Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7744 screenB599700Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07776_07808 : List CellEndpoint := [
  ⟨3890962,4150026⟩,
  ⟨3890900,4149968⟩,
  ⟨3890837,4149909⟩,
  ⟨3890775,4149850⟩,
  ⟨3890712,4149791⟩,
  ⟨3890650,4149732⟩,
  ⟨3890587,4149673⟩,
  ⟨3890524,4149614⟩,
  ⟨3890462,4149556⟩,
  ⟨3890399,4149497⟩,
  ⟨3890337,4149438⟩,
  ⟨3890274,4149379⟩,
  ⟨3890212,4149320⟩,
  ⟨3890149,4149262⟩,
  ⟨3890087,4149203⟩,
  ⟨3890024,4149144⟩,
  ⟨3889962,4149085⟩,
  ⟨3889899,4149027⟩,
  ⟨3889837,4148968⟩,
  ⟨3889774,4148909⟩,
  ⟨3889712,4148850⟩,
  ⟨3889649,4148792⟩,
  ⟨3889587,4148733⟩,
  ⟨3889524,4148674⟩,
  ⟨3889462,4148615⟩,
  ⟨3889399,4148557⟩,
  ⟨3889337,4148498⟩,
  ⟨3889275,4148439⟩,
  ⟨3889212,4148381⟩,
  ⟨3889150,4148322⟩,
  ⟨3889087,4148263⟩,
  ⟨3889025,4148205⟩
]

theorem screenB599700Block07776_07808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07776 screenB599700Boundary07808 screenB599700Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7776 screenB599700Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07808_07840 : List CellEndpoint := [
  ⟨3888963,4148146⟩,
  ⟨3888900,4148087⟩,
  ⟨3888838,4148029⟩,
  ⟨3888776,4147970⟩,
  ⟨3888713,4147911⟩,
  ⟨3888651,4147853⟩,
  ⟨3888589,4147794⟩,
  ⟨3888526,4147736⟩,
  ⟨3888464,4147677⟩,
  ⟨3888402,4147618⟩,
  ⟨3888339,4147560⟩,
  ⟨3888277,4147501⟩,
  ⟨3888215,4147443⟩,
  ⟨3888152,4147384⟩,
  ⟨3888090,4147326⟩,
  ⟨3888028,4147267⟩,
  ⟨3887965,4147208⟩,
  ⟨3887903,4147150⟩,
  ⟨3887841,4147091⟩,
  ⟨3887779,4147033⟩,
  ⟨3887716,4146974⟩,
  ⟨3887654,4146916⟩,
  ⟨3887592,4146857⟩,
  ⟨3887530,4146799⟩,
  ⟨3887468,4146740⟩,
  ⟨3887405,4146682⟩,
  ⟨3887343,4146623⟩,
  ⟨3887281,4146565⟩,
  ⟨3887219,4146506⟩,
  ⟨3887157,4146448⟩,
  ⟨3887094,4146389⟩,
  ⟨3887032,4146331⟩
]

theorem screenB599700Block07808_07840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07808 screenB599700Boundary07840 screenB599700Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7808 screenB599700Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07840_07872 : List CellEndpoint := [
  ⟨3886970,4146273⟩,
  ⟨3886908,4146214⟩,
  ⟨3886846,4146156⟩,
  ⟨3886784,4146097⟩,
  ⟨3886721,4146039⟩,
  ⟨3886659,4145980⟩,
  ⟨3886597,4145922⟩,
  ⟨3886535,4145864⟩,
  ⟨3886473,4145805⟩,
  ⟨3886411,4145747⟩,
  ⟨3886349,4145688⟩,
  ⟨3886287,4145630⟩,
  ⟨3886225,4145572⟩,
  ⟨3886163,4145513⟩,
  ⟨3886100,4145455⟩,
  ⟨3886038,4145397⟩,
  ⟨3885976,4145338⟩,
  ⟨3885914,4145280⟩,
  ⟨3885852,4145222⟩,
  ⟨3885790,4145163⟩,
  ⟨3885728,4145105⟩,
  ⟨3885666,4145047⟩,
  ⟨3885604,4144988⟩,
  ⟨3885542,4144930⟩,
  ⟨3885480,4144872⟩,
  ⟨3885418,4144814⟩,
  ⟨3885356,4144755⟩,
  ⟨3885294,4144697⟩,
  ⟨3885232,4144639⟩,
  ⟨3885170,4144581⟩,
  ⟨3885108,4144522⟩,
  ⟨3885046,4144464⟩
]

theorem screenB599700Block07840_07872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07840 screenB599700Boundary07872 screenB599700Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7840 screenB599700Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07872_07904 : List CellEndpoint := [
  ⟨3884984,4144406⟩,
  ⟨3884923,4144348⟩,
  ⟨3884861,4144289⟩,
  ⟨3884799,4144231⟩,
  ⟨3884737,4144173⟩,
  ⟨3884675,4144115⟩,
  ⟨3884613,4144057⟩,
  ⟨3884551,4143998⟩,
  ⟨3884489,4143940⟩,
  ⟨3884427,4143882⟩,
  ⟨3884365,4143824⟩,
  ⟨3884303,4143766⟩,
  ⟨3884242,4143708⟩,
  ⟨3884180,4143649⟩,
  ⟨3884118,4143591⟩,
  ⟨3884056,4143533⟩,
  ⟨3883994,4143475⟩,
  ⟨3883932,4143417⟩,
  ⟨3883871,4143359⟩,
  ⟨3883809,4143301⟩,
  ⟨3883747,4143243⟩,
  ⟨3883685,4143185⟩,
  ⟨3883623,4143127⟩,
  ⟨3883562,4143068⟩,
  ⟨3883500,4143010⟩,
  ⟨3883438,4142952⟩,
  ⟨3883376,4142894⟩,
  ⟨3883314,4142836⟩,
  ⟨3883253,4142778⟩,
  ⟨3883191,4142720⟩,
  ⟨3883129,4142662⟩,
  ⟨3883067,4142604⟩
]

theorem screenB599700Block07872_07904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07872 screenB599700Boundary07904 screenB599700Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7872 screenB599700Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07904_07936 : List CellEndpoint := [
  ⟨3883006,4142546⟩,
  ⟨3882944,4142488⟩,
  ⟨3882882,4142430⟩,
  ⟨3882821,4142372⟩,
  ⟨3882759,4142314⟩,
  ⟨3882697,4142256⟩,
  ⟨3882635,4142198⟩,
  ⟨3882574,4142140⟩,
  ⟨3882512,4142082⟩,
  ⟨3882450,4142024⟩,
  ⟨3882389,4141966⟩,
  ⟨3882327,4141908⟩,
  ⟨3882265,4141850⟩,
  ⟨3882204,4141792⟩,
  ⟨3882142,4141734⟩,
  ⟨3882081,4141677⟩,
  ⟨3882019,4141619⟩,
  ⟨3881957,4141561⟩,
  ⟨3881896,4141503⟩,
  ⟨3881834,4141445⟩,
  ⟨3881772,4141387⟩,
  ⟨3881711,4141329⟩,
  ⟨3881649,4141271⟩,
  ⟨3881588,4141213⟩,
  ⟨3881526,4141156⟩,
  ⟨3881465,4141098⟩,
  ⟨3881403,4141040⟩,
  ⟨3881342,4140982⟩,
  ⟨3881280,4140924⟩,
  ⟨3881218,4140866⟩,
  ⟨3881157,4140809⟩,
  ⟨3881095,4140751⟩
]

theorem screenB599700Block07904_07936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07904 screenB599700Boundary07936 screenB599700Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7904 screenB599700Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07936_07968 : List CellEndpoint := [
  ⟨3881034,4140693⟩,
  ⟨3880972,4140635⟩,
  ⟨3880911,4140577⟩,
  ⟨3880849,4140520⟩,
  ⟨3880788,4140462⟩,
  ⟨3880726,4140404⟩,
  ⟨3880665,4140346⟩,
  ⟨3880603,4140289⟩,
  ⟨3880542,4140231⟩,
  ⟨3880481,4140173⟩,
  ⟨3880419,4140115⟩,
  ⟨3880358,4140058⟩,
  ⟨3880296,4140000⟩,
  ⟨3880235,4139942⟩,
  ⟨3880173,4139884⟩,
  ⟨3880112,4139827⟩,
  ⟨3880051,4139769⟩,
  ⟨3879989,4139711⟩,
  ⟨3879928,4139654⟩,
  ⟨3879866,4139596⟩,
  ⟨3879805,4139538⟩,
  ⟨3879744,4139481⟩,
  ⟨3879682,4139423⟩,
  ⟨3879621,4139365⟩,
  ⟨3879560,4139308⟩,
  ⟨3879498,4139250⟩,
  ⟨3879437,4139192⟩,
  ⟨3879376,4139135⟩,
  ⟨3879314,4139077⟩,
  ⟨3879253,4139019⟩,
  ⟨3879192,4138962⟩,
  ⟨3879130,4138904⟩
]

theorem screenB599700Block07936_07968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07936 screenB599700Boundary07968 screenB599700Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7936 screenB599700Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07968_08000 : List CellEndpoint := [
  ⟨3879069,4138847⟩,
  ⟨3879008,4138789⟩,
  ⟨3878946,4138731⟩,
  ⟨3878885,4138674⟩,
  ⟨3878824,4138616⟩,
  ⟨3878763,4138559⟩,
  ⟨3878701,4138501⟩,
  ⟨3878640,4138444⟩,
  ⟨3878579,4138386⟩,
  ⟨3878518,4138329⟩,
  ⟨3878456,4138271⟩,
  ⟨3878395,4138213⟩,
  ⟨3878334,4138156⟩,
  ⟨3878273,4138098⟩,
  ⟨3878211,4138041⟩,
  ⟨3878150,4137983⟩,
  ⟨3878089,4137926⟩,
  ⟨3878028,4137868⟩,
  ⟨3877967,4137811⟩,
  ⟨3877906,4137754⟩,
  ⟨3877844,4137696⟩,
  ⟨3877783,4137639⟩,
  ⟨3877722,4137581⟩,
  ⟨3877661,4137524⟩,
  ⟨3877600,4137466⟩,
  ⟨3877539,4137409⟩,
  ⟨3877477,4137351⟩,
  ⟨3877416,4137294⟩,
  ⟨3877355,4137237⟩,
  ⟨3877294,4137179⟩,
  ⟨3877233,4137122⟩,
  ⟨3877172,4137064⟩
]

theorem screenB599700Block07968_08000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07968 screenB599700Boundary08000 screenB599700Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7968 screenB599700Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08000_08032 : List CellEndpoint := [
  ⟨3877111,4137007⟩,
  ⟨3877050,4136950⟩,
  ⟨3876989,4136892⟩,
  ⟨3876928,4136835⟩,
  ⟨3876867,4136777⟩,
  ⟨3876805,4136720⟩,
  ⟨3876744,4136663⟩,
  ⟨3876683,4136605⟩,
  ⟨3876622,4136548⟩,
  ⟨3876561,4136491⟩,
  ⟨3876500,4136433⟩,
  ⟨3876439,4136376⟩,
  ⟨3876378,4136319⟩,
  ⟨3876317,4136261⟩,
  ⟨3876256,4136204⟩,
  ⟨3876195,4136147⟩,
  ⟨3876134,4136090⟩,
  ⟨3876073,4136032⟩,
  ⟨3876012,4135975⟩,
  ⟨3875951,4135918⟩,
  ⟨3875890,4135860⟩,
  ⟨3875829,4135803⟩,
  ⟨3875768,4135746⟩,
  ⟨3875708,4135689⟩,
  ⟨3875647,4135631⟩,
  ⟨3875586,4135574⟩,
  ⟨3875525,4135517⟩,
  ⟨3875464,4135460⟩,
  ⟨3875403,4135403⟩,
  ⟨3875342,4135345⟩,
  ⟨3875281,4135288⟩,
  ⟨3875220,4135231⟩
]

theorem screenB599700Block08000_08032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08000 screenB599700Boundary08032 screenB599700Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8000 screenB599700Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08032_08064 : List CellEndpoint := [
  ⟨3875159,4135174⟩,
  ⟨3875098,4135117⟩,
  ⟨3875038,4135059⟩,
  ⟨3874977,4135002⟩,
  ⟨3874916,4134945⟩,
  ⟨3874855,4134888⟩,
  ⟨3874794,4134831⟩,
  ⟨3874733,4134774⟩,
  ⟨3874673,4134717⟩,
  ⟨3874612,4134659⟩,
  ⟨3874551,4134602⟩,
  ⟨3874490,4134545⟩,
  ⟨3874429,4134488⟩,
  ⟨3874369,4134431⟩,
  ⟨3874308,4134374⟩,
  ⟨3874247,4134317⟩,
  ⟨3874186,4134260⟩,
  ⟨3874125,4134203⟩,
  ⟨3874065,4134146⟩,
  ⟨3874004,4134089⟩,
  ⟨3873943,4134031⟩,
  ⟨3873882,4133974⟩,
  ⟨3873822,4133917⟩,
  ⟨3873761,4133860⟩,
  ⟨3873700,4133803⟩,
  ⟨3873640,4133746⟩,
  ⟨3873579,4133689⟩,
  ⟨3873518,4133632⟩,
  ⟨3873457,4133575⟩,
  ⟨3873397,4133518⟩,
  ⟨3873336,4133461⟩,
  ⟨3873275,4133404⟩
]

theorem screenB599700Block08032_08064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08032 screenB599700Boundary08064 screenB599700Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8032 screenB599700Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08064_08096 : List CellEndpoint := [
  ⟨3873215,4133347⟩,
  ⟨3873154,4133290⟩,
  ⟨3873093,4133233⟩,
  ⟨3873033,4133176⟩,
  ⟨3872972,4133119⟩,
  ⟨3872911,4133062⟩,
  ⟨3872851,4133006⟩,
  ⟨3872790,4132949⟩,
  ⟨3872730,4132892⟩,
  ⟨3872669,4132835⟩,
  ⟨3872608,4132778⟩,
  ⟨3872548,4132721⟩,
  ⟨3872487,4132664⟩,
  ⟨3872427,4132607⟩,
  ⟨3872366,4132550⟩,
  ⟨3872305,4132493⟩,
  ⟨3872245,4132436⟩,
  ⟨3872184,4132380⟩,
  ⟨3872124,4132323⟩,
  ⟨3872063,4132266⟩,
  ⟨3872003,4132209⟩,
  ⟨3871942,4132152⟩,
  ⟨3871882,4132095⟩,
  ⟨3871821,4132038⟩,
  ⟨3871760,4131982⟩,
  ⟨3871700,4131925⟩,
  ⟨3871639,4131868⟩,
  ⟨3871579,4131811⟩,
  ⟨3871518,4131754⟩,
  ⟨3871458,4131698⟩,
  ⟨3871398,4131641⟩,
  ⟨3871337,4131584⟩
]

theorem screenB599700Block08064_08096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08064 screenB599700Boundary08096 screenB599700Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8064 screenB599700Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08096_08128 : List CellEndpoint := [
  ⟨3871277,4131527⟩,
  ⟨3871216,4131470⟩,
  ⟨3871156,4131414⟩,
  ⟨3871095,4131357⟩,
  ⟨3871035,4131300⟩,
  ⟨3870974,4131243⟩,
  ⟨3870914,4131187⟩,
  ⟨3870853,4131130⟩,
  ⟨3870793,4131073⟩,
  ⟨3870733,4131017⟩,
  ⟨3870672,4130960⟩,
  ⟨3870612,4130903⟩,
  ⟨3870551,4130846⟩,
  ⟨3870491,4130790⟩,
  ⟨3870431,4130733⟩,
  ⟨3870370,4130676⟩,
  ⟨3870310,4130620⟩,
  ⟨3870250,4130563⟩,
  ⟨3870189,4130506⟩,
  ⟨3870129,4130450⟩,
  ⟨3870069,4130393⟩,
  ⟨3870008,4130336⟩,
  ⟨3869948,4130280⟩,
  ⟨3869888,4130223⟩,
  ⟨3869827,4130166⟩,
  ⟨3869767,4130110⟩,
  ⟨3869707,4130053⟩,
  ⟨3869646,4129997⟩,
  ⟨3869586,4129940⟩,
  ⟨3869526,4129883⟩,
  ⟨3869466,4129827⟩,
  ⟨3869405,4129770⟩
]

theorem screenB599700Block08096_08128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08096 screenB599700Boundary08128 screenB599700Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8096 screenB599700Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08128_08160 : List CellEndpoint := [
  ⟨3869345,4129714⟩,
  ⟨3869285,4129657⟩,
  ⟨3869224,4129601⟩,
  ⟨3869164,4129544⟩,
  ⟨3869104,4129487⟩,
  ⟨3869044,4129431⟩,
  ⟨3868984,4129374⟩,
  ⟨3868923,4129318⟩,
  ⟨3868863,4129261⟩,
  ⟨3868803,4129205⟩,
  ⟨3868743,4129148⟩,
  ⟨3868683,4129092⟩,
  ⟨3868622,4129035⟩,
  ⟨3868562,4128979⟩,
  ⟨3868502,4128922⟩,
  ⟨3868442,4128866⟩,
  ⟨3868382,4128809⟩,
  ⟨3868322,4128753⟩,
  ⟨3868261,4128696⟩,
  ⟨3868201,4128640⟩,
  ⟨3868141,4128583⟩,
  ⟨3868081,4128527⟩,
  ⟨3868021,4128471⟩,
  ⟨3867961,4128414⟩,
  ⟨3867901,4128358⟩,
  ⟨3867841,4128301⟩,
  ⟨3867780,4128245⟩,
  ⟨3867720,4128188⟩,
  ⟨3867660,4128132⟩,
  ⟨3867600,4128076⟩,
  ⟨3867540,4128019⟩,
  ⟨3867480,4127963⟩
]

theorem screenB599700Block08128_08160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08128 screenB599700Boundary08160 screenB599700Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8128 screenB599700Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows08160_08192 : List CellEndpoint := [
  ⟨3867420,4127907⟩,
  ⟨3867360,4127850⟩,
  ⟨3867300,4127794⟩,
  ⟨3867240,4127737⟩,
  ⟨3867180,4127681⟩,
  ⟨3867120,4127625⟩,
  ⟨3867060,4127568⟩,
  ⟨3867000,4127512⟩,
  ⟨3866940,4127456⟩,
  ⟨3866880,4127399⟩,
  ⟨3866820,4127343⟩,
  ⟨3866760,4127287⟩,
  ⟨3866700,4127230⟩,
  ⟨3866640,4127174⟩,
  ⟨3866580,4127118⟩,
  ⟨3866520,4127062⟩,
  ⟨3866460,4127005⟩,
  ⟨3866400,4126949⟩,
  ⟨3866340,4126893⟩,
  ⟨3866280,4126837⟩,
  ⟨3866220,4126780⟩,
  ⟨3866160,4126724⟩,
  ⟨3866100,4126668⟩,
  ⟨3866040,4126612⟩,
  ⟨3865981,4126555⟩,
  ⟨3865921,4126499⟩,
  ⟨3865861,4126443⟩,
  ⟨3865801,4126387⟩,
  ⟨3865741,4126330⟩,
  ⟨3865681,4126274⟩,
  ⟨3865621,4126218⟩,
  ⟨3865561,4126162⟩
]

theorem screenB599700Block08160_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08160 screenB599700Boundary08192 screenB599700Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 8160 screenB599700Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07168_07232 : List CellEndpoint := screenB599700Rows07168_07200++screenB599700Rows07200_07232
theorem screenB599700Block07168_07232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary07232 screenB599700Rows07168_07232 :=
  screenB599700Block07168_07200.append screenB599700Block07200_07232

def screenB599700Rows07232_07296 : List CellEndpoint := screenB599700Rows07232_07264++screenB599700Rows07264_07296
theorem screenB599700Block07232_07296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07232 screenB599700Boundary07296 screenB599700Rows07232_07296 :=
  screenB599700Block07232_07264.append screenB599700Block07264_07296

def screenB599700Rows07168_07296 : List CellEndpoint := screenB599700Rows07168_07232++screenB599700Rows07232_07296
theorem screenB599700Block07168_07296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary07296 screenB599700Rows07168_07296 :=
  screenB599700Block07168_07232.append screenB599700Block07232_07296

def screenB599700Rows07296_07360 : List CellEndpoint := screenB599700Rows07296_07328++screenB599700Rows07328_07360
theorem screenB599700Block07296_07360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07296 screenB599700Boundary07360 screenB599700Rows07296_07360 :=
  screenB599700Block07296_07328.append screenB599700Block07328_07360

def screenB599700Rows07360_07424 : List CellEndpoint := screenB599700Rows07360_07392++screenB599700Rows07392_07424
theorem screenB599700Block07360_07424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07360 screenB599700Boundary07424 screenB599700Rows07360_07424 :=
  screenB599700Block07360_07392.append screenB599700Block07392_07424

def screenB599700Rows07296_07424 : List CellEndpoint := screenB599700Rows07296_07360++screenB599700Rows07360_07424
theorem screenB599700Block07296_07424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07296 screenB599700Boundary07424 screenB599700Rows07296_07424 :=
  screenB599700Block07296_07360.append screenB599700Block07360_07424

def screenB599700Rows07168_07424 : List CellEndpoint := screenB599700Rows07168_07296++screenB599700Rows07296_07424
theorem screenB599700Block07168_07424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary07424 screenB599700Rows07168_07424 :=
  screenB599700Block07168_07296.append screenB599700Block07296_07424

def screenB599700Rows07424_07488 : List CellEndpoint := screenB599700Rows07424_07456++screenB599700Rows07456_07488
theorem screenB599700Block07424_07488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07424 screenB599700Boundary07488 screenB599700Rows07424_07488 :=
  screenB599700Block07424_07456.append screenB599700Block07456_07488

def screenB599700Rows07488_07552 : List CellEndpoint := screenB599700Rows07488_07520++screenB599700Rows07520_07552
theorem screenB599700Block07488_07552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07488 screenB599700Boundary07552 screenB599700Rows07488_07552 :=
  screenB599700Block07488_07520.append screenB599700Block07520_07552

def screenB599700Rows07424_07552 : List CellEndpoint := screenB599700Rows07424_07488++screenB599700Rows07488_07552
theorem screenB599700Block07424_07552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07424 screenB599700Boundary07552 screenB599700Rows07424_07552 :=
  screenB599700Block07424_07488.append screenB599700Block07488_07552

def screenB599700Rows07552_07616 : List CellEndpoint := screenB599700Rows07552_07584++screenB599700Rows07584_07616
theorem screenB599700Block07552_07616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07552 screenB599700Boundary07616 screenB599700Rows07552_07616 :=
  screenB599700Block07552_07584.append screenB599700Block07584_07616

def screenB599700Rows07616_07680 : List CellEndpoint := screenB599700Rows07616_07648++screenB599700Rows07648_07680
theorem screenB599700Block07616_07680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07616 screenB599700Boundary07680 screenB599700Rows07616_07680 :=
  screenB599700Block07616_07648.append screenB599700Block07648_07680

def screenB599700Rows07552_07680 : List CellEndpoint := screenB599700Rows07552_07616++screenB599700Rows07616_07680
theorem screenB599700Block07552_07680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07552 screenB599700Boundary07680 screenB599700Rows07552_07680 :=
  screenB599700Block07552_07616.append screenB599700Block07616_07680

def screenB599700Rows07424_07680 : List CellEndpoint := screenB599700Rows07424_07552++screenB599700Rows07552_07680
theorem screenB599700Block07424_07680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07424 screenB599700Boundary07680 screenB599700Rows07424_07680 :=
  screenB599700Block07424_07552.append screenB599700Block07552_07680

def screenB599700Rows07168_07680 : List CellEndpoint := screenB599700Rows07168_07424++screenB599700Rows07424_07680
theorem screenB599700Block07168_07680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary07680 screenB599700Rows07168_07680 :=
  screenB599700Block07168_07424.append screenB599700Block07424_07680

def screenB599700Rows07680_07744 : List CellEndpoint := screenB599700Rows07680_07712++screenB599700Rows07712_07744
theorem screenB599700Block07680_07744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07680 screenB599700Boundary07744 screenB599700Rows07680_07744 :=
  screenB599700Block07680_07712.append screenB599700Block07712_07744

def screenB599700Rows07744_07808 : List CellEndpoint := screenB599700Rows07744_07776++screenB599700Rows07776_07808
theorem screenB599700Block07744_07808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07744 screenB599700Boundary07808 screenB599700Rows07744_07808 :=
  screenB599700Block07744_07776.append screenB599700Block07776_07808

def screenB599700Rows07680_07808 : List CellEndpoint := screenB599700Rows07680_07744++screenB599700Rows07744_07808
theorem screenB599700Block07680_07808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07680 screenB599700Boundary07808 screenB599700Rows07680_07808 :=
  screenB599700Block07680_07744.append screenB599700Block07744_07808

def screenB599700Rows07808_07872 : List CellEndpoint := screenB599700Rows07808_07840++screenB599700Rows07840_07872
theorem screenB599700Block07808_07872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07808 screenB599700Boundary07872 screenB599700Rows07808_07872 :=
  screenB599700Block07808_07840.append screenB599700Block07840_07872

def screenB599700Rows07872_07936 : List CellEndpoint := screenB599700Rows07872_07904++screenB599700Rows07904_07936
theorem screenB599700Block07872_07936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07872 screenB599700Boundary07936 screenB599700Rows07872_07936 :=
  screenB599700Block07872_07904.append screenB599700Block07904_07936

def screenB599700Rows07808_07936 : List CellEndpoint := screenB599700Rows07808_07872++screenB599700Rows07872_07936
theorem screenB599700Block07808_07936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07808 screenB599700Boundary07936 screenB599700Rows07808_07936 :=
  screenB599700Block07808_07872.append screenB599700Block07872_07936

def screenB599700Rows07680_07936 : List CellEndpoint := screenB599700Rows07680_07808++screenB599700Rows07808_07936
theorem screenB599700Block07680_07936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07680 screenB599700Boundary07936 screenB599700Rows07680_07936 :=
  screenB599700Block07680_07808.append screenB599700Block07808_07936

def screenB599700Rows07936_08000 : List CellEndpoint := screenB599700Rows07936_07968++screenB599700Rows07968_08000
theorem screenB599700Block07936_08000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07936 screenB599700Boundary08000 screenB599700Rows07936_08000 :=
  screenB599700Block07936_07968.append screenB599700Block07968_08000

def screenB599700Rows08000_08064 : List CellEndpoint := screenB599700Rows08000_08032++screenB599700Rows08032_08064
theorem screenB599700Block08000_08064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08000 screenB599700Boundary08064 screenB599700Rows08000_08064 :=
  screenB599700Block08000_08032.append screenB599700Block08032_08064

def screenB599700Rows07936_08064 : List CellEndpoint := screenB599700Rows07936_08000++screenB599700Rows08000_08064
theorem screenB599700Block07936_08064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07936 screenB599700Boundary08064 screenB599700Rows07936_08064 :=
  screenB599700Block07936_08000.append screenB599700Block08000_08064

def screenB599700Rows08064_08128 : List CellEndpoint := screenB599700Rows08064_08096++screenB599700Rows08096_08128
theorem screenB599700Block08064_08128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08064 screenB599700Boundary08128 screenB599700Rows08064_08128 :=
  screenB599700Block08064_08096.append screenB599700Block08096_08128

def screenB599700Rows08128_08192 : List CellEndpoint := screenB599700Rows08128_08160++screenB599700Rows08160_08192
theorem screenB599700Block08128_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08128 screenB599700Boundary08192 screenB599700Rows08128_08192 :=
  screenB599700Block08128_08160.append screenB599700Block08160_08192

def screenB599700Rows08064_08192 : List CellEndpoint := screenB599700Rows08064_08128++screenB599700Rows08128_08192
theorem screenB599700Block08064_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08064 screenB599700Boundary08192 screenB599700Rows08064_08192 :=
  screenB599700Block08064_08128.append screenB599700Block08128_08192

def screenB599700Rows07936_08192 : List CellEndpoint := screenB599700Rows07936_08064++screenB599700Rows08064_08192
theorem screenB599700Block07936_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07936 screenB599700Boundary08192 screenB599700Rows07936_08192 :=
  screenB599700Block07936_08064.append screenB599700Block08064_08192

def screenB599700Rows07680_08192 : List CellEndpoint := screenB599700Rows07680_07936++screenB599700Rows07936_08192
theorem screenB599700Block07680_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07680 screenB599700Boundary08192 screenB599700Rows07680_08192 :=
  screenB599700Block07680_07936.append screenB599700Block07936_08192

def screenB599700Rows07168_08192 : List CellEndpoint := screenB599700Rows07168_07680++screenB599700Rows07680_08192
theorem screenB599700Block07168_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07168 screenB599700Boundary08192 screenB599700Rows07168_08192 :=
  screenB599700Block07168_07680.append screenB599700Block07680_08192

end V8.RealModel.ScreenGrid
