import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows11264_11296 : List CellEndpoint := [
  ⟨3680917,3954726⟩,
  ⟨3680871,3954683⟩,
  ⟨3680825,3954641⟩,
  ⟨3680778,3954599⟩,
  ⟨3680732,3954556⟩,
  ⟨3680686,3954514⟩,
  ⟨3680639,3954471⟩,
  ⟨3680593,3954429⟩,
  ⟨3680547,3954386⟩,
  ⟨3680500,3954344⟩,
  ⟨3680454,3954302⟩,
  ⟨3680408,3954259⟩,
  ⟨3680361,3954217⟩,
  ⟨3680315,3954174⟩,
  ⟨3680269,3954132⟩,
  ⟨3680222,3954089⟩,
  ⟨3680176,3954047⟩,
  ⟨3680130,3954005⟩,
  ⟨3680084,3953962⟩,
  ⟨3680037,3953920⟩,
  ⟨3679991,3953877⟩,
  ⟨3679945,3953835⟩,
  ⟨3679898,3953793⟩,
  ⟨3679852,3953750⟩,
  ⟨3679806,3953708⟩,
  ⟨3679760,3953666⟩,
  ⟨3679713,3953623⟩,
  ⟨3679667,3953581⟩,
  ⟨3679621,3953539⟩,
  ⟨3679574,3953496⟩,
  ⟨3679528,3953454⟩,
  ⟨3679482,3953411⟩
]

theorem screenB546400Block11264_11296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary11296 screenB546400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11264 screenB546400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11296_11328 : List CellEndpoint := [
  ⟨3679436,3953369⟩,
  ⟨3679389,3953327⟩,
  ⟨3679343,3953284⟩,
  ⟨3679297,3953242⟩,
  ⟨3679251,3953200⟩,
  ⟨3679204,3953157⟩,
  ⟨3679158,3953115⟩,
  ⟨3679112,3953073⟩,
  ⟨3679066,3953030⟩,
  ⟨3679020,3952988⟩,
  ⟨3678973,3952946⟩,
  ⟨3678927,3952903⟩,
  ⟨3678881,3952861⟩,
  ⟨3678835,3952819⟩,
  ⟨3678789,3952777⟩,
  ⟨3678742,3952734⟩,
  ⟨3678696,3952692⟩,
  ⟨3678650,3952650⟩,
  ⟨3678604,3952607⟩,
  ⟨3678558,3952565⟩,
  ⟨3678511,3952523⟩,
  ⟨3678465,3952481⟩,
  ⟨3678419,3952438⟩,
  ⟨3678373,3952396⟩,
  ⟨3678327,3952354⟩,
  ⟨3678280,3952311⟩,
  ⟨3678234,3952269⟩,
  ⟨3678188,3952227⟩,
  ⟨3678142,3952185⟩,
  ⟨3678096,3952142⟩,
  ⟨3678050,3952100⟩,
  ⟨3678004,3952058⟩
]

theorem screenB546400Block11296_11328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11296 screenB546400Boundary11328 screenB546400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11296 screenB546400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11328_11360 : List CellEndpoint := [
  ⟨3677957,3952016⟩,
  ⟨3677911,3951974⟩,
  ⟨3677865,3951931⟩,
  ⟨3677819,3951889⟩,
  ⟨3677773,3951847⟩,
  ⟨3677727,3951805⟩,
  ⟨3677681,3951762⟩,
  ⟨3677634,3951720⟩,
  ⟨3677588,3951678⟩,
  ⟨3677542,3951636⟩,
  ⟨3677496,3951594⟩,
  ⟨3677450,3951551⟩,
  ⟨3677404,3951509⟩,
  ⟨3677358,3951467⟩,
  ⟨3677312,3951425⟩,
  ⟨3677266,3951383⟩,
  ⟨3677219,3951340⟩,
  ⟨3677173,3951298⟩,
  ⟨3677127,3951256⟩,
  ⟨3677081,3951214⟩,
  ⟨3677035,3951172⟩,
  ⟨3676989,3951129⟩,
  ⟨3676943,3951087⟩,
  ⟨3676897,3951045⟩,
  ⟨3676851,3951003⟩,
  ⟨3676805,3950961⟩,
  ⟨3676759,3950919⟩,
  ⟨3676713,3950877⟩,
  ⟨3676667,3950834⟩,
  ⟨3676621,3950792⟩,
  ⟨3676575,3950750⟩,
  ⟨3676528,3950708⟩
]

theorem screenB546400Block11328_11360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11328 screenB546400Boundary11360 screenB546400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11328 screenB546400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11360_11392 : List CellEndpoint := [
  ⟨3676482,3950666⟩,
  ⟨3676436,3950624⟩,
  ⟨3676390,3950582⟩,
  ⟨3676344,3950539⟩,
  ⟨3676298,3950497⟩,
  ⟨3676252,3950455⟩,
  ⟨3676206,3950413⟩,
  ⟨3676160,3950371⟩,
  ⟨3676114,3950329⟩,
  ⟨3676068,3950287⟩,
  ⟨3676022,3950245⟩,
  ⟨3675976,3950203⟩,
  ⟨3675930,3950160⟩,
  ⟨3675884,3950118⟩,
  ⟨3675838,3950076⟩,
  ⟨3675792,3950034⟩,
  ⟨3675746,3949992⟩,
  ⟨3675700,3949950⟩,
  ⟨3675654,3949908⟩,
  ⟨3675608,3949866⟩,
  ⟨3675562,3949824⟩,
  ⟨3675516,3949782⟩,
  ⟨3675470,3949740⟩,
  ⟨3675424,3949698⟩,
  ⟨3675378,3949656⟩,
  ⟨3675332,3949614⟩,
  ⟨3675286,3949571⟩,
  ⟨3675240,3949529⟩,
  ⟨3675194,3949487⟩,
  ⟨3675149,3949445⟩,
  ⟨3675103,3949403⟩,
  ⟨3675057,3949361⟩
]

theorem screenB546400Block11360_11392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11360 screenB546400Boundary11392 screenB546400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11360 screenB546400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11392_11424 : List CellEndpoint := [
  ⟨3675011,3949319⟩,
  ⟨3674965,3949277⟩,
  ⟨3674919,3949235⟩,
  ⟨3674873,3949193⟩,
  ⟨3674827,3949151⟩,
  ⟨3674781,3949109⟩,
  ⟨3674735,3949067⟩,
  ⟨3674689,3949025⟩,
  ⟨3674643,3948983⟩,
  ⟨3674597,3948941⟩,
  ⟨3674551,3948899⟩,
  ⟨3674505,3948857⟩,
  ⟨3674460,3948815⟩,
  ⟨3674414,3948773⟩,
  ⟨3674368,3948731⟩,
  ⟨3674322,3948689⟩,
  ⟨3674276,3948647⟩,
  ⟨3674230,3948605⟩,
  ⟨3674184,3948563⟩,
  ⟨3674138,3948521⟩,
  ⟨3674092,3948479⟩,
  ⟨3674047,3948437⟩,
  ⟨3674001,3948395⟩,
  ⟨3673955,3948353⟩,
  ⟨3673909,3948312⟩,
  ⟨3673863,3948270⟩,
  ⟨3673817,3948228⟩,
  ⟨3673771,3948186⟩,
  ⟨3673726,3948144⟩,
  ⟨3673680,3948102⟩,
  ⟨3673634,3948060⟩,
  ⟨3673588,3948018⟩
]

theorem screenB546400Block11392_11424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11392 screenB546400Boundary11424 screenB546400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11392 screenB546400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11424_11456 : List CellEndpoint := [
  ⟨3673542,3947976⟩,
  ⟨3673496,3947934⟩,
  ⟨3673451,3947892⟩,
  ⟨3673405,3947850⟩,
  ⟨3673359,3947808⟩,
  ⟨3673313,3947766⟩,
  ⟨3673267,3947725⟩,
  ⟨3673221,3947683⟩,
  ⟨3673176,3947641⟩,
  ⟨3673130,3947599⟩,
  ⟨3673084,3947557⟩,
  ⟨3673038,3947515⟩,
  ⟨3672992,3947473⟩,
  ⟨3672947,3947431⟩,
  ⟨3672901,3947389⟩,
  ⟨3672855,3947348⟩,
  ⟨3672809,3947306⟩,
  ⟨3672763,3947264⟩,
  ⟨3672718,3947222⟩,
  ⟨3672672,3947180⟩,
  ⟨3672626,3947138⟩,
  ⟨3672580,3947096⟩,
  ⟨3672535,3947055⟩,
  ⟨3672489,3947013⟩,
  ⟨3672443,3946971⟩,
  ⟨3672397,3946929⟩,
  ⟨3672352,3946887⟩,
  ⟨3672306,3946845⟩,
  ⟨3672260,3946803⟩,
  ⟨3672214,3946762⟩,
  ⟨3672169,3946720⟩,
  ⟨3672123,3946678⟩
]

theorem screenB546400Block11424_11456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11424 screenB546400Boundary11456 screenB546400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11424 screenB546400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11456_11488 : List CellEndpoint := [
  ⟨3672077,3946636⟩,
  ⟨3672031,3946594⟩,
  ⟨3671986,3946553⟩,
  ⟨3671940,3946511⟩,
  ⟨3671894,3946469⟩,
  ⟨3671849,3946427⟩,
  ⟨3671803,3946385⟩,
  ⟨3671757,3946344⟩,
  ⟨3671711,3946302⟩,
  ⟨3671666,3946260⟩,
  ⟨3671620,3946218⟩,
  ⟨3671574,3946176⟩,
  ⟨3671529,3946135⟩,
  ⟨3671483,3946093⟩,
  ⟨3671437,3946051⟩,
  ⟨3671392,3946009⟩,
  ⟨3671346,3945968⟩,
  ⟨3671300,3945926⟩,
  ⟨3671254,3945884⟩,
  ⟨3671209,3945842⟩,
  ⟨3671163,3945800⟩,
  ⟨3671117,3945759⟩,
  ⟨3671072,3945717⟩,
  ⟨3671026,3945675⟩,
  ⟨3670980,3945633⟩,
  ⟨3670935,3945592⟩,
  ⟨3670889,3945550⟩,
  ⟨3670844,3945508⟩,
  ⟨3670798,3945467⟩,
  ⟨3670752,3945425⟩,
  ⟨3670707,3945383⟩,
  ⟨3670661,3945341⟩
]

theorem screenB546400Block11456_11488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11456 screenB546400Boundary11488 screenB546400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11456 screenB546400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11488_11520 : List CellEndpoint := [
  ⟨3670615,3945300⟩,
  ⟨3670570,3945258⟩,
  ⟨3670524,3945216⟩,
  ⟨3670478,3945175⟩,
  ⟨3670433,3945133⟩,
  ⟨3670387,3945091⟩,
  ⟨3670342,3945049⟩,
  ⟨3670296,3945008⟩,
  ⟨3670250,3944966⟩,
  ⟨3670205,3944924⟩,
  ⟨3670159,3944883⟩,
  ⟨3670114,3944841⟩,
  ⟨3670068,3944799⟩,
  ⟨3670022,3944758⟩,
  ⟨3669977,3944716⟩,
  ⟨3669931,3944674⟩,
  ⟨3669886,3944633⟩,
  ⟨3669840,3944591⟩,
  ⟨3669794,3944549⟩,
  ⟨3669749,3944508⟩,
  ⟨3669703,3944466⟩,
  ⟨3669658,3944424⟩,
  ⟨3669612,3944383⟩,
  ⟨3669567,3944341⟩,
  ⟨3669521,3944299⟩,
  ⟨3669475,3944258⟩,
  ⟨3669430,3944216⟩,
  ⟨3669384,3944175⟩,
  ⟨3669339,3944133⟩,
  ⟨3669293,3944091⟩,
  ⟨3669248,3944050⟩,
  ⟨3669202,3944008⟩
]

theorem screenB546400Block11488_11520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11488 screenB546400Boundary11520 screenB546400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11488 screenB546400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11520_11552 : List CellEndpoint := [
  ⟨3669157,3943966⟩,
  ⟨3669111,3943925⟩,
  ⟨3669066,3943883⟩,
  ⟨3669020,3943842⟩,
  ⟨3668974,3943800⟩,
  ⟨3668929,3943758⟩,
  ⟨3668883,3943717⟩,
  ⟨3668838,3943675⟩,
  ⟨3668792,3943634⟩,
  ⟨3668747,3943592⟩,
  ⟨3668701,3943551⟩,
  ⟨3668656,3943509⟩,
  ⟨3668610,3943467⟩,
  ⟨3668565,3943426⟩,
  ⟨3668519,3943384⟩,
  ⟨3668474,3943343⟩,
  ⟨3668428,3943301⟩,
  ⟨3668383,3943260⟩,
  ⟨3668338,3943218⟩,
  ⟨3668292,3943176⟩,
  ⟨3668247,3943135⟩,
  ⟨3668201,3943093⟩,
  ⟨3668156,3943052⟩,
  ⟨3668110,3943010⟩,
  ⟨3668065,3942969⟩,
  ⟨3668019,3942927⟩,
  ⟨3667974,3942886⟩,
  ⟨3667928,3942844⟩,
  ⟨3667883,3942803⟩,
  ⟨3667838,3942761⟩,
  ⟨3667792,3942720⟩,
  ⟨3667747,3942678⟩
]

theorem screenB546400Block11520_11552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11520 screenB546400Boundary11552 screenB546400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11520 screenB546400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11552_11584 : List CellEndpoint := [
  ⟨3667701,3942637⟩,
  ⟨3667656,3942595⟩,
  ⟨3667610,3942554⟩,
  ⟨3667565,3942512⟩,
  ⟨3667520,3942471⟩,
  ⟨3667474,3942429⟩,
  ⟨3667429,3942388⟩,
  ⟨3667383,3942346⟩,
  ⟨3667338,3942305⟩,
  ⟨3667292,3942263⟩,
  ⟨3667247,3942222⟩,
  ⟨3667202,3942180⟩,
  ⟨3667156,3942139⟩,
  ⟨3667111,3942097⟩,
  ⟨3667066,3942056⟩,
  ⟨3667020,3942014⟩,
  ⟨3666975,3941973⟩,
  ⟨3666929,3941931⟩,
  ⟨3666884,3941890⟩,
  ⟨3666839,3941848⟩,
  ⟨3666793,3941807⟩,
  ⟨3666748,3941766⟩,
  ⟨3666703,3941724⟩,
  ⟨3666657,3941683⟩,
  ⟨3666612,3941641⟩,
  ⟨3666567,3941600⟩,
  ⟨3666521,3941558⟩,
  ⟨3666476,3941517⟩,
  ⟨3666430,3941476⟩,
  ⟨3666385,3941434⟩,
  ⟨3666340,3941393⟩,
  ⟨3666294,3941351⟩
]

theorem screenB546400Block11552_11584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11552 screenB546400Boundary11584 screenB546400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11552 screenB546400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11584_11616 : List CellEndpoint := [
  ⟨3666249,3941310⟩,
  ⟨3666204,3941268⟩,
  ⟨3666159,3941227⟩,
  ⟨3666113,3941186⟩,
  ⟨3666068,3941144⟩,
  ⟨3666023,3941103⟩,
  ⟨3665977,3941062⟩,
  ⟨3665932,3941020⟩,
  ⟨3665887,3940979⟩,
  ⟨3665841,3940937⟩,
  ⟨3665796,3940896⟩,
  ⟨3665751,3940855⟩,
  ⟨3665705,3940813⟩,
  ⟨3665660,3940772⟩,
  ⟨3665615,3940731⟩,
  ⟨3665570,3940689⟩,
  ⟨3665524,3940648⟩,
  ⟨3665479,3940606⟩,
  ⟨3665434,3940565⟩,
  ⟨3665388,3940524⟩,
  ⟨3665343,3940482⟩,
  ⟨3665298,3940441⟩,
  ⟨3665253,3940400⟩,
  ⟨3665207,3940358⟩,
  ⟨3665162,3940317⟩,
  ⟨3665117,3940276⟩,
  ⟨3665072,3940234⟩,
  ⟨3665026,3940193⟩,
  ⟨3664981,3940152⟩,
  ⟨3664936,3940110⟩,
  ⟨3664891,3940069⟩,
  ⟨3664845,3940028⟩
]

theorem screenB546400Block11584_11616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11584 screenB546400Boundary11616 screenB546400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11584 screenB546400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11616_11648 : List CellEndpoint := [
  ⟨3664800,3939987⟩,
  ⟨3664755,3939945⟩,
  ⟨3664710,3939904⟩,
  ⟨3664664,3939863⟩,
  ⟨3664619,3939821⟩,
  ⟨3664574,3939780⟩,
  ⟨3664529,3939739⟩,
  ⟨3664484,3939697⟩,
  ⟨3664438,3939656⟩,
  ⟨3664393,3939615⟩,
  ⟨3664348,3939574⟩,
  ⟨3664303,3939532⟩,
  ⟨3664257,3939491⟩,
  ⟨3664212,3939450⟩,
  ⟨3664167,3939409⟩,
  ⟨3664122,3939367⟩,
  ⟨3664077,3939326⟩,
  ⟨3664032,3939285⟩,
  ⟨3663986,3939244⟩,
  ⟨3663941,3939202⟩,
  ⟨3663896,3939161⟩,
  ⟨3663851,3939120⟩,
  ⟨3663806,3939079⟩,
  ⟨3663761,3939037⟩,
  ⟨3663715,3938996⟩,
  ⟨3663670,3938955⟩,
  ⟨3663625,3938914⟩,
  ⟨3663580,3938872⟩,
  ⟨3663535,3938831⟩,
  ⟨3663490,3938790⟩,
  ⟨3663444,3938749⟩,
  ⟨3663399,3938708⟩
]

theorem screenB546400Block11616_11648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11616 screenB546400Boundary11648 screenB546400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11616 screenB546400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11648_11680 : List CellEndpoint := [
  ⟨3663354,3938666⟩,
  ⟨3663309,3938625⟩,
  ⟨3663264,3938584⟩,
  ⟨3663219,3938543⟩,
  ⟨3663174,3938502⟩,
  ⟨3663129,3938460⟩,
  ⟨3663083,3938419⟩,
  ⟨3663038,3938378⟩,
  ⟨3662993,3938337⟩,
  ⟨3662948,3938296⟩,
  ⟨3662903,3938254⟩,
  ⟨3662858,3938213⟩,
  ⟨3662813,3938172⟩,
  ⟨3662768,3938131⟩,
  ⟨3662723,3938090⟩,
  ⟨3662678,3938049⟩,
  ⟨3662632,3938008⟩,
  ⟨3662587,3937966⟩,
  ⟨3662542,3937925⟩,
  ⟨3662497,3937884⟩,
  ⟨3662452,3937843⟩,
  ⟨3662407,3937802⟩,
  ⟨3662362,3937761⟩,
  ⟨3662317,3937720⟩,
  ⟨3662272,3937678⟩,
  ⟨3662227,3937637⟩,
  ⟨3662182,3937596⟩,
  ⟨3662137,3937555⟩,
  ⟨3662092,3937514⟩,
  ⟨3662047,3937473⟩,
  ⟨3662002,3937432⟩,
  ⟨3661957,3937391⟩
]

theorem screenB546400Block11648_11680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11648 screenB546400Boundary11680 screenB546400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11648 screenB546400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11680_11712 : List CellEndpoint := [
  ⟨3661912,3937349⟩,
  ⟨3661867,3937308⟩,
  ⟨3661822,3937267⟩,
  ⟨3661777,3937226⟩,
  ⟨3661731,3937185⟩,
  ⟨3661686,3937144⟩,
  ⟨3661641,3937103⟩,
  ⟨3661596,3937062⟩,
  ⟨3661551,3937021⟩,
  ⟨3661506,3936980⟩,
  ⟨3661461,3936939⟩,
  ⟨3661416,3936898⟩,
  ⟨3661371,3936856⟩,
  ⟨3661326,3936815⟩,
  ⟨3661282,3936774⟩,
  ⟨3661237,3936733⟩,
  ⟨3661192,3936692⟩,
  ⟨3661147,3936651⟩,
  ⟨3661102,3936610⟩,
  ⟨3661057,3936569⟩,
  ⟨3661012,3936528⟩,
  ⟨3660967,3936487⟩,
  ⟨3660922,3936446⟩,
  ⟨3660877,3936405⟩,
  ⟨3660832,3936364⟩,
  ⟨3660787,3936323⟩,
  ⟨3660742,3936282⟩,
  ⟨3660697,3936241⟩,
  ⟨3660652,3936200⟩,
  ⟨3660607,3936159⟩,
  ⟨3660562,3936118⟩,
  ⟨3660517,3936077⟩
]

theorem screenB546400Block11680_11712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11680 screenB546400Boundary11712 screenB546400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11680 screenB546400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11712_11744 : List CellEndpoint := [
  ⟨3660472,3936036⟩,
  ⟨3660427,3935995⟩,
  ⟨3660382,3935954⟩,
  ⟨3660337,3935913⟩,
  ⟨3660293,3935872⟩,
  ⟨3660248,3935831⟩,
  ⟨3660203,3935790⟩,
  ⟨3660158,3935749⟩,
  ⟨3660113,3935708⟩,
  ⟨3660068,3935667⟩,
  ⟨3660023,3935626⟩,
  ⟨3659978,3935585⟩,
  ⟨3659933,3935544⟩,
  ⟨3659888,3935503⟩,
  ⟨3659843,3935462⟩,
  ⟨3659799,3935421⟩,
  ⟨3659754,3935380⟩,
  ⟨3659709,3935339⟩,
  ⟨3659664,3935298⟩,
  ⟨3659619,3935257⟩,
  ⟨3659574,3935216⟩,
  ⟨3659529,3935175⟩,
  ⟨3659484,3935134⟩,
  ⟨3659440,3935094⟩,
  ⟨3659395,3935053⟩,
  ⟨3659350,3935012⟩,
  ⟨3659305,3934971⟩,
  ⟨3659260,3934930⟩,
  ⟨3659215,3934889⟩,
  ⟨3659170,3934848⟩,
  ⟨3659126,3934807⟩,
  ⟨3659081,3934766⟩
]

theorem screenB546400Block11712_11744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11712 screenB546400Boundary11744 screenB546400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11712 screenB546400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11744_11776 : List CellEndpoint := [
  ⟨3659036,3934725⟩,
  ⟨3658991,3934684⟩,
  ⟨3658946,3934643⟩,
  ⟨3658901,3934603⟩,
  ⟨3658856,3934562⟩,
  ⟨3658812,3934521⟩,
  ⟨3658767,3934480⟩,
  ⟨3658722,3934439⟩,
  ⟨3658677,3934398⟩,
  ⟨3658632,3934357⟩,
  ⟨3658588,3934316⟩,
  ⟨3658543,3934275⟩,
  ⟨3658498,3934235⟩,
  ⟨3658453,3934194⟩,
  ⟨3658408,3934153⟩,
  ⟨3658363,3934112⟩,
  ⟨3658319,3934071⟩,
  ⟨3658274,3934030⟩,
  ⟨3658229,3933989⟩,
  ⟨3658184,3933949⟩,
  ⟨3658140,3933908⟩,
  ⟨3658095,3933867⟩,
  ⟨3658050,3933826⟩,
  ⟨3658005,3933785⟩,
  ⟨3657960,3933744⟩,
  ⟨3657916,3933704⟩,
  ⟨3657871,3933663⟩,
  ⟨3657826,3933622⟩,
  ⟨3657781,3933581⟩,
  ⟨3657737,3933540⟩,
  ⟨3657692,3933500⟩,
  ⟨3657647,3933459⟩
]

theorem screenB546400Block11744_11776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11744 screenB546400Boundary11776 screenB546400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11744 screenB546400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11776_11808 : List CellEndpoint := [
  ⟨3657602,3933418⟩,
  ⟨3657558,3933377⟩,
  ⟨3657513,3933336⟩,
  ⟨3657468,3933296⟩,
  ⟨3657423,3933255⟩,
  ⟨3657379,3933214⟩,
  ⟨3657334,3933173⟩,
  ⟨3657289,3933132⟩,
  ⟨3657245,3933092⟩,
  ⟨3657200,3933051⟩,
  ⟨3657155,3933010⟩,
  ⟨3657110,3932969⟩,
  ⟨3657066,3932928⟩,
  ⟨3657021,3932888⟩,
  ⟨3656976,3932847⟩,
  ⟨3656932,3932806⟩,
  ⟨3656887,3932765⟩,
  ⟨3656842,3932725⟩,
  ⟨3656798,3932684⟩,
  ⟨3656753,3932643⟩,
  ⟨3656708,3932602⟩,
  ⟨3656663,3932562⟩,
  ⟨3656619,3932521⟩,
  ⟨3656574,3932480⟩,
  ⟨3656529,3932439⟩,
  ⟨3656485,3932399⟩,
  ⟨3656440,3932358⟩,
  ⟨3656395,3932317⟩,
  ⟨3656351,3932277⟩,
  ⟨3656306,3932236⟩,
  ⟨3656262,3932195⟩,
  ⟨3656217,3932154⟩
]

theorem screenB546400Block11776_11808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11776 screenB546400Boundary11808 screenB546400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11776 screenB546400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11808_11840 : List CellEndpoint := [
  ⟨3656172,3932114⟩,
  ⟨3656128,3932073⟩,
  ⟨3656083,3932032⟩,
  ⟨3656038,3931992⟩,
  ⟨3655994,3931951⟩,
  ⟨3655949,3931910⟩,
  ⟨3655904,3931870⟩,
  ⟨3655860,3931829⟩,
  ⟨3655815,3931788⟩,
  ⟨3655771,3931747⟩,
  ⟨3655726,3931707⟩,
  ⟨3655681,3931666⟩,
  ⟨3655637,3931625⟩,
  ⟨3655592,3931585⟩,
  ⟨3655548,3931544⟩,
  ⟨3655503,3931503⟩,
  ⟨3655458,3931463⟩,
  ⟨3655414,3931422⟩,
  ⟨3655369,3931382⟩,
  ⟨3655325,3931341⟩,
  ⟨3655280,3931300⟩,
  ⟨3655235,3931260⟩,
  ⟨3655191,3931219⟩,
  ⟨3655146,3931178⟩,
  ⟨3655102,3931138⟩,
  ⟨3655057,3931097⟩,
  ⟨3655013,3931056⟩,
  ⟨3654968,3931016⟩,
  ⟨3654923,3930975⟩,
  ⟨3654879,3930935⟩,
  ⟨3654834,3930894⟩,
  ⟨3654790,3930853⟩
]

theorem screenB546400Block11808_11840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11808 screenB546400Boundary11840 screenB546400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11808 screenB546400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11840_11872 : List CellEndpoint := [
  ⟨3654745,3930813⟩,
  ⟨3654701,3930772⟩,
  ⟨3654656,3930731⟩,
  ⟨3654612,3930691⟩,
  ⟨3654567,3930650⟩,
  ⟨3654523,3930610⟩,
  ⟨3654478,3930569⟩,
  ⟨3654433,3930529⟩,
  ⟨3654389,3930488⟩,
  ⟨3654344,3930447⟩,
  ⟨3654300,3930407⟩,
  ⟨3654255,3930366⟩,
  ⟨3654211,3930326⟩,
  ⟨3654166,3930285⟩,
  ⟨3654122,3930244⟩,
  ⟨3654077,3930204⟩,
  ⟨3654033,3930163⟩,
  ⟨3653988,3930123⟩,
  ⟨3653944,3930082⟩,
  ⟨3653899,3930042⟩,
  ⟨3653855,3930001⟩,
  ⟨3653810,3929961⟩,
  ⟨3653766,3929920⟩,
  ⟨3653722,3929880⟩,
  ⟨3653677,3929839⟩,
  ⟨3653633,3929798⟩,
  ⟨3653588,3929758⟩,
  ⟨3653544,3929717⟩,
  ⟨3653499,3929677⟩,
  ⟨3653455,3929636⟩,
  ⟨3653410,3929596⟩,
  ⟨3653366,3929555⟩
]

theorem screenB546400Block11840_11872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11840 screenB546400Boundary11872 screenB546400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11840 screenB546400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11872_11904 : List CellEndpoint := [
  ⟨3653321,3929515⟩,
  ⟨3653277,3929474⟩,
  ⟨3653232,3929434⟩,
  ⟨3653188,3929393⟩,
  ⟨3653144,3929353⟩,
  ⟨3653099,3929312⟩,
  ⟨3653055,3929272⟩,
  ⟨3653010,3929231⟩,
  ⟨3652966,3929191⟩,
  ⟨3652921,3929150⟩,
  ⟨3652877,3929110⟩,
  ⟨3652832,3929069⟩,
  ⟨3652788,3929029⟩,
  ⟨3652744,3928988⟩,
  ⟨3652699,3928948⟩,
  ⟨3652655,3928907⟩,
  ⟨3652610,3928867⟩,
  ⟨3652566,3928827⟩,
  ⟨3652522,3928786⟩,
  ⟨3652477,3928746⟩,
  ⟨3652433,3928705⟩,
  ⟨3652388,3928665⟩,
  ⟨3652344,3928624⟩,
  ⟨3652300,3928584⟩,
  ⟨3652255,3928543⟩,
  ⟨3652211,3928503⟩,
  ⟨3652166,3928463⟩,
  ⟨3652122,3928422⟩,
  ⟨3652078,3928382⟩,
  ⟨3652033,3928341⟩,
  ⟨3651989,3928301⟩,
  ⟨3651945,3928260⟩
]

theorem screenB546400Block11872_11904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11872 screenB546400Boundary11904 screenB546400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11872 screenB546400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11904_11936 : List CellEndpoint := [
  ⟨3651900,3928220⟩,
  ⟨3651856,3928180⟩,
  ⟨3651811,3928139⟩,
  ⟨3651767,3928099⟩,
  ⟨3651723,3928058⟩,
  ⟨3651678,3928018⟩,
  ⟨3651634,3927978⟩,
  ⟨3651590,3927937⟩,
  ⟨3651545,3927897⟩,
  ⟨3651501,3927856⟩,
  ⟨3651457,3927816⟩,
  ⟨3651412,3927776⟩,
  ⟨3651368,3927735⟩,
  ⟨3651324,3927695⟩,
  ⟨3651279,3927654⟩,
  ⟨3651235,3927614⟩,
  ⟨3651191,3927574⟩,
  ⟨3651146,3927533⟩,
  ⟨3651102,3927493⟩,
  ⟨3651058,3927453⟩,
  ⟨3651014,3927412⟩,
  ⟨3650969,3927372⟩,
  ⟨3650925,3927332⟩,
  ⟨3650881,3927291⟩,
  ⟨3650836,3927251⟩,
  ⟨3650792,3927211⟩,
  ⟨3650748,3927170⟩,
  ⟨3650704,3927130⟩,
  ⟨3650659,3927090⟩,
  ⟨3650615,3927049⟩,
  ⟨3650571,3927009⟩,
  ⟨3650526,3926969⟩
]

theorem screenB546400Block11904_11936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11904 screenB546400Boundary11936 screenB546400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11904 screenB546400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11936_11968 : List CellEndpoint := [
  ⟨3650482,3926928⟩,
  ⟨3650438,3926888⟩,
  ⟨3650394,3926848⟩,
  ⟨3650349,3926807⟩,
  ⟨3650305,3926767⟩,
  ⟨3650261,3926727⟩,
  ⟨3650217,3926686⟩,
  ⟨3650172,3926646⟩,
  ⟨3650128,3926606⟩,
  ⟨3650084,3926566⟩,
  ⟨3650040,3926525⟩,
  ⟨3649995,3926485⟩,
  ⟨3649951,3926445⟩,
  ⟨3649907,3926404⟩,
  ⟨3649863,3926364⟩,
  ⟨3649819,3926324⟩,
  ⟨3649774,3926284⟩,
  ⟨3649730,3926243⟩,
  ⟨3649686,3926203⟩,
  ⟨3649642,3926163⟩,
  ⟨3649597,3926123⟩,
  ⟨3649553,3926082⟩,
  ⟨3649509,3926042⟩,
  ⟨3649465,3926002⟩,
  ⟨3649421,3925962⟩,
  ⟨3649376,3925921⟩,
  ⟨3649332,3925881⟩,
  ⟨3649288,3925841⟩,
  ⟨3649244,3925801⟩,
  ⟨3649200,3925760⟩,
  ⟨3649156,3925720⟩,
  ⟨3649111,3925680⟩
]

theorem screenB546400Block11936_11968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11936 screenB546400Boundary11968 screenB546400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11936 screenB546400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11968_12000 : List CellEndpoint := [
  ⟨3649067,3925640⟩,
  ⟨3649023,3925599⟩,
  ⟨3648979,3925559⟩,
  ⟨3648935,3925519⟩,
  ⟨3648891,3925479⟩,
  ⟨3648846,3925439⟩,
  ⟨3648802,3925398⟩,
  ⟨3648758,3925358⟩,
  ⟨3648714,3925318⟩,
  ⟨3648670,3925278⟩,
  ⟨3648626,3925238⟩,
  ⟨3648582,3925197⟩,
  ⟨3648537,3925157⟩,
  ⟨3648493,3925117⟩,
  ⟨3648449,3925077⟩,
  ⟨3648405,3925037⟩,
  ⟨3648361,3924996⟩,
  ⟨3648317,3924956⟩,
  ⟨3648273,3924916⟩,
  ⟨3648229,3924876⟩,
  ⟨3648185,3924836⟩,
  ⟨3648140,3924796⟩,
  ⟨3648096,3924755⟩,
  ⟨3648052,3924715⟩,
  ⟨3648008,3924675⟩,
  ⟨3647964,3924635⟩,
  ⟨3647920,3924595⟩,
  ⟨3647876,3924555⟩,
  ⟨3647832,3924515⟩,
  ⟨3647788,3924474⟩,
  ⟨3647744,3924434⟩,
  ⟨3647699,3924394⟩
]

theorem screenB546400Block11968_12000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11968 screenB546400Boundary12000 screenB546400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 11968 screenB546400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12000_12032 : List CellEndpoint := [
  ⟨3647655,3924354⟩,
  ⟨3647611,3924314⟩,
  ⟨3647567,3924274⟩,
  ⟨3647523,3924234⟩,
  ⟨3647479,3924194⟩,
  ⟨3647435,3924153⟩,
  ⟨3647391,3924113⟩,
  ⟨3647347,3924073⟩,
  ⟨3647303,3924033⟩,
  ⟨3647259,3923993⟩,
  ⟨3647215,3923953⟩,
  ⟨3647171,3923913⟩,
  ⟨3647127,3923873⟩,
  ⟨3647083,3923833⟩,
  ⟨3647039,3923793⟩,
  ⟨3646995,3923753⟩,
  ⟨3646951,3923712⟩,
  ⟨3646907,3923672⟩,
  ⟨3646863,3923632⟩,
  ⟨3646819,3923592⟩,
  ⟨3646775,3923552⟩,
  ⟨3646730,3923512⟩,
  ⟨3646686,3923472⟩,
  ⟨3646642,3923432⟩,
  ⟨3646598,3923392⟩,
  ⟨3646554,3923352⟩,
  ⟨3646510,3923312⟩,
  ⟨3646466,3923272⟩,
  ⟨3646422,3923232⟩,
  ⟨3646378,3923192⟩,
  ⟨3646334,3923152⟩,
  ⟨3646290,3923112⟩
]

theorem screenB546400Block12000_12032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12000 screenB546400Boundary12032 screenB546400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12000 screenB546400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12032_12064 : List CellEndpoint := [
  ⟨3646246,3923072⟩,
  ⟨3646203,3923032⟩,
  ⟨3646159,3922991⟩,
  ⟨3646115,3922951⟩,
  ⟨3646071,3922911⟩,
  ⟨3646027,3922871⟩,
  ⟨3645983,3922831⟩,
  ⟨3645939,3922791⟩,
  ⟨3645895,3922751⟩,
  ⟨3645851,3922711⟩,
  ⟨3645807,3922671⟩,
  ⟨3645763,3922631⟩,
  ⟨3645719,3922591⟩,
  ⟨3645675,3922551⟩,
  ⟨3645631,3922511⟩,
  ⟨3645587,3922471⟩,
  ⟨3645543,3922431⟩,
  ⟨3645499,3922391⟩,
  ⟨3645455,3922351⟩,
  ⟨3645411,3922311⟩,
  ⟨3645367,3922272⟩,
  ⟨3645323,3922232⟩,
  ⟨3645279,3922192⟩,
  ⟨3645236,3922152⟩,
  ⟨3645192,3922112⟩,
  ⟨3645148,3922072⟩,
  ⟨3645104,3922032⟩,
  ⟨3645060,3921992⟩,
  ⟨3645016,3921952⟩,
  ⟨3644972,3921912⟩,
  ⟨3644928,3921872⟩,
  ⟨3644884,3921832⟩
]

theorem screenB546400Block12032_12064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12032 screenB546400Boundary12064 screenB546400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12032 screenB546400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12064_12096 : List CellEndpoint := [
  ⟨3644840,3921792⟩,
  ⟨3644796,3921752⟩,
  ⟨3644753,3921712⟩,
  ⟨3644709,3921672⟩,
  ⟨3644665,3921632⟩,
  ⟨3644621,3921592⟩,
  ⟨3644577,3921552⟩,
  ⟨3644533,3921513⟩,
  ⟨3644489,3921473⟩,
  ⟨3644445,3921433⟩,
  ⟨3644402,3921393⟩,
  ⟨3644358,3921353⟩,
  ⟨3644314,3921313⟩,
  ⟨3644270,3921273⟩,
  ⟨3644226,3921233⟩,
  ⟨3644182,3921193⟩,
  ⟨3644138,3921153⟩,
  ⟨3644095,3921114⟩,
  ⟨3644051,3921074⟩,
  ⟨3644007,3921034⟩,
  ⟨3643963,3920994⟩,
  ⟨3643919,3920954⟩,
  ⟨3643875,3920914⟩,
  ⟨3643832,3920874⟩,
  ⟨3643788,3920834⟩,
  ⟨3643744,3920795⟩,
  ⟨3643700,3920755⟩,
  ⟨3643656,3920715⟩,
  ⟨3643613,3920675⟩,
  ⟨3643569,3920635⟩,
  ⟨3643525,3920595⟩,
  ⟨3643481,3920555⟩
]

theorem screenB546400Block12064_12096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12064 screenB546400Boundary12096 screenB546400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12064 screenB546400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12096_12128 : List CellEndpoint := [
  ⟨3643437,3920516⟩,
  ⟨3643394,3920476⟩,
  ⟨3643350,3920436⟩,
  ⟨3643306,3920396⟩,
  ⟨3643262,3920356⟩,
  ⟨3643218,3920316⟩,
  ⟨3643175,3920277⟩,
  ⟨3643131,3920237⟩,
  ⟨3643087,3920197⟩,
  ⟨3643043,3920157⟩,
  ⟨3642999,3920117⟩,
  ⟨3642956,3920077⟩,
  ⟨3642912,3920038⟩,
  ⟨3642868,3919998⟩,
  ⟨3642824,3919958⟩,
  ⟨3642781,3919918⟩,
  ⟨3642737,3919878⟩,
  ⟨3642693,3919839⟩,
  ⟨3642649,3919799⟩,
  ⟨3642606,3919759⟩,
  ⟨3642562,3919719⟩,
  ⟨3642518,3919680⟩,
  ⟨3642474,3919640⟩,
  ⟨3642431,3919600⟩,
  ⟨3642387,3919560⟩,
  ⟨3642343,3919520⟩,
  ⟨3642300,3919481⟩,
  ⟨3642256,3919441⟩,
  ⟨3642212,3919401⟩,
  ⟨3642168,3919361⟩,
  ⟨3642125,3919322⟩,
  ⟨3642081,3919282⟩
]

theorem screenB546400Block12096_12128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12096 screenB546400Boundary12128 screenB546400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12096 screenB546400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12128_12160 : List CellEndpoint := [
  ⟨3642037,3919242⟩,
  ⟨3641994,3919202⟩,
  ⟨3641950,3919163⟩,
  ⟨3641906,3919123⟩,
  ⟨3641863,3919083⟩,
  ⟨3641819,3919043⟩,
  ⟨3641775,3919004⟩,
  ⟨3641731,3918964⟩,
  ⟨3641688,3918924⟩,
  ⟨3641644,3918884⟩,
  ⟨3641600,3918845⟩,
  ⟨3641557,3918805⟩,
  ⟨3641513,3918765⟩,
  ⟨3641469,3918726⟩,
  ⟨3641426,3918686⟩,
  ⟨3641382,3918646⟩,
  ⟨3641338,3918606⟩,
  ⟨3641295,3918567⟩,
  ⟨3641251,3918527⟩,
  ⟨3641207,3918487⟩,
  ⟨3641164,3918448⟩,
  ⟨3641120,3918408⟩,
  ⟨3641076,3918368⟩,
  ⟨3641033,3918329⟩,
  ⟨3640989,3918289⟩,
  ⟨3640946,3918249⟩,
  ⟨3640902,3918210⟩,
  ⟨3640858,3918170⟩,
  ⟨3640815,3918130⟩,
  ⟨3640771,3918091⟩,
  ⟨3640727,3918051⟩,
  ⟨3640684,3918011⟩
]

theorem screenB546400Block12128_12160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12128 screenB546400Boundary12160 screenB546400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12128 screenB546400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12160_12192 : List CellEndpoint := [
  ⟨3640640,3917972⟩,
  ⟨3640597,3917932⟩,
  ⟨3640553,3917892⟩,
  ⟨3640509,3917853⟩,
  ⟨3640466,3917813⟩,
  ⟨3640422,3917773⟩,
  ⟨3640378,3917734⟩,
  ⟨3640335,3917694⟩,
  ⟨3640291,3917654⟩,
  ⟨3640248,3917615⟩,
  ⟨3640204,3917575⟩,
  ⟨3640161,3917536⟩,
  ⟨3640117,3917496⟩,
  ⟨3640073,3917456⟩,
  ⟨3640030,3917417⟩,
  ⟨3639986,3917377⟩,
  ⟨3639943,3917337⟩,
  ⟨3639899,3917298⟩,
  ⟨3639855,3917258⟩,
  ⟨3639812,3917219⟩,
  ⟨3639768,3917179⟩,
  ⟨3639725,3917139⟩,
  ⟨3639681,3917100⟩,
  ⟨3639638,3917060⟩,
  ⟨3639594,3917021⟩,
  ⟨3639551,3916981⟩,
  ⟨3639507,3916942⟩,
  ⟨3639464,3916902⟩,
  ⟨3639420,3916862⟩,
  ⟨3639376,3916823⟩,
  ⟨3639333,3916783⟩,
  ⟨3639289,3916744⟩
]

theorem screenB546400Block12160_12192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12160 screenB546400Boundary12192 screenB546400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12160 screenB546400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12192_12224 : List CellEndpoint := [
  ⟨3639246,3916704⟩,
  ⟨3639202,3916665⟩,
  ⟨3639159,3916625⟩,
  ⟨3639115,3916585⟩,
  ⟨3639072,3916546⟩,
  ⟨3639028,3916506⟩,
  ⟨3638985,3916467⟩,
  ⟨3638941,3916427⟩,
  ⟨3638898,3916388⟩,
  ⟨3638854,3916348⟩,
  ⟨3638811,3916309⟩,
  ⟨3638767,3916269⟩,
  ⟨3638724,3916230⟩,
  ⟨3638680,3916190⟩,
  ⟨3638637,3916150⟩,
  ⟨3638593,3916111⟩,
  ⟨3638550,3916071⟩,
  ⟨3638506,3916032⟩,
  ⟨3638463,3915992⟩,
  ⟨3638419,3915953⟩,
  ⟨3638376,3915913⟩,
  ⟨3638332,3915874⟩,
  ⟨3638289,3915834⟩,
  ⟨3638246,3915795⟩,
  ⟨3638202,3915755⟩,
  ⟨3638159,3915716⟩,
  ⟨3638115,3915676⟩,
  ⟨3638072,3915637⟩,
  ⟨3638028,3915597⟩,
  ⟨3637985,3915558⟩,
  ⟨3637941,3915518⟩,
  ⟨3637898,3915479⟩
]

theorem screenB546400Block12192_12224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12192 screenB546400Boundary12224 screenB546400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12192 screenB546400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12224_12256 : List CellEndpoint := [
  ⟨3637854,3915440⟩,
  ⟨3637811,3915400⟩,
  ⟨3637768,3915361⟩,
  ⟨3637724,3915321⟩,
  ⟨3637681,3915282⟩,
  ⟨3637637,3915242⟩,
  ⟨3637594,3915203⟩,
  ⟨3637551,3915163⟩,
  ⟨3637507,3915124⟩,
  ⟨3637464,3915084⟩,
  ⟨3637420,3915045⟩,
  ⟨3637377,3915005⟩,
  ⟨3637333,3914966⟩,
  ⟨3637290,3914927⟩,
  ⟨3637247,3914887⟩,
  ⟨3637203,3914848⟩,
  ⟨3637160,3914808⟩,
  ⟨3637116,3914769⟩,
  ⟨3637073,3914729⟩,
  ⟨3637030,3914690⟩,
  ⟨3636986,3914651⟩,
  ⟨3636943,3914611⟩,
  ⟨3636900,3914572⟩,
  ⟨3636856,3914532⟩,
  ⟨3636813,3914493⟩,
  ⟨3636769,3914454⟩,
  ⟨3636726,3914414⟩,
  ⟨3636683,3914375⟩,
  ⟨3636639,3914335⟩,
  ⟨3636596,3914296⟩,
  ⟨3636553,3914257⟩,
  ⟨3636509,3914217⟩
]

theorem screenB546400Block12224_12256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12224 screenB546400Boundary12256 screenB546400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12224 screenB546400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12256_12288 : List CellEndpoint := [
  ⟨3636466,3914178⟩,
  ⟨3636423,3914139⟩,
  ⟨3636379,3914099⟩,
  ⟨3636336,3914060⟩,
  ⟨3636293,3914020⟩,
  ⟨3636249,3913981⟩,
  ⟨3636206,3913942⟩,
  ⟨3636163,3913902⟩,
  ⟨3636119,3913863⟩,
  ⟨3636076,3913824⟩,
  ⟨3636033,3913784⟩,
  ⟨3635989,3913745⟩,
  ⟨3635946,3913706⟩,
  ⟨3635903,3913666⟩,
  ⟨3635859,3913627⟩,
  ⟨3635816,3913587⟩,
  ⟨3635773,3913548⟩,
  ⟨3635730,3913509⟩,
  ⟨3635686,3913470⟩,
  ⟨3635643,3913430⟩,
  ⟨3635600,3913391⟩,
  ⟨3635556,3913352⟩,
  ⟨3635513,3913312⟩,
  ⟨3635470,3913273⟩,
  ⟨3635427,3913234⟩,
  ⟨3635383,3913194⟩,
  ⟨3635340,3913155⟩,
  ⟨3635297,3913116⟩,
  ⟨3635253,3913076⟩,
  ⟨3635210,3913037⟩,
  ⟨3635167,3912998⟩,
  ⟨3635124,3912958⟩
]

theorem screenB546400Block12256_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12256 screenB546400Boundary12288 screenB546400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12256 screenB546400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows11264_11328 : List CellEndpoint := screenB546400Rows11264_11296++screenB546400Rows11296_11328
theorem screenB546400Block11264_11328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary11328 screenB546400Rows11264_11328 :=
  screenB546400Block11264_11296.append screenB546400Block11296_11328

def screenB546400Rows11328_11392 : List CellEndpoint := screenB546400Rows11328_11360++screenB546400Rows11360_11392
theorem screenB546400Block11328_11392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11328 screenB546400Boundary11392 screenB546400Rows11328_11392 :=
  screenB546400Block11328_11360.append screenB546400Block11360_11392

def screenB546400Rows11264_11392 : List CellEndpoint := screenB546400Rows11264_11328++screenB546400Rows11328_11392
theorem screenB546400Block11264_11392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary11392 screenB546400Rows11264_11392 :=
  screenB546400Block11264_11328.append screenB546400Block11328_11392

def screenB546400Rows11392_11456 : List CellEndpoint := screenB546400Rows11392_11424++screenB546400Rows11424_11456
theorem screenB546400Block11392_11456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11392 screenB546400Boundary11456 screenB546400Rows11392_11456 :=
  screenB546400Block11392_11424.append screenB546400Block11424_11456

def screenB546400Rows11456_11520 : List CellEndpoint := screenB546400Rows11456_11488++screenB546400Rows11488_11520
theorem screenB546400Block11456_11520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11456 screenB546400Boundary11520 screenB546400Rows11456_11520 :=
  screenB546400Block11456_11488.append screenB546400Block11488_11520

def screenB546400Rows11392_11520 : List CellEndpoint := screenB546400Rows11392_11456++screenB546400Rows11456_11520
theorem screenB546400Block11392_11520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11392 screenB546400Boundary11520 screenB546400Rows11392_11520 :=
  screenB546400Block11392_11456.append screenB546400Block11456_11520

def screenB546400Rows11264_11520 : List CellEndpoint := screenB546400Rows11264_11392++screenB546400Rows11392_11520
theorem screenB546400Block11264_11520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary11520 screenB546400Rows11264_11520 :=
  screenB546400Block11264_11392.append screenB546400Block11392_11520

def screenB546400Rows11520_11584 : List CellEndpoint := screenB546400Rows11520_11552++screenB546400Rows11552_11584
theorem screenB546400Block11520_11584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11520 screenB546400Boundary11584 screenB546400Rows11520_11584 :=
  screenB546400Block11520_11552.append screenB546400Block11552_11584

def screenB546400Rows11584_11648 : List CellEndpoint := screenB546400Rows11584_11616++screenB546400Rows11616_11648
theorem screenB546400Block11584_11648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11584 screenB546400Boundary11648 screenB546400Rows11584_11648 :=
  screenB546400Block11584_11616.append screenB546400Block11616_11648

def screenB546400Rows11520_11648 : List CellEndpoint := screenB546400Rows11520_11584++screenB546400Rows11584_11648
theorem screenB546400Block11520_11648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11520 screenB546400Boundary11648 screenB546400Rows11520_11648 :=
  screenB546400Block11520_11584.append screenB546400Block11584_11648

def screenB546400Rows11648_11712 : List CellEndpoint := screenB546400Rows11648_11680++screenB546400Rows11680_11712
theorem screenB546400Block11648_11712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11648 screenB546400Boundary11712 screenB546400Rows11648_11712 :=
  screenB546400Block11648_11680.append screenB546400Block11680_11712

def screenB546400Rows11712_11776 : List CellEndpoint := screenB546400Rows11712_11744++screenB546400Rows11744_11776
theorem screenB546400Block11712_11776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11712 screenB546400Boundary11776 screenB546400Rows11712_11776 :=
  screenB546400Block11712_11744.append screenB546400Block11744_11776

def screenB546400Rows11648_11776 : List CellEndpoint := screenB546400Rows11648_11712++screenB546400Rows11712_11776
theorem screenB546400Block11648_11776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11648 screenB546400Boundary11776 screenB546400Rows11648_11776 :=
  screenB546400Block11648_11712.append screenB546400Block11712_11776

def screenB546400Rows11520_11776 : List CellEndpoint := screenB546400Rows11520_11648++screenB546400Rows11648_11776
theorem screenB546400Block11520_11776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11520 screenB546400Boundary11776 screenB546400Rows11520_11776 :=
  screenB546400Block11520_11648.append screenB546400Block11648_11776

def screenB546400Rows11264_11776 : List CellEndpoint := screenB546400Rows11264_11520++screenB546400Rows11520_11776
theorem screenB546400Block11264_11776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary11776 screenB546400Rows11264_11776 :=
  screenB546400Block11264_11520.append screenB546400Block11520_11776

def screenB546400Rows11776_11840 : List CellEndpoint := screenB546400Rows11776_11808++screenB546400Rows11808_11840
theorem screenB546400Block11776_11840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11776 screenB546400Boundary11840 screenB546400Rows11776_11840 :=
  screenB546400Block11776_11808.append screenB546400Block11808_11840

def screenB546400Rows11840_11904 : List CellEndpoint := screenB546400Rows11840_11872++screenB546400Rows11872_11904
theorem screenB546400Block11840_11904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11840 screenB546400Boundary11904 screenB546400Rows11840_11904 :=
  screenB546400Block11840_11872.append screenB546400Block11872_11904

def screenB546400Rows11776_11904 : List CellEndpoint := screenB546400Rows11776_11840++screenB546400Rows11840_11904
theorem screenB546400Block11776_11904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11776 screenB546400Boundary11904 screenB546400Rows11776_11904 :=
  screenB546400Block11776_11840.append screenB546400Block11840_11904

def screenB546400Rows11904_11968 : List CellEndpoint := screenB546400Rows11904_11936++screenB546400Rows11936_11968
theorem screenB546400Block11904_11968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11904 screenB546400Boundary11968 screenB546400Rows11904_11968 :=
  screenB546400Block11904_11936.append screenB546400Block11936_11968

def screenB546400Rows11968_12032 : List CellEndpoint := screenB546400Rows11968_12000++screenB546400Rows12000_12032
theorem screenB546400Block11968_12032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11968 screenB546400Boundary12032 screenB546400Rows11968_12032 :=
  screenB546400Block11968_12000.append screenB546400Block12000_12032

def screenB546400Rows11904_12032 : List CellEndpoint := screenB546400Rows11904_11968++screenB546400Rows11968_12032
theorem screenB546400Block11904_12032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11904 screenB546400Boundary12032 screenB546400Rows11904_12032 :=
  screenB546400Block11904_11968.append screenB546400Block11968_12032

def screenB546400Rows11776_12032 : List CellEndpoint := screenB546400Rows11776_11904++screenB546400Rows11904_12032
theorem screenB546400Block11776_12032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11776 screenB546400Boundary12032 screenB546400Rows11776_12032 :=
  screenB546400Block11776_11904.append screenB546400Block11904_12032

def screenB546400Rows12032_12096 : List CellEndpoint := screenB546400Rows12032_12064++screenB546400Rows12064_12096
theorem screenB546400Block12032_12096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12032 screenB546400Boundary12096 screenB546400Rows12032_12096 :=
  screenB546400Block12032_12064.append screenB546400Block12064_12096

def screenB546400Rows12096_12160 : List CellEndpoint := screenB546400Rows12096_12128++screenB546400Rows12128_12160
theorem screenB546400Block12096_12160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12096 screenB546400Boundary12160 screenB546400Rows12096_12160 :=
  screenB546400Block12096_12128.append screenB546400Block12128_12160

def screenB546400Rows12032_12160 : List CellEndpoint := screenB546400Rows12032_12096++screenB546400Rows12096_12160
theorem screenB546400Block12032_12160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12032 screenB546400Boundary12160 screenB546400Rows12032_12160 :=
  screenB546400Block12032_12096.append screenB546400Block12096_12160

def screenB546400Rows12160_12224 : List CellEndpoint := screenB546400Rows12160_12192++screenB546400Rows12192_12224
theorem screenB546400Block12160_12224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12160 screenB546400Boundary12224 screenB546400Rows12160_12224 :=
  screenB546400Block12160_12192.append screenB546400Block12192_12224

def screenB546400Rows12224_12288 : List CellEndpoint := screenB546400Rows12224_12256++screenB546400Rows12256_12288
theorem screenB546400Block12224_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12224 screenB546400Boundary12288 screenB546400Rows12224_12288 :=
  screenB546400Block12224_12256.append screenB546400Block12256_12288

def screenB546400Rows12160_12288 : List CellEndpoint := screenB546400Rows12160_12224++screenB546400Rows12224_12288
theorem screenB546400Block12160_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12160 screenB546400Boundary12288 screenB546400Rows12160_12288 :=
  screenB546400Block12160_12224.append screenB546400Block12224_12288

def screenB546400Rows12032_12288 : List CellEndpoint := screenB546400Rows12032_12160++screenB546400Rows12160_12288
theorem screenB546400Block12032_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12032 screenB546400Boundary12288 screenB546400Rows12032_12288 :=
  screenB546400Block12032_12160.append screenB546400Block12160_12288

def screenB546400Rows11776_12288 : List CellEndpoint := screenB546400Rows11776_12032++screenB546400Rows12032_12288
theorem screenB546400Block11776_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11776 screenB546400Boundary12288 screenB546400Rows11776_12288 :=
  screenB546400Block11776_12032.append screenB546400Block12032_12288

def screenB546400Rows11264_12288 : List CellEndpoint := screenB546400Rows11264_11776++screenB546400Rows11776_12288
theorem screenB546400Block11264_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary11264 screenB546400Boundary12288 screenB546400Rows11264_12288 :=
  screenB546400Block11264_11776.append screenB546400Block11776_12288

end V8.RealModel.ScreenGrid
