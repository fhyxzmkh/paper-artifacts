import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows04096_04128 : List CellEndpoint := [
  ⟨4139174,4384735⟩,
  ⟨4139062,4384629⟩,
  ⟨4138950,4384523⟩,
  ⟨4138838,4384416⟩,
  ⟨4138727,4384310⟩,
  ⟨4138615,4384204⟩,
  ⟨4138503,4384098⟩,
  ⟨4138391,4383992⟩,
  ⟨4138279,4383885⟩,
  ⟨4138167,4383779⟩,
  ⟨4138056,4383673⟩,
  ⟨4137944,4383567⟩,
  ⟨4137832,4383461⟩,
  ⟨4137720,4383355⟩,
  ⟨4137609,4383249⟩,
  ⟨4137497,4383143⟩,
  ⟨4137385,4383037⟩,
  ⟨4137274,4382931⟩,
  ⟨4137162,4382826⟩,
  ⟨4137051,4382720⟩,
  ⟨4136939,4382614⟩,
  ⟨4136828,4382508⟩,
  ⟨4136716,4382402⟩,
  ⟨4136605,4382296⟩,
  ⟨4136493,4382191⟩,
  ⟨4136382,4382085⟩,
  ⟨4136271,4381979⟩,
  ⟨4136159,4381874⟩,
  ⟨4136048,4381768⟩,
  ⟨4135937,4381662⟩,
  ⟨4135825,4381557⟩,
  ⟨4135714,4381451⟩
]

theorem screenA482200Block04096_04128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary04128 screenA482200Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4096 screenA482200Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04128_04160 : List CellEndpoint := [
  ⟨4135603,4381346⟩,
  ⟨4135492,4381240⟩,
  ⟨4135380,4381135⟩,
  ⟨4135269,4381029⟩,
  ⟨4135158,4380924⟩,
  ⟨4135047,4380818⟩,
  ⟨4134936,4380713⟩,
  ⟨4134825,4380607⟩,
  ⟨4134714,4380502⟩,
  ⟨4134603,4380397⟩,
  ⟨4134492,4380291⟩,
  ⟨4134381,4380186⟩,
  ⟨4134270,4380081⟩,
  ⟨4134159,4379975⟩,
  ⟨4134048,4379870⟩,
  ⟨4133937,4379765⟩,
  ⟨4133826,4379660⟩,
  ⟨4133715,4379555⟩,
  ⟨4133605,4379450⟩,
  ⟨4133494,4379344⟩,
  ⟨4133383,4379239⟩,
  ⟨4133272,4379134⟩,
  ⟨4133162,4379029⟩,
  ⟨4133051,4378924⟩,
  ⟨4132940,4378819⟩,
  ⟨4132830,4378714⟩,
  ⟨4132719,4378609⟩,
  ⟨4132609,4378504⟩,
  ⟨4132498,4378399⟩,
  ⟨4132387,4378294⟩,
  ⟨4132277,4378190⟩,
  ⟨4132166,4378085⟩
]

theorem screenA482200Block04128_04160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04128 screenA482200Boundary04160 screenA482200Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4128 screenA482200Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04160_04192 : List CellEndpoint := [
  ⟨4132056,4377980⟩,
  ⟨4131946,4377875⟩,
  ⟨4131835,4377770⟩,
  ⟨4131725,4377666⟩,
  ⟨4131614,4377561⟩,
  ⟨4131504,4377456⟩,
  ⟨4131394,4377352⟩,
  ⟨4131283,4377247⟩,
  ⟨4131173,4377142⟩,
  ⟨4131063,4377038⟩,
  ⟨4130953,4376933⟩,
  ⟨4130842,4376828⟩,
  ⟨4130732,4376724⟩,
  ⟨4130622,4376619⟩,
  ⟨4130512,4376515⟩,
  ⟨4130402,4376410⟩,
  ⟨4130292,4376306⟩,
  ⟨4130182,4376202⟩,
  ⟨4130072,4376097⟩,
  ⟨4129962,4375993⟩,
  ⟨4129852,4375888⟩,
  ⟨4129742,4375784⟩,
  ⟨4129632,4375680⟩,
  ⟨4129522,4375575⟩,
  ⟨4129412,4375471⟩,
  ⟨4129302,4375367⟩,
  ⟨4129192,4375263⟩,
  ⟨4129082,4375158⟩,
  ⟨4128973,4375054⟩,
  ⟨4128863,4374950⟩,
  ⟨4128753,4374846⟩,
  ⟨4128643,4374742⟩
]

theorem screenA482200Block04160_04192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04160 screenA482200Boundary04192 screenA482200Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4160 screenA482200Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04192_04224 : List CellEndpoint := [
  ⟨4128534,4374638⟩,
  ⟨4128424,4374534⟩,
  ⟨4128314,4374430⟩,
  ⟨4128205,4374326⟩,
  ⟨4128095,4374222⟩,
  ⟨4127985,4374118⟩,
  ⟨4127876,4374014⟩,
  ⟨4127766,4373910⟩,
  ⟨4127657,4373806⟩,
  ⟨4127547,4373702⟩,
  ⟨4127438,4373598⟩,
  ⟨4127328,4373494⟩,
  ⟨4127219,4373390⟩,
  ⟨4127110,4373287⟩,
  ⟨4127000,4373183⟩,
  ⟨4126891,4373079⟩,
  ⟨4126781,4372975⟩,
  ⟨4126672,4372872⟩,
  ⟨4126563,4372768⟩,
  ⟨4126454,4372664⟩,
  ⟨4126344,4372561⟩,
  ⟨4126235,4372457⟩,
  ⟨4126126,4372353⟩,
  ⟨4126017,4372250⟩,
  ⟨4125908,4372146⟩,
  ⟨4125798,4372043⟩,
  ⟨4125689,4371939⟩,
  ⟨4125580,4371836⟩,
  ⟨4125471,4371732⟩,
  ⟨4125362,4371629⟩,
  ⟨4125253,4371525⟩,
  ⟨4125144,4371422⟩
]

theorem screenA482200Block04192_04224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04192 screenA482200Boundary04224 screenA482200Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4192 screenA482200Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04224_04256 : List CellEndpoint := [
  ⟨4125035,4371319⟩,
  ⟨4124926,4371215⟩,
  ⟨4124817,4371112⟩,
  ⟨4124709,4371009⟩,
  ⟨4124600,4370905⟩,
  ⟨4124491,4370802⟩,
  ⟨4124382,4370699⟩,
  ⟨4124273,4370596⟩,
  ⟨4124164,4370492⟩,
  ⟨4124056,4370389⟩,
  ⟨4123947,4370286⟩,
  ⟨4123838,4370183⟩,
  ⟨4123730,4370080⟩,
  ⟨4123621,4369977⟩,
  ⟨4123512,4369874⟩,
  ⟨4123404,4369771⟩,
  ⟨4123295,4369668⟩,
  ⟨4123186,4369565⟩,
  ⟨4123078,4369462⟩,
  ⟨4122969,4369359⟩,
  ⟨4122861,4369256⟩,
  ⟨4122752,4369153⟩,
  ⟨4122644,4369050⟩,
  ⟨4122536,4368947⟩,
  ⟨4122427,4368844⟩,
  ⟨4122319,4368742⟩,
  ⟨4122210,4368639⟩,
  ⟨4122102,4368536⟩,
  ⟨4121994,4368433⟩,
  ⟨4121885,4368330⟩,
  ⟨4121777,4368228⟩,
  ⟨4121669,4368125⟩
]

theorem screenA482200Block04224_04256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04224 screenA482200Boundary04256 screenA482200Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4224 screenA482200Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04256_04288 : List CellEndpoint := [
  ⟨4121561,4368022⟩,
  ⟨4121452,4367920⟩,
  ⟨4121344,4367817⟩,
  ⟨4121236,4367714⟩,
  ⟨4121128,4367612⟩,
  ⟨4121020,4367509⟩,
  ⟨4120912,4367407⟩,
  ⟨4120804,4367304⟩,
  ⟨4120696,4367202⟩,
  ⟨4120588,4367099⟩,
  ⟨4120480,4366997⟩,
  ⟨4120372,4366894⟩,
  ⟨4120264,4366792⟩,
  ⟨4120156,4366690⟩,
  ⟨4120048,4366587⟩,
  ⟨4119940,4366485⟩,
  ⟨4119832,4366383⟩,
  ⟨4119724,4366280⟩,
  ⟨4119617,4366178⟩,
  ⟨4119509,4366076⟩,
  ⟨4119401,4365974⟩,
  ⟨4119293,4365871⟩,
  ⟨4119186,4365769⟩,
  ⟨4119078,4365667⟩,
  ⟨4118970,4365565⟩,
  ⟨4118862,4365463⟩,
  ⟨4118755,4365361⟩,
  ⟨4118647,4365259⟩,
  ⟨4118540,4365157⟩,
  ⟨4118432,4365054⟩,
  ⟨4118325,4364952⟩,
  ⟨4118217,4364850⟩
]

theorem screenA482200Block04256_04288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04256 screenA482200Boundary04288 screenA482200Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4256 screenA482200Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04288_04320 : List CellEndpoint := [
  ⟨4118110,4364748⟩,
  ⟨4118002,4364647⟩,
  ⟨4117895,4364545⟩,
  ⟨4117787,4364443⟩,
  ⟨4117680,4364341⟩,
  ⟨4117572,4364239⟩,
  ⟨4117465,4364137⟩,
  ⟨4117358,4364035⟩,
  ⟨4117250,4363933⟩,
  ⟨4117143,4363832⟩,
  ⟨4117036,4363730⟩,
  ⟨4116929,4363628⟩,
  ⟨4116821,4363526⟩,
  ⟨4116714,4363425⟩,
  ⟨4116607,4363323⟩,
  ⟨4116500,4363221⟩,
  ⟨4116393,4363120⟩,
  ⟨4116285,4363018⟩,
  ⟨4116178,4362917⟩,
  ⟨4116071,4362815⟩,
  ⟨4115964,4362714⟩,
  ⟨4115857,4362612⟩,
  ⟨4115750,4362511⟩,
  ⟨4115643,4362409⟩,
  ⟨4115536,4362308⟩,
  ⟨4115429,4362206⟩,
  ⟨4115322,4362105⟩,
  ⟨4115216,4362003⟩,
  ⟨4115109,4361902⟩,
  ⟨4115002,4361801⟩,
  ⟨4114895,4361699⟩,
  ⟨4114788,4361598⟩
]

theorem screenA482200Block04288_04320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04288 screenA482200Boundary04320 screenA482200Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4288 screenA482200Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04320_04352 : List CellEndpoint := [
  ⟨4114681,4361497⟩,
  ⟨4114575,4361395⟩,
  ⟨4114468,4361294⟩,
  ⟨4114361,4361193⟩,
  ⟨4114254,4361092⟩,
  ⟨4114148,4360991⟩,
  ⟨4114041,4360889⟩,
  ⟨4113935,4360788⟩,
  ⟨4113828,4360687⟩,
  ⟨4113721,4360586⟩,
  ⟨4113615,4360485⟩,
  ⟨4113508,4360384⟩,
  ⟨4113402,4360283⟩,
  ⟨4113295,4360182⟩,
  ⟨4113189,4360081⟩,
  ⟨4113082,4359980⟩,
  ⟨4112976,4359879⟩,
  ⟨4112869,4359778⟩,
  ⟨4112763,4359677⟩,
  ⟨4112657,4359576⟩,
  ⟨4112550,4359475⟩,
  ⟨4112444,4359375⟩,
  ⟨4112338,4359274⟩,
  ⟨4112231,4359173⟩,
  ⟨4112125,4359072⟩,
  ⟨4112019,4358971⟩,
  ⟨4111913,4358871⟩,
  ⟨4111807,4358770⟩,
  ⟨4111700,4358669⟩,
  ⟨4111594,4358569⟩,
  ⟨4111488,4358468⟩,
  ⟨4111382,4358367⟩
]

theorem screenA482200Block04320_04352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04320 screenA482200Boundary04352 screenA482200Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4320 screenA482200Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04352_04384 : List CellEndpoint := [
  ⟨4111276,4358267⟩,
  ⟨4111170,4358166⟩,
  ⟨4111064,4358066⟩,
  ⟨4110958,4357965⟩,
  ⟨4110852,4357865⟩,
  ⟨4110746,4357764⟩,
  ⟨4110640,4357664⟩,
  ⟨4110534,4357563⟩,
  ⟨4110428,4357463⟩,
  ⟨4110322,4357362⟩,
  ⟨4110216,4357262⟩,
  ⟨4110111,4357161⟩,
  ⟨4110005,4357061⟩,
  ⟨4109899,4356961⟩,
  ⟨4109793,4356860⟩,
  ⟨4109687,4356760⟩,
  ⟨4109582,4356660⟩,
  ⟨4109476,4356560⟩,
  ⟨4109370,4356459⟩,
  ⟨4109265,4356359⟩,
  ⟨4109159,4356259⟩,
  ⟨4109053,4356159⟩,
  ⟨4108948,4356059⟩,
  ⟨4108842,4355959⟩,
  ⟨4108737,4355858⟩,
  ⟨4108631,4355758⟩,
  ⟨4108526,4355658⟩,
  ⟨4108420,4355558⟩,
  ⟨4108315,4355458⟩,
  ⟨4108209,4355358⟩,
  ⟨4108104,4355258⟩,
  ⟨4107998,4355158⟩
]

theorem screenA482200Block04352_04384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04352 screenA482200Boundary04384 screenA482200Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4352 screenA482200Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04384_04416 : List CellEndpoint := [
  ⟨4107893,4355058⟩,
  ⟨4107788,4354958⟩,
  ⟨4107682,4354858⟩,
  ⟨4107577,4354759⟩,
  ⟨4107472,4354659⟩,
  ⟨4107366,4354559⟩,
  ⟨4107261,4354459⟩,
  ⟨4107156,4354359⟩,
  ⟨4107051,4354259⟩,
  ⟨4106946,4354160⟩,
  ⟨4106840,4354060⟩,
  ⟨4106735,4353960⟩,
  ⟨4106630,4353861⟩,
  ⟨4106525,4353761⟩,
  ⟨4106420,4353661⟩,
  ⟨4106315,4353562⟩,
  ⟨4106210,4353462⟩,
  ⟨4106105,4353362⟩,
  ⟨4106000,4353263⟩,
  ⟨4105895,4353163⟩,
  ⟨4105790,4353064⟩,
  ⟨4105685,4352964⟩,
  ⟨4105580,4352865⟩,
  ⟨4105475,4352765⟩,
  ⟨4105370,4352666⟩,
  ⟨4105265,4352566⟩,
  ⟨4105161,4352467⟩,
  ⟨4105056,4352368⟩,
  ⟨4104951,4352268⟩,
  ⟨4104846,4352169⟩,
  ⟨4104741,4352070⟩,
  ⟨4104637,4351970⟩
]

theorem screenA482200Block04384_04416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04384 screenA482200Boundary04416 screenA482200Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4384 screenA482200Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04416_04448 : List CellEndpoint := [
  ⟨4104532,4351871⟩,
  ⟨4104427,4351772⟩,
  ⟨4104323,4351673⟩,
  ⟨4104218,4351573⟩,
  ⟨4104113,4351474⟩,
  ⟨4104009,4351375⟩,
  ⟨4103904,4351276⟩,
  ⟨4103800,4351177⟩,
  ⟨4103695,4351077⟩,
  ⟨4103591,4350978⟩,
  ⟨4103486,4350879⟩,
  ⟨4103382,4350780⟩,
  ⟨4103277,4350681⟩,
  ⟨4103173,4350582⟩,
  ⟨4103069,4350483⟩,
  ⟨4102964,4350384⟩,
  ⟨4102860,4350285⟩,
  ⟨4102755,4350186⟩,
  ⟨4102651,4350087⟩,
  ⟨4102547,4349988⟩,
  ⟨4102443,4349890⟩,
  ⟨4102338,4349791⟩,
  ⟨4102234,4349692⟩,
  ⟨4102130,4349593⟩,
  ⟨4102026,4349494⟩,
  ⟨4101922,4349396⟩,
  ⟨4101817,4349297⟩,
  ⟨4101713,4349198⟩,
  ⟨4101609,4349099⟩,
  ⟨4101505,4349001⟩,
  ⟨4101401,4348902⟩,
  ⟨4101297,4348803⟩
]

theorem screenA482200Block04416_04448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04416 screenA482200Boundary04448 screenA482200Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4416 screenA482200Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04448_04480 : List CellEndpoint := [
  ⟨4101193,4348705⟩,
  ⟨4101089,4348606⟩,
  ⟨4100985,4348507⟩,
  ⟨4100881,4348409⟩,
  ⟨4100777,4348310⟩,
  ⟨4100673,4348212⟩,
  ⟨4100569,4348113⟩,
  ⟨4100465,4348015⟩,
  ⟨4100362,4347916⟩,
  ⟨4100258,4347818⟩,
  ⟨4100154,4347719⟩,
  ⟨4100050,4347621⟩,
  ⟨4099946,4347523⟩,
  ⟨4099843,4347424⟩,
  ⟨4099739,4347326⟩,
  ⟨4099635,4347228⟩,
  ⟨4099531,4347129⟩,
  ⟨4099428,4347031⟩,
  ⟨4099324,4346933⟩,
  ⟨4099221,4346834⟩,
  ⟨4099117,4346736⟩,
  ⟨4099013,4346638⟩,
  ⟨4098910,4346540⟩,
  ⟨4098806,4346442⟩,
  ⟨4098703,4346343⟩,
  ⟨4098599,4346245⟩,
  ⟨4098496,4346147⟩,
  ⟨4098392,4346049⟩,
  ⟨4098289,4345951⟩,
  ⟨4098185,4345853⟩,
  ⟨4098082,4345755⟩,
  ⟨4097979,4345657⟩
]

theorem screenA482200Block04448_04480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04448 screenA482200Boundary04480 screenA482200Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4448 screenA482200Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04480_04512 : List CellEndpoint := [
  ⟨4097875,4345559⟩,
  ⟨4097772,4345461⟩,
  ⟨4097669,4345363⟩,
  ⟨4097565,4345265⟩,
  ⟨4097462,4345167⟩,
  ⟨4097359,4345069⟩,
  ⟨4097256,4344971⟩,
  ⟨4097152,4344873⟩,
  ⟨4097049,4344776⟩,
  ⟨4096946,4344678⟩,
  ⟨4096843,4344580⟩,
  ⟨4096740,4344482⟩,
  ⟨4096637,4344384⟩,
  ⟨4096534,4344287⟩,
  ⟨4096431,4344189⟩,
  ⟨4096327,4344091⟩,
  ⟨4096224,4343994⟩,
  ⟨4096121,4343896⟩,
  ⟨4096018,4343798⟩,
  ⟨4095916,4343701⟩,
  ⟨4095813,4343603⟩,
  ⟨4095710,4343506⟩,
  ⟨4095607,4343408⟩,
  ⟨4095504,4343310⟩,
  ⟨4095401,4343213⟩,
  ⟨4095298,4343115⟩,
  ⟨4095195,4343018⟩,
  ⟨4095093,4342920⟩,
  ⟨4094990,4342823⟩,
  ⟨4094887,4342726⟩,
  ⟨4094784,4342628⟩,
  ⟨4094682,4342531⟩
]

theorem screenA482200Block04480_04512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04480 screenA482200Boundary04512 screenA482200Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4480 screenA482200Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04512_04544 : List CellEndpoint := [
  ⟨4094579,4342433⟩,
  ⟨4094476,4342336⟩,
  ⟨4094374,4342239⟩,
  ⟨4094271,4342141⟩,
  ⟨4094168,4342044⟩,
  ⟨4094066,4341947⟩,
  ⟨4093963,4341850⟩,
  ⟨4093861,4341752⟩,
  ⟨4093758,4341655⟩,
  ⟨4093656,4341558⟩,
  ⟨4093553,4341461⟩,
  ⟨4093451,4341364⟩,
  ⟨4093348,4341267⟩,
  ⟨4093246,4341169⟩,
  ⟨4093143,4341072⟩,
  ⟨4093041,4340975⟩,
  ⟨4092939,4340878⟩,
  ⟨4092836,4340781⟩,
  ⟨4092734,4340684⟩,
  ⟨4092632,4340587⟩,
  ⟨4092529,4340490⟩,
  ⟨4092427,4340393⟩,
  ⟨4092325,4340296⟩,
  ⟨4092222,4340199⟩,
  ⟨4092120,4340103⟩,
  ⟨4092018,4340006⟩,
  ⟨4091916,4339909⟩,
  ⟨4091814,4339812⟩,
  ⟨4091712,4339715⟩,
  ⟨4091610,4339618⟩,
  ⟨4091507,4339522⟩,
  ⟨4091405,4339425⟩
]

theorem screenA482200Block04512_04544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04512 screenA482200Boundary04544 screenA482200Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4512 screenA482200Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04544_04576 : List CellEndpoint := [
  ⟨4091303,4339328⟩,
  ⟨4091201,4339231⟩,
  ⟨4091099,4339135⟩,
  ⟨4090997,4339038⟩,
  ⟨4090895,4338941⟩,
  ⟨4090793,4338845⟩,
  ⟨4090691,4338748⟩,
  ⟨4090590,4338651⟩,
  ⟨4090488,4338555⟩,
  ⟨4090386,4338458⟩,
  ⟨4090284,4338362⟩,
  ⟨4090182,4338265⟩,
  ⟨4090080,4338169⟩,
  ⟨4089979,4338072⟩,
  ⟨4089877,4337976⟩,
  ⟨4089775,4337879⟩,
  ⟨4089673,4337783⟩,
  ⟨4089572,4337686⟩,
  ⟨4089470,4337590⟩,
  ⟨4089368,4337494⟩,
  ⟨4089267,4337397⟩,
  ⟨4089165,4337301⟩,
  ⟨4089063,4337205⟩,
  ⟨4088962,4337108⟩,
  ⟨4088860,4337012⟩,
  ⟨4088759,4336916⟩,
  ⟨4088657,4336819⟩,
  ⟨4088556,4336723⟩,
  ⟨4088454,4336627⟩,
  ⟨4088353,4336531⟩,
  ⟨4088251,4336435⟩,
  ⟨4088150,4336339⟩
]

theorem screenA482200Block04544_04576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04544 screenA482200Boundary04576 screenA482200Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4544 screenA482200Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04576_04608 : List CellEndpoint := [
  ⟨4088048,4336242⟩,
  ⟨4087947,4336146⟩,
  ⟨4087846,4336050⟩,
  ⟨4087744,4335954⟩,
  ⟨4087643,4335858⟩,
  ⟨4087542,4335762⟩,
  ⟨4087440,4335666⟩,
  ⟨4087339,4335570⟩,
  ⟨4087238,4335474⟩,
  ⟨4087137,4335378⟩,
  ⟨4087035,4335282⟩,
  ⟨4086934,4335186⟩,
  ⟨4086833,4335090⟩,
  ⟨4086732,4334995⟩,
  ⟨4086631,4334899⟩,
  ⟨4086530,4334803⟩,
  ⟨4086429,4334707⟩,
  ⟨4086328,4334611⟩,
  ⟨4086226,4334515⟩,
  ⟨4086125,4334420⟩,
  ⟨4086024,4334324⟩,
  ⟨4085923,4334228⟩,
  ⟨4085822,4334132⟩,
  ⟨4085722,4334037⟩,
  ⟨4085621,4333941⟩,
  ⟨4085520,4333845⟩,
  ⟨4085419,4333750⟩,
  ⟨4085318,4333654⟩,
  ⟨4085217,4333559⟩,
  ⟨4085116,4333463⟩,
  ⟨4085015,4333367⟩,
  ⟨4084915,4333272⟩
]

theorem screenA482200Block04576_04608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04576 screenA482200Boundary04608 screenA482200Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4576 screenA482200Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04096_04160 : List CellEndpoint := screenA482200Rows04096_04128++screenA482200Rows04128_04160
theorem screenA482200Block04096_04160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary04160 screenA482200Rows04096_04160 :=
  screenA482200Block04096_04128.append screenA482200Block04128_04160

def screenA482200Rows04160_04224 : List CellEndpoint := screenA482200Rows04160_04192++screenA482200Rows04192_04224
theorem screenA482200Block04160_04224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04160 screenA482200Boundary04224 screenA482200Rows04160_04224 :=
  screenA482200Block04160_04192.append screenA482200Block04192_04224

def screenA482200Rows04096_04224 : List CellEndpoint := screenA482200Rows04096_04160++screenA482200Rows04160_04224
theorem screenA482200Block04096_04224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary04224 screenA482200Rows04096_04224 :=
  screenA482200Block04096_04160.append screenA482200Block04160_04224

def screenA482200Rows04224_04288 : List CellEndpoint := screenA482200Rows04224_04256++screenA482200Rows04256_04288
theorem screenA482200Block04224_04288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04224 screenA482200Boundary04288 screenA482200Rows04224_04288 :=
  screenA482200Block04224_04256.append screenA482200Block04256_04288

def screenA482200Rows04288_04352 : List CellEndpoint := screenA482200Rows04288_04320++screenA482200Rows04320_04352
theorem screenA482200Block04288_04352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04288 screenA482200Boundary04352 screenA482200Rows04288_04352 :=
  screenA482200Block04288_04320.append screenA482200Block04320_04352

def screenA482200Rows04224_04352 : List CellEndpoint := screenA482200Rows04224_04288++screenA482200Rows04288_04352
theorem screenA482200Block04224_04352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04224 screenA482200Boundary04352 screenA482200Rows04224_04352 :=
  screenA482200Block04224_04288.append screenA482200Block04288_04352

def screenA482200Rows04096_04352 : List CellEndpoint := screenA482200Rows04096_04224++screenA482200Rows04224_04352
theorem screenA482200Block04096_04352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary04352 screenA482200Rows04096_04352 :=
  screenA482200Block04096_04224.append screenA482200Block04224_04352

def screenA482200Rows04352_04416 : List CellEndpoint := screenA482200Rows04352_04384++screenA482200Rows04384_04416
theorem screenA482200Block04352_04416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04352 screenA482200Boundary04416 screenA482200Rows04352_04416 :=
  screenA482200Block04352_04384.append screenA482200Block04384_04416

def screenA482200Rows04416_04480 : List CellEndpoint := screenA482200Rows04416_04448++screenA482200Rows04448_04480
theorem screenA482200Block04416_04480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04416 screenA482200Boundary04480 screenA482200Rows04416_04480 :=
  screenA482200Block04416_04448.append screenA482200Block04448_04480

def screenA482200Rows04352_04480 : List CellEndpoint := screenA482200Rows04352_04416++screenA482200Rows04416_04480
theorem screenA482200Block04352_04480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04352 screenA482200Boundary04480 screenA482200Rows04352_04480 :=
  screenA482200Block04352_04416.append screenA482200Block04416_04480

def screenA482200Rows04480_04544 : List CellEndpoint := screenA482200Rows04480_04512++screenA482200Rows04512_04544
theorem screenA482200Block04480_04544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04480 screenA482200Boundary04544 screenA482200Rows04480_04544 :=
  screenA482200Block04480_04512.append screenA482200Block04512_04544

def screenA482200Rows04544_04608 : List CellEndpoint := screenA482200Rows04544_04576++screenA482200Rows04576_04608
theorem screenA482200Block04544_04608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04544 screenA482200Boundary04608 screenA482200Rows04544_04608 :=
  screenA482200Block04544_04576.append screenA482200Block04576_04608

def screenA482200Rows04480_04608 : List CellEndpoint := screenA482200Rows04480_04544++screenA482200Rows04544_04608
theorem screenA482200Block04480_04608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04480 screenA482200Boundary04608 screenA482200Rows04480_04608 :=
  screenA482200Block04480_04544.append screenA482200Block04544_04608

def screenA482200Rows04352_04608 : List CellEndpoint := screenA482200Rows04352_04480++screenA482200Rows04480_04608
theorem screenA482200Block04352_04608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04352 screenA482200Boundary04608 screenA482200Rows04352_04608 :=
  screenA482200Block04352_04480.append screenA482200Block04480_04608

def screenA482200Rows04096_04608 : List CellEndpoint := screenA482200Rows04096_04352++screenA482200Rows04352_04608
theorem screenA482200Block04096_04608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary04608 screenA482200Rows04096_04608 :=
  screenA482200Block04096_04352.append screenA482200Block04352_04608

end V8.RealModel.ScreenGrid
