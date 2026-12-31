import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows03072_03104 : List CellEndpoint := [
  ⟨4314921,4551817⟩,
  ⟨4314777,4551681⟩,
  ⟨4314633,4551544⟩,
  ⟨4314489,4551407⟩,
  ⟨4314346,4551270⟩,
  ⟨4314202,4551133⟩,
  ⟨4314059,4550997⟩,
  ⟨4313915,4550860⟩,
  ⟨4313772,4550723⟩,
  ⟨4313628,4550587⟩,
  ⟨4313485,4550450⟩,
  ⟨4313342,4550314⟩,
  ⟨4313198,4550177⟩,
  ⟨4313055,4550041⟩,
  ⟨4312912,4549904⟩,
  ⟨4312769,4549768⟩,
  ⟨4312626,4549632⟩,
  ⟨4312483,4549495⟩,
  ⟨4312339,4549359⟩,
  ⟨4312196,4549223⟩,
  ⟨4312054,4549087⟩,
  ⟨4311911,4548951⟩,
  ⟨4311768,4548815⟩,
  ⟨4311625,4548679⟩,
  ⟨4311482,4548543⟩,
  ⟨4311339,4548407⟩,
  ⟨4311197,4548271⟩,
  ⟨4311054,4548135⟩,
  ⟨4310911,4547999⟩,
  ⟨4310769,4547863⟩,
  ⟨4310626,4547727⟩,
  ⟨4310484,4547592⟩
]

theorem screenB585100Block03072_03104 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary03104 screenB585100Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3072 screenB585100Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03104_03136 : List CellEndpoint := [
  ⟨4310341,4547456⟩,
  ⟨4310199,4547320⟩,
  ⟨4310057,4547185⟩,
  ⟨4309914,4547049⟩,
  ⟨4309772,4546914⟩,
  ⟨4309630,4546778⟩,
  ⟨4309487,4546643⟩,
  ⟨4309345,4546507⟩,
  ⟨4309203,4546372⟩,
  ⟨4309061,4546237⟩,
  ⟨4308919,4546102⟩,
  ⟨4308777,4545966⟩,
  ⟨4308635,4545831⟩,
  ⟨4308493,4545696⟩,
  ⟨4308351,4545561⟩,
  ⟨4308210,4545426⟩,
  ⟨4308068,4545291⟩,
  ⟨4307926,4545156⟩,
  ⟨4307784,4545021⟩,
  ⟨4307643,4544886⟩,
  ⟨4307501,4544751⟩,
  ⟨4307359,4544616⟩,
  ⟨4307218,4544481⟩,
  ⟨4307076,4544347⟩,
  ⟨4306935,4544212⟩,
  ⟨4306793,4544077⟩,
  ⟨4306652,4543943⟩,
  ⟨4306511,4543808⟩,
  ⟨4306369,4543673⟩,
  ⟨4306228,4543539⟩,
  ⟨4306087,4543404⟩,
  ⟨4305946,4543270⟩
]

theorem screenB585100Block03104_03136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03104 screenB585100Boundary03136 screenB585100Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3104 screenB585100Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03136_03168 : List CellEndpoint := [
  ⟨4305805,4543136⟩,
  ⟨4305664,4543001⟩,
  ⟨4305522,4542867⟩,
  ⟨4305381,4542733⟩,
  ⟨4305240,4542598⟩,
  ⟨4305100,4542464⟩,
  ⟨4304959,4542330⟩,
  ⟨4304818,4542196⟩,
  ⟨4304677,4542062⟩,
  ⟨4304536,4541928⟩,
  ⟨4304396,4541794⟩,
  ⟨4304255,4541660⟩,
  ⟨4304114,4541526⟩,
  ⟨4303974,4541392⟩,
  ⟨4303833,4541258⟩,
  ⟨4303692,4541124⟩,
  ⟨4303552,4540990⟩,
  ⟨4303412,4540857⟩,
  ⟨4303271,4540723⟩,
  ⟨4303131,4540589⟩,
  ⟨4302990,4540456⟩,
  ⟨4302850,4540322⟩,
  ⟨4302710,4540189⟩,
  ⟨4302570,4540055⟩,
  ⟨4302430,4539922⟩,
  ⟨4302289,4539788⟩,
  ⟨4302149,4539655⟩,
  ⟨4302009,4539521⟩,
  ⟨4301869,4539388⟩,
  ⟨4301729,4539255⟩,
  ⟨4301589,4539122⟩,
  ⟨4301449,4538988⟩
]

theorem screenB585100Block03136_03168 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03136 screenB585100Boundary03168 screenB585100Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3136 screenB585100Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03168_03200 : List CellEndpoint := [
  ⟨4301310,4538855⟩,
  ⟨4301170,4538722⟩,
  ⟨4301030,4538589⟩,
  ⟨4300890,4538456⟩,
  ⟨4300751,4538323⟩,
  ⟨4300611,4538190⟩,
  ⟨4300471,4538057⟩,
  ⟨4300332,4537924⟩,
  ⟨4300192,4537791⟩,
  ⟨4300053,4537659⟩,
  ⟨4299913,4537526⟩,
  ⟨4299774,4537393⟩,
  ⟨4299635,4537260⟩,
  ⟨4299495,4537128⟩,
  ⟨4299356,4536995⟩,
  ⟨4299217,4536862⟩,
  ⟨4299078,4536730⟩,
  ⟨4298938,4536597⟩,
  ⟨4298799,4536465⟩,
  ⟨4298660,4536332⟩,
  ⟨4298521,4536200⟩,
  ⟨4298382,4536068⟩,
  ⟨4298243,4535935⟩,
  ⟨4298104,4535803⟩,
  ⟨4297965,4535671⟩,
  ⟨4297826,4535539⟩,
  ⟨4297688,4535407⟩,
  ⟨4297549,4535274⟩,
  ⟨4297410,4535142⟩,
  ⟨4297271,4535010⟩,
  ⟨4297133,4534878⟩,
  ⟨4296994,4534746⟩
]

theorem screenB585100Block03168_03200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03168 screenB585100Boundary03200 screenB585100Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3168 screenB585100Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03200_03232 : List CellEndpoint := [
  ⟨4296856,4534614⟩,
  ⟨4296717,4534482⟩,
  ⟨4296579,4534351⟩,
  ⟨4296440,4534219⟩,
  ⟨4296302,4534087⟩,
  ⟨4296163,4533955⟩,
  ⟨4296025,4533823⟩,
  ⟨4295887,4533692⟩,
  ⟨4295748,4533560⟩,
  ⟨4295610,4533429⟩,
  ⟨4295472,4533297⟩,
  ⟨4295334,4533165⟩,
  ⟨4295196,4533034⟩,
  ⟨4295058,4532902⟩,
  ⟨4294920,4532771⟩,
  ⟨4294782,4532640⟩,
  ⟨4294644,4532508⟩,
  ⟨4294506,4532377⟩,
  ⟨4294368,4532246⟩,
  ⟨4294230,4532115⟩,
  ⟨4294092,4531983⟩,
  ⟨4293955,4531852⟩,
  ⟨4293817,4531721⟩,
  ⟨4293679,4531590⟩,
  ⟨4293541,4531459⟩,
  ⟨4293404,4531328⟩,
  ⟨4293266,4531197⟩,
  ⟨4293129,4531066⟩,
  ⟨4292991,4530935⟩,
  ⟨4292854,4530804⟩,
  ⟨4292716,4530673⟩,
  ⟨4292579,4530543⟩
]

theorem screenB585100Block03200_03232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03200 screenB585100Boundary03232 screenB585100Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3200 screenB585100Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03232_03264 : List CellEndpoint := [
  ⟨4292442,4530412⟩,
  ⟨4292304,4530281⟩,
  ⟨4292167,4530151⟩,
  ⟨4292030,4530020⟩,
  ⟨4291893,4529889⟩,
  ⟨4291756,4529759⟩,
  ⟨4291619,4529628⟩,
  ⟨4291481,4529498⟩,
  ⟨4291344,4529367⟩,
  ⟨4291207,4529237⟩,
  ⟨4291070,4529106⟩,
  ⟨4290934,4528976⟩,
  ⟨4290797,4528846⟩,
  ⟨4290660,4528716⟩,
  ⟨4290523,4528585⟩,
  ⟨4290386,4528455⟩,
  ⟨4290250,4528325⟩,
  ⟨4290113,4528195⟩,
  ⟨4289976,4528065⟩,
  ⟨4289840,4527935⟩,
  ⟨4289703,4527805⟩,
  ⟨4289567,4527675⟩,
  ⟨4289430,4527545⟩,
  ⟨4289294,4527415⟩,
  ⟨4289157,4527285⟩,
  ⟨4289021,4527155⟩,
  ⟨4288884,4527025⟩,
  ⟨4288748,4526896⟩,
  ⟨4288612,4526766⟩,
  ⟨4288476,4526636⟩,
  ⟨4288339,4526507⟩,
  ⟨4288203,4526377⟩
]

theorem screenB585100Block03232_03264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03232 screenB585100Boundary03264 screenB585100Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3232 screenB585100Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03264_03296 : List CellEndpoint := [
  ⟨4288067,4526247⟩,
  ⟨4287931,4526118⟩,
  ⟨4287795,4525988⟩,
  ⟨4287659,4525859⟩,
  ⟨4287523,4525729⟩,
  ⟨4287387,4525600⟩,
  ⟨4287251,4525471⟩,
  ⟨4287115,4525341⟩,
  ⟨4286980,4525212⟩,
  ⟨4286844,4525083⟩,
  ⟨4286708,4524954⟩,
  ⟨4286572,4524824⟩,
  ⟨4286437,4524695⟩,
  ⟨4286301,4524566⟩,
  ⟨4286166,4524437⟩,
  ⟨4286030,4524308⟩,
  ⟨4285895,4524179⟩,
  ⟨4285759,4524050⟩,
  ⟨4285624,4523921⟩,
  ⟨4285488,4523792⟩,
  ⟨4285353,4523664⟩,
  ⟨4285217,4523535⟩,
  ⟨4285082,4523406⟩,
  ⟨4284947,4523277⟩,
  ⟨4284812,4523148⟩,
  ⟨4284677,4523020⟩,
  ⟨4284541,4522891⟩,
  ⟨4284406,4522763⟩,
  ⟨4284271,4522634⟩,
  ⟨4284136,4522505⟩,
  ⟨4284001,4522377⟩,
  ⟨4283866,4522248⟩
]

theorem screenB585100Block03264_03296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03264 screenB585100Boundary03296 screenB585100Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3264 screenB585100Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03296_03328 : List CellEndpoint := [
  ⟨4283731,4522120⟩,
  ⟨4283596,4521992⟩,
  ⟨4283462,4521863⟩,
  ⟨4283327,4521735⟩,
  ⟨4283192,4521607⟩,
  ⟨4283057,4521478⟩,
  ⟨4282923,4521350⟩,
  ⟨4282788,4521222⟩,
  ⟨4282653,4521094⟩,
  ⟨4282519,4520966⟩,
  ⟨4282384,4520838⟩,
  ⟨4282250,4520710⟩,
  ⟨4282115,4520582⟩,
  ⟨4281981,4520454⟩,
  ⟨4281846,4520326⟩,
  ⟨4281712,4520198⟩,
  ⟨4281578,4520070⟩,
  ⟨4281443,4519942⟩,
  ⟨4281309,4519814⟩,
  ⟨4281175,4519687⟩,
  ⟨4281041,4519559⟩,
  ⟨4280907,4519431⟩,
  ⟨4280772,4519304⟩,
  ⟨4280638,4519176⟩,
  ⟨4280504,4519049⟩,
  ⟨4280370,4518921⟩,
  ⟨4280236,4518793⟩,
  ⟨4280103,4518666⟩,
  ⟨4279969,4518539⟩,
  ⟨4279835,4518411⟩,
  ⟨4279701,4518284⟩,
  ⟨4279567,4518156⟩
]

theorem screenB585100Block03296_03328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03296 screenB585100Boundary03328 screenB585100Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3296 screenB585100Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03328_03360 : List CellEndpoint := [
  ⟨4279433,4518029⟩,
  ⟨4279300,4517902⟩,
  ⟨4279166,4517775⟩,
  ⟨4279032,4517647⟩,
  ⟨4278899,4517520⟩,
  ⟨4278765,4517393⟩,
  ⟨4278632,4517266⟩,
  ⟨4278498,4517139⟩,
  ⟨4278365,4517012⟩,
  ⟨4278231,4516885⟩,
  ⟨4278098,4516758⟩,
  ⟨4277965,4516631⟩,
  ⟨4277831,4516504⟩,
  ⟨4277698,4516377⟩,
  ⟨4277565,4516251⟩,
  ⟨4277432,4516124⟩,
  ⟨4277298,4515997⟩,
  ⟨4277165,4515870⟩,
  ⟨4277032,4515744⟩,
  ⟨4276899,4515617⟩,
  ⟨4276766,4515491⟩,
  ⟨4276633,4515364⟩,
  ⟨4276500,4515237⟩,
  ⟨4276367,4515111⟩,
  ⟨4276234,4514985⟩,
  ⟨4276102,4514858⟩,
  ⟨4275969,4514732⟩,
  ⟨4275836,4514605⟩,
  ⟨4275703,4514479⟩,
  ⟨4275571,4514353⟩,
  ⟨4275438,4514226⟩,
  ⟨4275305,4514100⟩
]

theorem screenB585100Block03328_03360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03328 screenB585100Boundary03360 screenB585100Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3328 screenB585100Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03360_03392 : List CellEndpoint := [
  ⟨4275173,4513974⟩,
  ⟨4275040,4513848⟩,
  ⟨4274908,4513722⟩,
  ⟨4274775,4513596⟩,
  ⟨4274643,4513470⟩,
  ⟨4274510,4513344⟩,
  ⟨4274378,4513218⟩,
  ⟨4274246,4513092⟩,
  ⟨4274113,4512966⟩,
  ⟨4273981,4512840⟩,
  ⟨4273849,4512714⟩,
  ⟨4273717,4512588⟩,
  ⟨4273584,4512462⟩,
  ⟨4273452,4512337⟩,
  ⟨4273320,4512211⟩,
  ⟨4273188,4512085⟩,
  ⟨4273056,4511960⟩,
  ⟨4272924,4511834⟩,
  ⟨4272792,4511709⟩,
  ⟨4272660,4511583⟩,
  ⟨4272528,4511457⟩,
  ⟨4272397,4511332⟩,
  ⟨4272265,4511207⟩,
  ⟨4272133,4511081⟩,
  ⟨4272001,4510956⟩,
  ⟨4271870,4510830⟩,
  ⟨4271738,4510705⟩,
  ⟨4271606,4510580⟩,
  ⟨4271475,4510455⟩,
  ⟨4271343,4510329⟩,
  ⟨4271212,4510204⟩,
  ⟨4271080,4510079⟩
]

theorem screenB585100Block03360_03392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03360 screenB585100Boundary03392 screenB585100Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3360 screenB585100Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03392_03424 : List CellEndpoint := [
  ⟨4270949,4509954⟩,
  ⟨4270817,4509829⟩,
  ⟨4270686,4509704⟩,
  ⟨4270554,4509579⟩,
  ⟨4270423,4509454⟩,
  ⟨4270292,4509329⟩,
  ⟨4270161,4509204⟩,
  ⟨4270029,4509079⟩,
  ⟨4269898,4508954⟩,
  ⟨4269767,4508830⟩,
  ⟨4269636,4508705⟩,
  ⟨4269505,4508580⟩,
  ⟨4269374,4508456⟩,
  ⟨4269243,4508331⟩,
  ⟨4269112,4508206⟩,
  ⟨4268981,4508082⟩,
  ⟨4268850,4507957⟩,
  ⟨4268719,4507833⟩,
  ⟨4268588,4507708⟩,
  ⟨4268458,4507584⟩,
  ⟨4268327,4507459⟩,
  ⟨4268196,4507335⟩,
  ⟨4268065,4507210⟩,
  ⟨4267935,4507086⟩,
  ⟨4267804,4506962⟩,
  ⟨4267673,4506837⟩,
  ⟨4267543,4506713⟩,
  ⟨4267412,4506589⟩,
  ⟨4267282,4506465⟩,
  ⟨4267151,4506341⟩,
  ⟨4267021,4506217⟩,
  ⟨4266891,4506093⟩
]

theorem screenB585100Block03392_03424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03392 screenB585100Boundary03424 screenB585100Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3392 screenB585100Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03424_03456 : List CellEndpoint := [
  ⟨4266760,4505969⟩,
  ⟨4266630,4505845⟩,
  ⟨4266500,4505721⟩,
  ⟨4266369,4505597⟩,
  ⟨4266239,4505473⟩,
  ⟨4266109,4505349⟩,
  ⟨4265979,4505225⟩,
  ⟨4265849,4505101⟩,
  ⟨4265719,4504978⟩,
  ⟨4265589,4504854⟩,
  ⟨4265459,4504730⟩,
  ⟨4265329,4504606⟩,
  ⟨4265199,4504483⟩,
  ⟨4265069,4504359⟩,
  ⟨4264939,4504236⟩,
  ⟨4264809,4504112⟩,
  ⟨4264679,4503989⟩,
  ⟨4264550,4503865⟩,
  ⟨4264420,4503742⟩,
  ⟨4264290,4503618⟩,
  ⟨4264161,4503495⟩,
  ⟨4264031,4503372⟩,
  ⟨4263901,4503248⟩,
  ⟨4263772,4503125⟩,
  ⟨4263642,4503002⟩,
  ⟨4263513,4502879⟩,
  ⟨4263383,4502755⟩,
  ⟨4263254,4502632⟩,
  ⟨4263125,4502509⟩,
  ⟨4262995,4502386⟩,
  ⟨4262866,4502263⟩,
  ⟨4262737,4502140⟩
]

theorem screenB585100Block03424_03456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03424 screenB585100Boundary03456 screenB585100Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3424 screenB585100Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03456_03488 : List CellEndpoint := [
  ⟨4262607,4502017⟩,
  ⟨4262478,4501894⟩,
  ⟨4262349,4501771⟩,
  ⟨4262220,4501648⟩,
  ⟨4262091,4501525⟩,
  ⟨4261962,4501403⟩,
  ⟨4261833,4501280⟩,
  ⟨4261703,4501157⟩,
  ⟨4261575,4501034⟩,
  ⟨4261446,4500912⟩,
  ⟨4261317,4500789⟩,
  ⟨4261188,4500666⟩,
  ⟨4261059,4500544⟩,
  ⟨4260930,4500421⟩,
  ⟨4260801,4500299⟩,
  ⟨4260673,4500176⟩,
  ⟨4260544,4500054⟩,
  ⟨4260415,4499931⟩,
  ⟨4260287,4499809⟩,
  ⟨4260158,4499686⟩,
  ⟨4260029,4499564⟩,
  ⟨4259901,4499442⟩,
  ⟨4259772,4499320⟩,
  ⟨4259644,4499197⟩,
  ⟨4259515,4499075⟩,
  ⟨4259387,4498953⟩,
  ⟨4259259,4498831⟩,
  ⟨4259130,4498709⟩,
  ⟨4259002,4498587⟩,
  ⟨4258874,4498465⟩,
  ⟨4258745,4498343⟩,
  ⟨4258617,4498221⟩
]

theorem screenB585100Block03456_03488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03456 screenB585100Boundary03488 screenB585100Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3456 screenB585100Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03488_03520 : List CellEndpoint := [
  ⟨4258489,4498099⟩,
  ⟨4258361,4497977⟩,
  ⟨4258233,4497855⟩,
  ⟨4258105,4497733⟩,
  ⟨4257977,4497611⟩,
  ⟨4257849,4497489⟩,
  ⟨4257721,4497368⟩,
  ⟨4257593,4497246⟩,
  ⟨4257465,4497124⟩,
  ⟨4257337,4497003⟩,
  ⟨4257209,4496881⟩,
  ⟨4257081,4496759⟩,
  ⟨4256953,4496638⟩,
  ⟨4256826,4496516⟩,
  ⟨4256698,4496395⟩,
  ⟨4256570,4496273⟩,
  ⟨4256443,4496152⟩,
  ⟨4256315,4496030⟩,
  ⟨4256187,4495909⟩,
  ⟨4256060,4495788⟩,
  ⟨4255932,4495666⟩,
  ⟨4255805,4495545⟩,
  ⟨4255677,4495424⟩,
  ⟨4255550,4495303⟩,
  ⟨4255423,4495181⟩,
  ⟨4255295,4495060⟩,
  ⟨4255168,4494939⟩,
  ⟨4255041,4494818⟩,
  ⟨4254913,4494697⟩,
  ⟨4254786,4494576⟩,
  ⟨4254659,4494455⟩,
  ⟨4254532,4494334⟩
]

theorem screenB585100Block03488_03520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03488 screenB585100Boundary03520 screenB585100Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3488 screenB585100Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03520_03552 : List CellEndpoint := [
  ⟨4254405,4494213⟩,
  ⟨4254277,4494092⟩,
  ⟨4254150,4493971⟩,
  ⟨4254023,4493850⟩,
  ⟨4253896,4493730⟩,
  ⟨4253769,4493609⟩,
  ⟨4253642,4493488⟩,
  ⟨4253516,4493367⟩,
  ⟨4253389,4493247⟩,
  ⟨4253262,4493126⟩,
  ⟨4253135,4493005⟩,
  ⟨4253008,4492885⟩,
  ⟨4252882,4492764⟩,
  ⟨4252755,4492644⟩,
  ⟨4252628,4492523⟩,
  ⟨4252502,4492403⟩,
  ⟨4252375,4492282⟩,
  ⟨4252248,4492162⟩,
  ⟨4252122,4492041⟩,
  ⟨4251995,4491921⟩,
  ⟨4251869,4491801⟩,
  ⟨4251742,4491681⟩,
  ⟨4251616,4491560⟩,
  ⟨4251490,4491440⟩,
  ⟨4251363,4491320⟩,
  ⟨4251237,4491200⟩,
  ⟨4251111,4491080⟩,
  ⟨4250984,4490959⟩,
  ⟨4250858,4490839⟩,
  ⟨4250732,4490719⟩,
  ⟨4250606,4490599⟩,
  ⟨4250480,4490479⟩
]

theorem screenB585100Block03520_03552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03520 screenB585100Boundary03552 screenB585100Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3520 screenB585100Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03552_03584 : List CellEndpoint := [
  ⟨4250354,4490359⟩,
  ⟨4250228,4490240⟩,
  ⟨4250102,4490120⟩,
  ⟨4249976,4490000⟩,
  ⟨4249850,4489880⟩,
  ⟨4249724,4489760⟩,
  ⟨4249598,4489640⟩,
  ⟨4249472,4489521⟩,
  ⟨4249346,4489401⟩,
  ⟨4249220,4489281⟩,
  ⟨4249094,4489162⟩,
  ⟨4248969,4489042⟩,
  ⟨4248843,4488923⟩,
  ⟨4248717,4488803⟩,
  ⟨4248592,4488684⟩,
  ⟨4248466,4488564⟩,
  ⟨4248340,4488445⟩,
  ⟨4248215,4488325⟩,
  ⟨4248089,4488206⟩,
  ⟨4247964,4488086⟩,
  ⟨4247838,4487967⟩,
  ⟨4247713,4487848⟩,
  ⟨4247588,4487729⟩,
  ⟨4247462,4487609⟩,
  ⟨4247337,4487490⟩,
  ⟨4247212,4487371⟩,
  ⟨4247086,4487252⟩,
  ⟨4246961,4487133⟩,
  ⟨4246836,4487014⟩,
  ⟨4246711,4486894⟩,
  ⟨4246586,4486775⟩,
  ⟨4246461,4486656⟩
]

theorem screenB585100Block03552_03584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03552 screenB585100Boundary03584 screenB585100Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3552 screenB585100Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03584_03616 : List CellEndpoint := [
  ⟨4246336,4486537⟩,
  ⟨4246210,4486419⟩,
  ⟨4246085,4486300⟩,
  ⟨4245960,4486181⟩,
  ⟨4245836,4486062⟩,
  ⟨4245711,4485943⟩,
  ⟨4245586,4485824⟩,
  ⟨4245461,4485706⟩,
  ⟨4245336,4485587⟩,
  ⟨4245211,4485468⟩,
  ⟨4245087,4485350⟩,
  ⟨4244962,4485231⟩,
  ⟨4244837,4485112⟩,
  ⟨4244712,4484994⟩,
  ⟨4244588,4484875⟩,
  ⟨4244463,4484757⟩,
  ⟨4244339,4484638⟩,
  ⟨4244214,4484520⟩,
  ⟨4244090,4484401⟩,
  ⟨4243965,4484283⟩,
  ⟨4243841,4484165⟩,
  ⟨4243716,4484046⟩,
  ⟨4243592,4483928⟩,
  ⟨4243467,4483810⟩,
  ⟨4243343,4483691⟩,
  ⟨4243219,4483573⟩,
  ⟨4243095,4483455⟩,
  ⟨4242970,4483337⟩,
  ⟨4242846,4483219⟩,
  ⟨4242722,4483101⟩,
  ⟨4242598,4482983⟩,
  ⟨4242474,4482865⟩
]

theorem screenB585100Block03584_03616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03584 screenB585100Boundary03616 screenB585100Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3584 screenB585100Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03616_03648 : List CellEndpoint := [
  ⟨4242350,4482747⟩,
  ⟨4242226,4482629⟩,
  ⟨4242102,4482511⟩,
  ⟨4241978,4482393⟩,
  ⟨4241854,4482275⟩,
  ⟨4241730,4482157⟩,
  ⟨4241606,4482039⟩,
  ⟨4241482,4481921⟩,
  ⟨4241358,4481804⟩,
  ⟨4241234,4481686⟩,
  ⟨4241111,4481568⟩,
  ⟨4240987,4481450⟩,
  ⟨4240863,4481333⟩,
  ⟨4240740,4481215⟩,
  ⟨4240616,4481098⟩,
  ⟨4240492,4480980⟩,
  ⟨4240369,4480863⟩,
  ⟨4240245,4480745⟩,
  ⟨4240122,4480628⟩,
  ⟨4239998,4480510⟩,
  ⟨4239875,4480393⟩,
  ⟨4239751,4480275⟩,
  ⟨4239628,4480158⟩,
  ⟨4239505,4480041⟩,
  ⟨4239381,4479923⟩,
  ⟨4239258,4479806⟩,
  ⟨4239135,4479689⟩,
  ⟨4239011,4479572⟩,
  ⟨4238888,4479454⟩,
  ⟨4238765,4479337⟩,
  ⟨4238642,4479220⟩,
  ⟨4238519,4479103⟩
]

theorem screenB585100Block03616_03648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03616 screenB585100Boundary03648 screenB585100Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3616 screenB585100Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03648_03680 : List CellEndpoint := [
  ⟨4238396,4478986⟩,
  ⟨4238273,4478869⟩,
  ⟨4238150,4478752⟩,
  ⟨4238027,4478635⟩,
  ⟨4237904,4478518⟩,
  ⟨4237781,4478401⟩,
  ⟨4237658,4478284⟩,
  ⟨4237535,4478167⟩,
  ⟨4237412,4478051⟩,
  ⟨4237289,4477934⟩,
  ⟨4237166,4477817⟩,
  ⟨4237044,4477700⟩,
  ⟨4236921,4477584⟩,
  ⟨4236798,4477467⟩,
  ⟨4236676,4477350⟩,
  ⟨4236553,4477234⟩,
  ⟨4236430,4477117⟩,
  ⟨4236308,4477001⟩,
  ⟨4236185,4476884⟩,
  ⟨4236063,4476768⟩,
  ⟨4235940,4476651⟩,
  ⟨4235818,4476535⟩,
  ⟨4235695,4476418⟩,
  ⟨4235573,4476302⟩,
  ⟨4235451,4476185⟩,
  ⟨4235328,4476069⟩,
  ⟨4235206,4475953⟩,
  ⟨4235084,4475837⟩,
  ⟨4234961,4475720⟩,
  ⟨4234839,4475604⟩,
  ⟨4234717,4475488⟩,
  ⟨4234595,4475372⟩
]

theorem screenB585100Block03648_03680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03648 screenB585100Boundary03680 screenB585100Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3648 screenB585100Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03680_03712 : List CellEndpoint := [
  ⟨4234473,4475256⟩,
  ⟨4234351,4475139⟩,
  ⟨4234229,4475023⟩,
  ⟨4234107,4474907⟩,
  ⟨4233985,4474791⟩,
  ⟨4233863,4474675⟩,
  ⟨4233741,4474559⟩,
  ⟨4233619,4474444⟩,
  ⟨4233497,4474328⟩,
  ⟨4233375,4474212⟩,
  ⟨4233253,4474096⟩,
  ⟨4233131,4473980⟩,
  ⟨4233010,4473864⟩,
  ⟨4232888,4473749⟩,
  ⟨4232766,4473633⟩,
  ⟨4232644,4473517⟩,
  ⟨4232523,4473401⟩,
  ⟨4232401,4473286⟩,
  ⟨4232280,4473170⟩,
  ⟨4232158,4473055⟩,
  ⟨4232037,4472939⟩,
  ⟨4231915,4472824⟩,
  ⟨4231794,4472708⟩,
  ⟨4231672,4472593⟩,
  ⟨4231551,4472477⟩,
  ⟨4231429,4472362⟩,
  ⟨4231308,4472246⟩,
  ⟨4231187,4472131⟩,
  ⟨4231065,4472016⟩,
  ⟨4230944,4471900⟩,
  ⟨4230823,4471785⟩,
  ⟨4230702,4471670⟩
]

theorem screenB585100Block03680_03712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03680 screenB585100Boundary03712 screenB585100Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3680 screenB585100Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03712_03744 : List CellEndpoint := [
  ⟨4230581,4471555⟩,
  ⟨4230459,4471439⟩,
  ⟨4230338,4471324⟩,
  ⟨4230217,4471209⟩,
  ⟨4230096,4471094⟩,
  ⟨4229975,4470979⟩,
  ⟨4229854,4470864⟩,
  ⟨4229733,4470749⟩,
  ⟨4229612,4470634⟩,
  ⟨4229491,4470519⟩,
  ⟨4229370,4470404⟩,
  ⟨4229250,4470289⟩,
  ⟨4229129,4470174⟩,
  ⟨4229008,4470059⟩,
  ⟨4228887,4469945⟩,
  ⟨4228767,4469830⟩,
  ⟨4228646,4469715⟩,
  ⟨4228525,4469600⟩,
  ⟨4228404,4469486⟩,
  ⟨4228284,4469371⟩,
  ⟨4228163,4469256⟩,
  ⟨4228043,4469142⟩,
  ⟨4227922,4469027⟩,
  ⟨4227802,4468912⟩,
  ⟨4227681,4468798⟩,
  ⟨4227561,4468683⟩,
  ⟨4227440,4468569⟩,
  ⟨4227320,4468454⟩,
  ⟨4227200,4468340⟩,
  ⟨4227079,4468226⟩,
  ⟨4226959,4468111⟩,
  ⟨4226839,4467997⟩
]

theorem screenB585100Block03712_03744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03712 screenB585100Boundary03744 screenB585100Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3712 screenB585100Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03744_03776 : List CellEndpoint := [
  ⟨4226719,4467883⟩,
  ⟨4226598,4467768⟩,
  ⟨4226478,4467654⟩,
  ⟨4226358,4467540⟩,
  ⟨4226238,4467426⟩,
  ⟨4226118,4467311⟩,
  ⟨4225998,4467197⟩,
  ⟨4225878,4467083⟩,
  ⟨4225758,4466969⟩,
  ⟨4225638,4466855⟩,
  ⟨4225518,4466741⟩,
  ⟨4225398,4466627⟩,
  ⟨4225278,4466513⟩,
  ⟨4225158,4466399⟩,
  ⟨4225038,4466285⟩,
  ⟨4224918,4466171⟩,
  ⟨4224799,4466057⟩,
  ⟨4224679,4465943⟩,
  ⟨4224559,4465830⟩,
  ⟨4224440,4465716⟩,
  ⟨4224320,4465602⟩,
  ⟨4224200,4465488⟩,
  ⟨4224081,4465375⟩,
  ⟨4223961,4465261⟩,
  ⟨4223842,4465147⟩,
  ⟨4223722,4465034⟩,
  ⟨4223603,4464920⟩,
  ⟨4223483,4464807⟩,
  ⟨4223364,4464693⟩,
  ⟨4223244,4464579⟩,
  ⟨4223125,4464466⟩,
  ⟨4223006,4464353⟩
]

theorem screenB585100Block03744_03776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03744 screenB585100Boundary03776 screenB585100Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3744 screenB585100Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03776_03808 : List CellEndpoint := [
  ⟨4222886,4464239⟩,
  ⟨4222767,4464126⟩,
  ⟨4222648,4464012⟩,
  ⟨4222528,4463899⟩,
  ⟨4222409,4463786⟩,
  ⟨4222290,4463672⟩,
  ⟨4222171,4463559⟩,
  ⟨4222052,4463446⟩,
  ⟨4221933,4463333⟩,
  ⟨4221814,4463219⟩,
  ⟨4221695,4463106⟩,
  ⟨4221576,4462993⟩,
  ⟨4221457,4462880⟩,
  ⟨4221338,4462767⟩,
  ⟨4221219,4462654⟩,
  ⟨4221100,4462541⟩,
  ⟨4220981,4462428⟩,
  ⟨4220862,4462315⟩,
  ⟨4220743,4462202⟩,
  ⟨4220625,4462089⟩,
  ⟨4220506,4461976⟩,
  ⟨4220387,4461863⟩,
  ⟨4220268,4461750⟩,
  ⟨4220150,4461638⟩,
  ⟨4220031,4461525⟩,
  ⟨4219913,4461412⟩,
  ⟨4219794,4461299⟩,
  ⟨4219675,4461187⟩,
  ⟨4219557,4461074⟩,
  ⟨4219438,4460961⟩,
  ⟨4219320,4460849⟩,
  ⟨4219201,4460736⟩
]

theorem screenB585100Block03776_03808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03776 screenB585100Boundary03808 screenB585100Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3776 screenB585100Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03808_03840 : List CellEndpoint := [
  ⟨4219083,4460624⟩,
  ⟨4218965,4460511⟩,
  ⟨4218846,4460399⟩,
  ⟨4218728,4460286⟩,
  ⟨4218610,4460174⟩,
  ⟨4218491,4460061⟩,
  ⟨4218373,4459949⟩,
  ⟨4218255,4459836⟩,
  ⟨4218137,4459724⟩,
  ⟨4218019,4459612⟩,
  ⟨4217901,4459499⟩,
  ⟨4217782,4459387⟩,
  ⟨4217664,4459275⟩,
  ⟨4217546,4459163⟩,
  ⟨4217428,4459051⟩,
  ⟨4217310,4458938⟩,
  ⟨4217192,4458826⟩,
  ⟨4217074,4458714⟩,
  ⟨4216956,4458602⟩,
  ⟨4216839,4458490⟩,
  ⟨4216721,4458378⟩,
  ⟨4216603,4458266⟩,
  ⟨4216485,4458154⟩,
  ⟨4216367,4458042⟩,
  ⟨4216250,4457930⟩,
  ⟨4216132,4457818⟩,
  ⟨4216014,4457706⟩,
  ⟨4215897,4457595⟩,
  ⟨4215779,4457483⟩,
  ⟨4215661,4457371⟩,
  ⟨4215544,4457259⟩,
  ⟨4215426,4457147⟩
]

theorem screenB585100Block03808_03840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03808 screenB585100Boundary03840 screenB585100Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3808 screenB585100Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03840_03872 : List CellEndpoint := [
  ⟨4215309,4457036⟩,
  ⟨4215191,4456924⟩,
  ⟨4215074,4456812⟩,
  ⟨4214956,4456701⟩,
  ⟨4214839,4456589⟩,
  ⟨4214721,4456478⟩,
  ⟨4214604,4456366⟩,
  ⟨4214487,4456255⟩,
  ⟨4214370,4456143⟩,
  ⟨4214252,4456032⟩,
  ⟨4214135,4455920⟩,
  ⟨4214018,4455809⟩,
  ⟨4213901,4455697⟩,
  ⟨4213783,4455586⟩,
  ⟨4213666,4455475⟩,
  ⟨4213549,4455363⟩,
  ⟨4213432,4455252⟩,
  ⟨4213315,4455141⟩,
  ⟨4213198,4455030⟩,
  ⟨4213081,4454918⟩,
  ⟨4212964,4454807⟩,
  ⟨4212847,4454696⟩,
  ⟨4212730,4454585⟩,
  ⟨4212613,4454474⟩,
  ⟨4212496,4454363⟩,
  ⟨4212380,4454252⟩,
  ⟨4212263,4454141⟩,
  ⟨4212146,4454030⟩,
  ⟨4212029,4453919⟩,
  ⟨4211913,4453808⟩,
  ⟨4211796,4453697⟩,
  ⟨4211679,4453586⟩
]

theorem screenB585100Block03840_03872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03840 screenB585100Boundary03872 screenB585100Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3840 screenB585100Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03872_03904 : List CellEndpoint := [
  ⟨4211563,4453475⟩,
  ⟨4211446,4453364⟩,
  ⟨4211329,4453253⟩,
  ⟨4211213,4453143⟩,
  ⟨4211096,4453032⟩,
  ⟨4210980,4452921⟩,
  ⟨4210863,4452810⟩,
  ⟨4210747,4452700⟩,
  ⟨4210630,4452589⟩,
  ⟨4210514,4452478⟩,
  ⟨4210398,4452368⟩,
  ⟨4210281,4452257⟩,
  ⟨4210165,4452147⟩,
  ⟨4210049,4452036⟩,
  ⟨4209932,4451926⟩,
  ⟨4209816,4451815⟩,
  ⟨4209700,4451705⟩,
  ⟨4209584,4451594⟩,
  ⟨4209468,4451484⟩,
  ⟨4209351,4451374⟩,
  ⟨4209235,4451263⟩,
  ⟨4209119,4451153⟩,
  ⟨4209003,4451043⟩,
  ⟨4208887,4450932⟩,
  ⟨4208771,4450822⟩,
  ⟨4208655,4450712⟩,
  ⟨4208539,4450602⟩,
  ⟨4208423,4450492⟩,
  ⟨4208308,4450381⟩,
  ⟨4208192,4450271⟩,
  ⟨4208076,4450161⟩,
  ⟨4207960,4450051⟩
]

theorem screenB585100Block03872_03904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03872 screenB585100Boundary03904 screenB585100Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3872 screenB585100Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03904_03936 : List CellEndpoint := [
  ⟨4207844,4449941⟩,
  ⟨4207728,4449831⟩,
  ⟨4207613,4449721⟩,
  ⟨4207497,4449611⟩,
  ⟨4207381,4449501⟩,
  ⟨4207266,4449391⟩,
  ⟨4207150,4449281⟩,
  ⟨4207035,4449172⟩,
  ⟨4206919,4449062⟩,
  ⟨4206803,4448952⟩,
  ⟨4206688,4448842⟩,
  ⟨4206572,4448732⟩,
  ⟨4206457,4448623⟩,
  ⟨4206342,4448513⟩,
  ⟨4206226,4448403⟩,
  ⟨4206111,4448294⟩,
  ⟨4205995,4448184⟩,
  ⟨4205880,4448074⟩,
  ⟨4205765,4447965⟩,
  ⟨4205649,4447855⟩,
  ⟨4205534,4447746⟩,
  ⟨4205419,4447636⟩,
  ⟨4205304,4447527⟩,
  ⟨4205189,4447417⟩,
  ⟨4205074,4447308⟩,
  ⟨4204958,4447198⟩,
  ⟨4204843,4447089⟩,
  ⟨4204728,4446980⟩,
  ⟨4204613,4446870⟩,
  ⟨4204498,4446761⟩,
  ⟨4204383,4446652⟩,
  ⟨4204268,4446543⟩
]

theorem screenB585100Block03904_03936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03904 screenB585100Boundary03936 screenB585100Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3904 screenB585100Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03936_03968 : List CellEndpoint := [
  ⟨4204153,4446433⟩,
  ⟨4204038,4446324⟩,
  ⟨4203924,4446215⟩,
  ⟨4203809,4446106⟩,
  ⟨4203694,4445997⟩,
  ⟨4203579,4445888⟩,
  ⟨4203464,4445779⟩,
  ⟨4203350,4445670⟩,
  ⟨4203235,4445561⟩,
  ⟨4203120,4445452⟩,
  ⟨4203005,4445343⟩,
  ⟨4202891,4445234⟩,
  ⟨4202776,4445125⟩,
  ⟨4202662,4445016⟩,
  ⟨4202547,4444907⟩,
  ⟨4202433,4444798⟩,
  ⟨4202318,4444689⟩,
  ⟨4202204,4444580⟩,
  ⟨4202089,4444472⟩,
  ⟨4201975,4444363⟩,
  ⟨4201860,4444254⟩,
  ⟨4201746,4444146⟩,
  ⟨4201631,4444037⟩,
  ⟨4201517,4443928⟩,
  ⟨4201403,4443820⟩,
  ⟨4201289,4443711⟩,
  ⟨4201174,4443602⟩,
  ⟨4201060,4443494⟩,
  ⟨4200946,4443385⟩,
  ⟨4200832,4443277⟩,
  ⟨4200718,4443168⟩,
  ⟨4200603,4443060⟩
]

theorem screenB585100Block03936_03968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03936 screenB585100Boundary03968 screenB585100Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3936 screenB585100Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03968_04000 : List CellEndpoint := [
  ⟨4200489,4442952⟩,
  ⟨4200375,4442843⟩,
  ⟨4200261,4442735⟩,
  ⟨4200147,4442626⟩,
  ⟨4200033,4442518⟩,
  ⟨4199919,4442410⟩,
  ⟨4199805,4442302⟩,
  ⟨4199691,4442193⟩,
  ⟨4199578,4442085⟩,
  ⟨4199464,4441977⟩,
  ⟨4199350,4441869⟩,
  ⟨4199236,4441761⟩,
  ⟨4199122,4441653⟩,
  ⟨4199008,4441544⟩,
  ⟨4198895,4441436⟩,
  ⟨4198781,4441328⟩,
  ⟨4198667,4441220⟩,
  ⟨4198554,4441112⟩,
  ⟨4198440,4441004⟩,
  ⟨4198326,4440896⟩,
  ⟨4198213,4440788⟩,
  ⟨4198099,4440681⟩,
  ⟨4197986,4440573⟩,
  ⟨4197872,4440465⟩,
  ⟨4197759,4440357⟩,
  ⟨4197645,4440249⟩,
  ⟨4197532,4440141⟩,
  ⟨4197419,4440034⟩,
  ⟨4197305,4439926⟩,
  ⟨4197192,4439818⟩,
  ⟨4197079,4439711⟩,
  ⟨4196965,4439603⟩
]

theorem screenB585100Block03968_04000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03968 screenB585100Boundary04000 screenB585100Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 3968 screenB585100Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04000_04032 : List CellEndpoint := [
  ⟨4196852,4439495⟩,
  ⟨4196739,4439388⟩,
  ⟨4196625,4439280⟩,
  ⟨4196512,4439173⟩,
  ⟨4196399,4439065⟩,
  ⟨4196286,4438958⟩,
  ⟨4196173,4438850⟩,
  ⟨4196060,4438743⟩,
  ⟨4195947,4438635⟩,
  ⟨4195834,4438528⟩,
  ⟨4195721,4438420⟩,
  ⟨4195608,4438313⟩,
  ⟨4195495,4438206⟩,
  ⟨4195382,4438098⟩,
  ⟨4195269,4437991⟩,
  ⟨4195156,4437884⟩,
  ⟨4195043,4437777⟩,
  ⟨4194930,4437669⟩,
  ⟨4194817,4437562⟩,
  ⟨4194705,4437455⟩,
  ⟨4194592,4437348⟩,
  ⟨4194479,4437241⟩,
  ⟨4194366,4437134⟩,
  ⟨4194254,4437027⟩,
  ⟨4194141,4436920⟩,
  ⟨4194028,4436813⟩,
  ⟨4193916,4436706⟩,
  ⟨4193803,4436599⟩,
  ⟨4193691,4436492⟩,
  ⟨4193578,4436385⟩,
  ⟨4193466,4436278⟩,
  ⟨4193353,4436171⟩
]

theorem screenB585100Block04000_04032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04000 screenB585100Boundary04032 screenB585100Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4000 screenB585100Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04032_04064 : List CellEndpoint := [
  ⟨4193241,4436064⟩,
  ⟨4193128,4435957⟩,
  ⟨4193016,4435850⟩,
  ⟨4192903,4435744⟩,
  ⟨4192791,4435637⟩,
  ⟨4192679,4435530⟩,
  ⟨4192566,4435424⟩,
  ⟨4192454,4435317⟩,
  ⟨4192342,4435210⟩,
  ⟨4192230,4435104⟩,
  ⟨4192117,4434997⟩,
  ⟨4192005,4434890⟩,
  ⟨4191893,4434784⟩,
  ⟨4191781,4434677⟩,
  ⟨4191669,4434571⟩,
  ⟨4191557,4434464⟩,
  ⟨4191445,4434358⟩,
  ⟨4191333,4434251⟩,
  ⟨4191221,4434145⟩,
  ⟨4191109,4434039⟩,
  ⟨4190997,4433932⟩,
  ⟨4190885,4433826⟩,
  ⟨4190773,4433720⟩,
  ⟨4190661,4433613⟩,
  ⟨4190549,4433507⟩,
  ⟨4190437,4433401⟩,
  ⟨4190326,4433294⟩,
  ⟨4190214,4433188⟩,
  ⟨4190102,4433082⟩,
  ⟨4189990,4432976⟩,
  ⟨4189879,4432870⟩,
  ⟨4189767,4432764⟩
]

theorem screenB585100Block04032_04064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04032 screenB585100Boundary04064 screenB585100Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4032 screenB585100Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows04064_04096 : List CellEndpoint := [
  ⟨4189655,4432658⟩,
  ⟨4189544,4432552⟩,
  ⟨4189432,4432446⟩,
  ⟨4189320,4432340⟩,
  ⟨4189209,4432234⟩,
  ⟨4189097,4432128⟩,
  ⟨4188986,4432022⟩,
  ⟨4188874,4431916⟩,
  ⟨4188763,4431810⟩,
  ⟨4188651,4431704⟩,
  ⟨4188540,4431598⟩,
  ⟨4188429,4431492⟩,
  ⟨4188317,4431386⟩,
  ⟨4188206,4431281⟩,
  ⟨4188094,4431175⟩,
  ⟨4187983,4431069⟩,
  ⟨4187872,4430964⟩,
  ⟨4187761,4430858⟩,
  ⟨4187649,4430752⟩,
  ⟨4187538,4430647⟩,
  ⟨4187427,4430541⟩,
  ⟨4187316,4430435⟩,
  ⟨4187205,4430330⟩,
  ⟨4187094,4430224⟩,
  ⟨4186983,4430119⟩,
  ⟨4186872,4430013⟩,
  ⟨4186761,4429908⟩,
  ⟨4186650,4429802⟩,
  ⟨4186539,4429697⟩,
  ⟨4186428,4429592⟩,
  ⟨4186317,4429486⟩,
  ⟨4186206,4429381⟩
]

theorem screenB585100Block04064_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04064 screenB585100Boundary04096 screenB585100Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 4064 screenB585100Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows03072_03136 : List CellEndpoint := screenB585100Rows03072_03104++screenB585100Rows03104_03136
theorem screenB585100Block03072_03136 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary03136 screenB585100Rows03072_03136 :=
  screenB585100Block03072_03104.append screenB585100Block03104_03136

def screenB585100Rows03136_03200 : List CellEndpoint := screenB585100Rows03136_03168++screenB585100Rows03168_03200
theorem screenB585100Block03136_03200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03136 screenB585100Boundary03200 screenB585100Rows03136_03200 :=
  screenB585100Block03136_03168.append screenB585100Block03168_03200

def screenB585100Rows03072_03200 : List CellEndpoint := screenB585100Rows03072_03136++screenB585100Rows03136_03200
theorem screenB585100Block03072_03200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary03200 screenB585100Rows03072_03200 :=
  screenB585100Block03072_03136.append screenB585100Block03136_03200

def screenB585100Rows03200_03264 : List CellEndpoint := screenB585100Rows03200_03232++screenB585100Rows03232_03264
theorem screenB585100Block03200_03264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03200 screenB585100Boundary03264 screenB585100Rows03200_03264 :=
  screenB585100Block03200_03232.append screenB585100Block03232_03264

def screenB585100Rows03264_03328 : List CellEndpoint := screenB585100Rows03264_03296++screenB585100Rows03296_03328
theorem screenB585100Block03264_03328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03264 screenB585100Boundary03328 screenB585100Rows03264_03328 :=
  screenB585100Block03264_03296.append screenB585100Block03296_03328

def screenB585100Rows03200_03328 : List CellEndpoint := screenB585100Rows03200_03264++screenB585100Rows03264_03328
theorem screenB585100Block03200_03328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03200 screenB585100Boundary03328 screenB585100Rows03200_03328 :=
  screenB585100Block03200_03264.append screenB585100Block03264_03328

def screenB585100Rows03072_03328 : List CellEndpoint := screenB585100Rows03072_03200++screenB585100Rows03200_03328
theorem screenB585100Block03072_03328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary03328 screenB585100Rows03072_03328 :=
  screenB585100Block03072_03200.append screenB585100Block03200_03328

def screenB585100Rows03328_03392 : List CellEndpoint := screenB585100Rows03328_03360++screenB585100Rows03360_03392
theorem screenB585100Block03328_03392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03328 screenB585100Boundary03392 screenB585100Rows03328_03392 :=
  screenB585100Block03328_03360.append screenB585100Block03360_03392

def screenB585100Rows03392_03456 : List CellEndpoint := screenB585100Rows03392_03424++screenB585100Rows03424_03456
theorem screenB585100Block03392_03456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03392 screenB585100Boundary03456 screenB585100Rows03392_03456 :=
  screenB585100Block03392_03424.append screenB585100Block03424_03456

def screenB585100Rows03328_03456 : List CellEndpoint := screenB585100Rows03328_03392++screenB585100Rows03392_03456
theorem screenB585100Block03328_03456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03328 screenB585100Boundary03456 screenB585100Rows03328_03456 :=
  screenB585100Block03328_03392.append screenB585100Block03392_03456

def screenB585100Rows03456_03520 : List CellEndpoint := screenB585100Rows03456_03488++screenB585100Rows03488_03520
theorem screenB585100Block03456_03520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03456 screenB585100Boundary03520 screenB585100Rows03456_03520 :=
  screenB585100Block03456_03488.append screenB585100Block03488_03520

def screenB585100Rows03520_03584 : List CellEndpoint := screenB585100Rows03520_03552++screenB585100Rows03552_03584
theorem screenB585100Block03520_03584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03520 screenB585100Boundary03584 screenB585100Rows03520_03584 :=
  screenB585100Block03520_03552.append screenB585100Block03552_03584

def screenB585100Rows03456_03584 : List CellEndpoint := screenB585100Rows03456_03520++screenB585100Rows03520_03584
theorem screenB585100Block03456_03584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03456 screenB585100Boundary03584 screenB585100Rows03456_03584 :=
  screenB585100Block03456_03520.append screenB585100Block03520_03584

def screenB585100Rows03328_03584 : List CellEndpoint := screenB585100Rows03328_03456++screenB585100Rows03456_03584
theorem screenB585100Block03328_03584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03328 screenB585100Boundary03584 screenB585100Rows03328_03584 :=
  screenB585100Block03328_03456.append screenB585100Block03456_03584

def screenB585100Rows03072_03584 : List CellEndpoint := screenB585100Rows03072_03328++screenB585100Rows03328_03584
theorem screenB585100Block03072_03584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary03584 screenB585100Rows03072_03584 :=
  screenB585100Block03072_03328.append screenB585100Block03328_03584

def screenB585100Rows03584_03648 : List CellEndpoint := screenB585100Rows03584_03616++screenB585100Rows03616_03648
theorem screenB585100Block03584_03648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03584 screenB585100Boundary03648 screenB585100Rows03584_03648 :=
  screenB585100Block03584_03616.append screenB585100Block03616_03648

def screenB585100Rows03648_03712 : List CellEndpoint := screenB585100Rows03648_03680++screenB585100Rows03680_03712
theorem screenB585100Block03648_03712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03648 screenB585100Boundary03712 screenB585100Rows03648_03712 :=
  screenB585100Block03648_03680.append screenB585100Block03680_03712

def screenB585100Rows03584_03712 : List CellEndpoint := screenB585100Rows03584_03648++screenB585100Rows03648_03712
theorem screenB585100Block03584_03712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03584 screenB585100Boundary03712 screenB585100Rows03584_03712 :=
  screenB585100Block03584_03648.append screenB585100Block03648_03712

def screenB585100Rows03712_03776 : List CellEndpoint := screenB585100Rows03712_03744++screenB585100Rows03744_03776
theorem screenB585100Block03712_03776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03712 screenB585100Boundary03776 screenB585100Rows03712_03776 :=
  screenB585100Block03712_03744.append screenB585100Block03744_03776

def screenB585100Rows03776_03840 : List CellEndpoint := screenB585100Rows03776_03808++screenB585100Rows03808_03840
theorem screenB585100Block03776_03840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03776 screenB585100Boundary03840 screenB585100Rows03776_03840 :=
  screenB585100Block03776_03808.append screenB585100Block03808_03840

def screenB585100Rows03712_03840 : List CellEndpoint := screenB585100Rows03712_03776++screenB585100Rows03776_03840
theorem screenB585100Block03712_03840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03712 screenB585100Boundary03840 screenB585100Rows03712_03840 :=
  screenB585100Block03712_03776.append screenB585100Block03776_03840

def screenB585100Rows03584_03840 : List CellEndpoint := screenB585100Rows03584_03712++screenB585100Rows03712_03840
theorem screenB585100Block03584_03840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03584 screenB585100Boundary03840 screenB585100Rows03584_03840 :=
  screenB585100Block03584_03712.append screenB585100Block03712_03840

def screenB585100Rows03840_03904 : List CellEndpoint := screenB585100Rows03840_03872++screenB585100Rows03872_03904
theorem screenB585100Block03840_03904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03840 screenB585100Boundary03904 screenB585100Rows03840_03904 :=
  screenB585100Block03840_03872.append screenB585100Block03872_03904

def screenB585100Rows03904_03968 : List CellEndpoint := screenB585100Rows03904_03936++screenB585100Rows03936_03968
theorem screenB585100Block03904_03968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03904 screenB585100Boundary03968 screenB585100Rows03904_03968 :=
  screenB585100Block03904_03936.append screenB585100Block03936_03968

def screenB585100Rows03840_03968 : List CellEndpoint := screenB585100Rows03840_03904++screenB585100Rows03904_03968
theorem screenB585100Block03840_03968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03840 screenB585100Boundary03968 screenB585100Rows03840_03968 :=
  screenB585100Block03840_03904.append screenB585100Block03904_03968

def screenB585100Rows03968_04032 : List CellEndpoint := screenB585100Rows03968_04000++screenB585100Rows04000_04032
theorem screenB585100Block03968_04032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03968 screenB585100Boundary04032 screenB585100Rows03968_04032 :=
  screenB585100Block03968_04000.append screenB585100Block04000_04032

def screenB585100Rows04032_04096 : List CellEndpoint := screenB585100Rows04032_04064++screenB585100Rows04064_04096
theorem screenB585100Block04032_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04032 screenB585100Boundary04096 screenB585100Rows04032_04096 :=
  screenB585100Block04032_04064.append screenB585100Block04064_04096

def screenB585100Rows03968_04096 : List CellEndpoint := screenB585100Rows03968_04032++screenB585100Rows04032_04096
theorem screenB585100Block03968_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03968 screenB585100Boundary04096 screenB585100Rows03968_04096 :=
  screenB585100Block03968_04032.append screenB585100Block04032_04096

def screenB585100Rows03840_04096 : List CellEndpoint := screenB585100Rows03840_03968++screenB585100Rows03968_04096
theorem screenB585100Block03840_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03840 screenB585100Boundary04096 screenB585100Rows03840_04096 :=
  screenB585100Block03840_03968.append screenB585100Block03968_04096

def screenB585100Rows03584_04096 : List CellEndpoint := screenB585100Rows03584_03840++screenB585100Rows03840_04096
theorem screenB585100Block03584_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03584 screenB585100Boundary04096 screenB585100Rows03584_04096 :=
  screenB585100Block03584_03840.append screenB585100Block03840_04096

def screenB585100Rows03072_04096 : List CellEndpoint := screenB585100Rows03072_03584++screenB585100Rows03584_04096
theorem screenB585100Block03072_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary03072 screenB585100Boundary04096 screenB585100Rows03072_04096 :=
  screenB585100Block03072_03584.append screenB585100Block03584_04096

end V8.RealModel.ScreenGrid
