import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows05632_05664 : List CellEndpoint := [
  ⟨4047773,4298079⟩,
  ⟨4047690,4298000⟩,
  ⟨4047607,4297921⟩,
  ⟨4047524,4297843⟩,
  ⟨4047441,4297764⟩,
  ⟨4047358,4297685⟩,
  ⟨4047275,4297607⟩,
  ⟨4047192,4297528⟩,
  ⟨4047109,4297449⟩,
  ⟨4047026,4297371⟩,
  ⟨4046943,4297292⟩,
  ⟨4046860,4297214⟩,
  ⟨4046777,4297135⟩,
  ⟨4046694,4297057⟩,
  ⟨4046611,4296978⟩,
  ⟨4046528,4296899⟩,
  ⟨4046445,4296821⟩,
  ⟨4046362,4296742⟩,
  ⟨4046279,4296664⟩,
  ⟨4046196,4296585⟩,
  ⟨4046113,4296507⟩,
  ⟨4046030,4296428⟩,
  ⟨4045947,4296350⟩,
  ⟨4045864,4296271⟩,
  ⟨4045782,4296193⟩,
  ⟨4045699,4296115⟩,
  ⟨4045616,4296036⟩,
  ⟨4045533,4295958⟩,
  ⟨4045450,4295879⟩,
  ⟨4045368,4295801⟩,
  ⟨4045285,4295723⟩,
  ⟨4045202,4295644⟩
]

theorem screenA606900Block05632_05664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05632 screenA606900Boundary05664 screenA606900Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5632 screenA606900Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05664_05696 : List CellEndpoint := [
  ⟨4045119,4295566⟩,
  ⟨4045037,4295488⟩,
  ⟨4044954,4295409⟩,
  ⟨4044871,4295331⟩,
  ⟨4044789,4295253⟩,
  ⟨4044706,4295175⟩,
  ⟨4044623,4295096⟩,
  ⟨4044541,4295018⟩,
  ⟨4044458,4294940⟩,
  ⟨4044375,4294862⟩,
  ⟨4044293,4294783⟩,
  ⟨4044210,4294705⟩,
  ⟨4044128,4294627⟩,
  ⟨4044045,4294549⟩,
  ⟨4043962,4294471⟩,
  ⟨4043880,4294393⟩,
  ⟨4043797,4294314⟩,
  ⟨4043715,4294236⟩,
  ⟨4043632,4294158⟩,
  ⟨4043550,4294080⟩,
  ⟨4043467,4294002⟩,
  ⟨4043385,4293924⟩,
  ⟨4043303,4293846⟩,
  ⟨4043220,4293768⟩,
  ⟨4043138,4293690⟩,
  ⟨4043055,4293612⟩,
  ⟨4042973,4293534⟩,
  ⟨4042891,4293456⟩,
  ⟨4042808,4293378⟩,
  ⟨4042726,4293300⟩,
  ⟨4042643,4293222⟩,
  ⟨4042561,4293144⟩
]

theorem screenA606900Block05664_05696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05664 screenA606900Boundary05696 screenA606900Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5664 screenA606900Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05696_05728 : List CellEndpoint := [
  ⟨4042479,4293066⟩,
  ⟨4042396,4292988⟩,
  ⟨4042314,4292910⟩,
  ⟨4042232,4292832⟩,
  ⟨4042150,4292754⟩,
  ⟨4042067,4292676⟩,
  ⟨4041985,4292599⟩,
  ⟨4041903,4292521⟩,
  ⟨4041821,4292443⟩,
  ⟨4041738,4292365⟩,
  ⟨4041656,4292287⟩,
  ⟨4041574,4292209⟩,
  ⟨4041492,4292132⟩,
  ⟨4041410,4292054⟩,
  ⟨4041328,4291976⟩,
  ⟨4041246,4291898⟩,
  ⟨4041163,4291821⟩,
  ⟨4041081,4291743⟩,
  ⟨4040999,4291665⟩,
  ⟨4040917,4291588⟩,
  ⟨4040835,4291510⟩,
  ⟨4040753,4291432⟩,
  ⟨4040671,4291355⟩,
  ⟨4040589,4291277⟩,
  ⟨4040507,4291199⟩,
  ⟨4040425,4291122⟩,
  ⟨4040343,4291044⟩,
  ⟨4040261,4290966⟩,
  ⟨4040179,4290889⟩,
  ⟨4040097,4290811⟩,
  ⟨4040015,4290734⟩,
  ⟨4039933,4290656⟩
]

theorem screenA606900Block05696_05728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05696 screenA606900Boundary05728 screenA606900Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5696 screenA606900Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05728_05760 : List CellEndpoint := [
  ⟨4039851,4290579⟩,
  ⟨4039769,4290501⟩,
  ⟨4039688,4290424⟩,
  ⟨4039606,4290346⟩,
  ⟨4039524,4290269⟩,
  ⟨4039442,4290191⟩,
  ⟨4039360,4290114⟩,
  ⟨4039278,4290036⟩,
  ⟨4039197,4289959⟩,
  ⟨4039115,4289881⟩,
  ⟨4039033,4289804⟩,
  ⟨4038951,4289726⟩,
  ⟨4038869,4289649⟩,
  ⟨4038788,4289572⟩,
  ⟨4038706,4289494⟩,
  ⟨4038624,4289417⟩,
  ⟨4038543,4289340⟩,
  ⟨4038461,4289262⟩,
  ⟨4038379,4289185⟩,
  ⟨4038297,4289108⟩,
  ⟨4038216,4289030⟩,
  ⟨4038134,4288953⟩,
  ⟨4038053,4288876⟩,
  ⟨4037971,4288799⟩,
  ⟨4037889,4288721⟩,
  ⟨4037808,4288644⟩,
  ⟨4037726,4288567⟩,
  ⟨4037645,4288490⟩,
  ⟨4037563,4288412⟩,
  ⟨4037481,4288335⟩,
  ⟨4037400,4288258⟩,
  ⟨4037318,4288181⟩
]

theorem screenA606900Block05728_05760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05728 screenA606900Boundary05760 screenA606900Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5728 screenA606900Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05760_05792 : List CellEndpoint := [
  ⟨4037237,4288104⟩,
  ⟨4037155,4288027⟩,
  ⟨4037074,4287949⟩,
  ⟨4036993,4287872⟩,
  ⟨4036911,4287795⟩,
  ⟨4036830,4287718⟩,
  ⟨4036748,4287641⟩,
  ⟨4036667,4287564⟩,
  ⟨4036585,4287487⟩,
  ⟨4036504,4287410⟩,
  ⟨4036423,4287333⟩,
  ⟨4036341,4287256⟩,
  ⟨4036260,4287179⟩,
  ⟨4036179,4287102⟩,
  ⟨4036097,4287025⟩,
  ⟨4036016,4286948⟩,
  ⟨4035935,4286871⟩,
  ⟨4035853,4286794⟩,
  ⟨4035772,4286717⟩,
  ⟨4035691,4286640⟩,
  ⟨4035610,4286563⟩,
  ⟨4035528,4286486⟩,
  ⟨4035447,4286409⟩,
  ⟨4035366,4286333⟩,
  ⟨4035285,4286256⟩,
  ⟨4035203,4286179⟩,
  ⟨4035122,4286102⟩,
  ⟨4035041,4286025⟩,
  ⟨4034960,4285948⟩,
  ⟨4034879,4285872⟩,
  ⟨4034798,4285795⟩,
  ⟨4034717,4285718⟩
]

theorem screenA606900Block05760_05792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05760 screenA606900Boundary05792 screenA606900Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5760 screenA606900Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05792_05824 : List CellEndpoint := [
  ⟨4034636,4285641⟩,
  ⟨4034554,4285565⟩,
  ⟨4034473,4285488⟩,
  ⟨4034392,4285411⟩,
  ⟨4034311,4285334⟩,
  ⟨4034230,4285258⟩,
  ⟨4034149,4285181⟩,
  ⟨4034068,4285104⟩,
  ⟨4033987,4285028⟩,
  ⟨4033906,4284951⟩,
  ⟨4033825,4284874⟩,
  ⟨4033744,4284798⟩,
  ⟨4033663,4284721⟩,
  ⟨4033582,4284644⟩,
  ⟨4033501,4284568⟩,
  ⟨4033420,4284491⟩,
  ⟨4033340,4284415⟩,
  ⟨4033259,4284338⟩,
  ⟨4033178,4284262⟩,
  ⟨4033097,4284185⟩,
  ⟨4033016,4284109⟩,
  ⟨4032935,4284032⟩,
  ⟨4032854,4283956⟩,
  ⟨4032774,4283879⟩,
  ⟨4032693,4283803⟩,
  ⟨4032612,4283726⟩,
  ⟨4032531,4283650⟩,
  ⟨4032450,4283573⟩,
  ⟨4032370,4283497⟩,
  ⟨4032289,4283420⟩,
  ⟨4032208,4283344⟩,
  ⟨4032128,4283268⟩
]

theorem screenA606900Block05792_05824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05792 screenA606900Boundary05824 screenA606900Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5792 screenA606900Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05824_05856 : List CellEndpoint := [
  ⟨4032047,4283191⟩,
  ⟨4031966,4283115⟩,
  ⟨4031885,4283038⟩,
  ⟨4031805,4282962⟩,
  ⟨4031724,4282886⟩,
  ⟨4031644,4282809⟩,
  ⟨4031563,4282733⟩,
  ⟨4031482,4282657⟩,
  ⟨4031402,4282581⟩,
  ⟨4031321,4282504⟩,
  ⟨4031240,4282428⟩,
  ⟨4031160,4282352⟩,
  ⟨4031079,4282276⟩,
  ⟨4030999,4282199⟩,
  ⟨4030918,4282123⟩,
  ⟨4030838,4282047⟩,
  ⟨4030757,4281971⟩,
  ⟨4030677,4281895⟩,
  ⟨4030596,4281818⟩,
  ⟨4030516,4281742⟩,
  ⟨4030435,4281666⟩,
  ⟨4030355,4281590⟩,
  ⟨4030274,4281514⟩,
  ⟨4030194,4281438⟩,
  ⟨4030114,4281362⟩,
  ⟨4030033,4281285⟩,
  ⟨4029953,4281209⟩,
  ⟨4029872,4281133⟩,
  ⟨4029792,4281057⟩,
  ⟨4029712,4280981⟩,
  ⟨4029631,4280905⟩,
  ⟨4029551,4280829⟩
]

theorem screenA606900Block05824_05856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05824 screenA606900Boundary05856 screenA606900Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5824 screenA606900Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05856_05888 : List CellEndpoint := [
  ⟨4029471,4280753⟩,
  ⟨4029391,4280677⟩,
  ⟨4029310,4280601⟩,
  ⟨4029230,4280525⟩,
  ⟨4029150,4280449⟩,
  ⟨4029069,4280373⟩,
  ⟨4028989,4280297⟩,
  ⟨4028909,4280222⟩,
  ⟨4028829,4280146⟩,
  ⟨4028749,4280070⟩,
  ⟨4028668,4279994⟩,
  ⟨4028588,4279918⟩,
  ⟨4028508,4279842⟩,
  ⟨4028428,4279766⟩,
  ⟨4028348,4279690⟩,
  ⟨4028268,4279615⟩,
  ⟨4028187,4279539⟩,
  ⟨4028107,4279463⟩,
  ⟨4028027,4279387⟩,
  ⟨4027947,4279311⟩,
  ⟨4027867,4279236⟩,
  ⟨4027787,4279160⟩,
  ⟨4027707,4279084⟩,
  ⟨4027627,4279008⟩,
  ⟨4027547,4278933⟩,
  ⟨4027467,4278857⟩,
  ⟨4027387,4278781⟩,
  ⟨4027307,4278706⟩,
  ⟨4027227,4278630⟩,
  ⟨4027147,4278554⟩,
  ⟨4027067,4278479⟩,
  ⟨4026987,4278403⟩
]

theorem screenA606900Block05856_05888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05856 screenA606900Boundary05888 screenA606900Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5856 screenA606900Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05888_05920 : List CellEndpoint := [
  ⟨4026907,4278327⟩,
  ⟨4026827,4278252⟩,
  ⟨4026748,4278176⟩,
  ⟨4026668,4278100⟩,
  ⟨4026588,4278025⟩,
  ⟨4026508,4277949⟩,
  ⟨4026428,4277874⟩,
  ⟨4026348,4277798⟩,
  ⟨4026268,4277723⟩,
  ⟨4026189,4277647⟩,
  ⟨4026109,4277572⟩,
  ⟨4026029,4277496⟩,
  ⟨4025949,4277421⟩,
  ⟨4025869,4277345⟩,
  ⟨4025790,4277270⟩,
  ⟨4025710,4277194⟩,
  ⟨4025630,4277119⟩,
  ⟨4025551,4277043⟩,
  ⟨4025471,4276968⟩,
  ⟨4025391,4276892⟩,
  ⟨4025311,4276817⟩,
  ⟨4025232,4276742⟩,
  ⟨4025152,4276666⟩,
  ⟨4025072,4276591⟩,
  ⟨4024993,4276516⟩,
  ⟨4024913,4276440⟩,
  ⟨4024834,4276365⟩,
  ⟨4024754,4276290⟩,
  ⟨4024674,4276214⟩,
  ⟨4024595,4276139⟩,
  ⟨4024515,4276064⟩,
  ⟨4024436,4275988⟩
]

theorem screenA606900Block05888_05920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05888 screenA606900Boundary05920 screenA606900Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5888 screenA606900Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05920_05952 : List CellEndpoint := [
  ⟨4024356,4275913⟩,
  ⟨4024277,4275838⟩,
  ⟨4024197,4275763⟩,
  ⟨4024118,4275688⟩,
  ⟨4024038,4275612⟩,
  ⟨4023959,4275537⟩,
  ⟨4023879,4275462⟩,
  ⟨4023800,4275387⟩,
  ⟨4023720,4275312⟩,
  ⟨4023641,4275236⟩,
  ⟨4023561,4275161⟩,
  ⟨4023482,4275086⟩,
  ⟨4023403,4275011⟩,
  ⟨4023323,4274936⟩,
  ⟨4023244,4274861⟩,
  ⟨4023165,4274786⟩,
  ⟨4023085,4274711⟩,
  ⟨4023006,4274636⟩,
  ⟨4022927,4274561⟩,
  ⟨4022847,4274485⟩,
  ⟨4022768,4274410⟩,
  ⟨4022689,4274335⟩,
  ⟨4022609,4274260⟩,
  ⟨4022530,4274185⟩,
  ⟨4022451,4274110⟩,
  ⟨4022372,4274035⟩,
  ⟨4022292,4273960⟩,
  ⟨4022213,4273886⟩,
  ⟨4022134,4273811⟩,
  ⟨4022055,4273736⟩,
  ⟨4021976,4273661⟩,
  ⟨4021896,4273586⟩
]

theorem screenA606900Block05920_05952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05920 screenA606900Boundary05952 screenA606900Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5920 screenA606900Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05952_05984 : List CellEndpoint := [
  ⟨4021817,4273511⟩,
  ⟨4021738,4273436⟩,
  ⟨4021659,4273361⟩,
  ⟨4021580,4273286⟩,
  ⟨4021501,4273211⟩,
  ⟨4021422,4273137⟩,
  ⟨4021343,4273062⟩,
  ⟨4021264,4272987⟩,
  ⟨4021185,4272912⟩,
  ⟨4021105,4272837⟩,
  ⟨4021026,4272763⟩,
  ⟨4020947,4272688⟩,
  ⟨4020868,4272613⟩,
  ⟨4020789,4272538⟩,
  ⟨4020710,4272464⟩,
  ⟨4020631,4272389⟩,
  ⟨4020552,4272314⟩,
  ⟨4020473,4272239⟩,
  ⟨4020395,4272165⟩,
  ⟨4020316,4272090⟩,
  ⟨4020237,4272015⟩,
  ⟨4020158,4271941⟩,
  ⟨4020079,4271866⟩,
  ⟨4020000,4271792⟩,
  ⟨4019921,4271717⟩,
  ⟨4019842,4271642⟩,
  ⟨4019763,4271568⟩,
  ⟨4019685,4271493⟩,
  ⟨4019606,4271419⟩,
  ⟨4019527,4271344⟩,
  ⟨4019448,4271269⟩,
  ⟨4019369,4271195⟩
]

theorem screenA606900Block05952_05984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05952 screenA606900Boundary05984 screenA606900Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5952 screenA606900Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05984_06016 : List CellEndpoint := [
  ⟨4019291,4271120⟩,
  ⟨4019212,4271046⟩,
  ⟨4019133,4270971⟩,
  ⟨4019054,4270897⟩,
  ⟨4018976,4270822⟩,
  ⟨4018897,4270748⟩,
  ⟨4018818,4270673⟩,
  ⟨4018739,4270599⟩,
  ⟨4018661,4270525⟩,
  ⟨4018582,4270450⟩,
  ⟨4018503,4270376⟩,
  ⟨4018425,4270301⟩,
  ⟨4018346,4270227⟩,
  ⟨4018268,4270152⟩,
  ⟨4018189,4270078⟩,
  ⟨4018110,4270004⟩,
  ⟨4018032,4269929⟩,
  ⟨4017953,4269855⟩,
  ⟨4017875,4269781⟩,
  ⟨4017796,4269706⟩,
  ⟨4017717,4269632⟩,
  ⟨4017639,4269558⟩,
  ⟨4017560,4269484⟩,
  ⟨4017482,4269409⟩,
  ⟨4017403,4269335⟩,
  ⟨4017325,4269261⟩,
  ⟨4017246,4269186⟩,
  ⟨4017168,4269112⟩,
  ⟨4017090,4269038⟩,
  ⟨4017011,4268964⟩,
  ⟨4016933,4268890⟩,
  ⟨4016854,4268815⟩
]

theorem screenA606900Block05984_06016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05984 screenA606900Boundary06016 screenA606900Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 5984 screenA606900Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06016_06048 : List CellEndpoint := [
  ⟨4016776,4268741⟩,
  ⟨4016697,4268667⟩,
  ⟨4016619,4268593⟩,
  ⟨4016541,4268519⟩,
  ⟨4016462,4268445⟩,
  ⟨4016384,4268371⟩,
  ⟨4016306,4268296⟩,
  ⟨4016227,4268222⟩,
  ⟨4016149,4268148⟩,
  ⟨4016071,4268074⟩,
  ⟨4015992,4268000⟩,
  ⟨4015914,4267926⟩,
  ⟨4015836,4267852⟩,
  ⟨4015758,4267778⟩,
  ⟨4015679,4267704⟩,
  ⟨4015601,4267630⟩,
  ⟨4015523,4267556⟩,
  ⟨4015445,4267482⟩,
  ⟨4015367,4267408⟩,
  ⟨4015288,4267334⟩,
  ⟨4015210,4267260⟩,
  ⟨4015132,4267186⟩,
  ⟨4015054,4267112⟩,
  ⟨4014976,4267038⟩,
  ⟨4014898,4266964⟩,
  ⟨4014819,4266891⟩,
  ⟨4014741,4266817⟩,
  ⟨4014663,4266743⟩,
  ⟨4014585,4266669⟩,
  ⟨4014507,4266595⟩,
  ⟨4014429,4266521⟩,
  ⟨4014351,4266447⟩
]

theorem screenA606900Block06016_06048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06016 screenA606900Boundary06048 screenA606900Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6016 screenA606900Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06048_06080 : List CellEndpoint := [
  ⟨4014273,4266374⟩,
  ⟨4014195,4266300⟩,
  ⟨4014117,4266226⟩,
  ⟨4014039,4266152⟩,
  ⟨4013961,4266078⟩,
  ⟨4013883,4266005⟩,
  ⟨4013805,4265931⟩,
  ⟨4013727,4265857⟩,
  ⟨4013649,4265783⟩,
  ⟨4013571,4265710⟩,
  ⟨4013493,4265636⟩,
  ⟨4013415,4265562⟩,
  ⟨4013337,4265489⟩,
  ⟨4013260,4265415⟩,
  ⟨4013182,4265341⟩,
  ⟨4013104,4265268⟩,
  ⟨4013026,4265194⟩,
  ⟨4012948,4265120⟩,
  ⟨4012870,4265047⟩,
  ⟨4012792,4264973⟩,
  ⟨4012715,4264900⟩,
  ⟨4012637,4264826⟩,
  ⟨4012559,4264752⟩,
  ⟨4012481,4264679⟩,
  ⟨4012404,4264605⟩,
  ⟨4012326,4264532⟩,
  ⟨4012248,4264458⟩,
  ⟨4012170,4264385⟩,
  ⟨4012093,4264311⟩,
  ⟨4012015,4264238⟩,
  ⟨4011937,4264164⟩,
  ⟨4011860,4264091⟩
]

theorem screenA606900Block06048_06080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06048 screenA606900Boundary06080 screenA606900Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6048 screenA606900Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06080_06112 : List CellEndpoint := [
  ⟨4011782,4264017⟩,
  ⟨4011704,4263944⟩,
  ⟨4011627,4263870⟩,
  ⟨4011549,4263797⟩,
  ⟨4011471,4263724⟩,
  ⟨4011394,4263650⟩,
  ⟨4011316,4263577⟩,
  ⟨4011238,4263503⟩,
  ⟨4011161,4263430⟩,
  ⟨4011083,4263357⟩,
  ⟨4011006,4263283⟩,
  ⟨4010928,4263210⟩,
  ⟨4010851,4263137⟩,
  ⟨4010773,4263063⟩,
  ⟨4010696,4262990⟩,
  ⟨4010618,4262917⟩,
  ⟨4010541,4262843⟩,
  ⟨4010463,4262770⟩,
  ⟨4010386,4262697⟩,
  ⟨4010308,4262624⟩,
  ⟨4010231,4262550⟩,
  ⟨4010153,4262477⟩,
  ⟨4010076,4262404⟩,
  ⟨4009999,4262331⟩,
  ⟨4009921,4262257⟩,
  ⟨4009844,4262184⟩,
  ⟨4009766,4262111⟩,
  ⟨4009689,4262038⟩,
  ⟨4009612,4261965⟩,
  ⟨4009534,4261892⟩,
  ⟨4009457,4261818⟩,
  ⟨4009380,4261745⟩
]

theorem screenA606900Block06080_06112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06080 screenA606900Boundary06112 screenA606900Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6080 screenA606900Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06112_06144 : List CellEndpoint := [
  ⟨4009302,4261672⟩,
  ⟨4009225,4261599⟩,
  ⟨4009148,4261526⟩,
  ⟨4009071,4261453⟩,
  ⟨4008993,4261380⟩,
  ⟨4008916,4261307⟩,
  ⟨4008839,4261234⟩,
  ⟨4008762,4261161⟩,
  ⟨4008684,4261088⟩,
  ⟨4008607,4261015⟩,
  ⟨4008530,4260942⟩,
  ⟨4008453,4260869⟩,
  ⟨4008376,4260796⟩,
  ⟨4008298,4260723⟩,
  ⟨4008221,4260650⟩,
  ⟨4008144,4260577⟩,
  ⟨4008067,4260504⟩,
  ⟨4007990,4260431⟩,
  ⟨4007913,4260358⟩,
  ⟨4007836,4260285⟩,
  ⟨4007759,4260212⟩,
  ⟨4007681,4260139⟩,
  ⟨4007604,4260066⟩,
  ⟨4007527,4259993⟩,
  ⟨4007450,4259921⟩,
  ⟨4007373,4259848⟩,
  ⟨4007296,4259775⟩,
  ⟨4007219,4259702⟩,
  ⟨4007142,4259629⟩,
  ⟨4007065,4259556⟩,
  ⟨4006988,4259484⟩,
  ⟨4006911,4259411⟩
]

theorem screenA606900Block06112_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06112 screenA606900Boundary06144 screenA606900Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6112 screenA606900Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows05632_05696 : List CellEndpoint := screenA606900Rows05632_05664++screenA606900Rows05664_05696
theorem screenA606900Block05632_05696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05632 screenA606900Boundary05696 screenA606900Rows05632_05696 :=
  screenA606900Block05632_05664.append screenA606900Block05664_05696

def screenA606900Rows05696_05760 : List CellEndpoint := screenA606900Rows05696_05728++screenA606900Rows05728_05760
theorem screenA606900Block05696_05760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05696 screenA606900Boundary05760 screenA606900Rows05696_05760 :=
  screenA606900Block05696_05728.append screenA606900Block05728_05760

def screenA606900Rows05632_05760 : List CellEndpoint := screenA606900Rows05632_05696++screenA606900Rows05696_05760
theorem screenA606900Block05632_05760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05632 screenA606900Boundary05760 screenA606900Rows05632_05760 :=
  screenA606900Block05632_05696.append screenA606900Block05696_05760

def screenA606900Rows05760_05824 : List CellEndpoint := screenA606900Rows05760_05792++screenA606900Rows05792_05824
theorem screenA606900Block05760_05824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05760 screenA606900Boundary05824 screenA606900Rows05760_05824 :=
  screenA606900Block05760_05792.append screenA606900Block05792_05824

def screenA606900Rows05824_05888 : List CellEndpoint := screenA606900Rows05824_05856++screenA606900Rows05856_05888
theorem screenA606900Block05824_05888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05824 screenA606900Boundary05888 screenA606900Rows05824_05888 :=
  screenA606900Block05824_05856.append screenA606900Block05856_05888

def screenA606900Rows05760_05888 : List CellEndpoint := screenA606900Rows05760_05824++screenA606900Rows05824_05888
theorem screenA606900Block05760_05888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05760 screenA606900Boundary05888 screenA606900Rows05760_05888 :=
  screenA606900Block05760_05824.append screenA606900Block05824_05888

def screenA606900Rows05632_05888 : List CellEndpoint := screenA606900Rows05632_05760++screenA606900Rows05760_05888
theorem screenA606900Block05632_05888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05632 screenA606900Boundary05888 screenA606900Rows05632_05888 :=
  screenA606900Block05632_05760.append screenA606900Block05760_05888

def screenA606900Rows05888_05952 : List CellEndpoint := screenA606900Rows05888_05920++screenA606900Rows05920_05952
theorem screenA606900Block05888_05952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05888 screenA606900Boundary05952 screenA606900Rows05888_05952 :=
  screenA606900Block05888_05920.append screenA606900Block05920_05952

def screenA606900Rows05952_06016 : List CellEndpoint := screenA606900Rows05952_05984++screenA606900Rows05984_06016
theorem screenA606900Block05952_06016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05952 screenA606900Boundary06016 screenA606900Rows05952_06016 :=
  screenA606900Block05952_05984.append screenA606900Block05984_06016

def screenA606900Rows05888_06016 : List CellEndpoint := screenA606900Rows05888_05952++screenA606900Rows05952_06016
theorem screenA606900Block05888_06016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05888 screenA606900Boundary06016 screenA606900Rows05888_06016 :=
  screenA606900Block05888_05952.append screenA606900Block05952_06016

def screenA606900Rows06016_06080 : List CellEndpoint := screenA606900Rows06016_06048++screenA606900Rows06048_06080
theorem screenA606900Block06016_06080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06016 screenA606900Boundary06080 screenA606900Rows06016_06080 :=
  screenA606900Block06016_06048.append screenA606900Block06048_06080

def screenA606900Rows06080_06144 : List CellEndpoint := screenA606900Rows06080_06112++screenA606900Rows06112_06144
theorem screenA606900Block06080_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06080 screenA606900Boundary06144 screenA606900Rows06080_06144 :=
  screenA606900Block06080_06112.append screenA606900Block06112_06144

def screenA606900Rows06016_06144 : List CellEndpoint := screenA606900Rows06016_06080++screenA606900Rows06080_06144
theorem screenA606900Block06016_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06016 screenA606900Boundary06144 screenA606900Rows06016_06144 :=
  screenA606900Block06016_06080.append screenA606900Block06080_06144

def screenA606900Rows05888_06144 : List CellEndpoint := screenA606900Rows05888_06016++screenA606900Rows06016_06144
theorem screenA606900Block05888_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05888 screenA606900Boundary06144 screenA606900Rows05888_06144 :=
  screenA606900Block05888_06016.append screenA606900Block06016_06144

def screenA606900Rows05632_06144 : List CellEndpoint := screenA606900Rows05632_05888++screenA606900Rows05888_06144
theorem screenA606900Block05632_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05632 screenA606900Boundary06144 screenA606900Rows05632_06144 :=
  screenA606900Block05632_05888.append screenA606900Block05888_06144

end V8.RealModel.ScreenGrid
