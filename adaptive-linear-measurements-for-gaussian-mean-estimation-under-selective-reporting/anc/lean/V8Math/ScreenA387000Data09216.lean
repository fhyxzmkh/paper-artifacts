import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows09216_09248 : List CellEndpoint := [
  ⟨3691593,3963171⟩,
  ⟨3691537,3963119⟩,
  ⟨3691481,3963067⟩,
  ⟨3691425,3963016⟩,
  ⟨3691370,3962964⟩,
  ⟨3691314,3962912⟩,
  ⟨3691258,3962860⟩,
  ⟨3691202,3962809⟩,
  ⟨3691147,3962757⟩,
  ⟨3691091,3962705⟩,
  ⟨3691035,3962653⟩,
  ⟨3690979,3962602⟩,
  ⟨3690924,3962550⟩,
  ⟨3690868,3962498⟩,
  ⟨3690812,3962446⟩,
  ⟨3690756,3962395⟩,
  ⟨3690701,3962343⟩,
  ⟨3690645,3962291⟩,
  ⟨3690589,3962240⟩,
  ⟨3690534,3962188⟩,
  ⟨3690478,3962136⟩,
  ⟨3690422,3962084⟩,
  ⟨3690367,3962033⟩,
  ⟨3690311,3961981⟩,
  ⟨3690255,3961929⟩,
  ⟨3690200,3961878⟩,
  ⟨3690144,3961826⟩,
  ⟨3690088,3961774⟩,
  ⟨3690033,3961723⟩,
  ⟨3689977,3961671⟩,
  ⟨3689921,3961620⟩,
  ⟨3689866,3961568⟩
]

theorem screenA387000Block09216_09248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary09248 screenA387000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9216 screenA387000Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09248_09280 : List CellEndpoint := [
  ⟨3689810,3961516⟩,
  ⟨3689754,3961465⟩,
  ⟨3689699,3961413⟩,
  ⟨3689643,3961361⟩,
  ⟨3689587,3961310⟩,
  ⟨3689532,3961258⟩,
  ⟨3689476,3961207⟩,
  ⟨3689421,3961155⟩,
  ⟨3689365,3961103⟩,
  ⟨3689309,3961052⟩,
  ⟨3689254,3961000⟩,
  ⟨3689198,3960949⟩,
  ⟨3689143,3960897⟩,
  ⟨3689087,3960846⟩,
  ⟨3689032,3960794⟩,
  ⟨3688976,3960742⟩,
  ⟨3688920,3960691⟩,
  ⟨3688865,3960639⟩,
  ⟨3688809,3960588⟩,
  ⟨3688754,3960536⟩,
  ⟨3688698,3960485⟩,
  ⟨3688643,3960433⟩,
  ⟨3688587,3960382⟩,
  ⟨3688532,3960330⟩,
  ⟨3688476,3960279⟩,
  ⟨3688421,3960227⟩,
  ⟨3688365,3960176⟩,
  ⟨3688310,3960124⟩,
  ⟨3688254,3960073⟩,
  ⟨3688199,3960021⟩,
  ⟨3688143,3959970⟩,
  ⟨3688088,3959918⟩
]

theorem screenA387000Block09248_09280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09248 screenA387000Boundary09280 screenA387000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9248 screenA387000Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09280_09312 : List CellEndpoint := [
  ⟨3688032,3959867⟩,
  ⟨3687977,3959815⟩,
  ⟨3687921,3959764⟩,
  ⟨3687866,3959712⟩,
  ⟨3687810,3959661⟩,
  ⟨3687755,3959609⟩,
  ⟨3687699,3959558⟩,
  ⟨3687644,3959507⟩,
  ⟨3687588,3959455⟩,
  ⟨3687533,3959404⟩,
  ⟨3687478,3959352⟩,
  ⟨3687422,3959301⟩,
  ⟨3687367,3959249⟩,
  ⟨3687311,3959198⟩,
  ⟨3687256,3959147⟩,
  ⟨3687201,3959095⟩,
  ⟨3687145,3959044⟩,
  ⟨3687090,3958993⟩,
  ⟨3687034,3958941⟩,
  ⟨3686979,3958890⟩,
  ⟨3686924,3958838⟩,
  ⟨3686868,3958787⟩,
  ⟨3686813,3958736⟩,
  ⟨3686757,3958684⟩,
  ⟨3686702,3958633⟩,
  ⟨3686647,3958582⟩,
  ⟨3686591,3958530⟩,
  ⟨3686536,3958479⟩,
  ⟨3686481,3958428⟩,
  ⟨3686425,3958376⟩,
  ⟨3686370,3958325⟩,
  ⟨3686315,3958274⟩
]

theorem screenA387000Block09280_09312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09280 screenA387000Boundary09312 screenA387000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9280 screenA387000Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09312_09344 : List CellEndpoint := [
  ⟨3686259,3958222⟩,
  ⟨3686204,3958171⟩,
  ⟨3686149,3958120⟩,
  ⟨3686093,3958068⟩,
  ⟨3686038,3958017⟩,
  ⟨3685983,3957966⟩,
  ⟨3685928,3957915⟩,
  ⟨3685872,3957863⟩,
  ⟨3685817,3957812⟩,
  ⟨3685762,3957761⟩,
  ⟨3685707,3957709⟩,
  ⟨3685651,3957658⟩,
  ⟨3685596,3957607⟩,
  ⟨3685541,3957556⟩,
  ⟨3685485,3957504⟩,
  ⟨3685430,3957453⟩,
  ⟨3685375,3957402⟩,
  ⟨3685320,3957351⟩,
  ⟨3685264,3957299⟩,
  ⟨3685209,3957248⟩,
  ⟨3685154,3957197⟩,
  ⟨3685099,3957146⟩,
  ⟨3685044,3957095⟩,
  ⟨3684988,3957043⟩,
  ⟨3684933,3956992⟩,
  ⟨3684878,3956941⟩,
  ⟨3684823,3956890⟩,
  ⟨3684768,3956839⟩,
  ⟨3684712,3956788⟩,
  ⟨3684657,3956736⟩,
  ⟨3684602,3956685⟩,
  ⟨3684547,3956634⟩
]

theorem screenA387000Block09312_09344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09312 screenA387000Boundary09344 screenA387000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9312 screenA387000Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09344_09376 : List CellEndpoint := [
  ⟨3684492,3956583⟩,
  ⟨3684437,3956532⟩,
  ⟨3684381,3956481⟩,
  ⟨3684326,3956429⟩,
  ⟨3684271,3956378⟩,
  ⟨3684216,3956327⟩,
  ⟨3684161,3956276⟩,
  ⟨3684106,3956225⟩,
  ⟨3684051,3956174⟩,
  ⟨3683996,3956123⟩,
  ⟨3683940,3956072⟩,
  ⟨3683885,3956020⟩,
  ⟨3683830,3955969⟩,
  ⟨3683775,3955918⟩,
  ⟨3683720,3955867⟩,
  ⟨3683665,3955816⟩,
  ⟨3683610,3955765⟩,
  ⟨3683555,3955714⟩,
  ⟨3683500,3955663⟩,
  ⟨3683445,3955612⟩,
  ⟨3683390,3955561⟩,
  ⟨3683335,3955510⟩,
  ⟨3683279,3955459⟩,
  ⟨3683224,3955408⟩,
  ⟨3683169,3955357⟩,
  ⟨3683114,3955306⟩,
  ⟨3683059,3955254⟩,
  ⟨3683004,3955203⟩,
  ⟨3682949,3955152⟩,
  ⟨3682894,3955101⟩,
  ⟨3682839,3955050⟩,
  ⟨3682784,3954999⟩
]

theorem screenA387000Block09344_09376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09344 screenA387000Boundary09376 screenA387000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9344 screenA387000Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09376_09408 : List CellEndpoint := [
  ⟨3682729,3954948⟩,
  ⟨3682674,3954897⟩,
  ⟨3682619,3954846⟩,
  ⟨3682564,3954795⟩,
  ⟨3682509,3954744⟩,
  ⟨3682454,3954693⟩,
  ⟨3682399,3954643⟩,
  ⟨3682344,3954592⟩,
  ⟨3682289,3954541⟩,
  ⟨3682234,3954490⟩,
  ⟨3682179,3954439⟩,
  ⟨3682124,3954388⟩,
  ⟨3682069,3954337⟩,
  ⟨3682014,3954286⟩,
  ⟨3681960,3954235⟩,
  ⟨3681905,3954184⟩,
  ⟨3681850,3954133⟩,
  ⟨3681795,3954082⟩,
  ⟨3681740,3954031⟩,
  ⟨3681685,3953980⟩,
  ⟨3681630,3953929⟩,
  ⟨3681575,3953879⟩,
  ⟨3681520,3953828⟩,
  ⟨3681465,3953777⟩,
  ⟨3681410,3953726⟩,
  ⟨3681355,3953675⟩,
  ⟨3681301,3953624⟩,
  ⟨3681246,3953573⟩,
  ⟨3681191,3953522⟩,
  ⟨3681136,3953471⟩,
  ⟨3681081,3953421⟩,
  ⟨3681026,3953370⟩
]

theorem screenA387000Block09376_09408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09376 screenA387000Boundary09408 screenA387000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9376 screenA387000Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09408_09440 : List CellEndpoint := [
  ⟨3680971,3953319⟩,
  ⟨3680917,3953268⟩,
  ⟨3680862,3953217⟩,
  ⟨3680807,3953166⟩,
  ⟨3680752,3953116⟩,
  ⟨3680697,3953065⟩,
  ⟨3680642,3953014⟩,
  ⟨3680588,3952963⟩,
  ⟨3680533,3952912⟩,
  ⟨3680478,3952862⟩,
  ⟨3680423,3952811⟩,
  ⟨3680368,3952760⟩,
  ⟨3680313,3952709⟩,
  ⟨3680259,3952658⟩,
  ⟨3680204,3952608⟩,
  ⟨3680149,3952557⟩,
  ⟨3680094,3952506⟩,
  ⟨3680040,3952455⟩,
  ⟨3679985,3952405⟩,
  ⟨3679930,3952354⟩,
  ⟨3679875,3952303⟩,
  ⟨3679821,3952252⟩,
  ⟨3679766,3952202⟩,
  ⟨3679711,3952151⟩,
  ⟨3679656,3952100⟩,
  ⟨3679602,3952049⟩,
  ⟨3679547,3951999⟩,
  ⟨3679492,3951948⟩,
  ⟨3679437,3951897⟩,
  ⟨3679383,3951846⟩,
  ⟨3679328,3951796⟩,
  ⟨3679273,3951745⟩
]

theorem screenA387000Block09408_09440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09408 screenA387000Boundary09440 screenA387000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9408 screenA387000Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09440_09472 : List CellEndpoint := [
  ⟨3679219,3951694⟩,
  ⟨3679164,3951644⟩,
  ⟨3679109,3951593⟩,
  ⟨3679054,3951542⟩,
  ⟨3679000,3951492⟩,
  ⟨3678945,3951441⟩,
  ⟨3678890,3951390⟩,
  ⟨3678836,3951340⟩,
  ⟨3678781,3951289⟩,
  ⟨3678726,3951238⟩,
  ⟨3678672,3951188⟩,
  ⟨3678617,3951137⟩,
  ⟨3678562,3951086⟩,
  ⟨3678508,3951036⟩,
  ⟨3678453,3950985⟩,
  ⟨3678399,3950935⟩,
  ⟨3678344,3950884⟩,
  ⟨3678289,3950833⟩,
  ⟨3678235,3950783⟩,
  ⟨3678180,3950732⟩,
  ⟨3678125,3950682⟩,
  ⟨3678071,3950631⟩,
  ⟨3678016,3950580⟩,
  ⟨3677962,3950530⟩,
  ⟨3677907,3950479⟩,
  ⟨3677853,3950429⟩,
  ⟨3677798,3950378⟩,
  ⟨3677743,3950327⟩,
  ⟨3677689,3950277⟩,
  ⟨3677634,3950226⟩,
  ⟨3677580,3950176⟩,
  ⟨3677525,3950125⟩
]

theorem screenA387000Block09440_09472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09440 screenA387000Boundary09472 screenA387000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9440 screenA387000Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09472_09504 : List CellEndpoint := [
  ⟨3677471,3950075⟩,
  ⟨3677416,3950024⟩,
  ⟨3677362,3949974⟩,
  ⟨3677307,3949923⟩,
  ⟨3677252,3949873⟩,
  ⟨3677198,3949822⟩,
  ⟨3677143,3949772⟩,
  ⟨3677089,3949721⟩,
  ⟨3677034,3949671⟩,
  ⟨3676980,3949620⟩,
  ⟨3676925,3949570⟩,
  ⟨3676871,3949519⟩,
  ⟨3676816,3949469⟩,
  ⟨3676762,3949418⟩,
  ⟨3676707,3949368⟩,
  ⟨3676653,3949317⟩,
  ⟨3676598,3949267⟩,
  ⟨3676544,3949216⟩,
  ⟨3676490,3949166⟩,
  ⟨3676435,3949115⟩,
  ⟨3676381,3949065⟩,
  ⟨3676326,3949014⟩,
  ⟨3676272,3948964⟩,
  ⟨3676217,3948914⟩,
  ⟨3676163,3948863⟩,
  ⟨3676108,3948813⟩,
  ⟨3676054,3948762⟩,
  ⟨3676000,3948712⟩,
  ⟨3675945,3948662⟩,
  ⟨3675891,3948611⟩,
  ⟨3675836,3948561⟩,
  ⟨3675782,3948510⟩
]

theorem screenA387000Block09472_09504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09472 screenA387000Boundary09504 screenA387000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9472 screenA387000Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09504_09536 : List CellEndpoint := [
  ⟨3675728,3948460⟩,
  ⟨3675673,3948410⟩,
  ⟨3675619,3948359⟩,
  ⟨3675564,3948309⟩,
  ⟨3675510,3948258⟩,
  ⟨3675456,3948208⟩,
  ⟨3675401,3948158⟩,
  ⟨3675347,3948107⟩,
  ⟨3675293,3948057⟩,
  ⟨3675238,3948007⟩,
  ⟨3675184,3947956⟩,
  ⟨3675130,3947906⟩,
  ⟨3675075,3947856⟩,
  ⟨3675021,3947805⟩,
  ⟨3674967,3947755⟩,
  ⟨3674912,3947705⟩,
  ⟨3674858,3947654⟩,
  ⟨3674804,3947604⟩,
  ⟨3674749,3947554⟩,
  ⟨3674695,3947503⟩,
  ⟨3674641,3947453⟩,
  ⟨3674586,3947403⟩,
  ⟨3674532,3947353⟩,
  ⟨3674478,3947302⟩,
  ⟨3674424,3947252⟩,
  ⟨3674369,3947202⟩,
  ⟨3674315,3947152⟩,
  ⟨3674261,3947101⟩,
  ⟨3674206,3947051⟩,
  ⟨3674152,3947001⟩,
  ⟨3674098,3946950⟩,
  ⟨3674044,3946900⟩
]

theorem screenA387000Block09504_09536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09504 screenA387000Boundary09536 screenA387000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9504 screenA387000Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09536_09568 : List CellEndpoint := [
  ⟨3673989,3946850⟩,
  ⟨3673935,3946800⟩,
  ⟨3673881,3946750⟩,
  ⟨3673827,3946699⟩,
  ⟨3673772,3946649⟩,
  ⟨3673718,3946599⟩,
  ⟨3673664,3946549⟩,
  ⟨3673610,3946498⟩,
  ⟨3673556,3946448⟩,
  ⟨3673501,3946398⟩,
  ⟨3673447,3946348⟩,
  ⟨3673393,3946298⟩,
  ⟨3673339,3946248⟩,
  ⟨3673285,3946197⟩,
  ⟨3673230,3946147⟩,
  ⟨3673176,3946097⟩,
  ⟨3673122,3946047⟩,
  ⟨3673068,3945997⟩,
  ⟨3673014,3945947⟩,
  ⟨3672960,3945896⟩,
  ⟨3672905,3945846⟩,
  ⟨3672851,3945796⟩,
  ⟨3672797,3945746⟩,
  ⟨3672743,3945696⟩,
  ⟨3672689,3945646⟩,
  ⟨3672635,3945596⟩,
  ⟨3672581,3945545⟩,
  ⟨3672526,3945495⟩,
  ⟨3672472,3945445⟩,
  ⟨3672418,3945395⟩,
  ⟨3672364,3945345⟩,
  ⟨3672310,3945295⟩
]

theorem screenA387000Block09536_09568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09536 screenA387000Boundary09568 screenA387000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9536 screenA387000Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09568_09600 : List CellEndpoint := [
  ⟨3672256,3945245⟩,
  ⟨3672202,3945195⟩,
  ⟨3672148,3945145⟩,
  ⟨3672094,3945095⟩,
  ⟨3672040,3945045⟩,
  ⟨3671985,3944995⟩,
  ⟨3671931,3944944⟩,
  ⟨3671877,3944894⟩,
  ⟨3671823,3944844⟩,
  ⟨3671769,3944794⟩,
  ⟨3671715,3944744⟩,
  ⟨3671661,3944694⟩,
  ⟨3671607,3944644⟩,
  ⟨3671553,3944594⟩,
  ⟨3671499,3944544⟩,
  ⟨3671445,3944494⟩,
  ⟨3671391,3944444⟩,
  ⟨3671337,3944394⟩,
  ⟨3671283,3944344⟩,
  ⟨3671229,3944294⟩,
  ⟨3671175,3944244⟩,
  ⟨3671121,3944194⟩,
  ⟨3671067,3944144⟩,
  ⟨3671013,3944094⟩,
  ⟨3670959,3944044⟩,
  ⟨3670905,3943994⟩,
  ⟨3670851,3943944⟩,
  ⟨3670797,3943894⟩,
  ⟨3670743,3943844⟩,
  ⟨3670689,3943794⟩,
  ⟨3670635,3943744⟩,
  ⟨3670581,3943694⟩
]

theorem screenA387000Block09568_09600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09568 screenA387000Boundary09600 screenA387000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9568 screenA387000Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09600_09632 : List CellEndpoint := [
  ⟨3670527,3943645⟩,
  ⟨3670473,3943595⟩,
  ⟨3670419,3943545⟩,
  ⟨3670365,3943495⟩,
  ⟨3670311,3943445⟩,
  ⟨3670257,3943395⟩,
  ⟨3670204,3943345⟩,
  ⟨3670150,3943295⟩,
  ⟨3670096,3943245⟩,
  ⟨3670042,3943195⟩,
  ⟨3669988,3943145⟩,
  ⟨3669934,3943095⟩,
  ⟨3669880,3943046⟩,
  ⟨3669826,3942996⟩,
  ⟨3669772,3942946⟩,
  ⟨3669718,3942896⟩,
  ⟨3669665,3942846⟩,
  ⟨3669611,3942796⟩,
  ⟨3669557,3942746⟩,
  ⟨3669503,3942697⟩,
  ⟨3669449,3942647⟩,
  ⟨3669395,3942597⟩,
  ⟨3669341,3942547⟩,
  ⟨3669288,3942497⟩,
  ⟨3669234,3942447⟩,
  ⟨3669180,3942398⟩,
  ⟨3669126,3942348⟩,
  ⟨3669072,3942298⟩,
  ⟨3669018,3942248⟩,
  ⟨3668965,3942198⟩,
  ⟨3668911,3942148⟩,
  ⟨3668857,3942099⟩
]

theorem screenA387000Block09600_09632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09600 screenA387000Boundary09632 screenA387000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9600 screenA387000Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09632_09664 : List CellEndpoint := [
  ⟨3668803,3942049⟩,
  ⟨3668749,3941999⟩,
  ⟨3668696,3941949⟩,
  ⟨3668642,3941900⟩,
  ⟨3668588,3941850⟩,
  ⟨3668534,3941800⟩,
  ⟨3668481,3941750⟩,
  ⟨3668427,3941700⟩,
  ⟨3668373,3941651⟩,
  ⟨3668319,3941601⟩,
  ⟨3668266,3941551⟩,
  ⟨3668212,3941501⟩,
  ⟨3668158,3941452⟩,
  ⟨3668104,3941402⟩,
  ⟨3668051,3941352⟩,
  ⟨3667997,3941303⟩,
  ⟨3667943,3941253⟩,
  ⟨3667889,3941203⟩,
  ⟨3667836,3941153⟩,
  ⟨3667782,3941104⟩,
  ⟨3667728,3941054⟩,
  ⟨3667675,3941004⟩,
  ⟨3667621,3940955⟩,
  ⟨3667567,3940905⟩,
  ⟨3667514,3940855⟩,
  ⟨3667460,3940806⟩,
  ⟨3667406,3940756⟩,
  ⟨3667352,3940706⟩,
  ⟨3667299,3940657⟩,
  ⟨3667245,3940607⟩,
  ⟨3667191,3940557⟩,
  ⟨3667138,3940508⟩
]

theorem screenA387000Block09632_09664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09632 screenA387000Boundary09664 screenA387000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9632 screenA387000Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09664_09696 : List CellEndpoint := [
  ⟨3667084,3940458⟩,
  ⟨3667030,3940408⟩,
  ⟨3666977,3940359⟩,
  ⟨3666923,3940309⟩,
  ⟨3666870,3940259⟩,
  ⟨3666816,3940210⟩,
  ⟨3666762,3940160⟩,
  ⟨3666709,3940111⟩,
  ⟨3666655,3940061⟩,
  ⟨3666601,3940011⟩,
  ⟨3666548,3939962⟩,
  ⟨3666494,3939912⟩,
  ⟨3666441,3939863⟩,
  ⟨3666387,3939813⟩,
  ⟨3666333,3939763⟩,
  ⟨3666280,3939714⟩,
  ⟨3666226,3939664⟩,
  ⟨3666173,3939615⟩,
  ⟨3666119,3939565⟩,
  ⟨3666065,3939516⟩,
  ⟨3666012,3939466⟩,
  ⟨3665958,3939416⟩,
  ⟨3665905,3939367⟩,
  ⟨3665851,3939317⟩,
  ⟨3665798,3939268⟩,
  ⟨3665744,3939218⟩,
  ⟨3665691,3939169⟩,
  ⟨3665637,3939119⟩,
  ⟨3665583,3939070⟩,
  ⟨3665530,3939020⟩,
  ⟨3665476,3938971⟩,
  ⟨3665423,3938921⟩
]

theorem screenA387000Block09664_09696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09664 screenA387000Boundary09696 screenA387000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9664 screenA387000Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09696_09728 : List CellEndpoint := [
  ⟨3665369,3938872⟩,
  ⟨3665316,3938822⟩,
  ⟨3665262,3938773⟩,
  ⟨3665209,3938723⟩,
  ⟨3665155,3938674⟩,
  ⟨3665102,3938624⟩,
  ⟨3665048,3938575⟩,
  ⟨3664995,3938525⟩,
  ⟨3664941,3938476⟩,
  ⟨3664888,3938426⟩,
  ⟨3664834,3938377⟩,
  ⟨3664781,3938328⟩,
  ⟨3664728,3938278⟩,
  ⟨3664674,3938229⟩,
  ⟨3664621,3938179⟩,
  ⟨3664567,3938130⟩,
  ⟨3664514,3938080⟩,
  ⟨3664460,3938031⟩,
  ⟨3664407,3937982⟩,
  ⟨3664353,3937932⟩,
  ⟨3664300,3937883⟩,
  ⟨3664247,3937833⟩,
  ⟨3664193,3937784⟩,
  ⟨3664140,3937735⟩,
  ⟨3664086,3937685⟩,
  ⟨3664033,3937636⟩,
  ⟨3663980,3937586⟩,
  ⟨3663926,3937537⟩,
  ⟨3663873,3937488⟩,
  ⟨3663819,3937438⟩,
  ⟨3663766,3937389⟩,
  ⟨3663713,3937340⟩
]

theorem screenA387000Block09696_09728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09696 screenA387000Boundary09728 screenA387000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9696 screenA387000Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09216_09280 : List CellEndpoint := screenA387000Rows09216_09248++screenA387000Rows09248_09280
theorem screenA387000Block09216_09280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary09280 screenA387000Rows09216_09280 :=
  screenA387000Block09216_09248.append screenA387000Block09248_09280

def screenA387000Rows09280_09344 : List CellEndpoint := screenA387000Rows09280_09312++screenA387000Rows09312_09344
theorem screenA387000Block09280_09344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09280 screenA387000Boundary09344 screenA387000Rows09280_09344 :=
  screenA387000Block09280_09312.append screenA387000Block09312_09344

def screenA387000Rows09216_09344 : List CellEndpoint := screenA387000Rows09216_09280++screenA387000Rows09280_09344
theorem screenA387000Block09216_09344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary09344 screenA387000Rows09216_09344 :=
  screenA387000Block09216_09280.append screenA387000Block09280_09344

def screenA387000Rows09344_09408 : List CellEndpoint := screenA387000Rows09344_09376++screenA387000Rows09376_09408
theorem screenA387000Block09344_09408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09344 screenA387000Boundary09408 screenA387000Rows09344_09408 :=
  screenA387000Block09344_09376.append screenA387000Block09376_09408

def screenA387000Rows09408_09472 : List CellEndpoint := screenA387000Rows09408_09440++screenA387000Rows09440_09472
theorem screenA387000Block09408_09472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09408 screenA387000Boundary09472 screenA387000Rows09408_09472 :=
  screenA387000Block09408_09440.append screenA387000Block09440_09472

def screenA387000Rows09344_09472 : List CellEndpoint := screenA387000Rows09344_09408++screenA387000Rows09408_09472
theorem screenA387000Block09344_09472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09344 screenA387000Boundary09472 screenA387000Rows09344_09472 :=
  screenA387000Block09344_09408.append screenA387000Block09408_09472

def screenA387000Rows09216_09472 : List CellEndpoint := screenA387000Rows09216_09344++screenA387000Rows09344_09472
theorem screenA387000Block09216_09472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary09472 screenA387000Rows09216_09472 :=
  screenA387000Block09216_09344.append screenA387000Block09344_09472

def screenA387000Rows09472_09536 : List CellEndpoint := screenA387000Rows09472_09504++screenA387000Rows09504_09536
theorem screenA387000Block09472_09536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09472 screenA387000Boundary09536 screenA387000Rows09472_09536 :=
  screenA387000Block09472_09504.append screenA387000Block09504_09536

def screenA387000Rows09536_09600 : List CellEndpoint := screenA387000Rows09536_09568++screenA387000Rows09568_09600
theorem screenA387000Block09536_09600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09536 screenA387000Boundary09600 screenA387000Rows09536_09600 :=
  screenA387000Block09536_09568.append screenA387000Block09568_09600

def screenA387000Rows09472_09600 : List CellEndpoint := screenA387000Rows09472_09536++screenA387000Rows09536_09600
theorem screenA387000Block09472_09600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09472 screenA387000Boundary09600 screenA387000Rows09472_09600 :=
  screenA387000Block09472_09536.append screenA387000Block09536_09600

def screenA387000Rows09600_09664 : List CellEndpoint := screenA387000Rows09600_09632++screenA387000Rows09632_09664
theorem screenA387000Block09600_09664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09600 screenA387000Boundary09664 screenA387000Rows09600_09664 :=
  screenA387000Block09600_09632.append screenA387000Block09632_09664

def screenA387000Rows09664_09728 : List CellEndpoint := screenA387000Rows09664_09696++screenA387000Rows09696_09728
theorem screenA387000Block09664_09728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09664 screenA387000Boundary09728 screenA387000Rows09664_09728 :=
  screenA387000Block09664_09696.append screenA387000Block09696_09728

def screenA387000Rows09600_09728 : List CellEndpoint := screenA387000Rows09600_09664++screenA387000Rows09664_09728
theorem screenA387000Block09600_09728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09600 screenA387000Boundary09728 screenA387000Rows09600_09728 :=
  screenA387000Block09600_09664.append screenA387000Block09664_09728

def screenA387000Rows09472_09728 : List CellEndpoint := screenA387000Rows09472_09600++screenA387000Rows09600_09728
theorem screenA387000Block09472_09728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09472 screenA387000Boundary09728 screenA387000Rows09472_09728 :=
  screenA387000Block09472_09600.append screenA387000Block09600_09728

def screenA387000Rows09216_09728 : List CellEndpoint := screenA387000Rows09216_09472++screenA387000Rows09472_09728
theorem screenA387000Block09216_09728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary09728 screenA387000Rows09216_09728 :=
  screenA387000Block09216_09472.append screenA387000Block09472_09728

end V8.RealModel.ScreenGrid
