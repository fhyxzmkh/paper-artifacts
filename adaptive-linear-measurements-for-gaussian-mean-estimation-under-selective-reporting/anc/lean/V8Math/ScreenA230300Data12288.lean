import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows12288_12320 : List CellEndpoint := [
  ⟨3390363,3684678⟩,
  ⟨3390317,3684636⟩,
  ⟨3390271,3684595⟩,
  ⟨3390225,3684553⟩,
  ⟨3390179,3684512⟩,
  ⟨3390133,3684470⟩,
  ⟨3390087,3684429⟩,
  ⟨3390041,3684387⟩,
  ⟨3389995,3684346⟩,
  ⟨3389949,3684305⟩,
  ⟨3389903,3684263⟩,
  ⟨3389857,3684222⟩,
  ⟨3389811,3684180⟩,
  ⟨3389765,3684139⟩,
  ⟨3389719,3684097⟩,
  ⟨3389674,3684056⟩,
  ⟨3389628,3684015⟩,
  ⟨3389582,3683973⟩,
  ⟨3389536,3683932⟩,
  ⟨3389490,3683890⟩,
  ⟨3389444,3683849⟩,
  ⟨3389398,3683808⟩,
  ⟨3389352,3683766⟩,
  ⟨3389306,3683725⟩,
  ⟨3389260,3683683⟩,
  ⟨3389214,3683642⟩,
  ⟨3389169,3683601⟩,
  ⟨3389123,3683559⟩,
  ⟨3389077,3683518⟩,
  ⟨3389031,3683477⟩,
  ⟨3388985,3683435⟩,
  ⟨3388939,3683394⟩
]

theorem screenA230300Block12288_12320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary12320 screenA230300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12288 screenA230300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12320_12352 : List CellEndpoint := [
  ⟨3388893,3683352⟩,
  ⟨3388847,3683311⟩,
  ⟨3388801,3683270⟩,
  ⟨3388756,3683228⟩,
  ⟨3388710,3683187⟩,
  ⟨3388664,3683146⟩,
  ⟨3388618,3683104⟩,
  ⟨3388572,3683063⟩,
  ⟨3388526,3683022⟩,
  ⟨3388480,3682980⟩,
  ⟨3388435,3682939⟩,
  ⟨3388389,3682898⟩,
  ⟨3388343,3682856⟩,
  ⟨3388297,3682815⟩,
  ⟨3388251,3682774⟩,
  ⟨3388205,3682732⟩,
  ⟨3388160,3682691⟩,
  ⟨3388114,3682650⟩,
  ⟨3388068,3682608⟩,
  ⟨3388022,3682567⟩,
  ⟨3387976,3682526⟩,
  ⟨3387930,3682484⟩,
  ⟨3387885,3682443⟩,
  ⟨3387839,3682402⟩,
  ⟨3387793,3682361⟩,
  ⟨3387747,3682319⟩,
  ⟨3387701,3682278⟩,
  ⟨3387656,3682237⟩,
  ⟨3387610,3682195⟩,
  ⟨3387564,3682154⟩,
  ⟨3387518,3682113⟩,
  ⟨3387472,3682072⟩
]

theorem screenA230300Block12320_12352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12320 screenA230300Boundary12352 screenA230300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12320 screenA230300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12352_12384 : List CellEndpoint := [
  ⟨3387427,3682030⟩,
  ⟨3387381,3681989⟩,
  ⟨3387335,3681948⟩,
  ⟨3387289,3681907⟩,
  ⟨3387243,3681865⟩,
  ⟨3387198,3681824⟩,
  ⟨3387152,3681783⟩,
  ⟨3387106,3681742⟩,
  ⟨3387060,3681700⟩,
  ⟨3387015,3681659⟩,
  ⟨3386969,3681618⟩,
  ⟨3386923,3681577⟩,
  ⟨3386877,3681535⟩,
  ⟨3386832,3681494⟩,
  ⟨3386786,3681453⟩,
  ⟨3386740,3681412⟩,
  ⟨3386694,3681370⟩,
  ⟨3386649,3681329⟩,
  ⟨3386603,3681288⟩,
  ⟨3386557,3681247⟩,
  ⟨3386511,3681206⟩,
  ⟨3386466,3681164⟩,
  ⟨3386420,3681123⟩,
  ⟨3386374,3681082⟩,
  ⟨3386329,3681041⟩,
  ⟨3386283,3681000⟩,
  ⟨3386237,3680958⟩,
  ⟨3386191,3680917⟩,
  ⟨3386146,3680876⟩,
  ⟨3386100,3680835⟩,
  ⟨3386054,3680794⟩,
  ⟨3386009,3680752⟩
]

theorem screenA230300Block12352_12384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12352 screenA230300Boundary12384 screenA230300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12352 screenA230300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12384_12416 : List CellEndpoint := [
  ⟨3385963,3680711⟩,
  ⟨3385917,3680670⟩,
  ⟨3385872,3680629⟩,
  ⟨3385826,3680588⟩,
  ⟨3385780,3680547⟩,
  ⟨3385734,3680505⟩,
  ⟨3385689,3680464⟩,
  ⟨3385643,3680423⟩,
  ⟨3385597,3680382⟩,
  ⟨3385552,3680341⟩,
  ⟨3385506,3680300⟩,
  ⟨3385460,3680258⟩,
  ⟨3385415,3680217⟩,
  ⟨3385369,3680176⟩,
  ⟨3385323,3680135⟩,
  ⟨3385278,3680094⟩,
  ⟨3385232,3680053⟩,
  ⟨3385187,3680012⟩,
  ⟨3385141,3679971⟩,
  ⟨3385095,3679929⟩,
  ⟨3385050,3679888⟩,
  ⟨3385004,3679847⟩,
  ⟨3384958,3679806⟩,
  ⟨3384913,3679765⟩,
  ⟨3384867,3679724⟩,
  ⟨3384821,3679683⟩,
  ⟨3384776,3679642⟩,
  ⟨3384730,3679601⟩,
  ⟨3384685,3679559⟩,
  ⟨3384639,3679518⟩,
  ⟨3384593,3679477⟩,
  ⟨3384548,3679436⟩
]

theorem screenA230300Block12384_12416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12384 screenA230300Boundary12416 screenA230300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12384 screenA230300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12416_12448 : List CellEndpoint := [
  ⟨3384502,3679395⟩,
  ⟨3384456,3679354⟩,
  ⟨3384411,3679313⟩,
  ⟨3384365,3679272⟩,
  ⟨3384320,3679231⟩,
  ⟨3384274,3679190⟩,
  ⟨3384229,3679149⟩,
  ⟨3384183,3679108⟩,
  ⟨3384137,3679067⟩,
  ⟨3384092,3679025⟩,
  ⟨3384046,3678984⟩,
  ⟨3384001,3678943⟩,
  ⟨3383955,3678902⟩,
  ⟨3383909,3678861⟩,
  ⟨3383864,3678820⟩,
  ⟨3383818,3678779⟩,
  ⟨3383773,3678738⟩,
  ⟨3383727,3678697⟩,
  ⟨3383682,3678656⟩,
  ⟨3383636,3678615⟩,
  ⟨3383591,3678574⟩,
  ⟨3383545,3678533⟩,
  ⟨3383500,3678492⟩,
  ⟨3383454,3678451⟩,
  ⟨3383408,3678410⟩,
  ⟨3383363,3678369⟩,
  ⟨3383317,3678328⟩,
  ⟨3383272,3678287⟩,
  ⟨3383226,3678246⟩,
  ⟨3383181,3678205⟩,
  ⟨3383135,3678164⟩,
  ⟨3383090,3678123⟩
]

theorem screenA230300Block12416_12448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12416 screenA230300Boundary12448 screenA230300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12416 screenA230300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12448_12480 : List CellEndpoint := [
  ⟨3383044,3678082⟩,
  ⟨3382999,3678041⟩,
  ⟨3382953,3678000⟩,
  ⟨3382908,3677959⟩,
  ⟨3382862,3677918⟩,
  ⟨3382817,3677877⟩,
  ⟨3382771,3677836⟩,
  ⟨3382726,3677795⟩,
  ⟨3382680,3677754⟩,
  ⟨3382635,3677713⟩,
  ⟨3382589,3677672⟩,
  ⟨3382544,3677631⟩,
  ⟨3382498,3677590⟩,
  ⟨3382453,3677549⟩,
  ⟨3382407,3677508⟩,
  ⟨3382362,3677467⟩,
  ⟨3382317,3677426⟩,
  ⟨3382271,3677386⟩,
  ⟨3382226,3677345⟩,
  ⟨3382180,3677304⟩,
  ⟨3382135,3677263⟩,
  ⟨3382089,3677222⟩,
  ⟨3382044,3677181⟩,
  ⟨3381998,3677140⟩,
  ⟨3381953,3677099⟩,
  ⟨3381907,3677058⟩,
  ⟨3381862,3677017⟩,
  ⟨3381817,3676976⟩,
  ⟨3381771,3676935⟩,
  ⟨3381726,3676894⟩,
  ⟨3381680,3676854⟩,
  ⟨3381635,3676813⟩
]

theorem screenA230300Block12448_12480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12448 screenA230300Boundary12480 screenA230300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12448 screenA230300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12480_12512 : List CellEndpoint := [
  ⟨3381589,3676772⟩,
  ⟨3381544,3676731⟩,
  ⟨3381499,3676690⟩,
  ⟨3381453,3676649⟩,
  ⟨3381408,3676608⟩,
  ⟨3381362,3676567⟩,
  ⟨3381317,3676526⟩,
  ⟨3381271,3676486⟩,
  ⟨3381226,3676445⟩,
  ⟨3381181,3676404⟩,
  ⟨3381135,3676363⟩,
  ⟨3381090,3676322⟩,
  ⟨3381044,3676281⟩,
  ⟨3380999,3676240⟩,
  ⟨3380954,3676199⟩,
  ⟨3380908,3676159⟩,
  ⟨3380863,3676118⟩,
  ⟨3380818,3676077⟩,
  ⟨3380772,3676036⟩,
  ⟨3380727,3675995⟩,
  ⟨3380681,3675954⟩,
  ⟨3380636,3675914⟩,
  ⟨3380591,3675873⟩,
  ⟨3380545,3675832⟩,
  ⟨3380500,3675791⟩,
  ⟨3380455,3675750⟩,
  ⟨3380409,3675709⟩,
  ⟨3380364,3675669⟩,
  ⟨3380319,3675628⟩,
  ⟨3380273,3675587⟩,
  ⟨3380228,3675546⟩,
  ⟨3380183,3675505⟩
]

theorem screenA230300Block12480_12512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12480 screenA230300Boundary12512 screenA230300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12480 screenA230300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12512_12544 : List CellEndpoint := [
  ⟨3380137,3675464⟩,
  ⟨3380092,3675424⟩,
  ⟨3380047,3675383⟩,
  ⟨3380001,3675342⟩,
  ⟨3379956,3675301⟩,
  ⟨3379911,3675260⟩,
  ⟨3379865,3675220⟩,
  ⟨3379820,3675179⟩,
  ⟨3379775,3675138⟩,
  ⟨3379729,3675097⟩,
  ⟨3379684,3675057⟩,
  ⟨3379639,3675016⟩,
  ⟨3379593,3674975⟩,
  ⟨3379548,3674934⟩,
  ⟨3379503,3674893⟩,
  ⟨3379457,3674853⟩,
  ⟨3379412,3674812⟩,
  ⟨3379367,3674771⟩,
  ⟨3379322,3674730⟩,
  ⟨3379276,3674690⟩,
  ⟨3379231,3674649⟩,
  ⟨3379186,3674608⟩,
  ⟨3379141,3674567⟩,
  ⟨3379095,3674527⟩,
  ⟨3379050,3674486⟩,
  ⟨3379005,3674445⟩,
  ⟨3378959,3674404⟩,
  ⟨3378914,3674364⟩,
  ⟨3378869,3674323⟩,
  ⟨3378824,3674282⟩,
  ⟨3378778,3674242⟩,
  ⟨3378733,3674201⟩
]

theorem screenA230300Block12512_12544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12512 screenA230300Boundary12544 screenA230300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12512 screenA230300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12544_12576 : List CellEndpoint := [
  ⟨3378688,3674160⟩,
  ⟨3378643,3674119⟩,
  ⟨3378597,3674079⟩,
  ⟨3378552,3674038⟩,
  ⟨3378507,3673997⟩,
  ⟨3378462,3673957⟩,
  ⟨3378416,3673916⟩,
  ⟨3378371,3673875⟩,
  ⟨3378326,3673835⟩,
  ⟨3378281,3673794⟩,
  ⟨3378236,3673753⟩,
  ⟨3378190,3673712⟩,
  ⟨3378145,3673672⟩,
  ⟨3378100,3673631⟩,
  ⟨3378055,3673590⟩,
  ⟨3378010,3673550⟩,
  ⟨3377964,3673509⟩,
  ⟨3377919,3673468⟩,
  ⟨3377874,3673428⟩,
  ⟨3377829,3673387⟩,
  ⟨3377784,3673346⟩,
  ⟨3377738,3673306⟩,
  ⟨3377693,3673265⟩,
  ⟨3377648,3673224⟩,
  ⟨3377603,3673184⟩,
  ⟨3377558,3673143⟩,
  ⟨3377512,3673103⟩,
  ⟨3377467,3673062⟩,
  ⟨3377422,3673021⟩,
  ⟨3377377,3672981⟩,
  ⟨3377332,3672940⟩,
  ⟨3377287,3672899⟩
]

theorem screenA230300Block12544_12576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12544 screenA230300Boundary12576 screenA230300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12544 screenA230300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12576_12608 : List CellEndpoint := [
  ⟨3377241,3672859⟩,
  ⟨3377196,3672818⟩,
  ⟨3377151,3672777⟩,
  ⟨3377106,3672737⟩,
  ⟨3377061,3672696⟩,
  ⟨3377016,3672656⟩,
  ⟨3376971,3672615⟩,
  ⟨3376925,3672574⟩,
  ⟨3376880,3672534⟩,
  ⟨3376835,3672493⟩,
  ⟨3376790,3672453⟩,
  ⟨3376745,3672412⟩,
  ⟨3376700,3672371⟩,
  ⟨3376655,3672331⟩,
  ⟨3376610,3672290⟩,
  ⟨3376564,3672250⟩,
  ⟨3376519,3672209⟩,
  ⟨3376474,3672169⟩,
  ⟨3376429,3672128⟩,
  ⟨3376384,3672087⟩,
  ⟨3376339,3672047⟩,
  ⟨3376294,3672006⟩,
  ⟨3376249,3671966⟩,
  ⟨3376204,3671925⟩,
  ⟨3376159,3671885⟩,
  ⟨3376113,3671844⟩,
  ⟨3376068,3671803⟩,
  ⟨3376023,3671763⟩,
  ⟨3375978,3671722⟩,
  ⟨3375933,3671682⟩,
  ⟨3375888,3671641⟩,
  ⟨3375843,3671601⟩
]

theorem screenA230300Block12576_12608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12576 screenA230300Boundary12608 screenA230300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12576 screenA230300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12608_12640 : List CellEndpoint := [
  ⟨3375798,3671560⟩,
  ⟨3375753,3671520⟩,
  ⟨3375708,3671479⟩,
  ⟨3375663,3671439⟩,
  ⟨3375618,3671398⟩,
  ⟨3375573,3671358⟩,
  ⟨3375528,3671317⟩,
  ⟨3375483,3671277⟩,
  ⟨3375437,3671236⟩,
  ⟨3375392,3671196⟩,
  ⟨3375347,3671155⟩,
  ⟨3375302,3671114⟩,
  ⟨3375257,3671074⟩,
  ⟨3375212,3671033⟩,
  ⟨3375167,3670993⟩,
  ⟨3375122,3670953⟩,
  ⟨3375077,3670912⟩,
  ⟨3375032,3670872⟩,
  ⟨3374987,3670831⟩,
  ⟨3374942,3670791⟩,
  ⟨3374897,3670750⟩,
  ⟨3374852,3670710⟩,
  ⟨3374807,3670669⟩,
  ⟨3374762,3670629⟩,
  ⟨3374717,3670588⟩,
  ⟨3374672,3670548⟩,
  ⟨3374627,3670507⟩,
  ⟨3374582,3670467⟩,
  ⟨3374537,3670426⟩,
  ⟨3374492,3670386⟩,
  ⟨3374447,3670345⟩,
  ⟨3374402,3670305⟩
]

theorem screenA230300Block12608_12640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12608 screenA230300Boundary12640 screenA230300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12608 screenA230300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12640_12672 : List CellEndpoint := [
  ⟨3374357,3670265⟩,
  ⟨3374312,3670224⟩,
  ⟨3374267,3670184⟩,
  ⟨3374222,3670143⟩,
  ⟨3374177,3670103⟩,
  ⟨3374132,3670062⟩,
  ⟨3374087,3670022⟩,
  ⟨3374042,3669982⟩,
  ⟨3373997,3669941⟩,
  ⟨3373952,3669901⟩,
  ⟨3373908,3669860⟩,
  ⟨3373863,3669820⟩,
  ⟨3373818,3669779⟩,
  ⟨3373773,3669739⟩,
  ⟨3373728,3669699⟩,
  ⟨3373683,3669658⟩,
  ⟨3373638,3669618⟩,
  ⟨3373593,3669577⟩,
  ⟨3373548,3669537⟩,
  ⟨3373503,3669497⟩,
  ⟨3373458,3669456⟩,
  ⟨3373413,3669416⟩,
  ⟨3373368,3669375⟩,
  ⟨3373323,3669335⟩,
  ⟨3373278,3669295⟩,
  ⟨3373234,3669254⟩,
  ⟨3373189,3669214⟩,
  ⟨3373144,3669174⟩,
  ⟨3373099,3669133⟩,
  ⟨3373054,3669093⟩,
  ⟨3373009,3669053⟩,
  ⟨3372964,3669012⟩
]

theorem screenA230300Block12640_12672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12640 screenA230300Boundary12672 screenA230300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12640 screenA230300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12672_12704 : List CellEndpoint := [
  ⟨3372919,3668972⟩,
  ⟨3372874,3668931⟩,
  ⟨3372829,3668891⟩,
  ⟨3372785,3668851⟩,
  ⟨3372740,3668810⟩,
  ⟨3372695,3668770⟩,
  ⟨3372650,3668730⟩,
  ⟨3372605,3668689⟩,
  ⟨3372560,3668649⟩,
  ⟨3372515,3668609⟩,
  ⟨3372470,3668568⟩,
  ⟨3372426,3668528⟩,
  ⟨3372381,3668488⟩,
  ⟨3372336,3668447⟩,
  ⟨3372291,3668407⟩,
  ⟨3372246,3668367⟩,
  ⟨3372201,3668326⟩,
  ⟨3372156,3668286⟩,
  ⟨3372112,3668246⟩,
  ⟨3372067,3668206⟩,
  ⟨3372022,3668165⟩,
  ⟨3371977,3668125⟩,
  ⟨3371932,3668085⟩,
  ⟨3371887,3668044⟩,
  ⟨3371843,3668004⟩,
  ⟨3371798,3667964⟩,
  ⟨3371753,3667924⟩,
  ⟨3371708,3667883⟩,
  ⟨3371663,3667843⟩,
  ⟨3371618,3667803⟩,
  ⟨3371574,3667762⟩,
  ⟨3371529,3667722⟩
]

theorem screenA230300Block12672_12704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12672 screenA230300Boundary12704 screenA230300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12672 screenA230300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12704_12736 : List CellEndpoint := [
  ⟨3371484,3667682⟩,
  ⟨3371439,3667642⟩,
  ⟨3371394,3667601⟩,
  ⟨3371350,3667561⟩,
  ⟨3371305,3667521⟩,
  ⟨3371260,3667481⟩,
  ⟨3371215,3667440⟩,
  ⟨3371170,3667400⟩,
  ⟨3371126,3667360⟩,
  ⟨3371081,3667320⟩,
  ⟨3371036,3667279⟩,
  ⟨3370991,3667239⟩,
  ⟨3370947,3667199⟩,
  ⟨3370902,3667159⟩,
  ⟨3370857,3667118⟩,
  ⟨3370812,3667078⟩,
  ⟨3370767,3667038⟩,
  ⟨3370723,3666998⟩,
  ⟨3370678,3666958⟩,
  ⟨3370633,3666917⟩,
  ⟨3370588,3666877⟩,
  ⟨3370544,3666837⟩,
  ⟨3370499,3666797⟩,
  ⟨3370454,3666757⟩,
  ⟨3370409,3666716⟩,
  ⟨3370365,3666676⟩,
  ⟨3370320,3666636⟩,
  ⟨3370275,3666596⟩,
  ⟨3370230,3666556⟩,
  ⟨3370186,3666515⟩,
  ⟨3370141,3666475⟩,
  ⟨3370096,3666435⟩
]

theorem screenA230300Block12704_12736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12704 screenA230300Boundary12736 screenA230300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12704 screenA230300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12736_12768 : List CellEndpoint := [
  ⟨3370052,3666395⟩,
  ⟨3370007,3666355⟩,
  ⟨3369962,3666314⟩,
  ⟨3369917,3666274⟩,
  ⟨3369873,3666234⟩,
  ⟨3369828,3666194⟩,
  ⟨3369783,3666154⟩,
  ⟨3369739,3666114⟩,
  ⟨3369694,3666073⟩,
  ⟨3369649,3666033⟩,
  ⟨3369604,3665993⟩,
  ⟨3369560,3665953⟩,
  ⟨3369515,3665913⟩,
  ⟨3369470,3665873⟩,
  ⟨3369426,3665833⟩,
  ⟨3369381,3665792⟩,
  ⟨3369336,3665752⟩,
  ⟨3369292,3665712⟩,
  ⟨3369247,3665672⟩,
  ⟨3369202,3665632⟩,
  ⟨3369158,3665592⟩,
  ⟨3369113,3665552⟩,
  ⟨3369068,3665512⟩,
  ⟨3369024,3665471⟩,
  ⟨3368979,3665431⟩,
  ⟨3368934,3665391⟩,
  ⟨3368890,3665351⟩,
  ⟨3368845,3665311⟩,
  ⟨3368800,3665271⟩,
  ⟨3368756,3665231⟩,
  ⟨3368711,3665191⟩,
  ⟨3368667,3665151⟩
]

theorem screenA230300Block12736_12768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12736 screenA230300Boundary12768 screenA230300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12736 screenA230300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12768_12800 : List CellEndpoint := [
  ⟨3368622,3665111⟩,
  ⟨3368577,3665070⟩,
  ⟨3368533,3665030⟩,
  ⟨3368488,3664990⟩,
  ⟨3368443,3664950⟩,
  ⟨3368399,3664910⟩,
  ⟨3368354,3664870⟩,
  ⟨3368310,3664830⟩,
  ⟨3368265,3664790⟩,
  ⟨3368220,3664750⟩,
  ⟨3368176,3664710⟩,
  ⟨3368131,3664670⟩,
  ⟨3368087,3664630⟩,
  ⟨3368042,3664590⟩,
  ⟨3367997,3664550⟩,
  ⟨3367953,3664510⟩,
  ⟨3367908,3664470⟩,
  ⟨3367864,3664429⟩,
  ⟨3367819,3664389⟩,
  ⟨3367774,3664349⟩,
  ⟨3367730,3664309⟩,
  ⟨3367685,3664269⟩,
  ⟨3367641,3664229⟩,
  ⟨3367596,3664189⟩,
  ⟨3367552,3664149⟩,
  ⟨3367507,3664109⟩,
  ⟨3367462,3664069⟩,
  ⟨3367418,3664029⟩,
  ⟨3367373,3663989⟩,
  ⟨3367329,3663949⟩,
  ⟨3367284,3663909⟩,
  ⟨3367240,3663869⟩
]

theorem screenA230300Block12768_12800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12768 screenA230300Boundary12800 screenA230300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12768 screenA230300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12288_12352 : List CellEndpoint := screenA230300Rows12288_12320++screenA230300Rows12320_12352
theorem screenA230300Block12288_12352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary12352 screenA230300Rows12288_12352 :=
  screenA230300Block12288_12320.append screenA230300Block12320_12352

def screenA230300Rows12352_12416 : List CellEndpoint := screenA230300Rows12352_12384++screenA230300Rows12384_12416
theorem screenA230300Block12352_12416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12352 screenA230300Boundary12416 screenA230300Rows12352_12416 :=
  screenA230300Block12352_12384.append screenA230300Block12384_12416

def screenA230300Rows12288_12416 : List CellEndpoint := screenA230300Rows12288_12352++screenA230300Rows12352_12416
theorem screenA230300Block12288_12416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary12416 screenA230300Rows12288_12416 :=
  screenA230300Block12288_12352.append screenA230300Block12352_12416

def screenA230300Rows12416_12480 : List CellEndpoint := screenA230300Rows12416_12448++screenA230300Rows12448_12480
theorem screenA230300Block12416_12480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12416 screenA230300Boundary12480 screenA230300Rows12416_12480 :=
  screenA230300Block12416_12448.append screenA230300Block12448_12480

def screenA230300Rows12480_12544 : List CellEndpoint := screenA230300Rows12480_12512++screenA230300Rows12512_12544
theorem screenA230300Block12480_12544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12480 screenA230300Boundary12544 screenA230300Rows12480_12544 :=
  screenA230300Block12480_12512.append screenA230300Block12512_12544

def screenA230300Rows12416_12544 : List CellEndpoint := screenA230300Rows12416_12480++screenA230300Rows12480_12544
theorem screenA230300Block12416_12544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12416 screenA230300Boundary12544 screenA230300Rows12416_12544 :=
  screenA230300Block12416_12480.append screenA230300Block12480_12544

def screenA230300Rows12288_12544 : List CellEndpoint := screenA230300Rows12288_12416++screenA230300Rows12416_12544
theorem screenA230300Block12288_12544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary12544 screenA230300Rows12288_12544 :=
  screenA230300Block12288_12416.append screenA230300Block12416_12544

def screenA230300Rows12544_12608 : List CellEndpoint := screenA230300Rows12544_12576++screenA230300Rows12576_12608
theorem screenA230300Block12544_12608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12544 screenA230300Boundary12608 screenA230300Rows12544_12608 :=
  screenA230300Block12544_12576.append screenA230300Block12576_12608

def screenA230300Rows12608_12672 : List CellEndpoint := screenA230300Rows12608_12640++screenA230300Rows12640_12672
theorem screenA230300Block12608_12672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12608 screenA230300Boundary12672 screenA230300Rows12608_12672 :=
  screenA230300Block12608_12640.append screenA230300Block12640_12672

def screenA230300Rows12544_12672 : List CellEndpoint := screenA230300Rows12544_12608++screenA230300Rows12608_12672
theorem screenA230300Block12544_12672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12544 screenA230300Boundary12672 screenA230300Rows12544_12672 :=
  screenA230300Block12544_12608.append screenA230300Block12608_12672

def screenA230300Rows12672_12736 : List CellEndpoint := screenA230300Rows12672_12704++screenA230300Rows12704_12736
theorem screenA230300Block12672_12736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12672 screenA230300Boundary12736 screenA230300Rows12672_12736 :=
  screenA230300Block12672_12704.append screenA230300Block12704_12736

def screenA230300Rows12736_12800 : List CellEndpoint := screenA230300Rows12736_12768++screenA230300Rows12768_12800
theorem screenA230300Block12736_12800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12736 screenA230300Boundary12800 screenA230300Rows12736_12800 :=
  screenA230300Block12736_12768.append screenA230300Block12768_12800

def screenA230300Rows12672_12800 : List CellEndpoint := screenA230300Rows12672_12736++screenA230300Rows12736_12800
theorem screenA230300Block12672_12800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12672 screenA230300Boundary12800 screenA230300Rows12672_12800 :=
  screenA230300Block12672_12736.append screenA230300Block12736_12800

def screenA230300Rows12544_12800 : List CellEndpoint := screenA230300Rows12544_12672++screenA230300Rows12672_12800
theorem screenA230300Block12544_12800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12544 screenA230300Boundary12800 screenA230300Rows12544_12800 :=
  screenA230300Block12544_12672.append screenA230300Block12672_12800

def screenA230300Rows12288_12800 : List CellEndpoint := screenA230300Rows12288_12544++screenA230300Rows12544_12800
theorem screenA230300Block12288_12800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary12800 screenA230300Rows12288_12800 :=
  screenA230300Block12288_12544.append screenA230300Block12544_12800

end V8.RealModel.ScreenGrid
