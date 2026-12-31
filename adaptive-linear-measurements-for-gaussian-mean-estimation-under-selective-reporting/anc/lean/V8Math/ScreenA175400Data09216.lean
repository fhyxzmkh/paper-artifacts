import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows09216_09248 : List CellEndpoint := [
  ⟨3471982,3758254⟩,
  ⟨3471922,3758199⟩,
  ⟨3471863,3758145⟩,
  ⟨3471804,3758091⟩,
  ⟨3471745,3758036⟩,
  ⟨3471686,3757982⟩,
  ⟨3471627,3757928⟩,
  ⟨3471568,3757874⟩,
  ⟨3471509,3757819⟩,
  ⟨3471450,3757765⟩,
  ⟨3471391,3757711⟩,
  ⟨3471332,3757657⟩,
  ⟨3471273,3757602⟩,
  ⟨3471214,3757548⟩,
  ⟨3471155,3757494⟩,
  ⟨3471096,3757440⟩,
  ⟨3471037,3757385⟩,
  ⟨3470978,3757331⟩,
  ⟨3470919,3757277⟩,
  ⟨3470860,3757223⟩,
  ⟨3470801,3757168⟩,
  ⟨3470742,3757114⟩,
  ⟨3470683,3757060⟩,
  ⟨3470624,3757006⟩,
  ⟨3470565,3756952⟩,
  ⟨3470506,3756897⟩,
  ⟨3470447,3756843⟩,
  ⟨3470388,3756789⟩,
  ⟨3470329,3756735⟩,
  ⟨3470270,3756681⟩,
  ⟨3470211,3756627⟩,
  ⟨3470152,3756572⟩
]

theorem screenA175400Block09216_09248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary09248 screenA175400Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9216 screenA175400Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09248_09280 : List CellEndpoint := [
  ⟨3470093,3756518⟩,
  ⟨3470035,3756464⟩,
  ⟨3469976,3756410⟩,
  ⟨3469917,3756356⟩,
  ⟨3469858,3756302⟩,
  ⟨3469799,3756248⟩,
  ⟨3469740,3756194⟩,
  ⟨3469681,3756139⟩,
  ⟨3469622,3756085⟩,
  ⟨3469563,3756031⟩,
  ⟨3469505,3755977⟩,
  ⟨3469446,3755923⟩,
  ⟨3469387,3755869⟩,
  ⟨3469328,3755815⟩,
  ⟨3469269,3755761⟩,
  ⟨3469210,3755707⟩,
  ⟨3469151,3755653⟩,
  ⟨3469093,3755599⟩,
  ⟨3469034,3755545⟩,
  ⟨3468975,3755490⟩,
  ⟨3468916,3755436⟩,
  ⟨3468857,3755382⟩,
  ⟨3468799,3755328⟩,
  ⟨3468740,3755274⟩,
  ⟨3468681,3755220⟩,
  ⟨3468622,3755166⟩,
  ⟨3468563,3755112⟩,
  ⟨3468505,3755058⟩,
  ⟨3468446,3755004⟩,
  ⟨3468387,3754950⟩,
  ⟨3468328,3754896⟩,
  ⟨3468270,3754842⟩
]

theorem screenA175400Block09248_09280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09248 screenA175400Boundary09280 screenA175400Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9248 screenA175400Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09280_09312 : List CellEndpoint := [
  ⟨3468211,3754788⟩,
  ⟨3468152,3754734⟩,
  ⟨3468093,3754680⟩,
  ⟨3468035,3754626⟩,
  ⟨3467976,3754572⟩,
  ⟨3467917,3754518⟩,
  ⟨3467858,3754464⟩,
  ⟨3467800,3754411⟩,
  ⟨3467741,3754357⟩,
  ⟨3467682,3754303⟩,
  ⟨3467624,3754249⟩,
  ⟨3467565,3754195⟩,
  ⟨3467506,3754141⟩,
  ⟨3467448,3754087⟩,
  ⟨3467389,3754033⟩,
  ⟨3467330,3753979⟩,
  ⟨3467271,3753925⟩,
  ⟨3467213,3753871⟩,
  ⟨3467154,3753817⟩,
  ⟨3467095,3753764⟩,
  ⟨3467037,3753710⟩,
  ⟨3466978,3753656⟩,
  ⟨3466920,3753602⟩,
  ⟨3466861,3753548⟩,
  ⟨3466802,3753494⟩,
  ⟨3466744,3753440⟩,
  ⟨3466685,3753386⟩,
  ⟨3466626,3753333⟩,
  ⟨3466568,3753279⟩,
  ⟨3466509,3753225⟩,
  ⟨3466451,3753171⟩,
  ⟨3466392,3753117⟩
]

theorem screenA175400Block09280_09312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09280 screenA175400Boundary09312 screenA175400Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9280 screenA175400Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09312_09344 : List CellEndpoint := [
  ⟨3466333,3753063⟩,
  ⟨3466275,3753010⟩,
  ⟨3466216,3752956⟩,
  ⟨3466158,3752902⟩,
  ⟨3466099,3752848⟩,
  ⟨3466040,3752794⟩,
  ⟨3465982,3752741⟩,
  ⟨3465923,3752687⟩,
  ⟨3465865,3752633⟩,
  ⟨3465806,3752579⟩,
  ⟨3465748,3752526⟩,
  ⟨3465689,3752472⟩,
  ⟨3465631,3752418⟩,
  ⟨3465572,3752364⟩,
  ⟨3465513,3752311⟩,
  ⟨3465455,3752257⟩,
  ⟨3465396,3752203⟩,
  ⟨3465338,3752149⟩,
  ⟨3465279,3752096⟩,
  ⟨3465221,3752042⟩,
  ⟨3465162,3751988⟩,
  ⟨3465104,3751934⟩,
  ⟨3465045,3751881⟩,
  ⟨3464987,3751827⟩,
  ⟨3464929,3751773⟩,
  ⟨3464870,3751720⟩,
  ⟨3464812,3751666⟩,
  ⟨3464753,3751612⟩,
  ⟨3464695,3751559⟩,
  ⟨3464636,3751505⟩,
  ⟨3464578,3751451⟩,
  ⟨3464519,3751398⟩
]

theorem screenA175400Block09312_09344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09312 screenA175400Boundary09344 screenA175400Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9312 screenA175400Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09344_09376 : List CellEndpoint := [
  ⟨3464461,3751344⟩,
  ⟨3464402,3751290⟩,
  ⟨3464344,3751237⟩,
  ⟨3464286,3751183⟩,
  ⟨3464227,3751129⟩,
  ⟨3464169,3751076⟩,
  ⟨3464110,3751022⟩,
  ⟨3464052,3750968⟩,
  ⟨3463994,3750915⟩,
  ⟨3463935,3750861⟩,
  ⟨3463877,3750808⟩,
  ⟨3463818,3750754⟩,
  ⟨3463760,3750700⟩,
  ⟨3463702,3750647⟩,
  ⟨3463643,3750593⟩,
  ⟨3463585,3750540⟩,
  ⟨3463527,3750486⟩,
  ⟨3463468,3750432⟩,
  ⟨3463410,3750379⟩,
  ⟨3463352,3750325⟩,
  ⟨3463293,3750272⟩,
  ⟨3463235,3750218⟩,
  ⟨3463177,3750165⟩,
  ⟨3463118,3750111⟩,
  ⟨3463060,3750058⟩,
  ⟨3463002,3750004⟩,
  ⟨3462943,3749951⟩,
  ⟨3462885,3749897⟩,
  ⟨3462827,3749844⟩,
  ⟨3462769,3749790⟩,
  ⟨3462710,3749736⟩,
  ⟨3462652,3749683⟩
]

theorem screenA175400Block09344_09376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09344 screenA175400Boundary09376 screenA175400Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9344 screenA175400Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09376_09408 : List CellEndpoint := [
  ⟨3462594,3749629⟩,
  ⟨3462536,3749576⟩,
  ⟨3462477,3749523⟩,
  ⟨3462419,3749469⟩,
  ⟨3462361,3749416⟩,
  ⟨3462303,3749362⟩,
  ⟨3462244,3749309⟩,
  ⟨3462186,3749255⟩,
  ⟨3462128,3749202⟩,
  ⟨3462070,3749148⟩,
  ⟨3462011,3749095⟩,
  ⟨3461953,3749041⟩,
  ⟨3461895,3748988⟩,
  ⟨3461837,3748934⟩,
  ⟨3461779,3748881⟩,
  ⟨3461720,3748828⟩,
  ⟨3461662,3748774⟩,
  ⟨3461604,3748721⟩,
  ⟨3461546,3748667⟩,
  ⟨3461488,3748614⟩,
  ⟨3461430,3748561⟩,
  ⟨3461371,3748507⟩,
  ⟨3461313,3748454⟩,
  ⟨3461255,3748400⟩,
  ⟨3461197,3748347⟩,
  ⟨3461139,3748294⟩,
  ⟨3461081,3748240⟩,
  ⟨3461023,3748187⟩,
  ⟨3460964,3748134⟩,
  ⟨3460906,3748080⟩,
  ⟨3460848,3748027⟩,
  ⟨3460790,3747974⟩
]

theorem screenA175400Block09376_09408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09376 screenA175400Boundary09408 screenA175400Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9376 screenA175400Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09408_09440 : List CellEndpoint := [
  ⟨3460732,3747920⟩,
  ⟨3460674,3747867⟩,
  ⟨3460616,3747814⟩,
  ⟨3460558,3747760⟩,
  ⟨3460500,3747707⟩,
  ⟨3460441,3747654⟩,
  ⟨3460383,3747600⟩,
  ⟨3460325,3747547⟩,
  ⟨3460267,3747494⟩,
  ⟨3460209,3747440⟩,
  ⟨3460151,3747387⟩,
  ⟨3460093,3747334⟩,
  ⟨3460035,3747281⟩,
  ⟨3459977,3747227⟩,
  ⟨3459919,3747174⟩,
  ⟨3459861,3747121⟩,
  ⟨3459803,3747068⟩,
  ⟨3459745,3747014⟩,
  ⟨3459687,3746961⟩,
  ⟨3459629,3746908⟩,
  ⟨3459571,3746855⟩,
  ⟨3459513,3746801⟩,
  ⟨3459455,3746748⟩,
  ⟨3459397,3746695⟩,
  ⟨3459339,3746642⟩,
  ⟨3459281,3746588⟩,
  ⟨3459223,3746535⟩,
  ⟨3459165,3746482⟩,
  ⟨3459107,3746429⟩,
  ⟨3459049,3746376⟩,
  ⟨3458991,3746322⟩,
  ⟨3458933,3746269⟩
]

theorem screenA175400Block09408_09440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09408 screenA175400Boundary09440 screenA175400Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9408 screenA175400Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09440_09472 : List CellEndpoint := [
  ⟨3458875,3746216⟩,
  ⟨3458817,3746163⟩,
  ⟨3458759,3746110⟩,
  ⟨3458701,3746057⟩,
  ⟨3458643,3746003⟩,
  ⟨3458585,3745950⟩,
  ⟨3458527,3745897⟩,
  ⟨3458469,3745844⟩,
  ⟨3458411,3745791⟩,
  ⟨3458353,3745738⟩,
  ⟨3458296,3745685⟩,
  ⟨3458238,3745631⟩,
  ⟨3458180,3745578⟩,
  ⟨3458122,3745525⟩,
  ⟨3458064,3745472⟩,
  ⟨3458006,3745419⟩,
  ⟨3457948,3745366⟩,
  ⟨3457890,3745313⟩,
  ⟨3457832,3745260⟩,
  ⟨3457775,3745207⟩,
  ⟨3457717,3745154⟩,
  ⟨3457659,3745100⟩,
  ⟨3457601,3745047⟩,
  ⟨3457543,3744994⟩,
  ⟨3457485,3744941⟩,
  ⟨3457428,3744888⟩,
  ⟨3457370,3744835⟩,
  ⟨3457312,3744782⟩,
  ⟨3457254,3744729⟩,
  ⟨3457196,3744676⟩,
  ⟨3457139,3744623⟩,
  ⟨3457081,3744570⟩
]

theorem screenA175400Block09440_09472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09440 screenA175400Boundary09472 screenA175400Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9440 screenA175400Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09472_09504 : List CellEndpoint := [
  ⟨3457023,3744517⟩,
  ⟨3456965,3744464⟩,
  ⟨3456907,3744411⟩,
  ⟨3456850,3744358⟩,
  ⟨3456792,3744305⟩,
  ⟨3456734,3744252⟩,
  ⟨3456676,3744199⟩,
  ⟨3456619,3744146⟩,
  ⟨3456561,3744093⟩,
  ⟨3456503,3744040⟩,
  ⟨3456445,3743987⟩,
  ⟨3456388,3743934⟩,
  ⟨3456330,3743881⟩,
  ⟨3456272,3743828⟩,
  ⟨3456214,3743775⟩,
  ⟨3456157,3743722⟩,
  ⟨3456099,3743669⟩,
  ⟨3456041,3743616⟩,
  ⟨3455984,3743563⟩,
  ⟨3455926,3743511⟩,
  ⟨3455868,3743458⟩,
  ⟨3455811,3743405⟩,
  ⟨3455753,3743352⟩,
  ⟨3455695,3743299⟩,
  ⟨3455638,3743246⟩,
  ⟨3455580,3743193⟩,
  ⟨3455522,3743140⟩,
  ⟨3455465,3743087⟩,
  ⟨3455407,3743034⟩,
  ⟨3455349,3742982⟩,
  ⟨3455292,3742929⟩,
  ⟨3455234,3742876⟩
]

theorem screenA175400Block09472_09504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09472 screenA175400Boundary09504 screenA175400Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9472 screenA175400Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09504_09536 : List CellEndpoint := [
  ⟨3455176,3742823⟩,
  ⟨3455119,3742770⟩,
  ⟨3455061,3742717⟩,
  ⟨3455003,3742664⟩,
  ⟨3454946,3742612⟩,
  ⟨3454888,3742559⟩,
  ⟨3454831,3742506⟩,
  ⟨3454773,3742453⟩,
  ⟨3454715,3742400⟩,
  ⟨3454658,3742347⟩,
  ⟨3454600,3742295⟩,
  ⟨3454543,3742242⟩,
  ⟨3454485,3742189⟩,
  ⟨3454427,3742136⟩,
  ⟨3454370,3742083⟩,
  ⟨3454312,3742031⟩,
  ⟨3454255,3741978⟩,
  ⟨3454197,3741925⟩,
  ⟨3454140,3741872⟩,
  ⟨3454082,3741820⟩,
  ⟨3454025,3741767⟩,
  ⟨3453967,3741714⟩,
  ⟨3453909,3741661⟩,
  ⟨3453852,3741608⟩,
  ⟨3453794,3741556⟩,
  ⟨3453737,3741503⟩,
  ⟨3453679,3741450⟩,
  ⟨3453622,3741398⟩,
  ⟨3453564,3741345⟩,
  ⟨3453507,3741292⟩,
  ⟨3453449,3741239⟩,
  ⟨3453392,3741187⟩
]

theorem screenA175400Block09504_09536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09504 screenA175400Boundary09536 screenA175400Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9504 screenA175400Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09536_09568 : List CellEndpoint := [
  ⟨3453334,3741134⟩,
  ⟨3453277,3741081⟩,
  ⟨3453219,3741029⟩,
  ⟨3453162,3740976⟩,
  ⟨3453105,3740923⟩,
  ⟨3453047,3740870⟩,
  ⟨3452990,3740818⟩,
  ⟨3452932,3740765⟩,
  ⟨3452875,3740712⟩,
  ⟨3452817,3740660⟩,
  ⟨3452760,3740607⟩,
  ⟨3452702,3740555⟩,
  ⟨3452645,3740502⟩,
  ⟨3452588,3740449⟩,
  ⟨3452530,3740397⟩,
  ⟨3452473,3740344⟩,
  ⟨3452415,3740291⟩,
  ⟨3452358,3740239⟩,
  ⟨3452300,3740186⟩,
  ⟨3452243,3740133⟩,
  ⟨3452186,3740081⟩,
  ⟨3452128,3740028⟩,
  ⟨3452071,3739976⟩,
  ⟨3452014,3739923⟩,
  ⟨3451956,3739870⟩,
  ⟨3451899,3739818⟩,
  ⟨3451841,3739765⟩,
  ⟨3451784,3739713⟩,
  ⟨3451727,3739660⟩,
  ⟨3451669,3739608⟩,
  ⟨3451612,3739555⟩,
  ⟨3451555,3739502⟩
]

theorem screenA175400Block09536_09568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09536 screenA175400Boundary09568 screenA175400Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9536 screenA175400Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09568_09600 : List CellEndpoint := [
  ⟨3451497,3739450⟩,
  ⟨3451440,3739397⟩,
  ⟨3451383,3739345⟩,
  ⟨3451325,3739292⟩,
  ⟨3451268,3739240⟩,
  ⟨3451211,3739187⟩,
  ⟨3451154,3739135⟩,
  ⟨3451096,3739082⟩,
  ⟨3451039,3739030⟩,
  ⟨3450982,3738977⟩,
  ⟨3450924,3738925⟩,
  ⟨3450867,3738872⟩,
  ⟨3450810,3738820⟩,
  ⟨3450753,3738767⟩,
  ⟨3450695,3738715⟩,
  ⟨3450638,3738662⟩,
  ⟨3450581,3738610⟩,
  ⟨3450524,3738557⟩,
  ⟨3450466,3738505⟩,
  ⟨3450409,3738452⟩,
  ⟨3450352,3738400⟩,
  ⟨3450295,3738347⟩,
  ⟨3450238,3738295⟩,
  ⟨3450180,3738243⟩,
  ⟨3450123,3738190⟩,
  ⟨3450066,3738138⟩,
  ⟨3450009,3738085⟩,
  ⟨3449952,3738033⟩,
  ⟨3449894,3737980⟩,
  ⟨3449837,3737928⟩,
  ⟨3449780,3737876⟩,
  ⟨3449723,3737823⟩
]

theorem screenA175400Block09568_09600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09568 screenA175400Boundary09600 screenA175400Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9568 screenA175400Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09600_09632 : List CellEndpoint := [
  ⟨3449666,3737771⟩,
  ⟨3449608,3737718⟩,
  ⟨3449551,3737666⟩,
  ⟨3449494,3737614⟩,
  ⟨3449437,3737561⟩,
  ⟨3449380,3737509⟩,
  ⟨3449323,3737457⟩,
  ⟨3449266,3737404⟩,
  ⟨3449208,3737352⟩,
  ⟨3449151,3737299⟩,
  ⟨3449094,3737247⟩,
  ⟨3449037,3737195⟩,
  ⟨3448980,3737142⟩,
  ⟨3448923,3737090⟩,
  ⟨3448866,3737038⟩,
  ⟨3448809,3736985⟩,
  ⟨3448752,3736933⟩,
  ⟨3448694,3736881⟩,
  ⟨3448637,3736829⟩,
  ⟨3448580,3736776⟩,
  ⟨3448523,3736724⟩,
  ⟨3448466,3736672⟩,
  ⟨3448409,3736619⟩,
  ⟨3448352,3736567⟩,
  ⟨3448295,3736515⟩,
  ⟨3448238,3736462⟩,
  ⟨3448181,3736410⟩,
  ⟨3448124,3736358⟩,
  ⟨3448067,3736306⟩,
  ⟨3448010,3736253⟩,
  ⟨3447953,3736201⟩,
  ⟨3447896,3736149⟩
]

theorem screenA175400Block09600_09632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09600 screenA175400Boundary09632 screenA175400Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9600 screenA175400Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09632_09664 : List CellEndpoint := [
  ⟨3447839,3736097⟩,
  ⟨3447782,3736044⟩,
  ⟨3447725,3735992⟩,
  ⟨3447668,3735940⟩,
  ⟨3447611,3735888⟩,
  ⟨3447554,3735836⟩,
  ⟨3447497,3735783⟩,
  ⟨3447440,3735731⟩,
  ⟨3447383,3735679⟩,
  ⟨3447326,3735627⟩,
  ⟨3447269,3735575⟩,
  ⟨3447212,3735522⟩,
  ⟨3447155,3735470⟩,
  ⟨3447098,3735418⟩,
  ⟨3447041,3735366⟩,
  ⟨3446984,3735314⟩,
  ⟨3446927,3735261⟩,
  ⟨3446870,3735209⟩,
  ⟨3446813,3735157⟩,
  ⟨3446756,3735105⟩,
  ⟨3446699,3735053⟩,
  ⟨3446642,3735001⟩,
  ⟨3446585,3734949⟩,
  ⟨3446528,3734896⟩,
  ⟨3446471,3734844⟩,
  ⟨3446415,3734792⟩,
  ⟨3446358,3734740⟩,
  ⟨3446301,3734688⟩,
  ⟨3446244,3734636⟩,
  ⟨3446187,3734584⟩,
  ⟨3446130,3734532⟩,
  ⟨3446073,3734479⟩
]

theorem screenA175400Block09632_09664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09632 screenA175400Boundary09664 screenA175400Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9632 screenA175400Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09664_09696 : List CellEndpoint := [
  ⟨3446016,3734427⟩,
  ⟨3445960,3734375⟩,
  ⟨3445903,3734323⟩,
  ⟨3445846,3734271⟩,
  ⟨3445789,3734219⟩,
  ⟨3445732,3734167⟩,
  ⟨3445675,3734115⟩,
  ⟨3445618,3734063⟩,
  ⟨3445562,3734011⟩,
  ⟨3445505,3733959⟩,
  ⟨3445448,3733907⟩,
  ⟨3445391,3733855⟩,
  ⟨3445334,3733803⟩,
  ⟨3445277,3733751⟩,
  ⟨3445221,3733699⟩,
  ⟨3445164,3733647⟩,
  ⟨3445107,3733595⟩,
  ⟨3445050,3733543⟩,
  ⟨3444993,3733491⟩,
  ⟨3444937,3733439⟩,
  ⟨3444880,3733387⟩,
  ⟨3444823,3733335⟩,
  ⟨3444766,3733283⟩,
  ⟨3444710,3733231⟩,
  ⟨3444653,3733179⟩,
  ⟨3444596,3733127⟩,
  ⟨3444539,3733075⟩,
  ⟨3444483,3733023⟩,
  ⟨3444426,3732971⟩,
  ⟨3444369,3732919⟩,
  ⟨3444312,3732867⟩,
  ⟨3444256,3732815⟩
]

theorem screenA175400Block09664_09696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09664 screenA175400Boundary09696 screenA175400Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9664 screenA175400Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09696_09728 : List CellEndpoint := [
  ⟨3444199,3732763⟩,
  ⟨3444142,3732711⟩,
  ⟨3444086,3732659⟩,
  ⟨3444029,3732607⟩,
  ⟨3443972,3732555⟩,
  ⟨3443916,3732503⟩,
  ⟨3443859,3732451⟩,
  ⟨3443802,3732400⟩,
  ⟨3443745,3732348⟩,
  ⟨3443689,3732296⟩,
  ⟨3443632,3732244⟩,
  ⟨3443575,3732192⟩,
  ⟨3443519,3732140⟩,
  ⟨3443462,3732088⟩,
  ⟨3443405,3732036⟩,
  ⟨3443349,3731984⟩,
  ⟨3443292,3731933⟩,
  ⟨3443236,3731881⟩,
  ⟨3443179,3731829⟩,
  ⟨3443122,3731777⟩,
  ⟨3443066,3731725⟩,
  ⟨3443009,3731673⟩,
  ⟨3442952,3731621⟩,
  ⟨3442896,3731570⟩,
  ⟨3442839,3731518⟩,
  ⟨3442783,3731466⟩,
  ⟨3442726,3731414⟩,
  ⟨3442669,3731362⟩,
  ⟨3442613,3731311⟩,
  ⟨3442556,3731259⟩,
  ⟨3442500,3731207⟩,
  ⟨3442443,3731155⟩
]

theorem screenA175400Block09696_09728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09696 screenA175400Boundary09728 screenA175400Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9696 screenA175400Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09216_09280 : List CellEndpoint := screenA175400Rows09216_09248++screenA175400Rows09248_09280
theorem screenA175400Block09216_09280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary09280 screenA175400Rows09216_09280 :=
  screenA175400Block09216_09248.append screenA175400Block09248_09280

def screenA175400Rows09280_09344 : List CellEndpoint := screenA175400Rows09280_09312++screenA175400Rows09312_09344
theorem screenA175400Block09280_09344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09280 screenA175400Boundary09344 screenA175400Rows09280_09344 :=
  screenA175400Block09280_09312.append screenA175400Block09312_09344

def screenA175400Rows09216_09344 : List CellEndpoint := screenA175400Rows09216_09280++screenA175400Rows09280_09344
theorem screenA175400Block09216_09344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary09344 screenA175400Rows09216_09344 :=
  screenA175400Block09216_09280.append screenA175400Block09280_09344

def screenA175400Rows09344_09408 : List CellEndpoint := screenA175400Rows09344_09376++screenA175400Rows09376_09408
theorem screenA175400Block09344_09408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09344 screenA175400Boundary09408 screenA175400Rows09344_09408 :=
  screenA175400Block09344_09376.append screenA175400Block09376_09408

def screenA175400Rows09408_09472 : List CellEndpoint := screenA175400Rows09408_09440++screenA175400Rows09440_09472
theorem screenA175400Block09408_09472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09408 screenA175400Boundary09472 screenA175400Rows09408_09472 :=
  screenA175400Block09408_09440.append screenA175400Block09440_09472

def screenA175400Rows09344_09472 : List CellEndpoint := screenA175400Rows09344_09408++screenA175400Rows09408_09472
theorem screenA175400Block09344_09472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09344 screenA175400Boundary09472 screenA175400Rows09344_09472 :=
  screenA175400Block09344_09408.append screenA175400Block09408_09472

def screenA175400Rows09216_09472 : List CellEndpoint := screenA175400Rows09216_09344++screenA175400Rows09344_09472
theorem screenA175400Block09216_09472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary09472 screenA175400Rows09216_09472 :=
  screenA175400Block09216_09344.append screenA175400Block09344_09472

def screenA175400Rows09472_09536 : List CellEndpoint := screenA175400Rows09472_09504++screenA175400Rows09504_09536
theorem screenA175400Block09472_09536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09472 screenA175400Boundary09536 screenA175400Rows09472_09536 :=
  screenA175400Block09472_09504.append screenA175400Block09504_09536

def screenA175400Rows09536_09600 : List CellEndpoint := screenA175400Rows09536_09568++screenA175400Rows09568_09600
theorem screenA175400Block09536_09600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09536 screenA175400Boundary09600 screenA175400Rows09536_09600 :=
  screenA175400Block09536_09568.append screenA175400Block09568_09600

def screenA175400Rows09472_09600 : List CellEndpoint := screenA175400Rows09472_09536++screenA175400Rows09536_09600
theorem screenA175400Block09472_09600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09472 screenA175400Boundary09600 screenA175400Rows09472_09600 :=
  screenA175400Block09472_09536.append screenA175400Block09536_09600

def screenA175400Rows09600_09664 : List CellEndpoint := screenA175400Rows09600_09632++screenA175400Rows09632_09664
theorem screenA175400Block09600_09664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09600 screenA175400Boundary09664 screenA175400Rows09600_09664 :=
  screenA175400Block09600_09632.append screenA175400Block09632_09664

def screenA175400Rows09664_09728 : List CellEndpoint := screenA175400Rows09664_09696++screenA175400Rows09696_09728
theorem screenA175400Block09664_09728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09664 screenA175400Boundary09728 screenA175400Rows09664_09728 :=
  screenA175400Block09664_09696.append screenA175400Block09696_09728

def screenA175400Rows09600_09728 : List CellEndpoint := screenA175400Rows09600_09664++screenA175400Rows09664_09728
theorem screenA175400Block09600_09728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09600 screenA175400Boundary09728 screenA175400Rows09600_09728 :=
  screenA175400Block09600_09664.append screenA175400Block09664_09728

def screenA175400Rows09472_09728 : List CellEndpoint := screenA175400Rows09472_09600++screenA175400Rows09600_09728
theorem screenA175400Block09472_09728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09472 screenA175400Boundary09728 screenA175400Rows09472_09728 :=
  screenA175400Block09472_09600.append screenA175400Block09600_09728

def screenA175400Rows09216_09728 : List CellEndpoint := screenA175400Rows09216_09472++screenA175400Rows09472_09728
theorem screenA175400Block09216_09728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary09728 screenA175400Rows09216_09728 :=
  screenA175400Block09216_09472.append screenA175400Block09472_09728

end V8.RealModel.ScreenGrid
