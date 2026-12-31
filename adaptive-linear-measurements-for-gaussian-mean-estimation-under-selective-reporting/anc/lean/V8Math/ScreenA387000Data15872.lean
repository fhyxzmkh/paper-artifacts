import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows15872_15904 : List CellEndpoint := [
  ⟨3396359,3695596⟩,
  ⟨3396323,3695564⟩,
  ⟨3396287,3695532⟩,
  ⟨3396250,3695500⟩,
  ⟨3396214,3695468⟩,
  ⟨3396178,3695436⟩,
  ⟨3396141,3695404⟩,
  ⟨3396105,3695372⟩,
  ⟨3396069,3695340⟩,
  ⟨3396032,3695308⟩,
  ⟨3395996,3695276⟩,
  ⟨3395960,3695244⟩,
  ⟨3395923,3695212⟩,
  ⟨3395887,3695180⟩,
  ⟨3395851,3695148⟩,
  ⟨3395815,3695116⟩,
  ⟨3395778,3695084⟩,
  ⟨3395742,3695052⟩,
  ⟨3395706,3695020⟩,
  ⟨3395669,3694988⟩,
  ⟨3395633,3694956⟩,
  ⟨3395597,3694924⟩,
  ⟨3395561,3694892⟩,
  ⟨3395524,3694860⟩,
  ⟨3395488,3694828⟩,
  ⟨3395452,3694796⟩,
  ⟨3395415,3694764⟩,
  ⟨3395379,3694732⟩,
  ⟨3395343,3694701⟩,
  ⟨3395307,3694669⟩,
  ⟨3395270,3694637⟩,
  ⟨3395234,3694605⟩
]

theorem screenA387000Block15872_15904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15872 screenA387000Boundary15904 screenA387000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15872 screenA387000Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15904_15936 : List CellEndpoint := [
  ⟨3395198,3694573⟩,
  ⟨3395161,3694541⟩,
  ⟨3395125,3694509⟩,
  ⟨3395089,3694477⟩,
  ⟨3395053,3694445⟩,
  ⟨3395016,3694413⟩,
  ⟨3394980,3694381⟩,
  ⟨3394944,3694349⟩,
  ⟨3394908,3694317⟩,
  ⟨3394871,3694285⟩,
  ⟨3394835,3694253⟩,
  ⟨3394799,3694221⟩,
  ⟨3394763,3694189⟩,
  ⟨3394726,3694157⟩,
  ⟨3394690,3694125⟩,
  ⟨3394654,3694094⟩,
  ⟨3394618,3694062⟩,
  ⟨3394581,3694030⟩,
  ⟨3394545,3693998⟩,
  ⟨3394509,3693966⟩,
  ⟨3394473,3693934⟩,
  ⟨3394436,3693902⟩,
  ⟨3394400,3693870⟩,
  ⟨3394364,3693838⟩,
  ⟨3394328,3693806⟩,
  ⟨3394291,3693774⟩,
  ⟨3394255,3693742⟩,
  ⟨3394219,3693711⟩,
  ⟨3394183,3693679⟩,
  ⟨3394146,3693647⟩,
  ⟨3394110,3693615⟩,
  ⟨3394074,3693583⟩
]

theorem screenA387000Block15904_15936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15904 screenA387000Boundary15936 screenA387000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15904 screenA387000Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15936_15968 : List CellEndpoint := [
  ⟨3394038,3693551⟩,
  ⟨3394002,3693519⟩,
  ⟨3393965,3693487⟩,
  ⟨3393929,3693455⟩,
  ⟨3393893,3693423⟩,
  ⟨3393857,3693392⟩,
  ⟨3393821,3693360⟩,
  ⟨3393784,3693328⟩,
  ⟨3393748,3693296⟩,
  ⟨3393712,3693264⟩,
  ⟨3393676,3693232⟩,
  ⟨3393640,3693200⟩,
  ⟨3393603,3693168⟩,
  ⟨3393567,3693136⟩,
  ⟨3393531,3693105⟩,
  ⟨3393495,3693073⟩,
  ⟨3393459,3693041⟩,
  ⟨3393422,3693009⟩,
  ⟨3393386,3692977⟩,
  ⟨3393350,3692945⟩,
  ⟨3393314,3692913⟩,
  ⟨3393278,3692882⟩,
  ⟨3393241,3692850⟩,
  ⟨3393205,3692818⟩,
  ⟨3393169,3692786⟩,
  ⟨3393133,3692754⟩,
  ⟨3393097,3692722⟩,
  ⟨3393061,3692690⟩,
  ⟨3393024,3692659⟩,
  ⟨3392988,3692627⟩,
  ⟨3392952,3692595⟩,
  ⟨3392916,3692563⟩
]

theorem screenA387000Block15936_15968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15936 screenA387000Boundary15968 screenA387000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15936 screenA387000Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15968_16000 : List CellEndpoint := [
  ⟨3392880,3692531⟩,
  ⟨3392844,3692499⟩,
  ⟨3392807,3692467⟩,
  ⟨3392771,3692436⟩,
  ⟨3392735,3692404⟩,
  ⟨3392699,3692372⟩,
  ⟨3392663,3692340⟩,
  ⟨3392627,3692308⟩,
  ⟨3392590,3692276⟩,
  ⟨3392554,3692245⟩,
  ⟨3392518,3692213⟩,
  ⟨3392482,3692181⟩,
  ⟨3392446,3692149⟩,
  ⟨3392410,3692117⟩,
  ⟨3392374,3692085⟩,
  ⟨3392337,3692054⟩,
  ⟨3392301,3692022⟩,
  ⟨3392265,3691990⟩,
  ⟨3392229,3691958⟩,
  ⟨3392193,3691926⟩,
  ⟨3392157,3691895⟩,
  ⟨3392121,3691863⟩,
  ⟨3392085,3691831⟩,
  ⟨3392048,3691799⟩,
  ⟨3392012,3691767⟩,
  ⟨3391976,3691736⟩,
  ⟨3391940,3691704⟩,
  ⟨3391904,3691672⟩,
  ⟨3391868,3691640⟩,
  ⟨3391832,3691608⟩,
  ⟨3391796,3691577⟩,
  ⟨3391760,3691545⟩
]

theorem screenA387000Block15968_16000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15968 screenA387000Boundary16000 screenA387000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15968 screenA387000Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16000_16032 : List CellEndpoint := [
  ⟨3391723,3691513⟩,
  ⟨3391687,3691481⟩,
  ⟨3391651,3691449⟩,
  ⟨3391615,3691418⟩,
  ⟨3391579,3691386⟩,
  ⟨3391543,3691354⟩,
  ⟨3391507,3691322⟩,
  ⟨3391471,3691291⟩,
  ⟨3391435,3691259⟩,
  ⟨3391399,3691227⟩,
  ⟨3391362,3691195⟩,
  ⟨3391326,3691163⟩,
  ⟨3391290,3691132⟩,
  ⟨3391254,3691100⟩,
  ⟨3391218,3691068⟩,
  ⟨3391182,3691036⟩,
  ⟨3391146,3691005⟩,
  ⟨3391110,3690973⟩,
  ⟨3391074,3690941⟩,
  ⟨3391038,3690909⟩,
  ⟨3391002,3690878⟩,
  ⟨3390966,3690846⟩,
  ⟨3390930,3690814⟩,
  ⟨3390893,3690782⟩,
  ⟨3390857,3690751⟩,
  ⟨3390821,3690719⟩,
  ⟨3390785,3690687⟩,
  ⟨3390749,3690655⟩,
  ⟨3390713,3690624⟩,
  ⟨3390677,3690592⟩,
  ⟨3390641,3690560⟩,
  ⟨3390605,3690528⟩
]

theorem screenA387000Block16000_16032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16000 screenA387000Boundary16032 screenA387000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16000 screenA387000Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16032_16064 : List CellEndpoint := [
  ⟨3390569,3690497⟩,
  ⟨3390533,3690465⟩,
  ⟨3390497,3690433⟩,
  ⟨3390461,3690402⟩,
  ⟨3390425,3690370⟩,
  ⟨3390389,3690338⟩,
  ⟨3390353,3690306⟩,
  ⟨3390317,3690275⟩,
  ⟨3390281,3690243⟩,
  ⟨3390245,3690211⟩,
  ⟨3390209,3690180⟩,
  ⟨3390172,3690148⟩,
  ⟨3390136,3690116⟩,
  ⟨3390100,3690084⟩,
  ⟨3390064,3690053⟩,
  ⟨3390028,3690021⟩,
  ⟨3389992,3689989⟩,
  ⟨3389956,3689958⟩,
  ⟨3389920,3689926⟩,
  ⟨3389884,3689894⟩,
  ⟨3389848,3689862⟩,
  ⟨3389812,3689831⟩,
  ⟨3389776,3689799⟩,
  ⟨3389740,3689767⟩,
  ⟨3389704,3689736⟩,
  ⟨3389668,3689704⟩,
  ⟨3389632,3689672⟩,
  ⟨3389596,3689641⟩,
  ⟨3389560,3689609⟩,
  ⟨3389524,3689577⟩,
  ⟨3389488,3689546⟩,
  ⟨3389452,3689514⟩
]

theorem screenA387000Block16032_16064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16032 screenA387000Boundary16064 screenA387000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16032 screenA387000Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16064_16096 : List CellEndpoint := [
  ⟨3389416,3689482⟩,
  ⟨3389380,3689451⟩,
  ⟨3389344,3689419⟩,
  ⟨3389308,3689387⟩,
  ⟨3389272,3689356⟩,
  ⟨3389236,3689324⟩,
  ⟨3389200,3689292⟩,
  ⟨3389164,3689261⟩,
  ⟨3389128,3689229⟩,
  ⟨3389092,3689197⟩,
  ⟨3389056,3689166⟩,
  ⟨3389020,3689134⟩,
  ⟨3388984,3689102⟩,
  ⟨3388948,3689071⟩,
  ⟨3388912,3689039⟩,
  ⟨3388876,3689007⟩,
  ⟨3388841,3688976⟩,
  ⟨3388805,3688944⟩,
  ⟨3388769,3688912⟩,
  ⟨3388733,3688881⟩,
  ⟨3388697,3688849⟩,
  ⟨3388661,3688817⟩,
  ⟨3388625,3688786⟩,
  ⟨3388589,3688754⟩,
  ⟨3388553,3688723⟩,
  ⟨3388517,3688691⟩,
  ⟨3388481,3688659⟩,
  ⟨3388445,3688628⟩,
  ⟨3388409,3688596⟩,
  ⟨3388373,3688564⟩,
  ⟨3388337,3688533⟩,
  ⟨3388301,3688501⟩
]

theorem screenA387000Block16064_16096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16064 screenA387000Boundary16096 screenA387000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16064 screenA387000Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16096_16128 : List CellEndpoint := [
  ⟨3388265,3688469⟩,
  ⟨3388229,3688438⟩,
  ⟨3388193,3688406⟩,
  ⟨3388157,3688375⟩,
  ⟨3388121,3688343⟩,
  ⟨3388085,3688311⟩,
  ⟨3388050,3688280⟩,
  ⟨3388014,3688248⟩,
  ⟨3387978,3688217⟩,
  ⟨3387942,3688185⟩,
  ⟨3387906,3688153⟩,
  ⟨3387870,3688122⟩,
  ⟨3387834,3688090⟩,
  ⟨3387798,3688059⟩,
  ⟨3387762,3688027⟩,
  ⟨3387726,3687995⟩,
  ⟨3387690,3687964⟩,
  ⟨3387654,3687932⟩,
  ⟨3387618,3687901⟩,
  ⟨3387583,3687869⟩,
  ⟨3387547,3687837⟩,
  ⟨3387511,3687806⟩,
  ⟨3387475,3687774⟩,
  ⟨3387439,3687743⟩,
  ⟨3387403,3687711⟩,
  ⟨3387367,3687680⟩,
  ⟨3387331,3687648⟩,
  ⟨3387295,3687616⟩,
  ⟨3387259,3687585⟩,
  ⟨3387223,3687553⟩,
  ⟨3387188,3687522⟩,
  ⟨3387152,3687490⟩
]

theorem screenA387000Block16096_16128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16096 screenA387000Boundary16128 screenA387000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16096 screenA387000Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16128_16160 : List CellEndpoint := [
  ⟨3387116,3687459⟩,
  ⟨3387080,3687427⟩,
  ⟨3387044,3687395⟩,
  ⟨3387008,3687364⟩,
  ⟨3386972,3687332⟩,
  ⟨3386936,3687301⟩,
  ⟨3386900,3687269⟩,
  ⟨3386865,3687238⟩,
  ⟨3386829,3687206⟩,
  ⟨3386793,3687174⟩,
  ⟨3386757,3687143⟩,
  ⟨3386721,3687111⟩,
  ⟨3386685,3687080⟩,
  ⟨3386649,3687048⟩,
  ⟨3386614,3687017⟩,
  ⟨3386578,3686985⟩,
  ⟨3386542,3686954⟩,
  ⟨3386506,3686922⟩,
  ⟨3386470,3686891⟩,
  ⟨3386434,3686859⟩,
  ⟨3386398,3686828⟩,
  ⟨3386362,3686796⟩,
  ⟨3386327,3686764⟩,
  ⟨3386291,3686733⟩,
  ⟨3386255,3686701⟩,
  ⟨3386219,3686670⟩,
  ⟨3386183,3686638⟩,
  ⟨3386147,3686607⟩,
  ⟨3386112,3686575⟩,
  ⟨3386076,3686544⟩,
  ⟨3386040,3686512⟩,
  ⟨3386004,3686481⟩
]

theorem screenA387000Block16128_16160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16128 screenA387000Boundary16160 screenA387000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16128 screenA387000Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16160_16192 : List CellEndpoint := [
  ⟨3385968,3686449⟩,
  ⟨3385932,3686418⟩,
  ⟨3385896,3686386⟩,
  ⟨3385861,3686355⟩,
  ⟨3385825,3686323⟩,
  ⟨3385789,3686292⟩,
  ⟨3385753,3686260⟩,
  ⟨3385717,3686229⟩,
  ⟨3385682,3686197⟩,
  ⟨3385646,3686166⟩,
  ⟨3385610,3686134⟩,
  ⟨3385574,3686103⟩,
  ⟨3385538,3686071⟩,
  ⟨3385502,3686040⟩,
  ⟨3385467,3686008⟩,
  ⟨3385431,3685977⟩,
  ⟨3385395,3685945⟩,
  ⟨3385359,3685914⟩,
  ⟨3385323,3685882⟩,
  ⟨3385288,3685851⟩,
  ⟨3385252,3685819⟩,
  ⟨3385216,3685788⟩,
  ⟨3385180,3685756⟩,
  ⟨3385144,3685725⟩,
  ⟨3385109,3685694⟩,
  ⟨3385073,3685662⟩,
  ⟨3385037,3685631⟩,
  ⟨3385001,3685599⟩,
  ⟨3384965,3685568⟩,
  ⟨3384930,3685536⟩,
  ⟨3384894,3685505⟩,
  ⟨3384858,3685473⟩
]

theorem screenA387000Block16160_16192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16160 screenA387000Boundary16192 screenA387000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16160 screenA387000Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16192_16224 : List CellEndpoint := [
  ⟨3384822,3685442⟩,
  ⟨3384786,3685410⟩,
  ⟨3384751,3685379⟩,
  ⟨3384715,3685347⟩,
  ⟨3384679,3685316⟩,
  ⟨3384643,3685285⟩,
  ⟨3384608,3685253⟩,
  ⟨3384572,3685222⟩,
  ⟨3384536,3685190⟩,
  ⟨3384500,3685159⟩,
  ⟨3384465,3685127⟩,
  ⟨3384429,3685096⟩,
  ⟨3384393,3685064⟩,
  ⟨3384357,3685033⟩,
  ⟨3384322,3685002⟩,
  ⟨3384286,3684970⟩,
  ⟨3384250,3684939⟩,
  ⟨3384214,3684907⟩,
  ⟨3384178,3684876⟩,
  ⟨3384143,3684844⟩,
  ⟨3384107,3684813⟩,
  ⟨3384071,3684782⟩,
  ⟨3384035,3684750⟩,
  ⟨3384000,3684719⟩,
  ⟨3383964,3684687⟩,
  ⟨3383928,3684656⟩,
  ⟨3383893,3684625⟩,
  ⟨3383857,3684593⟩,
  ⟨3383821,3684562⟩,
  ⟨3383785,3684530⟩,
  ⟨3383750,3684499⟩,
  ⟨3383714,3684467⟩
]

theorem screenA387000Block16192_16224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16192 screenA387000Boundary16224 screenA387000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16192 screenA387000Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16224_16256 : List CellEndpoint := [
  ⟨3383678,3684436⟩,
  ⟨3383642,3684405⟩,
  ⟨3383607,3684373⟩,
  ⟨3383571,3684342⟩,
  ⟨3383535,3684310⟩,
  ⟨3383500,3684279⟩,
  ⟨3383464,3684248⟩,
  ⟨3383428,3684216⟩,
  ⟨3383392,3684185⟩,
  ⟨3383357,3684154⟩,
  ⟨3383321,3684122⟩,
  ⟨3383285,3684091⟩,
  ⟨3383249,3684059⟩,
  ⟨3383214,3684028⟩,
  ⟨3383178,3683997⟩,
  ⟨3383142,3683965⟩,
  ⟨3383107,3683934⟩,
  ⟨3383071,3683903⟩,
  ⟨3383035,3683871⟩,
  ⟨3383000,3683840⟩,
  ⟨3382964,3683808⟩,
  ⟨3382928,3683777⟩,
  ⟨3382892,3683746⟩,
  ⟨3382857,3683714⟩,
  ⟨3382821,3683683⟩,
  ⟨3382785,3683652⟩,
  ⟨3382750,3683620⟩,
  ⟨3382714,3683589⟩,
  ⟨3382678,3683558⟩,
  ⟨3382643,3683526⟩,
  ⟨3382607,3683495⟩,
  ⟨3382571,3683463⟩
]

theorem screenA387000Block16224_16256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16224 screenA387000Boundary16256 screenA387000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16224 screenA387000Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16256_16288 : List CellEndpoint := [
  ⟨3382536,3683432⟩,
  ⟨3382500,3683401⟩,
  ⟨3382464,3683369⟩,
  ⟨3382429,3683338⟩,
  ⟨3382393,3683307⟩,
  ⟨3382357,3683275⟩,
  ⟨3382322,3683244⟩,
  ⟨3382286,3683213⟩,
  ⟨3382250,3683181⟩,
  ⟨3382215,3683150⟩,
  ⟨3382179,3683119⟩,
  ⟨3382143,3683087⟩,
  ⟨3382108,3683056⟩,
  ⟨3382072,3683025⟩,
  ⟨3382036,3682993⟩,
  ⟨3382001,3682962⟩,
  ⟨3381965,3682931⟩,
  ⟨3381929,3682899⟩,
  ⟨3381894,3682868⟩,
  ⟨3381858,3682837⟩,
  ⟨3381822,3682805⟩,
  ⟨3381787,3682774⟩,
  ⟨3381751,3682743⟩,
  ⟨3381716,3682712⟩,
  ⟨3381680,3682680⟩,
  ⟨3381644,3682649⟩,
  ⟨3381609,3682618⟩,
  ⟨3381573,3682586⟩,
  ⟨3381537,3682555⟩,
  ⟨3381502,3682524⟩,
  ⟨3381466,3682492⟩,
  ⟨3381431,3682461⟩
]

theorem screenA387000Block16256_16288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16256 screenA387000Boundary16288 screenA387000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16256 screenA387000Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16288_16320 : List CellEndpoint := [
  ⟨3381395,3682430⟩,
  ⟨3381359,3682399⟩,
  ⟨3381324,3682367⟩,
  ⟨3381288,3682336⟩,
  ⟨3381252,3682305⟩,
  ⟨3381217,3682273⟩,
  ⟨3381181,3682242⟩,
  ⟨3381146,3682211⟩,
  ⟨3381110,3682180⟩,
  ⟨3381074,3682148⟩,
  ⟨3381039,3682117⟩,
  ⟨3381003,3682086⟩,
  ⟨3380968,3682054⟩,
  ⟨3380932,3682023⟩,
  ⟨3380896,3681992⟩,
  ⟨3380861,3681961⟩,
  ⟨3380825,3681929⟩,
  ⟨3380790,3681898⟩,
  ⟨3380754,3681867⟩,
  ⟨3380718,3681836⟩,
  ⟨3380683,3681804⟩,
  ⟨3380647,3681773⟩,
  ⟨3380612,3681742⟩,
  ⟨3380576,3681711⟩,
  ⟨3380540,3681679⟩,
  ⟨3380505,3681648⟩,
  ⟨3380469,3681617⟩,
  ⟨3380434,3681586⟩,
  ⟨3380398,3681554⟩,
  ⟨3380363,3681523⟩,
  ⟨3380327,3681492⟩,
  ⟨3380291,3681461⟩
]

theorem screenA387000Block16288_16320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16288 screenA387000Boundary16320 screenA387000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16288 screenA387000Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16320_16352 : List CellEndpoint := [
  ⟨3380256,3681429⟩,
  ⟨3380220,3681398⟩,
  ⟨3380185,3681367⟩,
  ⟨3380149,3681336⟩,
  ⟨3380114,3681304⟩,
  ⟨3380078,3681273⟩,
  ⟨3380042,3681242⟩,
  ⟨3380007,3681211⟩,
  ⟨3379971,3681179⟩,
  ⟨3379936,3681148⟩,
  ⟨3379900,3681117⟩,
  ⟨3379865,3681086⟩,
  ⟨3379829,3681055⟩,
  ⟨3379794,3681023⟩,
  ⟨3379758,3680992⟩,
  ⟨3379722,3680961⟩,
  ⟨3379687,3680930⟩,
  ⟨3379651,3680898⟩,
  ⟨3379616,3680867⟩,
  ⟨3379580,3680836⟩,
  ⟨3379545,3680805⟩,
  ⟨3379509,3680774⟩,
  ⟨3379474,3680742⟩,
  ⟨3379438,3680711⟩,
  ⟨3379403,3680680⟩,
  ⟨3379367,3680649⟩,
  ⟨3379332,3680618⟩,
  ⟨3379296,3680586⟩,
  ⟨3379260,3680555⟩,
  ⟨3379225,3680524⟩,
  ⟨3379189,3680493⟩,
  ⟨3379154,3680462⟩
]

theorem screenA387000Block16320_16352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16320 screenA387000Boundary16352 screenA387000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16320 screenA387000Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows16352_16384 : List CellEndpoint := [
  ⟨3379118,3680431⟩,
  ⟨3379083,3680399⟩,
  ⟨3379047,3680368⟩,
  ⟨3379012,3680337⟩,
  ⟨3378976,3680306⟩,
  ⟨3378941,3680275⟩,
  ⟨3378905,3680243⟩,
  ⟨3378870,3680212⟩,
  ⟨3378834,3680181⟩,
  ⟨3378799,3680150⟩,
  ⟨3378763,3680119⟩,
  ⟨3378728,3680088⟩,
  ⟨3378692,3680056⟩,
  ⟨3378657,3680025⟩,
  ⟨3378621,3679994⟩,
  ⟨3378586,3679963⟩,
  ⟨3378550,3679932⟩,
  ⟨3378515,3679901⟩,
  ⟨3378479,3679869⟩,
  ⟨3378444,3679838⟩,
  ⟨3378408,3679807⟩,
  ⟨3378373,3679776⟩,
  ⟨3378337,3679745⟩,
  ⟨3378302,3679714⟩,
  ⟨3378266,3679683⟩,
  ⟨3378231,3679651⟩,
  ⟨3378196,3679620⟩,
  ⟨3378160,3679589⟩,
  ⟨3378125,3679558⟩,
  ⟨3378089,3679527⟩,
  ⟨3378054,3679496⟩,
  ⟨3378018,3679465⟩
]

theorem screenA387000Block16352_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16352 screenA387000Boundary16384 screenA387000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 16352 screenA387000Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15872_15936 : List CellEndpoint := screenA387000Rows15872_15904++screenA387000Rows15904_15936
theorem screenA387000Block15872_15936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15872 screenA387000Boundary15936 screenA387000Rows15872_15936 :=
  screenA387000Block15872_15904.append screenA387000Block15904_15936

def screenA387000Rows15936_16000 : List CellEndpoint := screenA387000Rows15936_15968++screenA387000Rows15968_16000
theorem screenA387000Block15936_16000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15936 screenA387000Boundary16000 screenA387000Rows15936_16000 :=
  screenA387000Block15936_15968.append screenA387000Block15968_16000

def screenA387000Rows15872_16000 : List CellEndpoint := screenA387000Rows15872_15936++screenA387000Rows15936_16000
theorem screenA387000Block15872_16000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15872 screenA387000Boundary16000 screenA387000Rows15872_16000 :=
  screenA387000Block15872_15936.append screenA387000Block15936_16000

def screenA387000Rows16000_16064 : List CellEndpoint := screenA387000Rows16000_16032++screenA387000Rows16032_16064
theorem screenA387000Block16000_16064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16000 screenA387000Boundary16064 screenA387000Rows16000_16064 :=
  screenA387000Block16000_16032.append screenA387000Block16032_16064

def screenA387000Rows16064_16128 : List CellEndpoint := screenA387000Rows16064_16096++screenA387000Rows16096_16128
theorem screenA387000Block16064_16128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16064 screenA387000Boundary16128 screenA387000Rows16064_16128 :=
  screenA387000Block16064_16096.append screenA387000Block16096_16128

def screenA387000Rows16000_16128 : List CellEndpoint := screenA387000Rows16000_16064++screenA387000Rows16064_16128
theorem screenA387000Block16000_16128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16000 screenA387000Boundary16128 screenA387000Rows16000_16128 :=
  screenA387000Block16000_16064.append screenA387000Block16064_16128

def screenA387000Rows15872_16128 : List CellEndpoint := screenA387000Rows15872_16000++screenA387000Rows16000_16128
theorem screenA387000Block15872_16128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15872 screenA387000Boundary16128 screenA387000Rows15872_16128 :=
  screenA387000Block15872_16000.append screenA387000Block16000_16128

def screenA387000Rows16128_16192 : List CellEndpoint := screenA387000Rows16128_16160++screenA387000Rows16160_16192
theorem screenA387000Block16128_16192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16128 screenA387000Boundary16192 screenA387000Rows16128_16192 :=
  screenA387000Block16128_16160.append screenA387000Block16160_16192

def screenA387000Rows16192_16256 : List CellEndpoint := screenA387000Rows16192_16224++screenA387000Rows16224_16256
theorem screenA387000Block16192_16256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16192 screenA387000Boundary16256 screenA387000Rows16192_16256 :=
  screenA387000Block16192_16224.append screenA387000Block16224_16256

def screenA387000Rows16128_16256 : List CellEndpoint := screenA387000Rows16128_16192++screenA387000Rows16192_16256
theorem screenA387000Block16128_16256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16128 screenA387000Boundary16256 screenA387000Rows16128_16256 :=
  screenA387000Block16128_16192.append screenA387000Block16192_16256

def screenA387000Rows16256_16320 : List CellEndpoint := screenA387000Rows16256_16288++screenA387000Rows16288_16320
theorem screenA387000Block16256_16320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16256 screenA387000Boundary16320 screenA387000Rows16256_16320 :=
  screenA387000Block16256_16288.append screenA387000Block16288_16320

def screenA387000Rows16320_16384 : List CellEndpoint := screenA387000Rows16320_16352++screenA387000Rows16352_16384
theorem screenA387000Block16320_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16320 screenA387000Boundary16384 screenA387000Rows16320_16384 :=
  screenA387000Block16320_16352.append screenA387000Block16352_16384

def screenA387000Rows16256_16384 : List CellEndpoint := screenA387000Rows16256_16320++screenA387000Rows16320_16384
theorem screenA387000Block16256_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16256 screenA387000Boundary16384 screenA387000Rows16256_16384 :=
  screenA387000Block16256_16320.append screenA387000Block16320_16384

def screenA387000Rows16128_16384 : List CellEndpoint := screenA387000Rows16128_16256++screenA387000Rows16256_16384
theorem screenA387000Block16128_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary16128 screenA387000Boundary16384 screenA387000Rows16128_16384 :=
  screenA387000Block16128_16256.append screenA387000Block16256_16384

def screenA387000Rows15872_16384 : List CellEndpoint := screenA387000Rows15872_16128++screenA387000Rows16128_16384
theorem screenA387000Block15872_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15872 screenA387000Boundary16384 screenA387000Rows15872_16384 :=
  screenA387000Block15872_16128.append screenA387000Block16128_16384

end V8.RealModel.ScreenGrid
