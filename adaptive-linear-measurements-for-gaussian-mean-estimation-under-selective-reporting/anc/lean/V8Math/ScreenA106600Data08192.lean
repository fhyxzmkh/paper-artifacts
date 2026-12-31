import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows08192_08224 : List CellEndpoint := [
  ⟨3392870,3684320⟩,
  ⟨3392802,3684257⟩,
  ⟨3392734,3684195⟩,
  ⟨3392667,3684133⟩,
  ⟨3392599,3684071⟩,
  ⟨3392531,3684009⟩,
  ⟨3392464,3683947⟩,
  ⟨3392396,3683884⟩,
  ⟨3392328,3683822⟩,
  ⟨3392261,3683760⟩,
  ⟨3392193,3683698⟩,
  ⟨3392125,3683636⟩,
  ⟨3392058,3683574⟩,
  ⟨3391990,3683512⟩,
  ⟨3391923,3683450⟩,
  ⟨3391855,3683387⟩,
  ⟨3391787,3683325⟩,
  ⟨3391720,3683263⟩,
  ⟨3391652,3683201⟩,
  ⟨3391585,3683139⟩,
  ⟨3391517,3683077⟩,
  ⟨3391449,3683015⟩,
  ⟨3391382,3682953⟩,
  ⟨3391314,3682891⟩,
  ⟨3391247,3682829⟩,
  ⟨3391179,3682767⟩,
  ⟨3391112,3682705⟩,
  ⟨3391044,3682643⟩,
  ⟨3390977,3682581⟩,
  ⟨3390909,3682519⟩,
  ⟨3390842,3682457⟩,
  ⟨3390774,3682395⟩
]

theorem screenA106600Block08192_08224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary08224 screenA106600Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8192 screenA106600Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08224_08256 : List CellEndpoint := [
  ⟨3390707,3682333⟩,
  ⟨3390639,3682271⟩,
  ⟨3390572,3682209⟩,
  ⟨3390504,3682147⟩,
  ⟨3390437,3682085⟩,
  ⟨3390369,3682023⟩,
  ⟨3390302,3681961⟩,
  ⟨3390234,3681899⟩,
  ⟨3390167,3681837⟩,
  ⟨3390100,3681775⟩,
  ⟨3390032,3681713⟩,
  ⟨3389965,3681651⟩,
  ⟨3389897,3681590⟩,
  ⟨3389830,3681528⟩,
  ⟨3389762,3681466⟩,
  ⟨3389695,3681404⟩,
  ⟨3389628,3681342⟩,
  ⟨3389560,3681280⟩,
  ⟨3389493,3681218⟩,
  ⟨3389426,3681156⟩,
  ⟨3389358,3681095⟩,
  ⟨3389291,3681033⟩,
  ⟨3389224,3680971⟩,
  ⟨3389156,3680909⟩,
  ⟨3389089,3680847⟩,
  ⟨3389021,3680785⟩,
  ⟨3388954,3680724⟩,
  ⟨3388887,3680662⟩,
  ⟨3388820,3680600⟩,
  ⟨3388752,3680538⟩,
  ⟨3388685,3680476⟩,
  ⟨3388618,3680415⟩
]

theorem screenA106600Block08224_08256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08224 screenA106600Boundary08256 screenA106600Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8224 screenA106600Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08256_08288 : List CellEndpoint := [
  ⟨3388550,3680353⟩,
  ⟨3388483,3680291⟩,
  ⟨3388416,3680229⟩,
  ⟨3388349,3680168⟩,
  ⟨3388281,3680106⟩,
  ⟨3388214,3680044⟩,
  ⟨3388147,3679982⟩,
  ⟨3388080,3679921⟩,
  ⟨3388012,3679859⟩,
  ⟨3387945,3679797⟩,
  ⟨3387878,3679736⟩,
  ⟨3387811,3679674⟩,
  ⟨3387743,3679612⟩,
  ⟨3387676,3679550⟩,
  ⟨3387609,3679489⟩,
  ⟨3387542,3679427⟩,
  ⟨3387475,3679365⟩,
  ⟨3387408,3679304⟩,
  ⟨3387340,3679242⟩,
  ⟨3387273,3679180⟩,
  ⟨3387206,3679119⟩,
  ⟨3387139,3679057⟩,
  ⟨3387072,3678996⟩,
  ⟨3387005,3678934⟩,
  ⟨3386938,3678872⟩,
  ⟨3386870,3678811⟩,
  ⟨3386803,3678749⟩,
  ⟨3386736,3678688⟩,
  ⟨3386669,3678626⟩,
  ⟨3386602,3678564⟩,
  ⟨3386535,3678503⟩,
  ⟨3386468,3678441⟩
]

theorem screenA106600Block08256_08288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08256 screenA106600Boundary08288 screenA106600Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8256 screenA106600Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08288_08320 : List CellEndpoint := [
  ⟨3386401,3678380⟩,
  ⟨3386334,3678318⟩,
  ⟨3386267,3678257⟩,
  ⟨3386200,3678195⟩,
  ⟨3386133,3678133⟩,
  ⟨3386066,3678072⟩,
  ⟨3385998,3678010⟩,
  ⟨3385931,3677949⟩,
  ⟨3385864,3677887⟩,
  ⟨3385797,3677826⟩,
  ⟨3385730,3677764⟩,
  ⟨3385663,3677703⟩,
  ⟨3385596,3677641⟩,
  ⟨3385529,3677580⟩,
  ⟨3385462,3677518⟩,
  ⟨3385395,3677457⟩,
  ⟨3385329,3677396⟩,
  ⟨3385262,3677334⟩,
  ⟨3385195,3677273⟩,
  ⟨3385128,3677211⟩,
  ⟨3385061,3677150⟩,
  ⟨3384994,3677088⟩,
  ⟨3384927,3677027⟩,
  ⟨3384860,3676965⟩,
  ⟨3384793,3676904⟩,
  ⟨3384726,3676843⟩,
  ⟨3384659,3676781⟩,
  ⟨3384592,3676720⟩,
  ⟨3384525,3676659⟩,
  ⟨3384459,3676597⟩,
  ⟨3384392,3676536⟩,
  ⟨3384325,3676474⟩
]

theorem screenA106600Block08288_08320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08288 screenA106600Boundary08320 screenA106600Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8288 screenA106600Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08320_08352 : List CellEndpoint := [
  ⟨3384258,3676413⟩,
  ⟨3384191,3676352⟩,
  ⟨3384124,3676290⟩,
  ⟨3384057,3676229⟩,
  ⟨3383991,3676168⟩,
  ⟨3383924,3676106⟩,
  ⟨3383857,3676045⟩,
  ⟨3383790,3675984⟩,
  ⟨3383723,3675922⟩,
  ⟨3383656,3675861⟩,
  ⟨3383590,3675800⟩,
  ⟨3383523,3675739⟩,
  ⟨3383456,3675677⟩,
  ⟨3383389,3675616⟩,
  ⟨3383323,3675555⟩,
  ⟨3383256,3675493⟩,
  ⟨3383189,3675432⟩,
  ⟨3383122,3675371⟩,
  ⟨3383056,3675310⟩,
  ⟨3382989,3675249⟩,
  ⟨3382922,3675187⟩,
  ⟨3382855,3675126⟩,
  ⟨3382789,3675065⟩,
  ⟨3382722,3675004⟩,
  ⟨3382655,3674942⟩,
  ⟨3382588,3674881⟩,
  ⟨3382522,3674820⟩,
  ⟨3382455,3674759⟩,
  ⟨3382388,3674698⟩,
  ⟨3382322,3674637⟩,
  ⟨3382255,3674575⟩,
  ⟨3382188,3674514⟩
]

theorem screenA106600Block08320_08352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08320 screenA106600Boundary08352 screenA106600Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8320 screenA106600Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08352_08384 : List CellEndpoint := [
  ⟨3382122,3674453⟩,
  ⟨3382055,3674392⟩,
  ⟨3381988,3674331⟩,
  ⟨3381922,3674270⟩,
  ⟨3381855,3674209⟩,
  ⟨3381788,3674147⟩,
  ⟨3381722,3674086⟩,
  ⟨3381655,3674025⟩,
  ⟨3381589,3673964⟩,
  ⟨3381522,3673903⟩,
  ⟨3381455,3673842⟩,
  ⟨3381389,3673781⟩,
  ⟨3381322,3673720⟩,
  ⟨3381256,3673659⟩,
  ⟨3381189,3673598⟩,
  ⟨3381123,3673537⟩,
  ⟨3381056,3673476⟩,
  ⟨3380989,3673415⟩,
  ⟨3380923,3673353⟩,
  ⟨3380856,3673292⟩,
  ⟨3380790,3673231⟩,
  ⟨3380723,3673170⟩,
  ⟨3380657,3673109⟩,
  ⟨3380590,3673048⟩,
  ⟨3380524,3672987⟩,
  ⟨3380457,3672926⟩,
  ⟨3380391,3672865⟩,
  ⟨3380324,3672804⟩,
  ⟨3380258,3672743⟩,
  ⟨3380191,3672683⟩,
  ⟨3380125,3672622⟩,
  ⟨3380058,3672561⟩
]

theorem screenA106600Block08352_08384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08352 screenA106600Boundary08384 screenA106600Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8352 screenA106600Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08384_08416 : List CellEndpoint := [
  ⟨3379992,3672500⟩,
  ⟨3379925,3672439⟩,
  ⟨3379859,3672378⟩,
  ⟨3379793,3672317⟩,
  ⟨3379726,3672256⟩,
  ⟨3379660,3672195⟩,
  ⟨3379593,3672134⟩,
  ⟨3379527,3672073⟩,
  ⟨3379461,3672012⟩,
  ⟨3379394,3671951⟩,
  ⟨3379328,3671891⟩,
  ⟨3379261,3671830⟩,
  ⟨3379195,3671769⟩,
  ⟨3379129,3671708⟩,
  ⟨3379062,3671647⟩,
  ⟨3378996,3671586⟩,
  ⟨3378930,3671525⟩,
  ⟨3378863,3671465⟩,
  ⟨3378797,3671404⟩,
  ⟨3378730,3671343⟩,
  ⟨3378664,3671282⟩,
  ⟨3378598,3671221⟩,
  ⟨3378532,3671161⟩,
  ⟨3378465,3671100⟩,
  ⟨3378399,3671039⟩,
  ⟨3378333,3670978⟩,
  ⟨3378266,3670917⟩,
  ⟨3378200,3670857⟩,
  ⟨3378134,3670796⟩,
  ⟨3378068,3670735⟩,
  ⟨3378001,3670674⟩,
  ⟨3377935,3670614⟩
]

theorem screenA106600Block08384_08416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08384 screenA106600Boundary08416 screenA106600Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8384 screenA106600Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08416_08448 : List CellEndpoint := [
  ⟨3377869,3670553⟩,
  ⟨3377803,3670492⟩,
  ⟨3377736,3670431⟩,
  ⟨3377670,3670371⟩,
  ⟨3377604,3670310⟩,
  ⟨3377538,3670249⟩,
  ⟨3377471,3670188⟩,
  ⟨3377405,3670128⟩,
  ⟨3377339,3670067⟩,
  ⟨3377273,3670006⟩,
  ⟨3377207,3669946⟩,
  ⟨3377140,3669885⟩,
  ⟨3377074,3669824⟩,
  ⟨3377008,3669764⟩,
  ⟨3376942,3669703⟩,
  ⟨3376876,3669642⟩,
  ⟨3376810,3669582⟩,
  ⟨3376743,3669521⟩,
  ⟨3376677,3669461⟩,
  ⟨3376611,3669400⟩,
  ⟨3376545,3669339⟩,
  ⟨3376479,3669279⟩,
  ⟨3376413,3669218⟩,
  ⟨3376347,3669157⟩,
  ⟨3376281,3669097⟩,
  ⟨3376215,3669036⟩,
  ⟨3376148,3668976⟩,
  ⟨3376082,3668915⟩,
  ⟨3376016,3668855⟩,
  ⟨3375950,3668794⟩,
  ⟨3375884,3668733⟩,
  ⟨3375818,3668673⟩
]

theorem screenA106600Block08416_08448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08416 screenA106600Boundary08448 screenA106600Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8416 screenA106600Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08448_08480 : List CellEndpoint := [
  ⟨3375752,3668612⟩,
  ⟨3375686,3668552⟩,
  ⟨3375620,3668491⟩,
  ⟨3375554,3668431⟩,
  ⟨3375488,3668370⟩,
  ⟨3375422,3668310⟩,
  ⟨3375356,3668249⟩,
  ⟨3375290,3668189⟩,
  ⟨3375224,3668128⟩,
  ⟨3375158,3668068⟩,
  ⟨3375092,3668007⟩,
  ⟨3375026,3667947⟩,
  ⟨3374960,3667886⟩,
  ⟨3374894,3667826⟩,
  ⟨3374828,3667766⟩,
  ⟨3374762,3667705⟩,
  ⟨3374696,3667645⟩,
  ⟨3374630,3667584⟩,
  ⟨3374564,3667524⟩,
  ⟨3374498,3667463⟩,
  ⟨3374433,3667403⟩,
  ⟨3374367,3667343⟩,
  ⟨3374301,3667282⟩,
  ⟨3374235,3667222⟩,
  ⟨3374169,3667161⟩,
  ⟨3374103,3667101⟩,
  ⟨3374037,3667041⟩,
  ⟨3373971,3666980⟩,
  ⟨3373905,3666920⟩,
  ⟨3373840,3666859⟩,
  ⟨3373774,3666799⟩,
  ⟨3373708,3666739⟩
]

theorem screenA106600Block08448_08480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08448 screenA106600Boundary08480 screenA106600Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8448 screenA106600Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08480_08512 : List CellEndpoint := [
  ⟨3373642,3666678⟩,
  ⟨3373576,3666618⟩,
  ⟨3373510,3666558⟩,
  ⟨3373444,3666497⟩,
  ⟨3373379,3666437⟩,
  ⟨3373313,3666377⟩,
  ⟨3373247,3666317⟩,
  ⟨3373181,3666256⟩,
  ⟨3373115,3666196⟩,
  ⟨3373050,3666136⟩,
  ⟨3372984,3666075⟩,
  ⟨3372918,3666015⟩,
  ⟨3372852,3665955⟩,
  ⟨3372786,3665895⟩,
  ⟨3372721,3665834⟩,
  ⟨3372655,3665774⟩,
  ⟨3372589,3665714⟩,
  ⟨3372523,3665654⟩,
  ⟨3372458,3665593⟩,
  ⟨3372392,3665533⟩,
  ⟨3372326,3665473⟩,
  ⟨3372260,3665413⟩,
  ⟨3372195,3665353⟩,
  ⟨3372129,3665292⟩,
  ⟨3372063,3665232⟩,
  ⟨3371998,3665172⟩,
  ⟨3371932,3665112⟩,
  ⟨3371866,3665052⟩,
  ⟨3371801,3664991⟩,
  ⟨3371735,3664931⟩,
  ⟨3371669,3664871⟩,
  ⟨3371604,3664811⟩
]

theorem screenA106600Block08480_08512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08480 screenA106600Boundary08512 screenA106600Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8480 screenA106600Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08512_08544 : List CellEndpoint := [
  ⟨3371538,3664751⟩,
  ⟨3371472,3664691⟩,
  ⟨3371407,3664631⟩,
  ⟨3371341,3664570⟩,
  ⟨3371275,3664510⟩,
  ⟨3371210,3664450⟩,
  ⟨3371144,3664390⟩,
  ⟨3371078,3664330⟩,
  ⟨3371013,3664270⟩,
  ⟨3370947,3664210⟩,
  ⟨3370882,3664150⟩,
  ⟨3370816,3664090⟩,
  ⟨3370751,3664030⟩,
  ⟨3370685,3663970⟩,
  ⟨3370619,3663910⟩,
  ⟨3370554,3663849⟩,
  ⟨3370488,3663789⟩,
  ⟨3370423,3663729⟩,
  ⟨3370357,3663669⟩,
  ⟨3370292,3663609⟩,
  ⟨3370226,3663549⟩,
  ⟨3370161,3663489⟩,
  ⟨3370095,3663429⟩,
  ⟨3370030,3663369⟩,
  ⟨3369964,3663309⟩,
  ⟨3369899,3663249⟩,
  ⟨3369833,3663189⟩,
  ⟨3369768,3663129⟩,
  ⟨3369702,3663069⟩,
  ⟨3369637,3663009⟩,
  ⟨3369571,3662950⟩,
  ⟨3369506,3662890⟩
]

theorem screenA106600Block08512_08544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08512 screenA106600Boundary08544 screenA106600Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8512 screenA106600Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08544_08576 : List CellEndpoint := [
  ⟨3369440,3662830⟩,
  ⟨3369375,3662770⟩,
  ⟨3369309,3662710⟩,
  ⟨3369244,3662650⟩,
  ⟨3369179,3662590⟩,
  ⟨3369113,3662530⟩,
  ⟨3369048,3662470⟩,
  ⟨3368982,3662410⟩,
  ⟨3368917,3662350⟩,
  ⟨3368852,3662290⟩,
  ⟨3368786,3662231⟩,
  ⟨3368721,3662171⟩,
  ⟨3368655,3662111⟩,
  ⟨3368590,3662051⟩,
  ⟨3368525,3661991⟩,
  ⟨3368459,3661931⟩,
  ⟨3368394,3661871⟩,
  ⟨3368329,3661812⟩,
  ⟨3368263,3661752⟩,
  ⟨3368198,3661692⟩,
  ⟨3368133,3661632⟩,
  ⟨3368067,3661572⟩,
  ⟨3368002,3661512⟩,
  ⟨3367937,3661453⟩,
  ⟨3367871,3661393⟩,
  ⟨3367806,3661333⟩,
  ⟨3367741,3661273⟩,
  ⟨3367676,3661213⟩,
  ⟨3367610,3661154⟩,
  ⟨3367545,3661094⟩,
  ⟨3367480,3661034⟩,
  ⟨3367414,3660974⟩
]

theorem screenA106600Block08544_08576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08544 screenA106600Boundary08576 screenA106600Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8544 screenA106600Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08576_08608 : List CellEndpoint := [
  ⟨3367349,3660915⟩,
  ⟨3367284,3660855⟩,
  ⟨3367219,3660795⟩,
  ⟨3367153,3660735⟩,
  ⟨3367088,3660676⟩,
  ⟨3367023,3660616⟩,
  ⟨3366958,3660556⟩,
  ⟨3366892,3660497⟩,
  ⟨3366827,3660437⟩,
  ⟨3366762,3660377⟩,
  ⟨3366697,3660318⟩,
  ⟨3366632,3660258⟩,
  ⟨3366566,3660198⟩,
  ⟨3366501,3660138⟩,
  ⟨3366436,3660079⟩,
  ⟨3366371,3660019⟩,
  ⟨3366306,3659960⟩,
  ⟨3366241,3659900⟩,
  ⟨3366175,3659840⟩,
  ⟨3366110,3659781⟩,
  ⟨3366045,3659721⟩,
  ⟨3365980,3659661⟩,
  ⟨3365915,3659602⟩,
  ⟨3365850,3659542⟩,
  ⟨3365785,3659483⟩,
  ⟨3365720,3659423⟩,
  ⟨3365654,3659363⟩,
  ⟨3365589,3659304⟩,
  ⟨3365524,3659244⟩,
  ⟨3365459,3659185⟩,
  ⟨3365394,3659125⟩,
  ⟨3365329,3659066⟩
]

theorem screenA106600Block08576_08608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08576 screenA106600Boundary08608 screenA106600Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8576 screenA106600Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08608_08640 : List CellEndpoint := [
  ⟨3365264,3659006⟩,
  ⟨3365199,3658946⟩,
  ⟨3365134,3658887⟩,
  ⟨3365069,3658827⟩,
  ⟨3365004,3658768⟩,
  ⟨3364939,3658708⟩,
  ⟨3364874,3658649⟩,
  ⟨3364809,3658589⟩,
  ⟨3364744,3658530⟩,
  ⟨3364679,3658470⟩,
  ⟨3364614,3658411⟩,
  ⟨3364549,3658351⟩,
  ⟨3364484,3658292⟩,
  ⟨3364419,3658232⟩,
  ⟨3364354,3658173⟩,
  ⟨3364289,3658113⟩,
  ⟨3364224,3658054⟩,
  ⟨3364159,3657994⟩,
  ⟨3364094,3657935⟩,
  ⟨3364029,3657876⟩,
  ⟨3363964,3657816⟩,
  ⟨3363899,3657757⟩,
  ⟨3363834,3657697⟩,
  ⟨3363769,3657638⟩,
  ⟨3363704,3657578⟩,
  ⟨3363639,3657519⟩,
  ⟨3363574,3657460⟩,
  ⟨3363509,3657400⟩,
  ⟨3363445,3657341⟩,
  ⟨3363380,3657282⟩,
  ⟨3363315,3657222⟩,
  ⟨3363250,3657163⟩
]

theorem screenA106600Block08608_08640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08608 screenA106600Boundary08640 screenA106600Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8608 screenA106600Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08640_08672 : List CellEndpoint := [
  ⟨3363185,3657103⟩,
  ⟨3363120,3657044⟩,
  ⟨3363055,3656985⟩,
  ⟨3362990,3656925⟩,
  ⟨3362926,3656866⟩,
  ⟨3362861,3656807⟩,
  ⟨3362796,3656747⟩,
  ⟨3362731,3656688⟩,
  ⟨3362666,3656629⟩,
  ⟨3362601,3656569⟩,
  ⟨3362537,3656510⟩,
  ⟨3362472,3656451⟩,
  ⟨3362407,3656392⟩,
  ⟨3362342,3656332⟩,
  ⟨3362278,3656273⟩,
  ⟨3362213,3656214⟩,
  ⟨3362148,3656155⟩,
  ⟨3362083,3656095⟩,
  ⟨3362018,3656036⟩,
  ⟨3361954,3655977⟩,
  ⟨3361889,3655918⟩,
  ⟨3361824,3655858⟩,
  ⟨3361759,3655799⟩,
  ⟨3361695,3655740⟩,
  ⟨3361630,3655681⟩,
  ⟨3361565,3655621⟩,
  ⟨3361501,3655562⟩,
  ⟨3361436,3655503⟩,
  ⟨3361371,3655444⟩,
  ⟨3361307,3655385⟩,
  ⟨3361242,3655325⟩,
  ⟨3361177,3655266⟩
]

theorem screenA106600Block08640_08672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08640 screenA106600Boundary08672 screenA106600Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8640 screenA106600Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08672_08704 : List CellEndpoint := [
  ⟨3361112,3655207⟩,
  ⟨3361048,3655148⟩,
  ⟨3360983,3655089⟩,
  ⟨3360918,3655030⟩,
  ⟨3360854,3654970⟩,
  ⟨3360789,3654911⟩,
  ⟨3360725,3654852⟩,
  ⟨3360660,3654793⟩,
  ⟨3360595,3654734⟩,
  ⟨3360531,3654675⟩,
  ⟨3360466,3654616⟩,
  ⟨3360401,3654557⟩,
  ⟨3360337,3654498⟩,
  ⟨3360272,3654438⟩,
  ⟨3360208,3654379⟩,
  ⟨3360143,3654320⟩,
  ⟨3360078,3654261⟩,
  ⟨3360014,3654202⟩,
  ⟨3359949,3654143⟩,
  ⟨3359885,3654084⟩,
  ⟨3359820,3654025⟩,
  ⟨3359755,3653966⟩,
  ⟨3359691,3653907⟩,
  ⟨3359626,3653848⟩,
  ⟨3359562,3653789⟩,
  ⟨3359497,3653730⟩,
  ⟨3359433,3653671⟩,
  ⟨3359368,3653612⟩,
  ⟨3359304,3653553⟩,
  ⟨3359239,3653494⟩,
  ⟨3359175,3653435⟩,
  ⟨3359110,3653376⟩
]

theorem screenA106600Block08672_08704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08672 screenA106600Boundary08704 screenA106600Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8672 screenA106600Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08192_08256 : List CellEndpoint := screenA106600Rows08192_08224++screenA106600Rows08224_08256
theorem screenA106600Block08192_08256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary08256 screenA106600Rows08192_08256 :=
  screenA106600Block08192_08224.append screenA106600Block08224_08256

def screenA106600Rows08256_08320 : List CellEndpoint := screenA106600Rows08256_08288++screenA106600Rows08288_08320
theorem screenA106600Block08256_08320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08256 screenA106600Boundary08320 screenA106600Rows08256_08320 :=
  screenA106600Block08256_08288.append screenA106600Block08288_08320

def screenA106600Rows08192_08320 : List CellEndpoint := screenA106600Rows08192_08256++screenA106600Rows08256_08320
theorem screenA106600Block08192_08320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary08320 screenA106600Rows08192_08320 :=
  screenA106600Block08192_08256.append screenA106600Block08256_08320

def screenA106600Rows08320_08384 : List CellEndpoint := screenA106600Rows08320_08352++screenA106600Rows08352_08384
theorem screenA106600Block08320_08384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08320 screenA106600Boundary08384 screenA106600Rows08320_08384 :=
  screenA106600Block08320_08352.append screenA106600Block08352_08384

def screenA106600Rows08384_08448 : List CellEndpoint := screenA106600Rows08384_08416++screenA106600Rows08416_08448
theorem screenA106600Block08384_08448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08384 screenA106600Boundary08448 screenA106600Rows08384_08448 :=
  screenA106600Block08384_08416.append screenA106600Block08416_08448

def screenA106600Rows08320_08448 : List CellEndpoint := screenA106600Rows08320_08384++screenA106600Rows08384_08448
theorem screenA106600Block08320_08448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08320 screenA106600Boundary08448 screenA106600Rows08320_08448 :=
  screenA106600Block08320_08384.append screenA106600Block08384_08448

def screenA106600Rows08192_08448 : List CellEndpoint := screenA106600Rows08192_08320++screenA106600Rows08320_08448
theorem screenA106600Block08192_08448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary08448 screenA106600Rows08192_08448 :=
  screenA106600Block08192_08320.append screenA106600Block08320_08448

def screenA106600Rows08448_08512 : List CellEndpoint := screenA106600Rows08448_08480++screenA106600Rows08480_08512
theorem screenA106600Block08448_08512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08448 screenA106600Boundary08512 screenA106600Rows08448_08512 :=
  screenA106600Block08448_08480.append screenA106600Block08480_08512

def screenA106600Rows08512_08576 : List CellEndpoint := screenA106600Rows08512_08544++screenA106600Rows08544_08576
theorem screenA106600Block08512_08576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08512 screenA106600Boundary08576 screenA106600Rows08512_08576 :=
  screenA106600Block08512_08544.append screenA106600Block08544_08576

def screenA106600Rows08448_08576 : List CellEndpoint := screenA106600Rows08448_08512++screenA106600Rows08512_08576
theorem screenA106600Block08448_08576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08448 screenA106600Boundary08576 screenA106600Rows08448_08576 :=
  screenA106600Block08448_08512.append screenA106600Block08512_08576

def screenA106600Rows08576_08640 : List CellEndpoint := screenA106600Rows08576_08608++screenA106600Rows08608_08640
theorem screenA106600Block08576_08640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08576 screenA106600Boundary08640 screenA106600Rows08576_08640 :=
  screenA106600Block08576_08608.append screenA106600Block08608_08640

def screenA106600Rows08640_08704 : List CellEndpoint := screenA106600Rows08640_08672++screenA106600Rows08672_08704
theorem screenA106600Block08640_08704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08640 screenA106600Boundary08704 screenA106600Rows08640_08704 :=
  screenA106600Block08640_08672.append screenA106600Block08672_08704

def screenA106600Rows08576_08704 : List CellEndpoint := screenA106600Rows08576_08640++screenA106600Rows08640_08704
theorem screenA106600Block08576_08704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08576 screenA106600Boundary08704 screenA106600Rows08576_08704 :=
  screenA106600Block08576_08640.append screenA106600Block08640_08704

def screenA106600Rows08448_08704 : List CellEndpoint := screenA106600Rows08448_08576++screenA106600Rows08576_08704
theorem screenA106600Block08448_08704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08448 screenA106600Boundary08704 screenA106600Rows08448_08704 :=
  screenA106600Block08448_08576.append screenA106600Block08576_08704

def screenA106600Rows08192_08704 : List CellEndpoint := screenA106600Rows08192_08448++screenA106600Rows08448_08704
theorem screenA106600Block08192_08704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary08704 screenA106600Rows08192_08704 :=
  screenA106600Block08192_08448.append screenA106600Block08448_08704

end V8.RealModel.ScreenGrid
