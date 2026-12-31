import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows13824_13856 : List CellEndpoint := [
  ⟨3189966,3505046⟩,
  ⟨3189921,3505008⟩,
  ⟨3189877,3504969⟩,
  ⟨3189833,3504931⟩,
  ⟨3189789,3504892⟩,
  ⟨3189745,3504854⟩,
  ⟨3189701,3504815⟩,
  ⟨3189657,3504777⟩,
  ⟨3189613,3504738⟩,
  ⟨3189569,3504700⟩,
  ⟨3189525,3504661⟩,
  ⟨3189480,3504623⟩,
  ⟨3189436,3504584⟩,
  ⟨3189392,3504546⟩,
  ⟨3189348,3504507⟩,
  ⟨3189304,3504469⟩,
  ⟨3189260,3504430⟩,
  ⟨3189216,3504392⟩,
  ⟨3189172,3504353⟩,
  ⟨3189128,3504315⟩,
  ⟨3189084,3504276⟩,
  ⟨3189040,3504238⟩,
  ⟨3188996,3504199⟩,
  ⟨3188952,3504161⟩,
  ⟨3188907,3504122⟩,
  ⟨3188863,3504084⟩,
  ⟨3188819,3504045⟩,
  ⟨3188775,3504007⟩,
  ⟨3188731,3503969⟩,
  ⟨3188687,3503930⟩,
  ⟨3188643,3503892⟩,
  ⟨3188599,3503853⟩
]

theorem screenA148300Block13824_13856 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13824 screenA148300Boundary13856 screenA148300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13824 screenA148300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13856_13888 : List CellEndpoint := [
  ⟨3188555,3503815⟩,
  ⟨3188511,3503776⟩,
  ⟨3188467,3503738⟩,
  ⟨3188423,3503700⟩,
  ⟨3188379,3503661⟩,
  ⟨3188335,3503623⟩,
  ⟨3188291,3503584⟩,
  ⟨3188247,3503546⟩,
  ⟨3188203,3503507⟩,
  ⟨3188159,3503469⟩,
  ⟨3188115,3503431⟩,
  ⟨3188071,3503392⟩,
  ⟨3188027,3503354⟩,
  ⟨3187983,3503315⟩,
  ⟨3187939,3503277⟩,
  ⟨3187895,3503238⟩,
  ⟨3187851,3503200⟩,
  ⟨3187807,3503162⟩,
  ⟨3187763,3503123⟩,
  ⟨3187719,3503085⟩,
  ⟨3187675,3503046⟩,
  ⟨3187631,3503008⟩,
  ⟨3187587,3502970⟩,
  ⟨3187543,3502931⟩,
  ⟨3187499,3502893⟩,
  ⟨3187455,3502855⟩,
  ⟨3187411,3502816⟩,
  ⟨3187367,3502778⟩,
  ⟨3187323,3502739⟩,
  ⟨3187279,3502701⟩,
  ⟨3187235,3502663⟩,
  ⟨3187191,3502624⟩
]

theorem screenA148300Block13856_13888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13856 screenA148300Boundary13888 screenA148300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13856 screenA148300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13888_13920 : List CellEndpoint := [
  ⟨3187147,3502586⟩,
  ⟨3187103,3502548⟩,
  ⟨3187059,3502509⟩,
  ⟨3187015,3502471⟩,
  ⟨3186971,3502433⟩,
  ⟨3186927,3502394⟩,
  ⟨3186883,3502356⟩,
  ⟨3186839,3502317⟩,
  ⟨3186795,3502279⟩,
  ⟨3186751,3502241⟩,
  ⟨3186707,3502202⟩,
  ⟨3186663,3502164⟩,
  ⟨3186619,3502126⟩,
  ⟨3186575,3502087⟩,
  ⟨3186531,3502049⟩,
  ⟨3186488,3502011⟩,
  ⟨3186444,3501972⟩,
  ⟨3186400,3501934⟩,
  ⟨3186356,3501896⟩,
  ⟨3186312,3501857⟩,
  ⟨3186268,3501819⟩,
  ⟨3186224,3501781⟩,
  ⟨3186180,3501743⟩,
  ⟨3186136,3501704⟩,
  ⟨3186092,3501666⟩,
  ⟨3186048,3501628⟩,
  ⟨3186004,3501589⟩,
  ⟨3185960,3501551⟩,
  ⟨3185917,3501513⟩,
  ⟨3185873,3501474⟩,
  ⟨3185829,3501436⟩,
  ⟨3185785,3501398⟩
]

theorem screenA148300Block13888_13920 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13888 screenA148300Boundary13920 screenA148300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13888 screenA148300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13920_13952 : List CellEndpoint := [
  ⟨3185741,3501360⟩,
  ⟨3185697,3501321⟩,
  ⟨3185653,3501283⟩,
  ⟨3185609,3501245⟩,
  ⟨3185565,3501206⟩,
  ⟨3185521,3501168⟩,
  ⟨3185478,3501130⟩,
  ⟨3185434,3501092⟩,
  ⟨3185390,3501053⟩,
  ⟨3185346,3501015⟩,
  ⟨3185302,3500977⟩,
  ⟨3185258,3500939⟩,
  ⟨3185214,3500900⟩,
  ⟨3185170,3500862⟩,
  ⟨3185127,3500824⟩,
  ⟨3185083,3500786⟩,
  ⟨3185039,3500747⟩,
  ⟨3184995,3500709⟩,
  ⟨3184951,3500671⟩,
  ⟨3184907,3500633⟩,
  ⟨3184863,3500594⟩,
  ⟨3184820,3500556⟩,
  ⟨3184776,3500518⟩,
  ⟨3184732,3500480⟩,
  ⟨3184688,3500441⟩,
  ⟨3184644,3500403⟩,
  ⟨3184600,3500365⟩,
  ⟨3184557,3500327⟩,
  ⟨3184513,3500288⟩,
  ⟨3184469,3500250⟩,
  ⟨3184425,3500212⟩,
  ⟨3184381,3500174⟩
]

theorem screenA148300Block13920_13952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13920 screenA148300Boundary13952 screenA148300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13920 screenA148300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13952_13984 : List CellEndpoint := [
  ⟨3184337,3500136⟩,
  ⟨3184294,3500097⟩,
  ⟨3184250,3500059⟩,
  ⟨3184206,3500021⟩,
  ⟨3184162,3499983⟩,
  ⟨3184118,3499945⟩,
  ⟨3184075,3499906⟩,
  ⟨3184031,3499868⟩,
  ⟨3183987,3499830⟩,
  ⟨3183943,3499792⟩,
  ⟨3183899,3499754⟩,
  ⟨3183856,3499715⟩,
  ⟨3183812,3499677⟩,
  ⟨3183768,3499639⟩,
  ⟨3183724,3499601⟩,
  ⟨3183680,3499563⟩,
  ⟨3183637,3499525⟩,
  ⟨3183593,3499486⟩,
  ⟨3183549,3499448⟩,
  ⟨3183505,3499410⟩,
  ⟨3183462,3499372⟩,
  ⟨3183418,3499334⟩,
  ⟨3183374,3499296⟩,
  ⟨3183330,3499257⟩,
  ⟨3183286,3499219⟩,
  ⟨3183243,3499181⟩,
  ⟨3183199,3499143⟩,
  ⟨3183155,3499105⟩,
  ⟨3183111,3499067⟩,
  ⟨3183068,3499028⟩,
  ⟨3183024,3498990⟩,
  ⟨3182980,3498952⟩
]

theorem screenA148300Block13952_13984 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13952 screenA148300Boundary13984 screenA148300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13952 screenA148300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13984_14016 : List CellEndpoint := [
  ⟨3182936,3498914⟩,
  ⟨3182893,3498876⟩,
  ⟨3182849,3498838⟩,
  ⟨3182805,3498800⟩,
  ⟨3182761,3498762⟩,
  ⟨3182718,3498723⟩,
  ⟨3182674,3498685⟩,
  ⟨3182630,3498647⟩,
  ⟨3182586,3498609⟩,
  ⟨3182543,3498571⟩,
  ⟨3182499,3498533⟩,
  ⟨3182455,3498495⟩,
  ⟨3182412,3498457⟩,
  ⟨3182368,3498419⟩,
  ⟨3182324,3498380⟩,
  ⟨3182280,3498342⟩,
  ⟨3182237,3498304⟩,
  ⟨3182193,3498266⟩,
  ⟨3182149,3498228⟩,
  ⟨3182106,3498190⟩,
  ⟨3182062,3498152⟩,
  ⟨3182018,3498114⟩,
  ⟨3181974,3498076⟩,
  ⟨3181931,3498038⟩,
  ⟨3181887,3497999⟩,
  ⟨3181843,3497961⟩,
  ⟨3181800,3497923⟩,
  ⟨3181756,3497885⟩,
  ⟨3181712,3497847⟩,
  ⟨3181669,3497809⟩,
  ⟨3181625,3497771⟩,
  ⟨3181581,3497733⟩
]

theorem screenA148300Block13984_14016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13984 screenA148300Boundary14016 screenA148300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13984 screenA148300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14016_14048 : List CellEndpoint := [
  ⟨3181538,3497695⟩,
  ⟨3181494,3497657⟩,
  ⟨3181450,3497619⟩,
  ⟨3181407,3497581⟩,
  ⟨3181363,3497543⟩,
  ⟨3181319,3497505⟩,
  ⟨3181276,3497467⟩,
  ⟨3181232,3497429⟩,
  ⟨3181188,3497391⟩,
  ⟨3181145,3497353⟩,
  ⟨3181101,3497314⟩,
  ⟨3181057,3497276⟩,
  ⟨3181014,3497238⟩,
  ⟨3180970,3497200⟩,
  ⟨3180926,3497162⟩,
  ⟨3180883,3497124⟩,
  ⟨3180839,3497086⟩,
  ⟨3180795,3497048⟩,
  ⟨3180752,3497010⟩,
  ⟨3180708,3496972⟩,
  ⟨3180665,3496934⟩,
  ⟨3180621,3496896⟩,
  ⟨3180577,3496858⟩,
  ⟨3180534,3496820⟩,
  ⟨3180490,3496782⟩,
  ⟨3180446,3496744⟩,
  ⟨3180403,3496706⟩,
  ⟨3180359,3496668⟩,
  ⟨3180316,3496630⟩,
  ⟨3180272,3496592⟩,
  ⟨3180228,3496554⟩,
  ⟨3180185,3496516⟩
]

theorem screenA148300Block14016_14048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14016 screenA148300Boundary14048 screenA148300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14016 screenA148300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14048_14080 : List CellEndpoint := [
  ⟨3180141,3496478⟩,
  ⟨3180098,3496440⟩,
  ⟨3180054,3496402⟩,
  ⟨3180010,3496364⟩,
  ⟨3179967,3496326⟩,
  ⟨3179923,3496288⟩,
  ⟨3179880,3496250⟩,
  ⟨3179836,3496212⟩,
  ⟨3179792,3496174⟩,
  ⟨3179749,3496136⟩,
  ⟨3179705,3496099⟩,
  ⟨3179662,3496061⟩,
  ⟨3179618,3496023⟩,
  ⟨3179574,3495985⟩,
  ⟨3179531,3495947⟩,
  ⟨3179487,3495909⟩,
  ⟨3179444,3495871⟩,
  ⟨3179400,3495833⟩,
  ⟨3179357,3495795⟩,
  ⟨3179313,3495757⟩,
  ⟨3179269,3495719⟩,
  ⟨3179226,3495681⟩,
  ⟨3179182,3495643⟩,
  ⟨3179139,3495605⟩,
  ⟨3179095,3495567⟩,
  ⟨3179052,3495529⟩,
  ⟨3179008,3495491⟩,
  ⟨3178965,3495454⟩,
  ⟨3178921,3495416⟩,
  ⟨3178878,3495378⟩,
  ⟨3178834,3495340⟩,
  ⟨3178790,3495302⟩
]

theorem screenA148300Block14048_14080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14048 screenA148300Boundary14080 screenA148300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14048 screenA148300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14080_14112 : List CellEndpoint := [
  ⟨3178747,3495264⟩,
  ⟨3178703,3495226⟩,
  ⟨3178660,3495188⟩,
  ⟨3178616,3495150⟩,
  ⟨3178573,3495112⟩,
  ⟨3178529,3495074⟩,
  ⟨3178486,3495037⟩,
  ⟨3178442,3494999⟩,
  ⟨3178399,3494961⟩,
  ⟨3178355,3494923⟩,
  ⟨3178312,3494885⟩,
  ⟨3178268,3494847⟩,
  ⟨3178225,3494809⟩,
  ⟨3178181,3494771⟩,
  ⟨3178138,3494733⟩,
  ⟨3178094,3494696⟩,
  ⟨3178051,3494658⟩,
  ⟨3178007,3494620⟩,
  ⟨3177964,3494582⟩,
  ⟨3177920,3494544⟩,
  ⟨3177877,3494506⟩,
  ⟨3177833,3494468⟩,
  ⟨3177790,3494430⟩,
  ⟨3177746,3494393⟩,
  ⟨3177703,3494355⟩,
  ⟨3177659,3494317⟩,
  ⟨3177616,3494279⟩,
  ⟨3177572,3494241⟩,
  ⟨3177529,3494203⟩,
  ⟨3177485,3494166⟩,
  ⟨3177442,3494128⟩,
  ⟨3177399,3494090⟩
]

theorem screenA148300Block14080_14112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14080 screenA148300Boundary14112 screenA148300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14080 screenA148300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14112_14144 : List CellEndpoint := [
  ⟨3177355,3494052⟩,
  ⟨3177312,3494014⟩,
  ⟨3177268,3493976⟩,
  ⟨3177225,3493939⟩,
  ⟨3177181,3493901⟩,
  ⟨3177138,3493863⟩,
  ⟨3177094,3493825⟩,
  ⟨3177051,3493787⟩,
  ⟨3177007,3493749⟩,
  ⟨3176964,3493712⟩,
  ⟨3176921,3493674⟩,
  ⟨3176877,3493636⟩,
  ⟨3176834,3493598⟩,
  ⟨3176790,3493560⟩,
  ⟨3176747,3493523⟩,
  ⟨3176703,3493485⟩,
  ⟨3176660,3493447⟩,
  ⟨3176617,3493409⟩,
  ⟨3176573,3493371⟩,
  ⟨3176530,3493334⟩,
  ⟨3176486,3493296⟩,
  ⟨3176443,3493258⟩,
  ⟨3176399,3493220⟩,
  ⟨3176356,3493182⟩,
  ⟨3176313,3493145⟩,
  ⟨3176269,3493107⟩,
  ⟨3176226,3493069⟩,
  ⟨3176182,3493031⟩,
  ⟨3176139,3492994⟩,
  ⟨3176096,3492956⟩,
  ⟨3176052,3492918⟩,
  ⟨3176009,3492880⟩
]

theorem screenA148300Block14112_14144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14112 screenA148300Boundary14144 screenA148300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14112 screenA148300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14144_14176 : List CellEndpoint := [
  ⟨3175965,3492842⟩,
  ⟨3175922,3492805⟩,
  ⟨3175879,3492767⟩,
  ⟨3175835,3492729⟩,
  ⟨3175792,3492691⟩,
  ⟨3175749,3492654⟩,
  ⟨3175705,3492616⟩,
  ⟨3175662,3492578⟩,
  ⟨3175618,3492540⟩,
  ⟨3175575,3492503⟩,
  ⟨3175532,3492465⟩,
  ⟨3175488,3492427⟩,
  ⟨3175445,3492389⟩,
  ⟨3175402,3492352⟩,
  ⟨3175358,3492314⟩,
  ⟨3175315,3492276⟩,
  ⟨3175272,3492239⟩,
  ⟨3175228,3492201⟩,
  ⟨3175185,3492163⟩,
  ⟨3175141,3492125⟩,
  ⟨3175098,3492088⟩,
  ⟨3175055,3492050⟩,
  ⟨3175011,3492012⟩,
  ⟨3174968,3491975⟩,
  ⟨3174925,3491937⟩,
  ⟨3174881,3491899⟩,
  ⟨3174838,3491861⟩,
  ⟨3174795,3491824⟩,
  ⟨3174751,3491786⟩,
  ⟨3174708,3491748⟩,
  ⟨3174665,3491711⟩,
  ⟨3174622,3491673⟩
]

theorem screenA148300Block14144_14176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14144 screenA148300Boundary14176 screenA148300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14144 screenA148300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14176_14208 : List CellEndpoint := [
  ⟨3174578,3491635⟩,
  ⟨3174535,3491598⟩,
  ⟨3174492,3491560⟩,
  ⟨3174448,3491522⟩,
  ⟨3174405,3491485⟩,
  ⟨3174362,3491447⟩,
  ⟨3174318,3491409⟩,
  ⟨3174275,3491372⟩,
  ⟨3174232,3491334⟩,
  ⟨3174188,3491296⟩,
  ⟨3174145,3491259⟩,
  ⟨3174102,3491221⟩,
  ⟨3174059,3491183⟩,
  ⟨3174015,3491146⟩,
  ⟨3173972,3491108⟩,
  ⟨3173929,3491070⟩,
  ⟨3173885,3491033⟩,
  ⟨3173842,3490995⟩,
  ⟨3173799,3490957⟩,
  ⟨3173756,3490920⟩,
  ⟨3173712,3490882⟩,
  ⟨3173669,3490844⟩,
  ⟨3173626,3490807⟩,
  ⟨3173583,3490769⟩,
  ⟨3173539,3490731⟩,
  ⟨3173496,3490694⟩,
  ⟨3173453,3490656⟩,
  ⟨3173410,3490619⟩,
  ⟨3173366,3490581⟩,
  ⟨3173323,3490543⟩,
  ⟨3173280,3490506⟩,
  ⟨3173237,3490468⟩
]

theorem screenA148300Block14176_14208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14176 screenA148300Boundary14208 screenA148300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14176 screenA148300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14208_14240 : List CellEndpoint := [
  ⟨3173193,3490430⟩,
  ⟨3173150,3490393⟩,
  ⟨3173107,3490355⟩,
  ⟨3173064,3490318⟩,
  ⟨3173020,3490280⟩,
  ⟨3172977,3490242⟩,
  ⟨3172934,3490205⟩,
  ⟨3172891,3490167⟩,
  ⟨3172847,3490130⟩,
  ⟨3172804,3490092⟩,
  ⟨3172761,3490054⟩,
  ⟨3172718,3490017⟩,
  ⟨3172675,3489979⟩,
  ⟨3172631,3489942⟩,
  ⟨3172588,3489904⟩,
  ⟨3172545,3489866⟩,
  ⟨3172502,3489829⟩,
  ⟨3172458,3489791⟩,
  ⟨3172415,3489754⟩,
  ⟨3172372,3489716⟩,
  ⟨3172329,3489679⟩,
  ⟨3172286,3489641⟩,
  ⟨3172242,3489603⟩,
  ⟨3172199,3489566⟩,
  ⟨3172156,3489528⟩,
  ⟨3172113,3489491⟩,
  ⟨3172070,3489453⟩,
  ⟨3172026,3489416⟩,
  ⟨3171983,3489378⟩,
  ⟨3171940,3489341⟩,
  ⟨3171897,3489303⟩,
  ⟨3171854,3489266⟩
]

theorem screenA148300Block14208_14240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14208 screenA148300Boundary14240 screenA148300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14208 screenA148300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14240_14272 : List CellEndpoint := [
  ⟨3171810,3489228⟩,
  ⟨3171767,3489190⟩,
  ⟨3171724,3489153⟩,
  ⟨3171681,3489115⟩,
  ⟨3171638,3489078⟩,
  ⟨3171595,3489040⟩,
  ⟨3171551,3489003⟩,
  ⟨3171508,3488965⟩,
  ⟨3171465,3488928⟩,
  ⟨3171422,3488890⟩,
  ⟨3171379,3488853⟩,
  ⟨3171336,3488815⟩,
  ⟨3171292,3488778⟩,
  ⟨3171249,3488740⟩,
  ⟨3171206,3488703⟩,
  ⟨3171163,3488665⟩,
  ⟨3171120,3488628⟩,
  ⟨3171077,3488590⟩,
  ⟨3171034,3488553⟩,
  ⟨3170990,3488515⟩,
  ⟨3170947,3488478⟩,
  ⟨3170904,3488440⟩,
  ⟨3170861,3488403⟩,
  ⟨3170818,3488365⟩,
  ⟨3170775,3488328⟩,
  ⟨3170732,3488290⟩,
  ⟨3170689,3488253⟩,
  ⟨3170645,3488215⟩,
  ⟨3170602,3488178⟩,
  ⟨3170559,3488140⟩,
  ⟨3170516,3488103⟩,
  ⟨3170473,3488065⟩
]

theorem screenA148300Block14240_14272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14240 screenA148300Boundary14272 screenA148300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14240 screenA148300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14272_14304 : List CellEndpoint := [
  ⟨3170430,3488028⟩,
  ⟨3170387,3487990⟩,
  ⟨3170344,3487953⟩,
  ⟨3170301,3487915⟩,
  ⟨3170257,3487878⟩,
  ⟨3170214,3487841⟩,
  ⟨3170171,3487803⟩,
  ⟨3170128,3487766⟩,
  ⟨3170085,3487728⟩,
  ⟨3170042,3487691⟩,
  ⟨3169999,3487653⟩,
  ⟨3169956,3487616⟩,
  ⟨3169913,3487578⟩,
  ⟨3169870,3487541⟩,
  ⟨3169827,3487503⟩,
  ⟨3169784,3487466⟩,
  ⟨3169740,3487429⟩,
  ⟨3169697,3487391⟩,
  ⟨3169654,3487354⟩,
  ⟨3169611,3487316⟩,
  ⟨3169568,3487279⟩,
  ⟨3169525,3487241⟩,
  ⟨3169482,3487204⟩,
  ⟨3169439,3487167⟩,
  ⟨3169396,3487129⟩,
  ⟨3169353,3487092⟩,
  ⟨3169310,3487054⟩,
  ⟨3169267,3487017⟩,
  ⟨3169224,3486980⟩,
  ⟨3169181,3486942⟩,
  ⟨3169138,3486905⟩,
  ⟨3169095,3486867⟩
]

theorem screenA148300Block14272_14304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14272 screenA148300Boundary14304 screenA148300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14272 screenA148300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14304_14336 : List CellEndpoint := [
  ⟨3169052,3486830⟩,
  ⟨3169009,3486793⟩,
  ⟨3168966,3486755⟩,
  ⟨3168923,3486718⟩,
  ⟨3168880,3486680⟩,
  ⟨3168837,3486643⟩,
  ⟨3168793,3486606⟩,
  ⟨3168750,3486568⟩,
  ⟨3168707,3486531⟩,
  ⟨3168664,3486494⟩,
  ⟨3168621,3486456⟩,
  ⟨3168578,3486419⟩,
  ⟨3168535,3486381⟩,
  ⟨3168492,3486344⟩,
  ⟨3168449,3486307⟩,
  ⟨3168406,3486269⟩,
  ⟨3168363,3486232⟩,
  ⟨3168320,3486195⟩,
  ⟨3168277,3486157⟩,
  ⟨3168234,3486120⟩,
  ⟨3168191,3486083⟩,
  ⟨3168148,3486045⟩,
  ⟨3168105,3486008⟩,
  ⟨3168062,3485970⟩,
  ⟨3168020,3485933⟩,
  ⟨3167977,3485896⟩,
  ⟨3167934,3485858⟩,
  ⟨3167891,3485821⟩,
  ⟨3167848,3485784⟩,
  ⟨3167805,3485746⟩,
  ⟨3167762,3485709⟩,
  ⟨3167719,3485672⟩
]

theorem screenA148300Block14304_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14304 screenA148300Boundary14336 screenA148300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14304 screenA148300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13824_13888 : List CellEndpoint := screenA148300Rows13824_13856++screenA148300Rows13856_13888
theorem screenA148300Block13824_13888 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13824 screenA148300Boundary13888 screenA148300Rows13824_13888 :=
  screenA148300Block13824_13856.append screenA148300Block13856_13888

def screenA148300Rows13888_13952 : List CellEndpoint := screenA148300Rows13888_13920++screenA148300Rows13920_13952
theorem screenA148300Block13888_13952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13888 screenA148300Boundary13952 screenA148300Rows13888_13952 :=
  screenA148300Block13888_13920.append screenA148300Block13920_13952

def screenA148300Rows13824_13952 : List CellEndpoint := screenA148300Rows13824_13888++screenA148300Rows13888_13952
theorem screenA148300Block13824_13952 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13824 screenA148300Boundary13952 screenA148300Rows13824_13952 :=
  screenA148300Block13824_13888.append screenA148300Block13888_13952

def screenA148300Rows13952_14016 : List CellEndpoint := screenA148300Rows13952_13984++screenA148300Rows13984_14016
theorem screenA148300Block13952_14016 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13952 screenA148300Boundary14016 screenA148300Rows13952_14016 :=
  screenA148300Block13952_13984.append screenA148300Block13984_14016

def screenA148300Rows14016_14080 : List CellEndpoint := screenA148300Rows14016_14048++screenA148300Rows14048_14080
theorem screenA148300Block14016_14080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14016 screenA148300Boundary14080 screenA148300Rows14016_14080 :=
  screenA148300Block14016_14048.append screenA148300Block14048_14080

def screenA148300Rows13952_14080 : List CellEndpoint := screenA148300Rows13952_14016++screenA148300Rows14016_14080
theorem screenA148300Block13952_14080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13952 screenA148300Boundary14080 screenA148300Rows13952_14080 :=
  screenA148300Block13952_14016.append screenA148300Block14016_14080

def screenA148300Rows13824_14080 : List CellEndpoint := screenA148300Rows13824_13952++screenA148300Rows13952_14080
theorem screenA148300Block13824_14080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13824 screenA148300Boundary14080 screenA148300Rows13824_14080 :=
  screenA148300Block13824_13952.append screenA148300Block13952_14080

def screenA148300Rows14080_14144 : List CellEndpoint := screenA148300Rows14080_14112++screenA148300Rows14112_14144
theorem screenA148300Block14080_14144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14080 screenA148300Boundary14144 screenA148300Rows14080_14144 :=
  screenA148300Block14080_14112.append screenA148300Block14112_14144

def screenA148300Rows14144_14208 : List CellEndpoint := screenA148300Rows14144_14176++screenA148300Rows14176_14208
theorem screenA148300Block14144_14208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14144 screenA148300Boundary14208 screenA148300Rows14144_14208 :=
  screenA148300Block14144_14176.append screenA148300Block14176_14208

def screenA148300Rows14080_14208 : List CellEndpoint := screenA148300Rows14080_14144++screenA148300Rows14144_14208
theorem screenA148300Block14080_14208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14080 screenA148300Boundary14208 screenA148300Rows14080_14208 :=
  screenA148300Block14080_14144.append screenA148300Block14144_14208

def screenA148300Rows14208_14272 : List CellEndpoint := screenA148300Rows14208_14240++screenA148300Rows14240_14272
theorem screenA148300Block14208_14272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14208 screenA148300Boundary14272 screenA148300Rows14208_14272 :=
  screenA148300Block14208_14240.append screenA148300Block14240_14272

def screenA148300Rows14272_14336 : List CellEndpoint := screenA148300Rows14272_14304++screenA148300Rows14304_14336
theorem screenA148300Block14272_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14272 screenA148300Boundary14336 screenA148300Rows14272_14336 :=
  screenA148300Block14272_14304.append screenA148300Block14304_14336

def screenA148300Rows14208_14336 : List CellEndpoint := screenA148300Rows14208_14272++screenA148300Rows14272_14336
theorem screenA148300Block14208_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14208 screenA148300Boundary14336 screenA148300Rows14208_14336 :=
  screenA148300Block14208_14272.append screenA148300Block14272_14336

def screenA148300Rows14080_14336 : List CellEndpoint := screenA148300Rows14080_14208++screenA148300Rows14208_14336
theorem screenA148300Block14080_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14080 screenA148300Boundary14336 screenA148300Rows14080_14336 :=
  screenA148300Block14080_14208.append screenA148300Block14208_14336

def screenA148300Rows13824_14336 : List CellEndpoint := screenA148300Rows13824_14080++screenA148300Rows14080_14336
theorem screenA148300Block13824_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13824 screenA148300Boundary14336 screenA148300Rows13824_14336 :=
  screenA148300Block13824_14080.append screenA148300Block14080_14336

end V8.RealModel.ScreenGrid
