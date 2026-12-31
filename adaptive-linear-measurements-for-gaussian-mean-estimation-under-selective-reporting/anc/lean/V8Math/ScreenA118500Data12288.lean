import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows12288_12320 : List CellEndpoint := [
  ⟨3190390,3501188⟩,
  ⟨3190341,3501145⟩,
  ⟨3190292,3501101⟩,
  ⟨3190243,3501058⟩,
  ⟨3190194,3501014⟩,
  ⟨3190146,3500971⟩,
  ⟨3190097,3500928⟩,
  ⟨3190048,3500884⟩,
  ⟨3189999,3500841⟩,
  ⟨3189950,3500798⟩,
  ⟨3189902,3500754⟩,
  ⟨3189853,3500711⟩,
  ⟨3189804,3500668⟩,
  ⟨3189755,3500624⟩,
  ⟨3189706,3500581⟩,
  ⟨3189657,3500538⟩,
  ⟨3189609,3500494⟩,
  ⟨3189560,3500451⟩,
  ⟨3189511,3500408⟩,
  ⟨3189462,3500364⟩,
  ⟨3189414,3500321⟩,
  ⟨3189365,3500278⟩,
  ⟨3189316,3500234⟩,
  ⟨3189267,3500191⟩,
  ⟨3189218,3500148⟩,
  ⟨3189170,3500105⟩,
  ⟨3189121,3500061⟩,
  ⟨3189072,3500018⟩,
  ⟨3189023,3499975⟩,
  ⟨3188975,3499931⟩,
  ⟨3188926,3499888⟩,
  ⟨3188877,3499845⟩
]

theorem screenA118500Block12288_12320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary12320 screenA118500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12288 screenA118500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12320_12352 : List CellEndpoint := [
  ⟨3188828,3499802⟩,
  ⟨3188780,3499758⟩,
  ⟨3188731,3499715⟩,
  ⟨3188682,3499672⟩,
  ⟨3188633,3499628⟩,
  ⟨3188585,3499585⟩,
  ⟨3188536,3499542⟩,
  ⟨3188487,3499499⟩,
  ⟨3188438,3499455⟩,
  ⟨3188390,3499412⟩,
  ⟨3188341,3499369⟩,
  ⟨3188292,3499326⟩,
  ⟨3188243,3499282⟩,
  ⟨3188195,3499239⟩,
  ⟨3188146,3499196⟩,
  ⟨3188097,3499153⟩,
  ⟨3188049,3499110⟩,
  ⟨3188000,3499066⟩,
  ⟨3187951,3499023⟩,
  ⟨3187903,3498980⟩,
  ⟨3187854,3498937⟩,
  ⟨3187805,3498893⟩,
  ⟨3187756,3498850⟩,
  ⟨3187708,3498807⟩,
  ⟨3187659,3498764⟩,
  ⟨3187610,3498721⟩,
  ⟨3187562,3498677⟩,
  ⟨3187513,3498634⟩,
  ⟨3187464,3498591⟩,
  ⟨3187416,3498548⟩,
  ⟨3187367,3498505⟩,
  ⟨3187318,3498461⟩
]

theorem screenA118500Block12320_12352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12320 screenA118500Boundary12352 screenA118500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12320 screenA118500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12352_12384 : List CellEndpoint := [
  ⟨3187270,3498418⟩,
  ⟨3187221,3498375⟩,
  ⟨3187172,3498332⟩,
  ⟨3187124,3498289⟩,
  ⟨3187075,3498246⟩,
  ⟨3187027,3498202⟩,
  ⟨3186978,3498159⟩,
  ⟨3186929,3498116⟩,
  ⟨3186881,3498073⟩,
  ⟨3186832,3498030⟩,
  ⟨3186783,3497987⟩,
  ⟨3186735,3497943⟩,
  ⟨3186686,3497900⟩,
  ⟨3186638,3497857⟩,
  ⟨3186589,3497814⟩,
  ⟨3186540,3497771⟩,
  ⟨3186492,3497728⟩,
  ⟨3186443,3497685⟩,
  ⟨3186394,3497642⟩,
  ⟨3186346,3497598⟩,
  ⟨3186297,3497555⟩,
  ⟨3186249,3497512⟩,
  ⟨3186200,3497469⟩,
  ⟨3186152,3497426⟩,
  ⟨3186103,3497383⟩,
  ⟨3186054,3497340⟩,
  ⟨3186006,3497297⟩,
  ⟨3185957,3497254⟩,
  ⟨3185909,3497210⟩,
  ⟨3185860,3497167⟩,
  ⟨3185812,3497124⟩,
  ⟨3185763,3497081⟩
]

theorem screenA118500Block12352_12384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12352 screenA118500Boundary12384 screenA118500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12352 screenA118500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12384_12416 : List CellEndpoint := [
  ⟨3185714,3497038⟩,
  ⟨3185666,3496995⟩,
  ⟨3185617,3496952⟩,
  ⟨3185569,3496909⟩,
  ⟨3185520,3496866⟩,
  ⟨3185472,3496823⟩,
  ⟨3185423,3496780⟩,
  ⟨3185375,3496737⟩,
  ⟨3185326,3496694⟩,
  ⟨3185277,3496650⟩,
  ⟨3185229,3496607⟩,
  ⟨3185180,3496564⟩,
  ⟨3185132,3496521⟩,
  ⟨3185083,3496478⟩,
  ⟨3185035,3496435⟩,
  ⟨3184986,3496392⟩,
  ⟨3184938,3496349⟩,
  ⟨3184889,3496306⟩,
  ⟨3184841,3496263⟩,
  ⟨3184792,3496220⟩,
  ⟨3184744,3496177⟩,
  ⟨3184695,3496134⟩,
  ⟨3184647,3496091⟩,
  ⟨3184598,3496048⟩,
  ⟨3184550,3496005⟩,
  ⟨3184501,3495962⟩,
  ⟨3184453,3495919⟩,
  ⟨3184404,3495876⟩,
  ⟨3184356,3495833⟩,
  ⟨3184307,3495790⟩,
  ⟨3184259,3495747⟩,
  ⟨3184210,3495704⟩
]

theorem screenA118500Block12384_12416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12384 screenA118500Boundary12416 screenA118500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12384 screenA118500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12416_12448 : List CellEndpoint := [
  ⟨3184162,3495661⟩,
  ⟨3184113,3495618⟩,
  ⟨3184065,3495575⟩,
  ⟨3184017,3495532⟩,
  ⟨3183968,3495489⟩,
  ⟨3183920,3495446⟩,
  ⟨3183871,3495403⟩,
  ⟨3183823,3495360⟩,
  ⟨3183774,3495317⟩,
  ⟨3183726,3495274⟩,
  ⟨3183677,3495231⟩,
  ⟨3183629,3495188⟩,
  ⟨3183580,3495145⟩,
  ⟨3183532,3495102⟩,
  ⟨3183484,3495059⟩,
  ⟨3183435,3495017⟩,
  ⟨3183387,3494974⟩,
  ⟨3183338,3494931⟩,
  ⟨3183290,3494888⟩,
  ⟨3183241,3494845⟩,
  ⟨3183193,3494802⟩,
  ⟨3183145,3494759⟩,
  ⟨3183096,3494716⟩,
  ⟨3183048,3494673⟩,
  ⟨3182999,3494630⟩,
  ⟨3182951,3494587⟩,
  ⟨3182903,3494544⟩,
  ⟨3182854,3494501⟩,
  ⟨3182806,3494459⟩,
  ⟨3182757,3494416⟩,
  ⟨3182709,3494373⟩,
  ⟨3182661,3494330⟩
]

theorem screenA118500Block12416_12448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12416 screenA118500Boundary12448 screenA118500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12416 screenA118500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12448_12480 : List CellEndpoint := [
  ⟨3182612,3494287⟩,
  ⟨3182564,3494244⟩,
  ⟨3182516,3494201⟩,
  ⟨3182467,3494158⟩,
  ⟨3182419,3494115⟩,
  ⟨3182370,3494073⟩,
  ⟨3182322,3494030⟩,
  ⟨3182274,3493987⟩,
  ⟨3182225,3493944⟩,
  ⟨3182177,3493901⟩,
  ⟨3182129,3493858⟩,
  ⟨3182080,3493815⟩,
  ⟨3182032,3493772⟩,
  ⟨3181984,3493730⟩,
  ⟨3181935,3493687⟩,
  ⟨3181887,3493644⟩,
  ⟨3181839,3493601⟩,
  ⟨3181790,3493558⟩,
  ⟨3181742,3493515⟩,
  ⟨3181694,3493473⟩,
  ⟨3181645,3493430⟩,
  ⟨3181597,3493387⟩,
  ⟨3181549,3493344⟩,
  ⟨3181500,3493301⟩,
  ⟨3181452,3493258⟩,
  ⟨3181404,3493216⟩,
  ⟨3181355,3493173⟩,
  ⟨3181307,3493130⟩,
  ⟨3181259,3493087⟩,
  ⟨3181210,3493044⟩,
  ⟨3181162,3493002⟩,
  ⟨3181114,3492959⟩
]

theorem screenA118500Block12448_12480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12448 screenA118500Boundary12480 screenA118500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12448 screenA118500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12480_12512 : List CellEndpoint := [
  ⟨3181066,3492916⟩,
  ⟨3181017,3492873⟩,
  ⟨3180969,3492830⟩,
  ⟨3180921,3492788⟩,
  ⟨3180873,3492745⟩,
  ⟨3180824,3492702⟩,
  ⟨3180776,3492659⟩,
  ⟨3180728,3492616⟩,
  ⟨3180679,3492574⟩,
  ⟨3180631,3492531⟩,
  ⟨3180583,3492488⟩,
  ⟨3180535,3492445⟩,
  ⟨3180486,3492403⟩,
  ⟨3180438,3492360⟩,
  ⟨3180390,3492317⟩,
  ⟨3180342,3492274⟩,
  ⟨3180293,3492232⟩,
  ⟨3180245,3492189⟩,
  ⟨3180197,3492146⟩,
  ⟨3180149,3492103⟩,
  ⟨3180101,3492061⟩,
  ⟨3180052,3492018⟩,
  ⟨3180004,3491975⟩,
  ⟨3179956,3491932⟩,
  ⟨3179908,3491890⟩,
  ⟨3179859,3491847⟩,
  ⟨3179811,3491804⟩,
  ⟨3179763,3491762⟩,
  ⟨3179715,3491719⟩,
  ⟨3179667,3491676⟩,
  ⟨3179618,3491633⟩,
  ⟨3179570,3491591⟩
]

theorem screenA118500Block12480_12512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12480 screenA118500Boundary12512 screenA118500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12480 screenA118500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12512_12544 : List CellEndpoint := [
  ⟨3179522,3491548⟩,
  ⟨3179474,3491505⟩,
  ⟨3179426,3491463⟩,
  ⟨3179377,3491420⟩,
  ⟨3179329,3491377⟩,
  ⟨3179281,3491335⟩,
  ⟨3179233,3491292⟩,
  ⟨3179185,3491249⟩,
  ⟨3179137,3491207⟩,
  ⟨3179088,3491164⟩,
  ⟨3179040,3491121⟩,
  ⟨3178992,3491078⟩,
  ⟨3178944,3491036⟩,
  ⟨3178896,3490993⟩,
  ⟨3178848,3490951⟩,
  ⟨3178800,3490908⟩,
  ⟨3178751,3490865⟩,
  ⟨3178703,3490823⟩,
  ⟨3178655,3490780⟩,
  ⟨3178607,3490737⟩,
  ⟨3178559,3490695⟩,
  ⟨3178511,3490652⟩,
  ⟨3178463,3490609⟩,
  ⟨3178414,3490567⟩,
  ⟨3178366,3490524⟩,
  ⟨3178318,3490481⟩,
  ⟨3178270,3490439⟩,
  ⟨3178222,3490396⟩,
  ⟨3178174,3490354⟩,
  ⟨3178126,3490311⟩,
  ⟨3178078,3490268⟩,
  ⟨3178030,3490226⟩
]

theorem screenA118500Block12512_12544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12512 screenA118500Boundary12544 screenA118500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12512 screenA118500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12544_12576 : List CellEndpoint := [
  ⟨3177981,3490183⟩,
  ⟨3177933,3490141⟩,
  ⟨3177885,3490098⟩,
  ⟨3177837,3490055⟩,
  ⟨3177789,3490013⟩,
  ⟨3177741,3489970⟩,
  ⟨3177693,3489928⟩,
  ⟨3177645,3489885⟩,
  ⟨3177597,3489842⟩,
  ⟨3177549,3489800⟩,
  ⟨3177500,3489757⟩,
  ⟨3177452,3489715⟩,
  ⟨3177404,3489672⟩,
  ⟨3177356,3489629⟩,
  ⟨3177308,3489587⟩,
  ⟨3177260,3489544⟩,
  ⟨3177212,3489502⟩,
  ⟨3177164,3489459⟩,
  ⟨3177116,3489417⟩,
  ⟨3177068,3489374⟩,
  ⟨3177020,3489332⟩,
  ⟨3176972,3489289⟩,
  ⟨3176924,3489246⟩,
  ⟨3176876,3489204⟩,
  ⟨3176828,3489161⟩,
  ⟨3176780,3489119⟩,
  ⟨3176732,3489076⟩,
  ⟨3176684,3489034⟩,
  ⟨3176636,3488991⟩,
  ⟨3176588,3488949⟩,
  ⟨3176540,3488906⟩,
  ⟨3176492,3488864⟩
]

theorem screenA118500Block12544_12576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12544 screenA118500Boundary12576 screenA118500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12544 screenA118500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12576_12608 : List CellEndpoint := [
  ⟨3176444,3488821⟩,
  ⟨3176396,3488779⟩,
  ⟨3176348,3488736⟩,
  ⟨3176300,3488694⟩,
  ⟨3176252,3488651⟩,
  ⟨3176204,3488609⟩,
  ⟨3176156,3488566⟩,
  ⟨3176108,3488524⟩,
  ⟨3176060,3488481⟩,
  ⟨3176012,3488439⟩,
  ⟨3175964,3488396⟩,
  ⟨3175916,3488354⟩,
  ⟨3175868,3488311⟩,
  ⟨3175820,3488269⟩,
  ⟨3175772,3488226⟩,
  ⟨3175724,3488184⟩,
  ⟨3175676,3488141⟩,
  ⟨3175628,3488099⟩,
  ⟨3175580,3488056⟩,
  ⟨3175532,3488014⟩,
  ⟨3175484,3487972⟩,
  ⟨3175436,3487929⟩,
  ⟨3175388,3487887⟩,
  ⟨3175340,3487844⟩,
  ⟨3175292,3487802⟩,
  ⟨3175244,3487759⟩,
  ⟨3175196,3487717⟩,
  ⟨3175148,3487674⟩,
  ⟨3175100,3487632⟩,
  ⟨3175052,3487590⟩,
  ⟨3175004,3487547⟩,
  ⟨3174956,3487505⟩
]

theorem screenA118500Block12576_12608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12576 screenA118500Boundary12608 screenA118500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12576 screenA118500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12608_12640 : List CellEndpoint := [
  ⟨3174909,3487462⟩,
  ⟨3174861,3487420⟩,
  ⟨3174813,3487377⟩,
  ⟨3174765,3487335⟩,
  ⟨3174717,3487293⟩,
  ⟨3174669,3487250⟩,
  ⟨3174621,3487208⟩,
  ⟨3174573,3487165⟩,
  ⟨3174525,3487123⟩,
  ⟨3174477,3487081⟩,
  ⟨3174429,3487038⟩,
  ⟨3174382,3486996⟩,
  ⟨3174334,3486953⟩,
  ⟨3174286,3486911⟩,
  ⟨3174238,3486869⟩,
  ⟨3174190,3486826⟩,
  ⟨3174142,3486784⟩,
  ⟨3174094,3486742⟩,
  ⟨3174046,3486699⟩,
  ⟨3173999,3486657⟩,
  ⟨3173951,3486615⟩,
  ⟨3173903,3486572⟩,
  ⟨3173855,3486530⟩,
  ⟨3173807,3486487⟩,
  ⟨3173759,3486445⟩,
  ⟨3173711,3486403⟩,
  ⟨3173664,3486360⟩,
  ⟨3173616,3486318⟩,
  ⟨3173568,3486276⟩,
  ⟨3173520,3486233⟩,
  ⟨3173472,3486191⟩,
  ⟨3173424,3486149⟩
]

theorem screenA118500Block12608_12640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12608 screenA118500Boundary12640 screenA118500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12608 screenA118500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12640_12672 : List CellEndpoint := [
  ⟨3173377,3486106⟩,
  ⟨3173329,3486064⟩,
  ⟨3173281,3486022⟩,
  ⟨3173233,3485979⟩,
  ⟨3173185,3485937⟩,
  ⟨3173137,3485895⟩,
  ⟨3173090,3485852⟩,
  ⟨3173042,3485810⟩,
  ⟨3172994,3485768⟩,
  ⟨3172946,3485726⟩,
  ⟨3172898,3485683⟩,
  ⟨3172851,3485641⟩,
  ⟨3172803,3485599⟩,
  ⟨3172755,3485556⟩,
  ⟨3172707,3485514⟩,
  ⟨3172659,3485472⟩,
  ⟨3172612,3485430⟩,
  ⟨3172564,3485387⟩,
  ⟨3172516,3485345⟩,
  ⟨3172468,3485303⟩,
  ⟨3172420,3485260⟩,
  ⟨3172373,3485218⟩,
  ⟨3172325,3485176⟩,
  ⟨3172277,3485134⟩,
  ⟨3172229,3485091⟩,
  ⟨3172182,3485049⟩,
  ⟨3172134,3485007⟩,
  ⟨3172086,3484965⟩,
  ⟨3172038,3484922⟩,
  ⟨3171991,3484880⟩,
  ⟨3171943,3484838⟩,
  ⟨3171895,3484796⟩
]

theorem screenA118500Block12640_12672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12640 screenA118500Boundary12672 screenA118500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12640 screenA118500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12672_12704 : List CellEndpoint := [
  ⟨3171847,3484753⟩,
  ⟨3171800,3484711⟩,
  ⟨3171752,3484669⟩,
  ⟨3171704,3484627⟩,
  ⟨3171656,3484585⟩,
  ⟨3171609,3484542⟩,
  ⟨3171561,3484500⟩,
  ⟨3171513,3484458⟩,
  ⟨3171466,3484416⟩,
  ⟨3171418,3484373⟩,
  ⟨3171370,3484331⟩,
  ⟨3171322,3484289⟩,
  ⟨3171275,3484247⟩,
  ⟨3171227,3484205⟩,
  ⟨3171179,3484162⟩,
  ⟨3171132,3484120⟩,
  ⟨3171084,3484078⟩,
  ⟨3171036,3484036⟩,
  ⟨3170988,3483994⟩,
  ⟨3170941,3483951⟩,
  ⟨3170893,3483909⟩,
  ⟨3170845,3483867⟩,
  ⟨3170798,3483825⟩,
  ⟨3170750,3483783⟩,
  ⟨3170702,3483741⟩,
  ⟨3170655,3483698⟩,
  ⟨3170607,3483656⟩,
  ⟨3170559,3483614⟩,
  ⟨3170512,3483572⟩,
  ⟨3170464,3483530⟩,
  ⟨3170416,3483488⟩,
  ⟨3170369,3483446⟩
]

theorem screenA118500Block12672_12704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12672 screenA118500Boundary12704 screenA118500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12672 screenA118500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12704_12736 : List CellEndpoint := [
  ⟨3170321,3483403⟩,
  ⟨3170273,3483361⟩,
  ⟨3170226,3483319⟩,
  ⟨3170178,3483277⟩,
  ⟨3170130,3483235⟩,
  ⟨3170083,3483193⟩,
  ⟨3170035,3483151⟩,
  ⟨3169987,3483108⟩,
  ⟨3169940,3483066⟩,
  ⟨3169892,3483024⟩,
  ⟨3169845,3482982⟩,
  ⟨3169797,3482940⟩,
  ⟨3169749,3482898⟩,
  ⟨3169702,3482856⟩,
  ⟨3169654,3482814⟩,
  ⟨3169606,3482772⟩,
  ⟨3169559,3482730⟩,
  ⟨3169511,3482687⟩,
  ⟨3169464,3482645⟩,
  ⟨3169416,3482603⟩,
  ⟨3169368,3482561⟩,
  ⟨3169321,3482519⟩,
  ⟨3169273,3482477⟩,
  ⟨3169226,3482435⟩,
  ⟨3169178,3482393⟩,
  ⟨3169130,3482351⟩,
  ⟨3169083,3482309⟩,
  ⟨3169035,3482267⟩,
  ⟨3168988,3482225⟩,
  ⟨3168940,3482183⟩,
  ⟨3168893,3482140⟩,
  ⟨3168845,3482098⟩
]

theorem screenA118500Block12704_12736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12704 screenA118500Boundary12736 screenA118500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12704 screenA118500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12736_12768 : List CellEndpoint := [
  ⟨3168797,3482056⟩,
  ⟨3168750,3482014⟩,
  ⟨3168702,3481972⟩,
  ⟨3168655,3481930⟩,
  ⟨3168607,3481888⟩,
  ⟨3168560,3481846⟩,
  ⟨3168512,3481804⟩,
  ⟨3168465,3481762⟩,
  ⟨3168417,3481720⟩,
  ⟨3168370,3481678⟩,
  ⟨3168322,3481636⟩,
  ⟨3168274,3481594⟩,
  ⟨3168227,3481552⟩,
  ⟨3168179,3481510⟩,
  ⟨3168132,3481468⟩,
  ⟨3168084,3481426⟩,
  ⟨3168037,3481384⟩,
  ⟨3167989,3481342⟩,
  ⟨3167942,3481300⟩,
  ⟨3167894,3481258⟩,
  ⟨3167847,3481216⟩,
  ⟨3167799,3481174⟩,
  ⟨3167752,3481132⟩,
  ⟨3167704,3481090⟩,
  ⟨3167657,3481048⟩,
  ⟨3167609,3481006⟩,
  ⟨3167562,3480964⟩,
  ⟨3167514,3480922⟩,
  ⟨3167467,3480880⟩,
  ⟨3167419,3480838⟩,
  ⟨3167372,3480796⟩,
  ⟨3167324,3480754⟩
]

theorem screenA118500Block12736_12768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12736 screenA118500Boundary12768 screenA118500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12736 screenA118500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12768_12800 : List CellEndpoint := [
  ⟨3167277,3480712⟩,
  ⟨3167229,3480670⟩,
  ⟨3167182,3480628⟩,
  ⟨3167134,3480586⟩,
  ⟨3167087,3480544⟩,
  ⟨3167040,3480502⟩,
  ⟨3166992,3480460⟩,
  ⟨3166945,3480419⟩,
  ⟨3166897,3480377⟩,
  ⟨3166850,3480335⟩,
  ⟨3166802,3480293⟩,
  ⟨3166755,3480251⟩,
  ⟨3166707,3480209⟩,
  ⟨3166660,3480167⟩,
  ⟨3166612,3480125⟩,
  ⟨3166565,3480083⟩,
  ⟨3166518,3480041⟩,
  ⟨3166470,3479999⟩,
  ⟨3166423,3479957⟩,
  ⟨3166375,3479915⟩,
  ⟨3166328,3479874⟩,
  ⟨3166280,3479832⟩,
  ⟨3166233,3479790⟩,
  ⟨3166186,3479748⟩,
  ⟨3166138,3479706⟩,
  ⟨3166091,3479664⟩,
  ⟨3166043,3479622⟩,
  ⟨3165996,3479580⟩,
  ⟨3165949,3479538⟩,
  ⟨3165901,3479497⟩,
  ⟨3165854,3479455⟩,
  ⟨3165806,3479413⟩
]

theorem screenA118500Block12768_12800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12768 screenA118500Boundary12800 screenA118500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12768 screenA118500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12288_12352 : List CellEndpoint := screenA118500Rows12288_12320++screenA118500Rows12320_12352
theorem screenA118500Block12288_12352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary12352 screenA118500Rows12288_12352 :=
  screenA118500Block12288_12320.append screenA118500Block12320_12352

def screenA118500Rows12352_12416 : List CellEndpoint := screenA118500Rows12352_12384++screenA118500Rows12384_12416
theorem screenA118500Block12352_12416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12352 screenA118500Boundary12416 screenA118500Rows12352_12416 :=
  screenA118500Block12352_12384.append screenA118500Block12384_12416

def screenA118500Rows12288_12416 : List CellEndpoint := screenA118500Rows12288_12352++screenA118500Rows12352_12416
theorem screenA118500Block12288_12416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary12416 screenA118500Rows12288_12416 :=
  screenA118500Block12288_12352.append screenA118500Block12352_12416

def screenA118500Rows12416_12480 : List CellEndpoint := screenA118500Rows12416_12448++screenA118500Rows12448_12480
theorem screenA118500Block12416_12480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12416 screenA118500Boundary12480 screenA118500Rows12416_12480 :=
  screenA118500Block12416_12448.append screenA118500Block12448_12480

def screenA118500Rows12480_12544 : List CellEndpoint := screenA118500Rows12480_12512++screenA118500Rows12512_12544
theorem screenA118500Block12480_12544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12480 screenA118500Boundary12544 screenA118500Rows12480_12544 :=
  screenA118500Block12480_12512.append screenA118500Block12512_12544

def screenA118500Rows12416_12544 : List CellEndpoint := screenA118500Rows12416_12480++screenA118500Rows12480_12544
theorem screenA118500Block12416_12544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12416 screenA118500Boundary12544 screenA118500Rows12416_12544 :=
  screenA118500Block12416_12480.append screenA118500Block12480_12544

def screenA118500Rows12288_12544 : List CellEndpoint := screenA118500Rows12288_12416++screenA118500Rows12416_12544
theorem screenA118500Block12288_12544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary12544 screenA118500Rows12288_12544 :=
  screenA118500Block12288_12416.append screenA118500Block12416_12544

def screenA118500Rows12544_12608 : List CellEndpoint := screenA118500Rows12544_12576++screenA118500Rows12576_12608
theorem screenA118500Block12544_12608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12544 screenA118500Boundary12608 screenA118500Rows12544_12608 :=
  screenA118500Block12544_12576.append screenA118500Block12576_12608

def screenA118500Rows12608_12672 : List CellEndpoint := screenA118500Rows12608_12640++screenA118500Rows12640_12672
theorem screenA118500Block12608_12672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12608 screenA118500Boundary12672 screenA118500Rows12608_12672 :=
  screenA118500Block12608_12640.append screenA118500Block12640_12672

def screenA118500Rows12544_12672 : List CellEndpoint := screenA118500Rows12544_12608++screenA118500Rows12608_12672
theorem screenA118500Block12544_12672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12544 screenA118500Boundary12672 screenA118500Rows12544_12672 :=
  screenA118500Block12544_12608.append screenA118500Block12608_12672

def screenA118500Rows12672_12736 : List CellEndpoint := screenA118500Rows12672_12704++screenA118500Rows12704_12736
theorem screenA118500Block12672_12736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12672 screenA118500Boundary12736 screenA118500Rows12672_12736 :=
  screenA118500Block12672_12704.append screenA118500Block12704_12736

def screenA118500Rows12736_12800 : List CellEndpoint := screenA118500Rows12736_12768++screenA118500Rows12768_12800
theorem screenA118500Block12736_12800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12736 screenA118500Boundary12800 screenA118500Rows12736_12800 :=
  screenA118500Block12736_12768.append screenA118500Block12768_12800

def screenA118500Rows12672_12800 : List CellEndpoint := screenA118500Rows12672_12736++screenA118500Rows12736_12800
theorem screenA118500Block12672_12800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12672 screenA118500Boundary12800 screenA118500Rows12672_12800 :=
  screenA118500Block12672_12736.append screenA118500Block12736_12800

def screenA118500Rows12544_12800 : List CellEndpoint := screenA118500Rows12544_12672++screenA118500Rows12672_12800
theorem screenA118500Block12544_12800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12544 screenA118500Boundary12800 screenA118500Rows12544_12800 :=
  screenA118500Block12544_12672.append screenA118500Block12672_12800

def screenA118500Rows12288_12800 : List CellEndpoint := screenA118500Rows12288_12544++screenA118500Rows12544_12800
theorem screenA118500Block12288_12800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary12800 screenA118500Rows12288_12800 :=
  screenA118500Block12288_12544.append screenA118500Block12544_12800

end V8.RealModel.ScreenGrid
