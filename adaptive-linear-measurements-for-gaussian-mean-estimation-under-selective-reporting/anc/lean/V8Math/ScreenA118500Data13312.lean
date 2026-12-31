import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows13312_13344 : List CellEndpoint := [
  ⟨3141844,3458296⟩,
  ⟨3141798,3458255⟩,
  ⟨3141752,3458215⟩,
  ⟨3141706,3458175⟩,
  ⟨3141660,3458134⟩,
  ⟨3141614,3458094⟩,
  ⟨3141568,3458053⟩,
  ⟨3141522,3458013⟩,
  ⟨3141476,3457972⟩,
  ⟨3141430,3457932⟩,
  ⟨3141384,3457891⟩,
  ⟨3141338,3457851⟩,
  ⟨3141292,3457810⟩,
  ⟨3141246,3457770⟩,
  ⟨3141200,3457730⟩,
  ⟨3141154,3457689⟩,
  ⟨3141108,3457649⟩,
  ⟨3141062,3457608⟩,
  ⟨3141016,3457568⟩,
  ⟨3140970,3457527⟩,
  ⟨3140924,3457487⟩,
  ⟨3140878,3457447⟩,
  ⟨3140832,3457406⟩,
  ⟨3140786,3457366⟩,
  ⟨3140740,3457325⟩,
  ⟨3140694,3457285⟩,
  ⟨3140648,3457245⟩,
  ⟨3140602,3457204⟩,
  ⟨3140556,3457164⟩,
  ⟨3140510,3457123⟩,
  ⟨3140464,3457083⟩,
  ⟨3140418,3457043⟩
]

theorem screenA118500Block13312_13344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary13344 screenA118500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13312 screenA118500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13344_13376 : List CellEndpoint := [
  ⟨3140372,3457002⟩,
  ⟨3140326,3456962⟩,
  ⟨3140280,3456921⟩,
  ⟨3140234,3456881⟩,
  ⟨3140188,3456841⟩,
  ⟨3140142,3456800⟩,
  ⟨3140096,3456760⟩,
  ⟨3140050,3456719⟩,
  ⟨3140004,3456679⟩,
  ⟨3139958,3456639⟩,
  ⟨3139912,3456598⟩,
  ⟨3139866,3456558⟩,
  ⟨3139820,3456518⟩,
  ⟨3139774,3456477⟩,
  ⟨3139728,3456437⟩,
  ⟨3139683,3456397⟩,
  ⟨3139637,3456356⟩,
  ⟨3139591,3456316⟩,
  ⟨3139545,3456276⟩,
  ⟨3139499,3456235⟩,
  ⟨3139453,3456195⟩,
  ⟨3139407,3456155⟩,
  ⟨3139361,3456114⟩,
  ⟨3139315,3456074⟩,
  ⟨3139269,3456034⟩,
  ⟨3139223,3455993⟩,
  ⟨3139177,3455953⟩,
  ⟨3139132,3455913⟩,
  ⟨3139086,3455872⟩,
  ⟨3139040,3455832⟩,
  ⟨3138994,3455792⟩,
  ⟨3138948,3455751⟩
]

theorem screenA118500Block13344_13376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13344 screenA118500Boundary13376 screenA118500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13344 screenA118500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13376_13408 : List CellEndpoint := [
  ⟨3138902,3455711⟩,
  ⟨3138856,3455671⟩,
  ⟨3138810,3455630⟩,
  ⟨3138764,3455590⟩,
  ⟨3138719,3455550⟩,
  ⟨3138673,3455510⟩,
  ⟨3138627,3455469⟩,
  ⟨3138581,3455429⟩,
  ⟨3138535,3455389⟩,
  ⟨3138489,3455348⟩,
  ⟨3138443,3455308⟩,
  ⟨3138398,3455268⟩,
  ⟨3138352,3455228⟩,
  ⟨3138306,3455187⟩,
  ⟨3138260,3455147⟩,
  ⟨3138214,3455107⟩,
  ⟨3138168,3455066⟩,
  ⟨3138122,3455026⟩,
  ⟨3138077,3454986⟩,
  ⟨3138031,3454946⟩,
  ⟨3137985,3454905⟩,
  ⟨3137939,3454865⟩,
  ⟨3137893,3454825⟩,
  ⟨3137847,3454785⟩,
  ⟨3137802,3454744⟩,
  ⟨3137756,3454704⟩,
  ⟨3137710,3454664⟩,
  ⟨3137664,3454624⟩,
  ⟨3137618,3454583⟩,
  ⟨3137573,3454543⟩,
  ⟨3137527,3454503⟩,
  ⟨3137481,3454463⟩
]

theorem screenA118500Block13376_13408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13376 screenA118500Boundary13408 screenA118500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13376 screenA118500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13408_13440 : List CellEndpoint := [
  ⟨3137435,3454423⟩,
  ⟨3137389,3454382⟩,
  ⟨3137343,3454342⟩,
  ⟨3137298,3454302⟩,
  ⟨3137252,3454262⟩,
  ⟨3137206,3454221⟩,
  ⟨3137160,3454181⟩,
  ⟨3137115,3454141⟩,
  ⟨3137069,3454101⟩,
  ⟨3137023,3454061⟩,
  ⟨3136977,3454020⟩,
  ⟨3136931,3453980⟩,
  ⟨3136886,3453940⟩,
  ⟨3136840,3453900⟩,
  ⟨3136794,3453860⟩,
  ⟨3136748,3453819⟩,
  ⟨3136703,3453779⟩,
  ⟨3136657,3453739⟩,
  ⟨3136611,3453699⟩,
  ⟨3136565,3453659⟩,
  ⟨3136520,3453619⟩,
  ⟨3136474,3453578⟩,
  ⟨3136428,3453538⟩,
  ⟨3136382,3453498⟩,
  ⟨3136337,3453458⟩,
  ⟨3136291,3453418⟩,
  ⟨3136245,3453378⟩,
  ⟨3136199,3453337⟩,
  ⟨3136154,3453297⟩,
  ⟨3136108,3453257⟩,
  ⟨3136062,3453217⟩,
  ⟨3136016,3453177⟩
]

theorem screenA118500Block13408_13440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13408 screenA118500Boundary13440 screenA118500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13408 screenA118500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13440_13472 : List CellEndpoint := [
  ⟨3135971,3453137⟩,
  ⟨3135925,3453097⟩,
  ⟨3135879,3453056⟩,
  ⟨3135834,3453016⟩,
  ⟨3135788,3452976⟩,
  ⟨3135742,3452936⟩,
  ⟨3135696,3452896⟩,
  ⟨3135651,3452856⟩,
  ⟨3135605,3452816⟩,
  ⟨3135559,3452776⟩,
  ⟨3135514,3452735⟩,
  ⟨3135468,3452695⟩,
  ⟨3135422,3452655⟩,
  ⟨3135377,3452615⟩,
  ⟨3135331,3452575⟩,
  ⟨3135285,3452535⟩,
  ⟨3135239,3452495⟩,
  ⟨3135194,3452455⟩,
  ⟨3135148,3452415⟩,
  ⟨3135102,3452375⟩,
  ⟨3135057,3452334⟩,
  ⟨3135011,3452294⟩,
  ⟨3134965,3452254⟩,
  ⟨3134920,3452214⟩,
  ⟨3134874,3452174⟩,
  ⟨3134828,3452134⟩,
  ⟨3134783,3452094⟩,
  ⟨3134737,3452054⟩,
  ⟨3134691,3452014⟩,
  ⟨3134646,3451974⟩,
  ⟨3134600,3451934⟩,
  ⟨3134554,3451894⟩
]

theorem screenA118500Block13440_13472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13440 screenA118500Boundary13472 screenA118500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13440 screenA118500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13472_13504 : List CellEndpoint := [
  ⟨3134509,3451854⟩,
  ⟨3134463,3451813⟩,
  ⟨3134418,3451773⟩,
  ⟨3134372,3451733⟩,
  ⟨3134326,3451693⟩,
  ⟨3134281,3451653⟩,
  ⟨3134235,3451613⟩,
  ⟨3134189,3451573⟩,
  ⟨3134144,3451533⟩,
  ⟨3134098,3451493⟩,
  ⟨3134052,3451453⟩,
  ⟨3134007,3451413⟩,
  ⟨3133961,3451373⟩,
  ⟨3133916,3451333⟩,
  ⟨3133870,3451293⟩,
  ⟨3133824,3451253⟩,
  ⟨3133779,3451213⟩,
  ⟨3133733,3451173⟩,
  ⟨3133688,3451133⟩,
  ⟨3133642,3451093⟩,
  ⟨3133596,3451053⟩,
  ⟨3133551,3451013⟩,
  ⟨3133505,3450973⟩,
  ⟨3133460,3450933⟩,
  ⟨3133414,3450893⟩,
  ⟨3133368,3450853⟩,
  ⟨3133323,3450813⟩,
  ⟨3133277,3450773⟩,
  ⟨3133232,3450733⟩,
  ⟨3133186,3450693⟩,
  ⟨3133140,3450653⟩,
  ⟨3133095,3450613⟩
]

theorem screenA118500Block13472_13504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13472 screenA118500Boundary13504 screenA118500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13472 screenA118500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13504_13536 : List CellEndpoint := [
  ⟨3133049,3450573⟩,
  ⟨3133004,3450533⟩,
  ⟨3132958,3450493⟩,
  ⟨3132913,3450453⟩,
  ⟨3132867,3450413⟩,
  ⟨3132821,3450373⟩,
  ⟨3132776,3450333⟩,
  ⟨3132730,3450293⟩,
  ⟨3132685,3450253⟩,
  ⟨3132639,3450213⟩,
  ⟨3132594,3450173⟩,
  ⟨3132548,3450133⟩,
  ⟨3132503,3450093⟩,
  ⟨3132457,3450054⟩,
  ⟨3132412,3450014⟩,
  ⟨3132366,3449974⟩,
  ⟨3132320,3449934⟩,
  ⟨3132275,3449894⟩,
  ⟨3132229,3449854⟩,
  ⟨3132184,3449814⟩,
  ⟨3132138,3449774⟩,
  ⟨3132093,3449734⟩,
  ⟨3132047,3449694⟩,
  ⟨3132002,3449654⟩,
  ⟨3131956,3449614⟩,
  ⟨3131911,3449574⟩,
  ⟨3131865,3449534⟩,
  ⟨3131820,3449495⟩,
  ⟨3131774,3449455⟩,
  ⟨3131729,3449415⟩,
  ⟨3131683,3449375⟩,
  ⟨3131638,3449335⟩
]

theorem screenA118500Block13504_13536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13504 screenA118500Boundary13536 screenA118500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13504 screenA118500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13536_13568 : List CellEndpoint := [
  ⟨3131592,3449295⟩,
  ⟨3131547,3449255⟩,
  ⟨3131501,3449215⟩,
  ⟨3131456,3449175⟩,
  ⟨3131410,3449136⟩,
  ⟨3131365,3449096⟩,
  ⟨3131319,3449056⟩,
  ⟨3131274,3449016⟩,
  ⟨3131229,3448976⟩,
  ⟨3131183,3448936⟩,
  ⟨3131138,3448896⟩,
  ⟨3131092,3448856⟩,
  ⟨3131047,3448817⟩,
  ⟨3131001,3448777⟩,
  ⟨3130956,3448737⟩,
  ⟨3130910,3448697⟩,
  ⟨3130865,3448657⟩,
  ⟨3130819,3448617⟩,
  ⟨3130774,3448577⟩,
  ⟨3130729,3448538⟩,
  ⟨3130683,3448498⟩,
  ⟨3130638,3448458⟩,
  ⟨3130592,3448418⟩,
  ⟨3130547,3448378⟩,
  ⟨3130501,3448338⟩,
  ⟨3130456,3448298⟩,
  ⟨3130411,3448259⟩,
  ⟨3130365,3448219⟩,
  ⟨3130320,3448179⟩,
  ⟨3130274,3448139⟩,
  ⟨3130229,3448099⟩,
  ⟨3130183,3448060⟩
]

theorem screenA118500Block13536_13568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13536 screenA118500Boundary13568 screenA118500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13536 screenA118500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13568_13600 : List CellEndpoint := [
  ⟨3130138,3448020⟩,
  ⟨3130093,3447980⟩,
  ⟨3130047,3447940⟩,
  ⟨3130002,3447900⟩,
  ⟨3129956,3447860⟩,
  ⟨3129911,3447821⟩,
  ⟨3129866,3447781⟩,
  ⟨3129820,3447741⟩,
  ⟨3129775,3447701⟩,
  ⟨3129729,3447662⟩,
  ⟨3129684,3447622⟩,
  ⟨3129639,3447582⟩,
  ⟨3129593,3447542⟩,
  ⟨3129548,3447502⟩,
  ⟨3129503,3447463⟩,
  ⟨3129457,3447423⟩,
  ⟨3129412,3447383⟩,
  ⟨3129366,3447343⟩,
  ⟨3129321,3447303⟩,
  ⟨3129276,3447264⟩,
  ⟨3129230,3447224⟩,
  ⟨3129185,3447184⟩,
  ⟨3129140,3447144⟩,
  ⟨3129094,3447105⟩,
  ⟨3129049,3447065⟩,
  ⟨3129004,3447025⟩,
  ⟨3128958,3446985⟩,
  ⟨3128913,3446946⟩,
  ⟨3128867,3446906⟩,
  ⟨3128822,3446866⟩,
  ⟨3128777,3446826⟩,
  ⟨3128731,3446787⟩
]

theorem screenA118500Block13568_13600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13568 screenA118500Boundary13600 screenA118500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13568 screenA118500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13600_13632 : List CellEndpoint := [
  ⟨3128686,3446747⟩,
  ⟨3128641,3446707⟩,
  ⟨3128595,3446668⟩,
  ⟨3128550,3446628⟩,
  ⟨3128505,3446588⟩,
  ⟨3128459,3446548⟩,
  ⟨3128414,3446509⟩,
  ⟨3128369,3446469⟩,
  ⟨3128324,3446429⟩,
  ⟨3128278,3446389⟩,
  ⟨3128233,3446350⟩,
  ⟨3128188,3446310⟩,
  ⟨3128142,3446270⟩,
  ⟨3128097,3446231⟩,
  ⟨3128052,3446191⟩,
  ⟨3128006,3446151⟩,
  ⟨3127961,3446112⟩,
  ⟨3127916,3446072⟩,
  ⟨3127870,3446032⟩,
  ⟨3127825,3445993⟩,
  ⟨3127780,3445953⟩,
  ⟨3127735,3445913⟩,
  ⟨3127689,3445873⟩,
  ⟨3127644,3445834⟩,
  ⟨3127599,3445794⟩,
  ⟨3127554,3445754⟩,
  ⟨3127508,3445715⟩,
  ⟨3127463,3445675⟩,
  ⟨3127418,3445635⟩,
  ⟨3127372,3445596⟩,
  ⟨3127327,3445556⟩,
  ⟨3127282,3445516⟩
]

theorem screenA118500Block13600_13632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13600 screenA118500Boundary13632 screenA118500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13600 screenA118500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13632_13664 : List CellEndpoint := [
  ⟨3127237,3445477⟩,
  ⟨3127191,3445437⟩,
  ⟨3127146,3445398⟩,
  ⟨3127101,3445358⟩,
  ⟨3127056,3445318⟩,
  ⟨3127010,3445279⟩,
  ⟨3126965,3445239⟩,
  ⟨3126920,3445199⟩,
  ⟨3126875,3445160⟩,
  ⟨3126829,3445120⟩,
  ⟨3126784,3445080⟩,
  ⟨3126739,3445041⟩,
  ⟨3126694,3445001⟩,
  ⟨3126649,3444962⟩,
  ⟨3126603,3444922⟩,
  ⟨3126558,3444882⟩,
  ⟨3126513,3444843⟩,
  ⟨3126468,3444803⟩,
  ⟨3126423,3444763⟩,
  ⟨3126377,3444724⟩,
  ⟨3126332,3444684⟩,
  ⟨3126287,3444645⟩,
  ⟨3126242,3444605⟩,
  ⟨3126196,3444565⟩,
  ⟨3126151,3444526⟩,
  ⟨3126106,3444486⟩,
  ⟨3126061,3444447⟩,
  ⟨3126016,3444407⟩,
  ⟨3125971,3444368⟩,
  ⟨3125925,3444328⟩,
  ⟨3125880,3444288⟩,
  ⟨3125835,3444249⟩
]

theorem screenA118500Block13632_13664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13632 screenA118500Boundary13664 screenA118500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13632 screenA118500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13664_13696 : List CellEndpoint := [
  ⟨3125790,3444209⟩,
  ⟨3125745,3444170⟩,
  ⟨3125699,3444130⟩,
  ⟨3125654,3444091⟩,
  ⟨3125609,3444051⟩,
  ⟨3125564,3444011⟩,
  ⟨3125519,3443972⟩,
  ⟨3125474,3443932⟩,
  ⟨3125428,3443893⟩,
  ⟨3125383,3443853⟩,
  ⟨3125338,3443814⟩,
  ⟨3125293,3443774⟩,
  ⟨3125248,3443735⟩,
  ⟨3125203,3443695⟩,
  ⟨3125157,3443655⟩,
  ⟨3125112,3443616⟩,
  ⟨3125067,3443576⟩,
  ⟨3125022,3443537⟩,
  ⟨3124977,3443497⟩,
  ⟨3124932,3443458⟩,
  ⟨3124887,3443418⟩,
  ⟨3124842,3443379⟩,
  ⟨3124796,3443339⟩,
  ⟨3124751,3443300⟩,
  ⟨3124706,3443260⟩,
  ⟨3124661,3443221⟩,
  ⟨3124616,3443181⟩,
  ⟨3124571,3443142⟩,
  ⟨3124526,3443102⟩,
  ⟨3124481,3443063⟩,
  ⟨3124435,3443023⟩,
  ⟨3124390,3442984⟩
]

theorem screenA118500Block13664_13696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13664 screenA118500Boundary13696 screenA118500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13664 screenA118500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13696_13728 : List CellEndpoint := [
  ⟨3124345,3442944⟩,
  ⟨3124300,3442905⟩,
  ⟨3124255,3442865⟩,
  ⟨3124210,3442826⟩,
  ⟨3124165,3442786⟩,
  ⟨3124120,3442747⟩,
  ⟨3124075,3442707⟩,
  ⟨3124030,3442668⟩,
  ⟨3123985,3442628⟩,
  ⟨3123939,3442589⟩,
  ⟨3123894,3442549⟩,
  ⟨3123849,3442510⟩,
  ⟨3123804,3442470⟩,
  ⟨3123759,3442431⟩,
  ⟨3123714,3442392⟩,
  ⟨3123669,3442352⟩,
  ⟨3123624,3442313⟩,
  ⟨3123579,3442273⟩,
  ⟨3123534,3442234⟩,
  ⟨3123489,3442194⟩,
  ⟨3123444,3442155⟩,
  ⟨3123399,3442115⟩,
  ⟨3123354,3442076⟩,
  ⟨3123309,3442037⟩,
  ⟨3123263,3441997⟩,
  ⟨3123218,3441958⟩,
  ⟨3123173,3441918⟩,
  ⟨3123128,3441879⟩,
  ⟨3123083,3441839⟩,
  ⟨3123038,3441800⟩,
  ⟨3122993,3441761⟩,
  ⟨3122948,3441721⟩
]

theorem screenA118500Block13696_13728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13696 screenA118500Boundary13728 screenA118500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13696 screenA118500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13728_13760 : List CellEndpoint := [
  ⟨3122903,3441682⟩,
  ⟨3122858,3441642⟩,
  ⟨3122813,3441603⟩,
  ⟨3122768,3441563⟩,
  ⟨3122723,3441524⟩,
  ⟨3122678,3441485⟩,
  ⟨3122633,3441445⟩,
  ⟨3122588,3441406⟩,
  ⟨3122543,3441366⟩,
  ⟨3122498,3441327⟩,
  ⟨3122453,3441288⟩,
  ⟨3122408,3441248⟩,
  ⟨3122363,3441209⟩,
  ⟨3122318,3441170⟩,
  ⟨3122273,3441130⟩,
  ⟨3122228,3441091⟩,
  ⟨3122183,3441051⟩,
  ⟨3122138,3441012⟩,
  ⟨3122093,3440973⟩,
  ⟨3122048,3440933⟩,
  ⟨3122003,3440894⟩,
  ⟨3121958,3440855⟩,
  ⟨3121913,3440815⟩,
  ⟨3121868,3440776⟩,
  ⟨3121823,3440737⟩,
  ⟨3121778,3440697⟩,
  ⟨3121733,3440658⟩,
  ⟨3121688,3440618⟩,
  ⟨3121643,3440579⟩,
  ⟨3121598,3440540⟩,
  ⟨3121553,3440500⟩,
  ⟨3121508,3440461⟩
]

theorem screenA118500Block13728_13760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13728 screenA118500Boundary13760 screenA118500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13728 screenA118500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13760_13792 : List CellEndpoint := [
  ⟨3121464,3440422⟩,
  ⟨3121419,3440382⟩,
  ⟨3121374,3440343⟩,
  ⟨3121329,3440304⟩,
  ⟨3121284,3440264⟩,
  ⟨3121239,3440225⟩,
  ⟨3121194,3440186⟩,
  ⟨3121149,3440146⟩,
  ⟨3121104,3440107⟩,
  ⟨3121059,3440068⟩,
  ⟨3121014,3440029⟩,
  ⟨3120969,3439989⟩,
  ⟨3120924,3439950⟩,
  ⟨3120879,3439911⟩,
  ⟨3120835,3439871⟩,
  ⟨3120790,3439832⟩,
  ⟨3120745,3439793⟩,
  ⟨3120700,3439753⟩,
  ⟨3120655,3439714⟩,
  ⟨3120610,3439675⟩,
  ⟨3120565,3439636⟩,
  ⟨3120520,3439596⟩,
  ⟨3120475,3439557⟩,
  ⟨3120430,3439518⟩,
  ⟨3120385,3439478⟩,
  ⟨3120341,3439439⟩,
  ⟨3120296,3439400⟩,
  ⟨3120251,3439361⟩,
  ⟨3120206,3439321⟩,
  ⟨3120161,3439282⟩,
  ⟨3120116,3439243⟩,
  ⟨3120071,3439204⟩
]

theorem screenA118500Block13760_13792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13760 screenA118500Boundary13792 screenA118500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13760 screenA118500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13792_13824 : List CellEndpoint := [
  ⟨3120026,3439164⟩,
  ⟨3119982,3439125⟩,
  ⟨3119937,3439086⟩,
  ⟨3119892,3439047⟩,
  ⟨3119847,3439007⟩,
  ⟨3119802,3438968⟩,
  ⟨3119757,3438929⟩,
  ⟨3119712,3438890⟩,
  ⟨3119667,3438850⟩,
  ⟨3119623,3438811⟩,
  ⟨3119578,3438772⟩,
  ⟨3119533,3438733⟩,
  ⟨3119488,3438693⟩,
  ⟨3119443,3438654⟩,
  ⟨3119398,3438615⟩,
  ⟨3119354,3438576⟩,
  ⟨3119309,3438537⟩,
  ⟨3119264,3438497⟩,
  ⟨3119219,3438458⟩,
  ⟨3119174,3438419⟩,
  ⟨3119129,3438380⟩,
  ⟨3119085,3438341⟩,
  ⟨3119040,3438301⟩,
  ⟨3118995,3438262⟩,
  ⟨3118950,3438223⟩,
  ⟨3118905,3438184⟩,
  ⟨3118860,3438145⟩,
  ⟨3118816,3438105⟩,
  ⟨3118771,3438066⟩,
  ⟨3118726,3438027⟩,
  ⟨3118681,3437988⟩,
  ⟨3118636,3437949⟩
]

theorem screenA118500Block13792_13824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13792 screenA118500Boundary13824 screenA118500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 13792 screenA118500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows13312_13376 : List CellEndpoint := screenA118500Rows13312_13344++screenA118500Rows13344_13376
theorem screenA118500Block13312_13376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary13376 screenA118500Rows13312_13376 :=
  screenA118500Block13312_13344.append screenA118500Block13344_13376

def screenA118500Rows13376_13440 : List CellEndpoint := screenA118500Rows13376_13408++screenA118500Rows13408_13440
theorem screenA118500Block13376_13440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13376 screenA118500Boundary13440 screenA118500Rows13376_13440 :=
  screenA118500Block13376_13408.append screenA118500Block13408_13440

def screenA118500Rows13312_13440 : List CellEndpoint := screenA118500Rows13312_13376++screenA118500Rows13376_13440
theorem screenA118500Block13312_13440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary13440 screenA118500Rows13312_13440 :=
  screenA118500Block13312_13376.append screenA118500Block13376_13440

def screenA118500Rows13440_13504 : List CellEndpoint := screenA118500Rows13440_13472++screenA118500Rows13472_13504
theorem screenA118500Block13440_13504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13440 screenA118500Boundary13504 screenA118500Rows13440_13504 :=
  screenA118500Block13440_13472.append screenA118500Block13472_13504

def screenA118500Rows13504_13568 : List CellEndpoint := screenA118500Rows13504_13536++screenA118500Rows13536_13568
theorem screenA118500Block13504_13568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13504 screenA118500Boundary13568 screenA118500Rows13504_13568 :=
  screenA118500Block13504_13536.append screenA118500Block13536_13568

def screenA118500Rows13440_13568 : List CellEndpoint := screenA118500Rows13440_13504++screenA118500Rows13504_13568
theorem screenA118500Block13440_13568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13440 screenA118500Boundary13568 screenA118500Rows13440_13568 :=
  screenA118500Block13440_13504.append screenA118500Block13504_13568

def screenA118500Rows13312_13568 : List CellEndpoint := screenA118500Rows13312_13440++screenA118500Rows13440_13568
theorem screenA118500Block13312_13568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary13568 screenA118500Rows13312_13568 :=
  screenA118500Block13312_13440.append screenA118500Block13440_13568

def screenA118500Rows13568_13632 : List CellEndpoint := screenA118500Rows13568_13600++screenA118500Rows13600_13632
theorem screenA118500Block13568_13632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13568 screenA118500Boundary13632 screenA118500Rows13568_13632 :=
  screenA118500Block13568_13600.append screenA118500Block13600_13632

def screenA118500Rows13632_13696 : List CellEndpoint := screenA118500Rows13632_13664++screenA118500Rows13664_13696
theorem screenA118500Block13632_13696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13632 screenA118500Boundary13696 screenA118500Rows13632_13696 :=
  screenA118500Block13632_13664.append screenA118500Block13664_13696

def screenA118500Rows13568_13696 : List CellEndpoint := screenA118500Rows13568_13632++screenA118500Rows13632_13696
theorem screenA118500Block13568_13696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13568 screenA118500Boundary13696 screenA118500Rows13568_13696 :=
  screenA118500Block13568_13632.append screenA118500Block13632_13696

def screenA118500Rows13696_13760 : List CellEndpoint := screenA118500Rows13696_13728++screenA118500Rows13728_13760
theorem screenA118500Block13696_13760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13696 screenA118500Boundary13760 screenA118500Rows13696_13760 :=
  screenA118500Block13696_13728.append screenA118500Block13728_13760

def screenA118500Rows13760_13824 : List CellEndpoint := screenA118500Rows13760_13792++screenA118500Rows13792_13824
theorem screenA118500Block13760_13824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13760 screenA118500Boundary13824 screenA118500Rows13760_13824 :=
  screenA118500Block13760_13792.append screenA118500Block13792_13824

def screenA118500Rows13696_13824 : List CellEndpoint := screenA118500Rows13696_13760++screenA118500Rows13760_13824
theorem screenA118500Block13696_13824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13696 screenA118500Boundary13824 screenA118500Rows13696_13824 :=
  screenA118500Block13696_13760.append screenA118500Block13760_13824

def screenA118500Rows13568_13824 : List CellEndpoint := screenA118500Rows13568_13696++screenA118500Rows13696_13824
theorem screenA118500Block13568_13824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13568 screenA118500Boundary13824 screenA118500Rows13568_13824 :=
  screenA118500Block13568_13696.append screenA118500Block13696_13824

def screenA118500Rows13312_13824 : List CellEndpoint := screenA118500Rows13312_13568++screenA118500Rows13568_13824
theorem screenA118500Block13312_13824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary13824 screenA118500Rows13312_13824 :=
  screenA118500Block13312_13568.append screenA118500Block13568_13824

end V8.RealModel.ScreenGrid
