import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows13312_13344 : List CellEndpoint := [
  ⟨3620676,3899851⟩,
  ⟨3620636,3899815⟩,
  ⟨3620596,3899779⟩,
  ⟨3620556,3899742⟩,
  ⟨3620515,3899706⟩,
  ⟨3620475,3899670⟩,
  ⟨3620435,3899633⟩,
  ⟨3620395,3899597⟩,
  ⟨3620355,3899560⟩,
  ⟨3620315,3899524⟩,
  ⟨3620275,3899488⟩,
  ⟨3620235,3899451⟩,
  ⟨3620194,3899415⟩,
  ⟨3620154,3899379⟩,
  ⟨3620114,3899342⟩,
  ⟨3620074,3899306⟩,
  ⟨3620034,3899270⟩,
  ⟨3619994,3899233⟩,
  ⟨3619954,3899197⟩,
  ⟨3619914,3899161⟩,
  ⟨3619873,3899124⟩,
  ⟨3619833,3899088⟩,
  ⟨3619793,3899052⟩,
  ⟨3619753,3899015⟩,
  ⟨3619713,3898979⟩,
  ⟨3619673,3898943⟩,
  ⟨3619633,3898906⟩,
  ⟨3619593,3898870⟩,
  ⟨3619553,3898834⟩,
  ⟨3619513,3898798⟩,
  ⟨3619472,3898761⟩,
  ⟨3619432,3898725⟩
]

theorem screenA606900Block13312_13344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary13344 screenA606900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13312 screenA606900Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13344_13376 : List CellEndpoint := [
  ⟨3619392,3898689⟩,
  ⟨3619352,3898652⟩,
  ⟨3619312,3898616⟩,
  ⟨3619272,3898580⟩,
  ⟨3619232,3898543⟩,
  ⟨3619192,3898507⟩,
  ⟨3619152,3898471⟩,
  ⟨3619112,3898435⟩,
  ⟨3619072,3898398⟩,
  ⟨3619032,3898362⟩,
  ⟨3618992,3898326⟩,
  ⟨3618952,3898290⟩,
  ⟨3618912,3898253⟩,
  ⟨3618872,3898217⟩,
  ⟨3618831,3898181⟩,
  ⟨3618791,3898144⟩,
  ⟨3618751,3898108⟩,
  ⟨3618711,3898072⟩,
  ⟨3618671,3898036⟩,
  ⟨3618631,3897999⟩,
  ⟨3618591,3897963⟩,
  ⟨3618551,3897927⟩,
  ⟨3618511,3897891⟩,
  ⟨3618471,3897854⟩,
  ⟨3618431,3897818⟩,
  ⟨3618391,3897782⟩,
  ⟨3618351,3897746⟩,
  ⟨3618311,3897709⟩,
  ⟨3618271,3897673⟩,
  ⟨3618231,3897637⟩,
  ⟨3618191,3897601⟩,
  ⟨3618151,3897565⟩
]

theorem screenA606900Block13344_13376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13344 screenA606900Boundary13376 screenA606900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13344 screenA606900Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13376_13408 : List CellEndpoint := [
  ⟨3618111,3897528⟩,
  ⟨3618071,3897492⟩,
  ⟨3618031,3897456⟩,
  ⟨3617991,3897420⟩,
  ⟨3617951,3897383⟩,
  ⟨3617911,3897347⟩,
  ⟨3617871,3897311⟩,
  ⟨3617831,3897275⟩,
  ⟨3617791,3897239⟩,
  ⟨3617751,3897202⟩,
  ⟨3617711,3897166⟩,
  ⟨3617671,3897130⟩,
  ⟨3617631,3897094⟩,
  ⟨3617591,3897058⟩,
  ⟨3617551,3897021⟩,
  ⟨3617511,3896985⟩,
  ⟨3617471,3896949⟩,
  ⟨3617431,3896913⟩,
  ⟨3617391,3896877⟩,
  ⟨3617351,3896841⟩,
  ⟨3617311,3896804⟩,
  ⟨3617272,3896768⟩,
  ⟨3617232,3896732⟩,
  ⟨3617192,3896696⟩,
  ⟨3617152,3896660⟩,
  ⟨3617112,3896624⟩,
  ⟨3617072,3896587⟩,
  ⟨3617032,3896551⟩,
  ⟨3616992,3896515⟩,
  ⟨3616952,3896479⟩,
  ⟨3616912,3896443⟩,
  ⟨3616872,3896407⟩
]

theorem screenA606900Block13376_13408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13376 screenA606900Boundary13408 screenA606900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13376 screenA606900Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13408_13440 : List CellEndpoint := [
  ⟨3616832,3896370⟩,
  ⟨3616792,3896334⟩,
  ⟨3616752,3896298⟩,
  ⟨3616712,3896262⟩,
  ⟨3616672,3896226⟩,
  ⟨3616633,3896190⟩,
  ⟨3616593,3896154⟩,
  ⟨3616553,3896118⟩,
  ⟨3616513,3896081⟩,
  ⟨3616473,3896045⟩,
  ⟨3616433,3896009⟩,
  ⟨3616393,3895973⟩,
  ⟨3616353,3895937⟩,
  ⟨3616313,3895901⟩,
  ⟨3616273,3895865⟩,
  ⟨3616233,3895829⟩,
  ⟨3616194,3895792⟩,
  ⟨3616154,3895756⟩,
  ⟨3616114,3895720⟩,
  ⟨3616074,3895684⟩,
  ⟨3616034,3895648⟩,
  ⟨3615994,3895612⟩,
  ⟨3615954,3895576⟩,
  ⟨3615914,3895540⟩,
  ⟨3615874,3895504⟩,
  ⟨3615835,3895468⟩,
  ⟨3615795,3895432⟩,
  ⟨3615755,3895395⟩,
  ⟨3615715,3895359⟩,
  ⟨3615675,3895323⟩,
  ⟨3615635,3895287⟩,
  ⟨3615595,3895251⟩
]

theorem screenA606900Block13408_13440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13408 screenA606900Boundary13440 screenA606900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13408 screenA606900Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13440_13472 : List CellEndpoint := [
  ⟨3615555,3895215⟩,
  ⟨3615516,3895179⟩,
  ⟨3615476,3895143⟩,
  ⟨3615436,3895107⟩,
  ⟨3615396,3895071⟩,
  ⟨3615356,3895035⟩,
  ⟨3615316,3894999⟩,
  ⟨3615277,3894963⟩,
  ⟨3615237,3894927⟩,
  ⟨3615197,3894891⟩,
  ⟨3615157,3894855⟩,
  ⟨3615117,3894818⟩,
  ⟨3615077,3894782⟩,
  ⟨3615038,3894746⟩,
  ⟨3614998,3894710⟩,
  ⟨3614958,3894674⟩,
  ⟨3614918,3894638⟩,
  ⟨3614878,3894602⟩,
  ⟨3614838,3894566⟩,
  ⟨3614799,3894530⟩,
  ⟨3614759,3894494⟩,
  ⟨3614719,3894458⟩,
  ⟨3614679,3894422⟩,
  ⟨3614639,3894386⟩,
  ⟨3614600,3894350⟩,
  ⟨3614560,3894314⟩,
  ⟨3614520,3894278⟩,
  ⟨3614480,3894242⟩,
  ⟨3614440,3894206⟩,
  ⟨3614401,3894170⟩,
  ⟨3614361,3894134⟩,
  ⟨3614321,3894098⟩
]

theorem screenA606900Block13440_13472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13440 screenA606900Boundary13472 screenA606900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13440 screenA606900Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13472_13504 : List CellEndpoint := [
  ⟨3614281,3894062⟩,
  ⟨3614242,3894026⟩,
  ⟨3614202,3893990⟩,
  ⟨3614162,3893954⟩,
  ⟨3614122,3893918⟩,
  ⟨3614082,3893882⟩,
  ⟨3614043,3893846⟩,
  ⟨3614003,3893810⟩,
  ⟨3613963,3893774⟩,
  ⟨3613923,3893738⟩,
  ⟨3613884,3893702⟩,
  ⟨3613844,3893666⟩,
  ⟨3613804,3893630⟩,
  ⟨3613764,3893594⟩,
  ⟨3613725,3893558⟩,
  ⟨3613685,3893523⟩,
  ⟨3613645,3893487⟩,
  ⟨3613605,3893451⟩,
  ⟨3613566,3893415⟩,
  ⟨3613526,3893379⟩,
  ⟨3613486,3893343⟩,
  ⟨3613446,3893307⟩,
  ⟨3613407,3893271⟩,
  ⟨3613367,3893235⟩,
  ⟨3613327,3893199⟩,
  ⟨3613288,3893163⟩,
  ⟨3613248,3893127⟩,
  ⟨3613208,3893091⟩,
  ⟨3613168,3893055⟩,
  ⟨3613129,3893019⟩,
  ⟨3613089,3892983⟩,
  ⟨3613049,3892948⟩
]

theorem screenA606900Block13472_13504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13472 screenA606900Boundary13504 screenA606900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13472 screenA606900Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13504_13536 : List CellEndpoint := [
  ⟨3613010,3892912⟩,
  ⟨3612970,3892876⟩,
  ⟨3612930,3892840⟩,
  ⟨3612891,3892804⟩,
  ⟨3612851,3892768⟩,
  ⟨3612811,3892732⟩,
  ⟨3612771,3892696⟩,
  ⟨3612732,3892660⟩,
  ⟨3612692,3892624⟩,
  ⟨3612652,3892588⟩,
  ⟨3612613,3892553⟩,
  ⟨3612573,3892517⟩,
  ⟨3612533,3892481⟩,
  ⟨3612494,3892445⟩,
  ⟨3612454,3892409⟩,
  ⟨3612414,3892373⟩,
  ⟨3612375,3892337⟩,
  ⟨3612335,3892301⟩,
  ⟨3612295,3892265⟩,
  ⟨3612256,3892230⟩,
  ⟨3612216,3892194⟩,
  ⟨3612176,3892158⟩,
  ⟨3612137,3892122⟩,
  ⟨3612097,3892086⟩,
  ⟨3612058,3892050⟩,
  ⟨3612018,3892014⟩,
  ⟨3611978,3891979⟩,
  ⟨3611939,3891943⟩,
  ⟨3611899,3891907⟩,
  ⟨3611859,3891871⟩,
  ⟨3611820,3891835⟩,
  ⟨3611780,3891799⟩
]

theorem screenA606900Block13504_13536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13504 screenA606900Boundary13536 screenA606900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13504 screenA606900Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13536_13568 : List CellEndpoint := [
  ⟨3611740,3891763⟩,
  ⟨3611701,3891728⟩,
  ⟨3611661,3891692⟩,
  ⟨3611622,3891656⟩,
  ⟨3611582,3891620⟩,
  ⟨3611542,3891584⟩,
  ⟨3611503,3891548⟩,
  ⟨3611463,3891513⟩,
  ⟨3611423,3891477⟩,
  ⟨3611384,3891441⟩,
  ⟨3611344,3891405⟩,
  ⟨3611305,3891369⟩,
  ⟨3611265,3891334⟩,
  ⟨3611225,3891298⟩,
  ⟨3611186,3891262⟩,
  ⟨3611146,3891226⟩,
  ⟨3611107,3891190⟩,
  ⟨3611067,3891155⟩,
  ⟨3611027,3891119⟩,
  ⟨3610988,3891083⟩,
  ⟨3610948,3891047⟩,
  ⟨3610909,3891011⟩,
  ⟨3610869,3890976⟩,
  ⟨3610829,3890940⟩,
  ⟨3610790,3890904⟩,
  ⟨3610750,3890868⟩,
  ⟨3610711,3890832⟩,
  ⟨3610671,3890797⟩,
  ⟨3610632,3890761⟩,
  ⟨3610592,3890725⟩,
  ⟨3610552,3890689⟩,
  ⟨3610513,3890654⟩
]

theorem screenA606900Block13536_13568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13536 screenA606900Boundary13568 screenA606900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13536 screenA606900Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13568_13600 : List CellEndpoint := [
  ⟨3610473,3890618⟩,
  ⟨3610434,3890582⟩,
  ⟨3610394,3890546⟩,
  ⟨3610355,3890511⟩,
  ⟨3610315,3890475⟩,
  ⟨3610276,3890439⟩,
  ⟨3610236,3890403⟩,
  ⟨3610196,3890367⟩,
  ⟨3610157,3890332⟩,
  ⟨3610117,3890296⟩,
  ⟨3610078,3890260⟩,
  ⟨3610038,3890225⟩,
  ⟨3609999,3890189⟩,
  ⟨3609959,3890153⟩,
  ⟨3609920,3890117⟩,
  ⟨3609880,3890082⟩,
  ⟨3609841,3890046⟩,
  ⟨3609801,3890010⟩,
  ⟨3609762,3889974⟩,
  ⟨3609722,3889939⟩,
  ⟨3609682,3889903⟩,
  ⟨3609643,3889867⟩,
  ⟨3609603,3889832⟩,
  ⟨3609564,3889796⟩,
  ⟨3609524,3889760⟩,
  ⟨3609485,3889724⟩,
  ⟨3609445,3889689⟩,
  ⟨3609406,3889653⟩,
  ⟨3609366,3889617⟩,
  ⟨3609327,3889582⟩,
  ⟨3609287,3889546⟩,
  ⟨3609248,3889510⟩
]

theorem screenA606900Block13568_13600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13568 screenA606900Boundary13600 screenA606900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13568 screenA606900Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13600_13632 : List CellEndpoint := [
  ⟨3609208,3889474⟩,
  ⟨3609169,3889439⟩,
  ⟨3609130,3889403⟩,
  ⟨3609090,3889367⟩,
  ⟨3609051,3889332⟩,
  ⟨3609011,3889296⟩,
  ⟨3608972,3889260⟩,
  ⟨3608932,3889225⟩,
  ⟨3608893,3889189⟩,
  ⟨3608853,3889153⟩,
  ⟨3608814,3889118⟩,
  ⟨3608774,3889082⟩,
  ⟨3608735,3889046⟩,
  ⟨3608695,3889011⟩,
  ⟨3608656,3888975⟩,
  ⟨3608616,3888939⟩,
  ⟨3608577,3888904⟩,
  ⟨3608538,3888868⟩,
  ⟨3608498,3888832⟩,
  ⟨3608459,3888797⟩,
  ⟨3608419,3888761⟩,
  ⟨3608380,3888725⟩,
  ⟨3608340,3888690⟩,
  ⟨3608301,3888654⟩,
  ⟨3608261,3888619⟩,
  ⟨3608222,3888583⟩,
  ⟨3608183,3888547⟩,
  ⟨3608143,3888512⟩,
  ⟨3608104,3888476⟩,
  ⟨3608064,3888440⟩,
  ⟨3608025,3888405⟩,
  ⟨3607986,3888369⟩
]

theorem screenA606900Block13600_13632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13600 screenA606900Boundary13632 screenA606900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13600 screenA606900Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13632_13664 : List CellEndpoint := [
  ⟨3607946,3888334⟩,
  ⟨3607907,3888298⟩,
  ⟨3607867,3888262⟩,
  ⟨3607828,3888227⟩,
  ⟨3607789,3888191⟩,
  ⟨3607749,3888156⟩,
  ⟨3607710,3888120⟩,
  ⟨3607670,3888084⟩,
  ⟨3607631,3888049⟩,
  ⟨3607592,3888013⟩,
  ⟨3607552,3887978⟩,
  ⟨3607513,3887942⟩,
  ⟨3607473,3887906⟩,
  ⟨3607434,3887871⟩,
  ⟨3607395,3887835⟩,
  ⟨3607355,3887800⟩,
  ⟨3607316,3887764⟩,
  ⟨3607277,3887728⟩,
  ⟨3607237,3887693⟩,
  ⟨3607198,3887657⟩,
  ⟨3607158,3887622⟩,
  ⟨3607119,3887586⟩,
  ⟨3607080,3887551⟩,
  ⟨3607040,3887515⟩,
  ⟨3607001,3887479⟩,
  ⟨3606962,3887444⟩,
  ⟨3606922,3887408⟩,
  ⟨3606883,3887373⟩,
  ⟨3606844,3887337⟩,
  ⟨3606804,3887302⟩,
  ⟨3606765,3887266⟩,
  ⟨3606726,3887231⟩
]

theorem screenA606900Block13632_13664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13632 screenA606900Boundary13664 screenA606900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13632 screenA606900Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13664_13696 : List CellEndpoint := [
  ⟨3606686,3887195⟩,
  ⟨3606647,3887159⟩,
  ⟨3606608,3887124⟩,
  ⟨3606568,3887088⟩,
  ⟨3606529,3887053⟩,
  ⟨3606490,3887017⟩,
  ⟨3606450,3886982⟩,
  ⟨3606411,3886946⟩,
  ⟨3606372,3886911⟩,
  ⟨3606332,3886875⟩,
  ⟨3606293,3886840⟩,
  ⟨3606254,3886804⟩,
  ⟨3606214,3886769⟩,
  ⟨3606175,3886733⟩,
  ⟨3606136,3886698⟩,
  ⟨3606097,3886662⟩,
  ⟨3606057,3886627⟩,
  ⟨3606018,3886591⟩,
  ⟨3605979,3886556⟩,
  ⟨3605939,3886520⟩,
  ⟨3605900,3886485⟩,
  ⟨3605861,3886449⟩,
  ⟨3605821,3886414⟩,
  ⟨3605782,3886378⟩,
  ⟨3605743,3886343⟩,
  ⟨3605704,3886307⟩,
  ⟨3605664,3886272⟩,
  ⟨3605625,3886236⟩,
  ⟨3605586,3886201⟩,
  ⟨3605546,3886165⟩,
  ⟨3605507,3886130⟩,
  ⟨3605468,3886094⟩
]

theorem screenA606900Block13664_13696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13664 screenA606900Boundary13696 screenA606900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13664 screenA606900Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13696_13728 : List CellEndpoint := [
  ⟨3605429,3886059⟩,
  ⟨3605389,3886023⟩,
  ⟨3605350,3885988⟩,
  ⟨3605311,3885952⟩,
  ⟨3605272,3885917⟩,
  ⟨3605232,3885882⟩,
  ⟨3605193,3885846⟩,
  ⟨3605154,3885811⟩,
  ⟨3605115,3885775⟩,
  ⟨3605075,3885740⟩,
  ⟨3605036,3885704⟩,
  ⟨3604997,3885669⟩,
  ⟨3604958,3885633⟩,
  ⟨3604918,3885598⟩,
  ⟨3604879,3885563⟩,
  ⟨3604840,3885527⟩,
  ⟨3604801,3885492⟩,
  ⟨3604761,3885456⟩,
  ⟨3604722,3885421⟩,
  ⟨3604683,3885385⟩,
  ⟨3604644,3885350⟩,
  ⟨3604605,3885315⟩,
  ⟨3604565,3885279⟩,
  ⟨3604526,3885244⟩,
  ⟨3604487,3885208⟩,
  ⟨3604448,3885173⟩,
  ⟨3604408,3885137⟩,
  ⟨3604369,3885102⟩,
  ⟨3604330,3885067⟩,
  ⟨3604291,3885031⟩,
  ⟨3604252,3884996⟩,
  ⟨3604212,3884960⟩
]

theorem screenA606900Block13696_13728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13696 screenA606900Boundary13728 screenA606900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13696 screenA606900Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13728_13760 : List CellEndpoint := [
  ⟨3604173,3884925⟩,
  ⟨3604134,3884890⟩,
  ⟨3604095,3884854⟩,
  ⟨3604056,3884819⟩,
  ⟨3604016,3884783⟩,
  ⟨3603977,3884748⟩,
  ⟨3603938,3884713⟩,
  ⟨3603899,3884677⟩,
  ⟨3603860,3884642⟩,
  ⟨3603820,3884607⟩,
  ⟨3603781,3884571⟩,
  ⟨3603742,3884536⟩,
  ⟨3603703,3884500⟩,
  ⟨3603664,3884465⟩,
  ⟨3603625,3884430⟩,
  ⟨3603585,3884394⟩,
  ⟨3603546,3884359⟩,
  ⟨3603507,3884324⟩,
  ⟨3603468,3884288⟩,
  ⟨3603429,3884253⟩,
  ⟨3603390,3884218⟩,
  ⟨3603351,3884182⟩,
  ⟨3603311,3884147⟩,
  ⟨3603272,3884112⟩,
  ⟨3603233,3884076⟩,
  ⟨3603194,3884041⟩,
  ⟨3603155,3884006⟩,
  ⟨3603116,3883970⟩,
  ⟨3603077,3883935⟩,
  ⟨3603037,3883900⟩,
  ⟨3602998,3883864⟩,
  ⟨3602959,3883829⟩
]

theorem screenA606900Block13728_13760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13728 screenA606900Boundary13760 screenA606900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13728 screenA606900Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13760_13792 : List CellEndpoint := [
  ⟨3602920,3883794⟩,
  ⟨3602881,3883758⟩,
  ⟨3602842,3883723⟩,
  ⟨3602803,3883688⟩,
  ⟨3602764,3883652⟩,
  ⟨3602724,3883617⟩,
  ⟨3602685,3883582⟩,
  ⟨3602646,3883546⟩,
  ⟨3602607,3883511⟩,
  ⟨3602568,3883476⟩,
  ⟨3602529,3883440⟩,
  ⟨3602490,3883405⟩,
  ⟨3602451,3883370⟩,
  ⟨3602412,3883335⟩,
  ⟨3602373,3883299⟩,
  ⟨3602333,3883264⟩,
  ⟨3602294,3883229⟩,
  ⟨3602255,3883193⟩,
  ⟨3602216,3883158⟩,
  ⟨3602177,3883123⟩,
  ⟨3602138,3883088⟩,
  ⟨3602099,3883052⟩,
  ⟨3602060,3883017⟩,
  ⟨3602021,3882982⟩,
  ⟨3601982,3882946⟩,
  ⟨3601943,3882911⟩,
  ⟨3601904,3882876⟩,
  ⟨3601865,3882841⟩,
  ⟨3601825,3882805⟩,
  ⟨3601786,3882770⟩,
  ⟨3601747,3882735⟩,
  ⟨3601708,3882700⟩
]

theorem screenA606900Block13760_13792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13760 screenA606900Boundary13792 screenA606900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13760 screenA606900Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13792_13824 : List CellEndpoint := [
  ⟨3601669,3882664⟩,
  ⟨3601630,3882629⟩,
  ⟨3601591,3882594⟩,
  ⟨3601552,3882559⟩,
  ⟨3601513,3882523⟩,
  ⟨3601474,3882488⟩,
  ⟨3601435,3882453⟩,
  ⟨3601396,3882418⟩,
  ⟨3601357,3882382⟩,
  ⟨3601318,3882347⟩,
  ⟨3601279,3882312⟩,
  ⟨3601240,3882277⟩,
  ⟨3601201,3882242⟩,
  ⟨3601162,3882206⟩,
  ⟨3601123,3882171⟩,
  ⟨3601084,3882136⟩,
  ⟨3601045,3882101⟩,
  ⟨3601006,3882066⟩,
  ⟨3600967,3882030⟩,
  ⟨3600928,3881995⟩,
  ⟨3600889,3881960⟩,
  ⟨3600850,3881925⟩,
  ⟨3600811,3881889⟩,
  ⟨3600772,3881854⟩,
  ⟨3600733,3881819⟩,
  ⟨3600694,3881784⟩,
  ⟨3600655,3881749⟩,
  ⟨3600616,3881714⟩,
  ⟨3600577,3881678⟩,
  ⟨3600538,3881643⟩,
  ⟨3600499,3881608⟩,
  ⟨3600460,3881573⟩
]

theorem screenA606900Block13792_13824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13792 screenA606900Boundary13824 screenA606900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13792 screenA606900Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13312_13376 : List CellEndpoint := screenA606900Rows13312_13344++screenA606900Rows13344_13376
theorem screenA606900Block13312_13376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary13376 screenA606900Rows13312_13376 :=
  screenA606900Block13312_13344.append screenA606900Block13344_13376

def screenA606900Rows13376_13440 : List CellEndpoint := screenA606900Rows13376_13408++screenA606900Rows13408_13440
theorem screenA606900Block13376_13440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13376 screenA606900Boundary13440 screenA606900Rows13376_13440 :=
  screenA606900Block13376_13408.append screenA606900Block13408_13440

def screenA606900Rows13312_13440 : List CellEndpoint := screenA606900Rows13312_13376++screenA606900Rows13376_13440
theorem screenA606900Block13312_13440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary13440 screenA606900Rows13312_13440 :=
  screenA606900Block13312_13376.append screenA606900Block13376_13440

def screenA606900Rows13440_13504 : List CellEndpoint := screenA606900Rows13440_13472++screenA606900Rows13472_13504
theorem screenA606900Block13440_13504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13440 screenA606900Boundary13504 screenA606900Rows13440_13504 :=
  screenA606900Block13440_13472.append screenA606900Block13472_13504

def screenA606900Rows13504_13568 : List CellEndpoint := screenA606900Rows13504_13536++screenA606900Rows13536_13568
theorem screenA606900Block13504_13568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13504 screenA606900Boundary13568 screenA606900Rows13504_13568 :=
  screenA606900Block13504_13536.append screenA606900Block13536_13568

def screenA606900Rows13440_13568 : List CellEndpoint := screenA606900Rows13440_13504++screenA606900Rows13504_13568
theorem screenA606900Block13440_13568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13440 screenA606900Boundary13568 screenA606900Rows13440_13568 :=
  screenA606900Block13440_13504.append screenA606900Block13504_13568

def screenA606900Rows13312_13568 : List CellEndpoint := screenA606900Rows13312_13440++screenA606900Rows13440_13568
theorem screenA606900Block13312_13568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary13568 screenA606900Rows13312_13568 :=
  screenA606900Block13312_13440.append screenA606900Block13440_13568

def screenA606900Rows13568_13632 : List CellEndpoint := screenA606900Rows13568_13600++screenA606900Rows13600_13632
theorem screenA606900Block13568_13632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13568 screenA606900Boundary13632 screenA606900Rows13568_13632 :=
  screenA606900Block13568_13600.append screenA606900Block13600_13632

def screenA606900Rows13632_13696 : List CellEndpoint := screenA606900Rows13632_13664++screenA606900Rows13664_13696
theorem screenA606900Block13632_13696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13632 screenA606900Boundary13696 screenA606900Rows13632_13696 :=
  screenA606900Block13632_13664.append screenA606900Block13664_13696

def screenA606900Rows13568_13696 : List CellEndpoint := screenA606900Rows13568_13632++screenA606900Rows13632_13696
theorem screenA606900Block13568_13696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13568 screenA606900Boundary13696 screenA606900Rows13568_13696 :=
  screenA606900Block13568_13632.append screenA606900Block13632_13696

def screenA606900Rows13696_13760 : List CellEndpoint := screenA606900Rows13696_13728++screenA606900Rows13728_13760
theorem screenA606900Block13696_13760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13696 screenA606900Boundary13760 screenA606900Rows13696_13760 :=
  screenA606900Block13696_13728.append screenA606900Block13728_13760

def screenA606900Rows13760_13824 : List CellEndpoint := screenA606900Rows13760_13792++screenA606900Rows13792_13824
theorem screenA606900Block13760_13824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13760 screenA606900Boundary13824 screenA606900Rows13760_13824 :=
  screenA606900Block13760_13792.append screenA606900Block13792_13824

def screenA606900Rows13696_13824 : List CellEndpoint := screenA606900Rows13696_13760++screenA606900Rows13760_13824
theorem screenA606900Block13696_13824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13696 screenA606900Boundary13824 screenA606900Rows13696_13824 :=
  screenA606900Block13696_13760.append screenA606900Block13760_13824

def screenA606900Rows13568_13824 : List CellEndpoint := screenA606900Rows13568_13696++screenA606900Rows13696_13824
theorem screenA606900Block13568_13824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13568 screenA606900Boundary13824 screenA606900Rows13568_13824 :=
  screenA606900Block13568_13696.append screenA606900Block13696_13824

def screenA606900Rows13312_13824 : List CellEndpoint := screenA606900Rows13312_13568++screenA606900Rows13568_13824
theorem screenA606900Block13312_13824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary13824 screenA606900Rows13312_13824 :=
  screenA606900Block13312_13568.append screenA606900Block13568_13824

end V8.RealModel.ScreenGrid
