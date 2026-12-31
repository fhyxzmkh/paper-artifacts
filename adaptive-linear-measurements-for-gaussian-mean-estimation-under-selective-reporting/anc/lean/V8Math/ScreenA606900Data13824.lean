import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows13824_13856 : List CellEndpoint := [
  ⟨3600421,3881538⟩,
  ⟨3600382,3881502⟩,
  ⟨3600343,3881467⟩,
  ⟨3600304,3881432⟩,
  ⟨3600265,3881397⟩,
  ⟨3600226,3881362⟩,
  ⟨3600187,3881327⟩,
  ⟨3600148,3881291⟩,
  ⟨3600109,3881256⟩,
  ⟨3600070,3881221⟩,
  ⟨3600031,3881186⟩,
  ⟨3599992,3881151⟩,
  ⟨3599953,3881116⟩,
  ⟨3599914,3881080⟩,
  ⟨3599875,3881045⟩,
  ⟨3599836,3881010⟩,
  ⟨3599797,3880975⟩,
  ⟨3599758,3880940⟩,
  ⟨3599719,3880905⟩,
  ⟨3599681,3880870⟩,
  ⟨3599642,3880835⟩,
  ⟨3599603,3880799⟩,
  ⟨3599564,3880764⟩,
  ⟨3599525,3880729⟩,
  ⟨3599486,3880694⟩,
  ⟨3599447,3880659⟩,
  ⟨3599408,3880624⟩,
  ⟨3599369,3880589⟩,
  ⟨3599330,3880554⟩,
  ⟨3599291,3880518⟩,
  ⟨3599252,3880483⟩,
  ⟨3599213,3880448⟩
]

theorem screenA606900Block13824_13856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13824 screenA606900Boundary13856 screenA606900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13824 screenA606900Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13856_13888 : List CellEndpoint := [
  ⟨3599175,3880413⟩,
  ⟨3599136,3880378⟩,
  ⟨3599097,3880343⟩,
  ⟨3599058,3880308⟩,
  ⟨3599019,3880273⟩,
  ⟨3598980,3880238⟩,
  ⟨3598941,3880202⟩,
  ⟨3598902,3880167⟩,
  ⟨3598863,3880132⟩,
  ⟨3598824,3880097⟩,
  ⟨3598786,3880062⟩,
  ⟨3598747,3880027⟩,
  ⟨3598708,3879992⟩,
  ⟨3598669,3879957⟩,
  ⟨3598630,3879922⟩,
  ⟨3598591,3879887⟩,
  ⟨3598552,3879852⟩,
  ⟨3598513,3879817⟩,
  ⟨3598475,3879782⟩,
  ⟨3598436,3879746⟩,
  ⟨3598397,3879711⟩,
  ⟨3598358,3879676⟩,
  ⟨3598319,3879641⟩,
  ⟨3598280,3879606⟩,
  ⟨3598241,3879571⟩,
  ⟨3598202,3879536⟩,
  ⟨3598164,3879501⟩,
  ⟨3598125,3879466⟩,
  ⟨3598086,3879431⟩,
  ⟨3598047,3879396⟩,
  ⟨3598008,3879361⟩,
  ⟨3597969,3879326⟩
]

theorem screenA606900Block13856_13888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13856 screenA606900Boundary13888 screenA606900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13856 screenA606900Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13888_13920 : List CellEndpoint := [
  ⟨3597931,3879291⟩,
  ⟨3597892,3879256⟩,
  ⟨3597853,3879221⟩,
  ⟨3597814,3879186⟩,
  ⟨3597775,3879151⟩,
  ⟨3597736,3879116⟩,
  ⟨3597698,3879081⟩,
  ⟨3597659,3879046⟩,
  ⟨3597620,3879011⟩,
  ⟨3597581,3878976⟩,
  ⟨3597542,3878941⟩,
  ⟨3597503,3878906⟩,
  ⟨3597465,3878871⟩,
  ⟨3597426,3878836⟩,
  ⟨3597387,3878801⟩,
  ⟨3597348,3878766⟩,
  ⟨3597309,3878731⟩,
  ⟨3597271,3878696⟩,
  ⟨3597232,3878661⟩,
  ⟨3597193,3878626⟩,
  ⟨3597154,3878591⟩,
  ⟨3597115,3878556⟩,
  ⟨3597077,3878521⟩,
  ⟨3597038,3878486⟩,
  ⟨3596999,3878451⟩,
  ⟨3596960,3878416⟩,
  ⟨3596921,3878381⟩,
  ⟨3596883,3878346⟩,
  ⟨3596844,3878311⟩,
  ⟨3596805,3878276⟩,
  ⟨3596766,3878241⟩,
  ⟨3596728,3878206⟩
]

theorem screenA606900Block13888_13920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13888 screenA606900Boundary13920 screenA606900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13888 screenA606900Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13920_13952 : List CellEndpoint := [
  ⟨3596689,3878171⟩,
  ⟨3596650,3878136⟩,
  ⟨3596611,3878101⟩,
  ⟨3596573,3878066⟩,
  ⟨3596534,3878031⟩,
  ⟨3596495,3877996⟩,
  ⟨3596456,3877961⟩,
  ⟨3596417,3877926⟩,
  ⟨3596379,3877891⟩,
  ⟨3596340,3877856⟩,
  ⟨3596301,3877821⟩,
  ⟨3596262,3877787⟩,
  ⟨3596224,3877752⟩,
  ⟨3596185,3877717⟩,
  ⟨3596146,3877682⟩,
  ⟨3596108,3877647⟩,
  ⟨3596069,3877612⟩,
  ⟨3596030,3877577⟩,
  ⟨3595991,3877542⟩,
  ⟨3595953,3877507⟩,
  ⟨3595914,3877472⟩,
  ⟨3595875,3877437⟩,
  ⟨3595836,3877402⟩,
  ⟨3595798,3877367⟩,
  ⟨3595759,3877333⟩,
  ⟨3595720,3877298⟩,
  ⟨3595682,3877263⟩,
  ⟨3595643,3877228⟩,
  ⟨3595604,3877193⟩,
  ⟨3595565,3877158⟩,
  ⟨3595527,3877123⟩,
  ⟨3595488,3877088⟩
]

theorem screenA606900Block13920_13952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13920 screenA606900Boundary13952 screenA606900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13920 screenA606900Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13952_13984 : List CellEndpoint := [
  ⟨3595449,3877053⟩,
  ⟨3595411,3877018⟩,
  ⟨3595372,3876984⟩,
  ⟨3595333,3876949⟩,
  ⟨3595295,3876914⟩,
  ⟨3595256,3876879⟩,
  ⟨3595217,3876844⟩,
  ⟨3595178,3876809⟩,
  ⟨3595140,3876774⟩,
  ⟨3595101,3876739⟩,
  ⟨3595062,3876705⟩,
  ⟨3595024,3876670⟩,
  ⟨3594985,3876635⟩,
  ⟨3594946,3876600⟩,
  ⟨3594908,3876565⟩,
  ⟨3594869,3876530⟩,
  ⟨3594830,3876495⟩,
  ⟨3594792,3876461⟩,
  ⟨3594753,3876426⟩,
  ⟨3594714,3876391⟩,
  ⟨3594676,3876356⟩,
  ⟨3594637,3876321⟩,
  ⟨3594598,3876286⟩,
  ⟨3594560,3876251⟩,
  ⟨3594521,3876217⟩,
  ⟨3594483,3876182⟩,
  ⟨3594444,3876147⟩,
  ⟨3594405,3876112⟩,
  ⟨3594367,3876077⟩,
  ⟨3594328,3876042⟩,
  ⟨3594289,3876008⟩,
  ⟨3594251,3875973⟩
]

theorem screenA606900Block13952_13984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13952 screenA606900Boundary13984 screenA606900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13952 screenA606900Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13984_14016 : List CellEndpoint := [
  ⟨3594212,3875938⟩,
  ⟨3594173,3875903⟩,
  ⟨3594135,3875868⟩,
  ⟨3594096,3875834⟩,
  ⟨3594058,3875799⟩,
  ⟨3594019,3875764⟩,
  ⟨3593980,3875729⟩,
  ⟨3593942,3875694⟩,
  ⟨3593903,3875659⟩,
  ⟨3593864,3875625⟩,
  ⟨3593826,3875590⟩,
  ⟨3593787,3875555⟩,
  ⟨3593749,3875520⟩,
  ⟨3593710,3875486⟩,
  ⟨3593671,3875451⟩,
  ⟨3593633,3875416⟩,
  ⟨3593594,3875381⟩,
  ⟨3593556,3875346⟩,
  ⟨3593517,3875312⟩,
  ⟨3593478,3875277⟩,
  ⟨3593440,3875242⟩,
  ⟨3593401,3875207⟩,
  ⟨3593363,3875172⟩,
  ⟨3593324,3875138⟩,
  ⟨3593286,3875103⟩,
  ⟨3593247,3875068⟩,
  ⟨3593208,3875033⟩,
  ⟨3593170,3874999⟩,
  ⟨3593131,3874964⟩,
  ⟨3593093,3874929⟩,
  ⟨3593054,3874894⟩,
  ⟨3593016,3874860⟩
]

theorem screenA606900Block13984_14016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13984 screenA606900Boundary14016 screenA606900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13984 screenA606900Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14016_14048 : List CellEndpoint := [
  ⟨3592977,3874825⟩,
  ⟨3592938,3874790⟩,
  ⟨3592900,3874755⟩,
  ⟨3592861,3874721⟩,
  ⟨3592823,3874686⟩,
  ⟨3592784,3874651⟩,
  ⟨3592746,3874616⟩,
  ⟨3592707,3874582⟩,
  ⟨3592669,3874547⟩,
  ⟨3592630,3874512⟩,
  ⟨3592591,3874477⟩,
  ⟨3592553,3874443⟩,
  ⟨3592514,3874408⟩,
  ⟨3592476,3874373⟩,
  ⟨3592437,3874339⟩,
  ⟨3592399,3874304⟩,
  ⟨3592360,3874269⟩,
  ⟨3592322,3874234⟩,
  ⟨3592283,3874200⟩,
  ⟨3592245,3874165⟩,
  ⟨3592206,3874130⟩,
  ⟨3592168,3874096⟩,
  ⟨3592129,3874061⟩,
  ⟨3592091,3874026⟩,
  ⟨3592052,3873992⟩,
  ⟨3592014,3873957⟩,
  ⟨3591975,3873922⟩,
  ⟨3591937,3873887⟩,
  ⟨3591898,3873853⟩,
  ⟨3591860,3873818⟩,
  ⟨3591821,3873783⟩,
  ⟨3591783,3873749⟩
]

theorem screenA606900Block14016_14048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14016 screenA606900Boundary14048 screenA606900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14016 screenA606900Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14048_14080 : List CellEndpoint := [
  ⟨3591744,3873714⟩,
  ⟨3591706,3873679⟩,
  ⟨3591667,3873645⟩,
  ⟨3591629,3873610⟩,
  ⟨3591590,3873575⟩,
  ⟨3591552,3873541⟩,
  ⟨3591513,3873506⟩,
  ⟨3591475,3873471⟩,
  ⟨3591436,3873437⟩,
  ⟨3591398,3873402⟩,
  ⟨3591359,3873367⟩,
  ⟨3591321,3873333⟩,
  ⟨3591282,3873298⟩,
  ⟨3591244,3873263⟩,
  ⟨3591206,3873229⟩,
  ⟨3591167,3873194⟩,
  ⟨3591129,3873159⟩,
  ⟨3591090,3873125⟩,
  ⟨3591052,3873090⟩,
  ⟨3591013,3873056⟩,
  ⟨3590975,3873021⟩,
  ⟨3590936,3872986⟩,
  ⟨3590898,3872952⟩,
  ⟨3590859,3872917⟩,
  ⟨3590821,3872882⟩,
  ⟨3590783,3872848⟩,
  ⟨3590744,3872813⟩,
  ⟨3590706,3872778⟩,
  ⟨3590667,3872744⟩,
  ⟨3590629,3872709⟩,
  ⟨3590590,3872675⟩,
  ⟨3590552,3872640⟩
]

theorem screenA606900Block14048_14080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14048 screenA606900Boundary14080 screenA606900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14048 screenA606900Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14080_14112 : List CellEndpoint := [
  ⟨3590514,3872605⟩,
  ⟨3590475,3872571⟩,
  ⟨3590437,3872536⟩,
  ⟨3590398,3872502⟩,
  ⟨3590360,3872467⟩,
  ⟨3590321,3872432⟩,
  ⟨3590283,3872398⟩,
  ⟨3590245,3872363⟩,
  ⟨3590206,3872329⟩,
  ⟨3590168,3872294⟩,
  ⟨3590129,3872259⟩,
  ⟨3590091,3872225⟩,
  ⟨3590053,3872190⟩,
  ⟨3590014,3872156⟩,
  ⟨3589976,3872121⟩,
  ⟨3589937,3872087⟩,
  ⟨3589899,3872052⟩,
  ⟨3589861,3872017⟩,
  ⟨3589822,3871983⟩,
  ⟨3589784,3871948⟩,
  ⟨3589745,3871914⟩,
  ⟨3589707,3871879⟩,
  ⟨3589669,3871845⟩,
  ⟨3589630,3871810⟩,
  ⟨3589592,3871775⟩,
  ⟨3589554,3871741⟩,
  ⟨3589515,3871706⟩,
  ⟨3589477,3871672⟩,
  ⟨3589439,3871637⟩,
  ⟨3589400,3871603⟩,
  ⟨3589362,3871568⟩,
  ⟨3589323,3871534⟩
]

theorem screenA606900Block14080_14112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14080 screenA606900Boundary14112 screenA606900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14080 screenA606900Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14112_14144 : List CellEndpoint := [
  ⟨3589285,3871499⟩,
  ⟨3589247,3871465⟩,
  ⟨3589208,3871430⟩,
  ⟨3589170,3871395⟩,
  ⟨3589132,3871361⟩,
  ⟨3589093,3871326⟩,
  ⟨3589055,3871292⟩,
  ⟨3589017,3871257⟩,
  ⟨3588978,3871223⟩,
  ⟨3588940,3871188⟩,
  ⟨3588902,3871154⟩,
  ⟨3588863,3871119⟩,
  ⟨3588825,3871085⟩,
  ⟨3588787,3871050⟩,
  ⟨3588748,3871016⟩,
  ⟨3588710,3870981⟩,
  ⟨3588672,3870947⟩,
  ⟨3588633,3870912⟩,
  ⟨3588595,3870878⟩,
  ⟨3588557,3870843⟩,
  ⟨3588518,3870809⟩,
  ⟨3588480,3870774⟩,
  ⟨3588442,3870740⟩,
  ⟨3588403,3870705⟩,
  ⟨3588365,3870671⟩,
  ⟨3588327,3870636⟩,
  ⟨3588289,3870602⟩,
  ⟨3588250,3870567⟩,
  ⟨3588212,3870533⟩,
  ⟨3588174,3870498⟩,
  ⟨3588135,3870464⟩,
  ⟨3588097,3870429⟩
]

theorem screenA606900Block14112_14144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14112 screenA606900Boundary14144 screenA606900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14112 screenA606900Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14144_14176 : List CellEndpoint := [
  ⟨3588059,3870395⟩,
  ⟨3588020,3870360⟩,
  ⟨3587982,3870326⟩,
  ⟨3587944,3870292⟩,
  ⟨3587906,3870257⟩,
  ⟨3587867,3870223⟩,
  ⟨3587829,3870188⟩,
  ⟨3587791,3870154⟩,
  ⟨3587753,3870119⟩,
  ⟨3587714,3870085⟩,
  ⟨3587676,3870050⟩,
  ⟨3587638,3870016⟩,
  ⟨3587599,3869981⟩,
  ⟨3587561,3869947⟩,
  ⟨3587523,3869913⟩,
  ⟨3587485,3869878⟩,
  ⟨3587446,3869844⟩,
  ⟨3587408,3869809⟩,
  ⟨3587370,3869775⟩,
  ⟨3587332,3869740⟩,
  ⟨3587293,3869706⟩,
  ⟨3587255,3869672⟩,
  ⟨3587217,3869637⟩,
  ⟨3587179,3869603⟩,
  ⟨3587140,3869568⟩,
  ⟨3587102,3869534⟩,
  ⟨3587064,3869499⟩,
  ⟨3587026,3869465⟩,
  ⟨3586988,3869431⟩,
  ⟨3586949,3869396⟩,
  ⟨3586911,3869362⟩,
  ⟨3586873,3869327⟩
]

theorem screenA606900Block14144_14176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14144 screenA606900Boundary14176 screenA606900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14144 screenA606900Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14176_14208 : List CellEndpoint := [
  ⟨3586835,3869293⟩,
  ⟨3586796,3869259⟩,
  ⟨3586758,3869224⟩,
  ⟨3586720,3869190⟩,
  ⟨3586682,3869155⟩,
  ⟨3586644,3869121⟩,
  ⟨3586605,3869087⟩,
  ⟨3586567,3869052⟩,
  ⟨3586529,3869018⟩,
  ⟨3586491,3868983⟩,
  ⟨3586453,3868949⟩,
  ⟨3586414,3868915⟩,
  ⟨3586376,3868880⟩,
  ⟨3586338,3868846⟩,
  ⟨3586300,3868812⟩,
  ⟨3586262,3868777⟩,
  ⟨3586223,3868743⟩,
  ⟨3586185,3868708⟩,
  ⟨3586147,3868674⟩,
  ⟨3586109,3868640⟩,
  ⟨3586071,3868605⟩,
  ⟨3586033,3868571⟩,
  ⟨3585994,3868537⟩,
  ⟨3585956,3868502⟩,
  ⟨3585918,3868468⟩,
  ⟨3585880,3868434⟩,
  ⟨3585842,3868399⟩,
  ⟨3585804,3868365⟩,
  ⟨3585765,3868331⟩,
  ⟨3585727,3868296⟩,
  ⟨3585689,3868262⟩,
  ⟨3585651,3868228⟩
]

theorem screenA606900Block14176_14208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14176 screenA606900Boundary14208 screenA606900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14176 screenA606900Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14208_14240 : List CellEndpoint := [
  ⟨3585613,3868193⟩,
  ⟨3585575,3868159⟩,
  ⟨3585537,3868125⟩,
  ⟨3585498,3868090⟩,
  ⟨3585460,3868056⟩,
  ⟨3585422,3868022⟩,
  ⟨3585384,3867987⟩,
  ⟨3585346,3867953⟩,
  ⟨3585308,3867919⟩,
  ⟨3585270,3867884⟩,
  ⟨3585231,3867850⟩,
  ⟨3585193,3867816⟩,
  ⟨3585155,3867781⟩,
  ⟨3585117,3867747⟩,
  ⟨3585079,3867713⟩,
  ⟨3585041,3867679⟩,
  ⟨3585003,3867644⟩,
  ⟨3584965,3867610⟩,
  ⟨3584927,3867576⟩,
  ⟨3584888,3867541⟩,
  ⟨3584850,3867507⟩,
  ⟨3584812,3867473⟩,
  ⟨3584774,3867438⟩,
  ⟨3584736,3867404⟩,
  ⟨3584698,3867370⟩,
  ⟨3584660,3867336⟩,
  ⟨3584622,3867301⟩,
  ⟨3584584,3867267⟩,
  ⟨3584545,3867233⟩,
  ⟨3584507,3867199⟩,
  ⟨3584469,3867164⟩,
  ⟨3584431,3867130⟩
]

theorem screenA606900Block14208_14240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14208 screenA606900Boundary14240 screenA606900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14208 screenA606900Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14240_14272 : List CellEndpoint := [
  ⟨3584393,3867096⟩,
  ⟨3584355,3867061⟩,
  ⟨3584317,3867027⟩,
  ⟨3584279,3866993⟩,
  ⟨3584241,3866959⟩,
  ⟨3584203,3866924⟩,
  ⟨3584165,3866890⟩,
  ⟨3584127,3866856⟩,
  ⟨3584089,3866822⟩,
  ⟨3584050,3866787⟩,
  ⟨3584012,3866753⟩,
  ⟨3583974,3866719⟩,
  ⟨3583936,3866685⟩,
  ⟨3583898,3866650⟩,
  ⟨3583860,3866616⟩,
  ⟨3583822,3866582⟩,
  ⟨3583784,3866548⟩,
  ⟨3583746,3866514⟩,
  ⟨3583708,3866479⟩,
  ⟨3583670,3866445⟩,
  ⟨3583632,3866411⟩,
  ⟨3583594,3866377⟩,
  ⟨3583556,3866342⟩,
  ⟨3583518,3866308⟩,
  ⟨3583480,3866274⟩,
  ⟨3583442,3866240⟩,
  ⟨3583404,3866206⟩,
  ⟨3583366,3866171⟩,
  ⟨3583328,3866137⟩,
  ⟨3583290,3866103⟩,
  ⟨3583251,3866069⟩,
  ⟨3583213,3866035⟩
]

theorem screenA606900Block14240_14272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14240 screenA606900Boundary14272 screenA606900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14240 screenA606900Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14272_14304 : List CellEndpoint := [
  ⟨3583175,3866000⟩,
  ⟨3583137,3865966⟩,
  ⟨3583099,3865932⟩,
  ⟨3583061,3865898⟩,
  ⟨3583023,3865864⟩,
  ⟨3582985,3865829⟩,
  ⟨3582947,3865795⟩,
  ⟨3582909,3865761⟩,
  ⟨3582871,3865727⟩,
  ⟨3582833,3865693⟩,
  ⟨3582795,3865659⟩,
  ⟨3582757,3865624⟩,
  ⟨3582719,3865590⟩,
  ⟨3582681,3865556⟩,
  ⟨3582643,3865522⟩,
  ⟨3582605,3865488⟩,
  ⟨3582567,3865454⟩,
  ⟨3582529,3865419⟩,
  ⟨3582491,3865385⟩,
  ⟨3582453,3865351⟩,
  ⟨3582415,3865317⟩,
  ⟨3582377,3865283⟩,
  ⟨3582339,3865249⟩,
  ⟨3582302,3865214⟩,
  ⟨3582264,3865180⟩,
  ⟨3582226,3865146⟩,
  ⟨3582188,3865112⟩,
  ⟨3582150,3865078⟩,
  ⟨3582112,3865044⟩,
  ⟨3582074,3865010⟩,
  ⟨3582036,3864975⟩,
  ⟨3581998,3864941⟩
]

theorem screenA606900Block14272_14304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14272 screenA606900Boundary14304 screenA606900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14272 screenA606900Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14304_14336 : List CellEndpoint := [
  ⟨3581960,3864907⟩,
  ⟨3581922,3864873⟩,
  ⟨3581884,3864839⟩,
  ⟨3581846,3864805⟩,
  ⟨3581808,3864771⟩,
  ⟨3581770,3864737⟩,
  ⟨3581732,3864702⟩,
  ⟨3581694,3864668⟩,
  ⟨3581656,3864634⟩,
  ⟨3581618,3864600⟩,
  ⟨3581580,3864566⟩,
  ⟨3581543,3864532⟩,
  ⟨3581505,3864498⟩,
  ⟨3581467,3864464⟩,
  ⟨3581429,3864430⟩,
  ⟨3581391,3864396⟩,
  ⟨3581353,3864361⟩,
  ⟨3581315,3864327⟩,
  ⟨3581277,3864293⟩,
  ⟨3581239,3864259⟩,
  ⟨3581201,3864225⟩,
  ⟨3581163,3864191⟩,
  ⟨3581125,3864157⟩,
  ⟨3581088,3864123⟩,
  ⟨3581050,3864089⟩,
  ⟨3581012,3864055⟩,
  ⟨3580974,3864021⟩,
  ⟨3580936,3863987⟩,
  ⟨3580898,3863952⟩,
  ⟨3580860,3863918⟩,
  ⟨3580822,3863884⟩,
  ⟨3580784,3863850⟩
]

theorem screenA606900Block14304_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14304 screenA606900Boundary14336 screenA606900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14304 screenA606900Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13824_13888 : List CellEndpoint := screenA606900Rows13824_13856++screenA606900Rows13856_13888
theorem screenA606900Block13824_13888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13824 screenA606900Boundary13888 screenA606900Rows13824_13888 :=
  screenA606900Block13824_13856.append screenA606900Block13856_13888

def screenA606900Rows13888_13952 : List CellEndpoint := screenA606900Rows13888_13920++screenA606900Rows13920_13952
theorem screenA606900Block13888_13952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13888 screenA606900Boundary13952 screenA606900Rows13888_13952 :=
  screenA606900Block13888_13920.append screenA606900Block13920_13952

def screenA606900Rows13824_13952 : List CellEndpoint := screenA606900Rows13824_13888++screenA606900Rows13888_13952
theorem screenA606900Block13824_13952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13824 screenA606900Boundary13952 screenA606900Rows13824_13952 :=
  screenA606900Block13824_13888.append screenA606900Block13888_13952

def screenA606900Rows13952_14016 : List CellEndpoint := screenA606900Rows13952_13984++screenA606900Rows13984_14016
theorem screenA606900Block13952_14016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13952 screenA606900Boundary14016 screenA606900Rows13952_14016 :=
  screenA606900Block13952_13984.append screenA606900Block13984_14016

def screenA606900Rows14016_14080 : List CellEndpoint := screenA606900Rows14016_14048++screenA606900Rows14048_14080
theorem screenA606900Block14016_14080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14016 screenA606900Boundary14080 screenA606900Rows14016_14080 :=
  screenA606900Block14016_14048.append screenA606900Block14048_14080

def screenA606900Rows13952_14080 : List CellEndpoint := screenA606900Rows13952_14016++screenA606900Rows14016_14080
theorem screenA606900Block13952_14080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13952 screenA606900Boundary14080 screenA606900Rows13952_14080 :=
  screenA606900Block13952_14016.append screenA606900Block14016_14080

def screenA606900Rows13824_14080 : List CellEndpoint := screenA606900Rows13824_13952++screenA606900Rows13952_14080
theorem screenA606900Block13824_14080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13824 screenA606900Boundary14080 screenA606900Rows13824_14080 :=
  screenA606900Block13824_13952.append screenA606900Block13952_14080

def screenA606900Rows14080_14144 : List CellEndpoint := screenA606900Rows14080_14112++screenA606900Rows14112_14144
theorem screenA606900Block14080_14144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14080 screenA606900Boundary14144 screenA606900Rows14080_14144 :=
  screenA606900Block14080_14112.append screenA606900Block14112_14144

def screenA606900Rows14144_14208 : List CellEndpoint := screenA606900Rows14144_14176++screenA606900Rows14176_14208
theorem screenA606900Block14144_14208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14144 screenA606900Boundary14208 screenA606900Rows14144_14208 :=
  screenA606900Block14144_14176.append screenA606900Block14176_14208

def screenA606900Rows14080_14208 : List CellEndpoint := screenA606900Rows14080_14144++screenA606900Rows14144_14208
theorem screenA606900Block14080_14208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14080 screenA606900Boundary14208 screenA606900Rows14080_14208 :=
  screenA606900Block14080_14144.append screenA606900Block14144_14208

def screenA606900Rows14208_14272 : List CellEndpoint := screenA606900Rows14208_14240++screenA606900Rows14240_14272
theorem screenA606900Block14208_14272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14208 screenA606900Boundary14272 screenA606900Rows14208_14272 :=
  screenA606900Block14208_14240.append screenA606900Block14240_14272

def screenA606900Rows14272_14336 : List CellEndpoint := screenA606900Rows14272_14304++screenA606900Rows14304_14336
theorem screenA606900Block14272_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14272 screenA606900Boundary14336 screenA606900Rows14272_14336 :=
  screenA606900Block14272_14304.append screenA606900Block14304_14336

def screenA606900Rows14208_14336 : List CellEndpoint := screenA606900Rows14208_14272++screenA606900Rows14272_14336
theorem screenA606900Block14208_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14208 screenA606900Boundary14336 screenA606900Rows14208_14336 :=
  screenA606900Block14208_14272.append screenA606900Block14272_14336

def screenA606900Rows14080_14336 : List CellEndpoint := screenA606900Rows14080_14208++screenA606900Rows14208_14336
theorem screenA606900Block14080_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14080 screenA606900Boundary14336 screenA606900Rows14080_14336 :=
  screenA606900Block14080_14208.append screenA606900Block14208_14336

def screenA606900Rows13824_14336 : List CellEndpoint := screenA606900Rows13824_14080++screenA606900Rows14080_14336
theorem screenA606900Block13824_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13824 screenA606900Boundary14336 screenA606900Rows13824_14336 :=
  screenA606900Block13824_14080.append screenA606900Block14080_14336

end V8.RealModel.ScreenGrid
