import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows15360_15392 : List CellEndpoint := [
  ⟨3083265,3409893⟩,
  ⟨3083223,3409858⟩,
  ⟨3083182,3409822⟩,
  ⟨3083141,3409787⟩,
  ⟨3083099,3409751⟩,
  ⟨3083058,3409716⟩,
  ⟨3083017,3409680⟩,
  ⟨3082976,3409645⟩,
  ⟨3082934,3409609⟩,
  ⟨3082893,3409574⟩,
  ⟨3082852,3409538⟩,
  ⟨3082810,3409503⟩,
  ⟨3082769,3409467⟩,
  ⟨3082728,3409432⟩,
  ⟨3082686,3409396⟩,
  ⟨3082645,3409361⟩,
  ⟨3082604,3409325⟩,
  ⟨3082563,3409290⟩,
  ⟨3082521,3409254⟩,
  ⟨3082480,3409219⟩,
  ⟨3082439,3409184⟩,
  ⟨3082398,3409148⟩,
  ⟨3082356,3409113⟩,
  ⟨3082315,3409077⟩,
  ⟨3082274,3409042⟩,
  ⟨3082232,3409006⟩,
  ⟨3082191,3408971⟩,
  ⟨3082150,3408935⟩,
  ⟨3082109,3408900⟩,
  ⟨3082067,3408864⟩,
  ⟨3082026,3408829⟩,
  ⟨3081985,3408793⟩
]

theorem screenA130300Block15360_15392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary15392 screenA130300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15360 screenA130300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15392_15424 : List CellEndpoint := [
  ⟨3081944,3408758⟩,
  ⟨3081902,3408723⟩,
  ⟨3081861,3408687⟩,
  ⟨3081820,3408652⟩,
  ⟨3081779,3408616⟩,
  ⟨3081737,3408581⟩,
  ⟨3081696,3408545⟩,
  ⟨3081655,3408510⟩,
  ⟨3081614,3408474⟩,
  ⟨3081572,3408439⟩,
  ⟨3081531,3408404⟩,
  ⟨3081490,3408368⟩,
  ⟨3081449,3408333⟩,
  ⟨3081408,3408297⟩,
  ⟨3081366,3408262⟩,
  ⟨3081325,3408226⟩,
  ⟨3081284,3408191⟩,
  ⟨3081243,3408156⟩,
  ⟨3081201,3408120⟩,
  ⟨3081160,3408085⟩,
  ⟨3081119,3408049⟩,
  ⟨3081078,3408014⟩,
  ⟨3081037,3407979⟩,
  ⟨3080995,3407943⟩,
  ⟨3080954,3407908⟩,
  ⟨3080913,3407872⟩,
  ⟨3080872,3407837⟩,
  ⟨3080830,3407802⟩,
  ⟨3080789,3407766⟩,
  ⟨3080748,3407731⟩,
  ⟨3080707,3407695⟩,
  ⟨3080666,3407660⟩
]

theorem screenA130300Block15392_15424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15392 screenA130300Boundary15424 screenA130300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15392 screenA130300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15424_15456 : List CellEndpoint := [
  ⟨3080624,3407625⟩,
  ⟨3080583,3407589⟩,
  ⟨3080542,3407554⟩,
  ⟨3080501,3407518⟩,
  ⟨3080460,3407483⟩,
  ⟨3080418,3407448⟩,
  ⟨3080377,3407412⟩,
  ⟨3080336,3407377⟩,
  ⟨3080295,3407342⟩,
  ⟨3080254,3407306⟩,
  ⟨3080213,3407271⟩,
  ⟨3080171,3407236⟩,
  ⟨3080130,3407200⟩,
  ⟨3080089,3407165⟩,
  ⟨3080048,3407129⟩,
  ⟨3080007,3407094⟩,
  ⟨3079965,3407059⟩,
  ⟨3079924,3407023⟩,
  ⟨3079883,3406988⟩,
  ⟨3079842,3406953⟩,
  ⟨3079801,3406917⟩,
  ⟨3079760,3406882⟩,
  ⟨3079719,3406847⟩,
  ⟨3079677,3406811⟩,
  ⟨3079636,3406776⟩,
  ⟨3079595,3406741⟩,
  ⟨3079554,3406705⟩,
  ⟨3079513,3406670⟩,
  ⟨3079472,3406635⟩,
  ⟨3079430,3406599⟩,
  ⟨3079389,3406564⟩,
  ⟨3079348,3406529⟩
]

theorem screenA130300Block15424_15456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15424 screenA130300Boundary15456 screenA130300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15424 screenA130300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15456_15488 : List CellEndpoint := [
  ⟨3079307,3406493⟩,
  ⟨3079266,3406458⟩,
  ⟨3079225,3406423⟩,
  ⟨3079184,3406387⟩,
  ⟨3079142,3406352⟩,
  ⟨3079101,3406317⟩,
  ⟨3079060,3406281⟩,
  ⟨3079019,3406246⟩,
  ⟨3078978,3406211⟩,
  ⟨3078937,3406175⟩,
  ⟨3078896,3406140⟩,
  ⟨3078855,3406105⟩,
  ⟨3078814,3406070⟩,
  ⟨3078772,3406034⟩,
  ⟨3078731,3405999⟩,
  ⟨3078690,3405964⟩,
  ⟨3078649,3405928⟩,
  ⟨3078608,3405893⟩,
  ⟨3078567,3405858⟩,
  ⟨3078526,3405823⟩,
  ⟨3078485,3405787⟩,
  ⟨3078444,3405752⟩,
  ⟨3078402,3405717⟩,
  ⟨3078361,3405681⟩,
  ⟨3078320,3405646⟩,
  ⟨3078279,3405611⟩,
  ⟨3078238,3405576⟩,
  ⟨3078197,3405540⟩,
  ⟨3078156,3405505⟩,
  ⟨3078115,3405470⟩,
  ⟨3078074,3405434⟩,
  ⟨3078033,3405399⟩
]

theorem screenA130300Block15456_15488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15456 screenA130300Boundary15488 screenA130300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15456 screenA130300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15488_15520 : List CellEndpoint := [
  ⟨3077992,3405364⟩,
  ⟨3077951,3405329⟩,
  ⟨3077909,3405293⟩,
  ⟨3077868,3405258⟩,
  ⟨3077827,3405223⟩,
  ⟨3077786,3405188⟩,
  ⟨3077745,3405152⟩,
  ⟨3077704,3405117⟩,
  ⟨3077663,3405082⟩,
  ⟨3077622,3405047⟩,
  ⟨3077581,3405011⟩,
  ⟨3077540,3404976⟩,
  ⟨3077499,3404941⟩,
  ⟨3077458,3404906⟩,
  ⟨3077417,3404871⟩,
  ⟨3077376,3404835⟩,
  ⟨3077335,3404800⟩,
  ⟨3077294,3404765⟩,
  ⟨3077253,3404730⟩,
  ⟨3077212,3404694⟩,
  ⟨3077171,3404659⟩,
  ⟨3077129,3404624⟩,
  ⟨3077088,3404589⟩,
  ⟨3077047,3404553⟩,
  ⟨3077006,3404518⟩,
  ⟨3076965,3404483⟩,
  ⟨3076924,3404448⟩,
  ⟨3076883,3404413⟩,
  ⟨3076842,3404377⟩,
  ⟨3076801,3404342⟩,
  ⟨3076760,3404307⟩,
  ⟨3076719,3404272⟩
]

theorem screenA130300Block15488_15520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15488 screenA130300Boundary15520 screenA130300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15488 screenA130300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15520_15552 : List CellEndpoint := [
  ⟨3076678,3404237⟩,
  ⟨3076637,3404201⟩,
  ⟨3076596,3404166⟩,
  ⟨3076555,3404131⟩,
  ⟨3076514,3404096⟩,
  ⟨3076473,3404061⟩,
  ⟨3076432,3404025⟩,
  ⟨3076391,3403990⟩,
  ⟨3076350,3403955⟩,
  ⟨3076309,3403920⟩,
  ⟨3076268,3403885⟩,
  ⟨3076227,3403850⟩,
  ⟨3076186,3403814⟩,
  ⟨3076145,3403779⟩,
  ⟨3076104,3403744⟩,
  ⟨3076063,3403709⟩,
  ⟨3076022,3403674⟩,
  ⟨3075981,3403639⟩,
  ⟨3075940,3403603⟩,
  ⟨3075899,3403568⟩,
  ⟨3075858,3403533⟩,
  ⟨3075817,3403498⟩,
  ⟨3075776,3403463⟩,
  ⟨3075735,3403428⟩,
  ⟨3075694,3403392⟩,
  ⟨3075653,3403357⟩,
  ⟨3075613,3403322⟩,
  ⟨3075572,3403287⟩,
  ⟨3075531,3403252⟩,
  ⟨3075490,3403217⟩,
  ⟨3075449,3403182⟩,
  ⟨3075408,3403146⟩
]

theorem screenA130300Block15520_15552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15520 screenA130300Boundary15552 screenA130300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15520 screenA130300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15552_15584 : List CellEndpoint := [
  ⟨3075367,3403111⟩,
  ⟨3075326,3403076⟩,
  ⟨3075285,3403041⟩,
  ⟨3075244,3403006⟩,
  ⟨3075203,3402971⟩,
  ⟨3075162,3402936⟩,
  ⟨3075121,3402901⟩,
  ⟨3075080,3402865⟩,
  ⟨3075039,3402830⟩,
  ⟨3074998,3402795⟩,
  ⟨3074957,3402760⟩,
  ⟨3074916,3402725⟩,
  ⟨3074875,3402690⟩,
  ⟨3074834,3402655⟩,
  ⟨3074794,3402620⟩,
  ⟨3074753,3402584⟩,
  ⟨3074712,3402549⟩,
  ⟨3074671,3402514⟩,
  ⟨3074630,3402479⟩,
  ⟨3074589,3402444⟩,
  ⟨3074548,3402409⟩,
  ⟨3074507,3402374⟩,
  ⟨3074466,3402339⟩,
  ⟨3074425,3402304⟩,
  ⟨3074384,3402269⟩,
  ⟨3074343,3402234⟩,
  ⟨3074303,3402198⟩,
  ⟨3074262,3402163⟩,
  ⟨3074221,3402128⟩,
  ⟨3074180,3402093⟩,
  ⟨3074139,3402058⟩,
  ⟨3074098,3402023⟩
]

theorem screenA130300Block15552_15584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15552 screenA130300Boundary15584 screenA130300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15552 screenA130300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15584_15616 : List CellEndpoint := [
  ⟨3074057,3401988⟩,
  ⟨3074016,3401953⟩,
  ⟨3073975,3401918⟩,
  ⟨3073934,3401883⟩,
  ⟨3073893,3401848⟩,
  ⟨3073853,3401813⟩,
  ⟨3073812,3401778⟩,
  ⟨3073771,3401742⟩,
  ⟨3073730,3401707⟩,
  ⟨3073689,3401672⟩,
  ⟨3073648,3401637⟩,
  ⟨3073607,3401602⟩,
  ⟨3073566,3401567⟩,
  ⟨3073526,3401532⟩,
  ⟨3073485,3401497⟩,
  ⟨3073444,3401462⟩,
  ⟨3073403,3401427⟩,
  ⟨3073362,3401392⟩,
  ⟨3073321,3401357⟩,
  ⟨3073280,3401322⟩,
  ⟨3073239,3401287⟩,
  ⟨3073199,3401252⟩,
  ⟨3073158,3401217⟩,
  ⟨3073117,3401182⟩,
  ⟨3073076,3401147⟩,
  ⟨3073035,3401112⟩,
  ⟨3072994,3401077⟩,
  ⟨3072953,3401042⟩,
  ⟨3072913,3401007⟩,
  ⟨3072872,3400972⟩,
  ⟨3072831,3400937⟩,
  ⟨3072790,3400902⟩
]

theorem screenA130300Block15584_15616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15584 screenA130300Boundary15616 screenA130300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15584 screenA130300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15616_15648 : List CellEndpoint := [
  ⟨3072749,3400867⟩,
  ⟨3072708,3400832⟩,
  ⟨3072668,3400797⟩,
  ⟨3072627,3400762⟩,
  ⟨3072586,3400727⟩,
  ⟨3072545,3400692⟩,
  ⟨3072504,3400657⟩,
  ⟨3072463,3400622⟩,
  ⟨3072423,3400587⟩,
  ⟨3072382,3400552⟩,
  ⟨3072341,3400517⟩,
  ⟨3072300,3400482⟩,
  ⟨3072259,3400447⟩,
  ⟨3072218,3400412⟩,
  ⟨3072178,3400377⟩,
  ⟨3072137,3400342⟩,
  ⟨3072096,3400307⟩,
  ⟨3072055,3400272⟩,
  ⟨3072014,3400237⟩,
  ⟨3071974,3400202⟩,
  ⟨3071933,3400167⟩,
  ⟨3071892,3400132⟩,
  ⟨3071851,3400097⟩,
  ⟨3071810,3400062⟩,
  ⟨3071770,3400027⟩,
  ⟨3071729,3399992⟩,
  ⟨3071688,3399957⟩,
  ⟨3071647,3399922⟩,
  ⟨3071606,3399887⟩,
  ⟨3071566,3399852⟩,
  ⟨3071525,3399817⟩,
  ⟨3071484,3399782⟩
]

theorem screenA130300Block15616_15648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15616 screenA130300Boundary15648 screenA130300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15616 screenA130300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15648_15680 : List CellEndpoint := [
  ⟨3071443,3399747⟩,
  ⟨3071403,3399712⟩,
  ⟨3071362,3399677⟩,
  ⟨3071321,3399642⟩,
  ⟨3071280,3399607⟩,
  ⟨3071239,3399572⟩,
  ⟨3071199,3399538⟩,
  ⟨3071158,3399503⟩,
  ⟨3071117,3399468⟩,
  ⟨3071076,3399433⟩,
  ⟨3071036,3399398⟩,
  ⟨3070995,3399363⟩,
  ⟨3070954,3399328⟩,
  ⟨3070913,3399293⟩,
  ⟨3070873,3399258⟩,
  ⟨3070832,3399223⟩,
  ⟨3070791,3399188⟩,
  ⟨3070750,3399153⟩,
  ⟨3070710,3399118⟩,
  ⟨3070669,3399083⟩,
  ⟨3070628,3399049⟩,
  ⟨3070587,3399014⟩,
  ⟨3070547,3398979⟩,
  ⟨3070506,3398944⟩,
  ⟨3070465,3398909⟩,
  ⟨3070424,3398874⟩,
  ⟨3070384,3398839⟩,
  ⟨3070343,3398804⟩,
  ⟨3070302,3398769⟩,
  ⟨3070262,3398734⟩,
  ⟨3070221,3398700⟩,
  ⟨3070180,3398665⟩
]

theorem screenA130300Block15648_15680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15648 screenA130300Boundary15680 screenA130300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15648 screenA130300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15680_15712 : List CellEndpoint := [
  ⟨3070139,3398630⟩,
  ⟨3070099,3398595⟩,
  ⟨3070058,3398560⟩,
  ⟨3070017,3398525⟩,
  ⟨3069977,3398490⟩,
  ⟨3069936,3398455⟩,
  ⟨3069895,3398420⟩,
  ⟨3069854,3398386⟩,
  ⟨3069814,3398351⟩,
  ⟨3069773,3398316⟩,
  ⟨3069732,3398281⟩,
  ⟨3069692,3398246⟩,
  ⟨3069651,3398211⟩,
  ⟨3069610,3398176⟩,
  ⟨3069569,3398142⟩,
  ⟨3069529,3398107⟩,
  ⟨3069488,3398072⟩,
  ⟨3069447,3398037⟩,
  ⟨3069407,3398002⟩,
  ⟨3069366,3397967⟩,
  ⟨3069325,3397932⟩,
  ⟨3069285,3397898⟩,
  ⟨3069244,3397863⟩,
  ⟨3069203,3397828⟩,
  ⟨3069163,3397793⟩,
  ⟨3069122,3397758⟩,
  ⟨3069081,3397723⟩,
  ⟨3069041,3397688⟩,
  ⟨3069000,3397654⟩,
  ⟨3068959,3397619⟩,
  ⟨3068919,3397584⟩,
  ⟨3068878,3397549⟩
]

theorem screenA130300Block15680_15712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15680 screenA130300Boundary15712 screenA130300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15680 screenA130300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15712_15744 : List CellEndpoint := [
  ⟨3068837,3397514⟩,
  ⟨3068797,3397479⟩,
  ⟨3068756,3397445⟩,
  ⟨3068715,3397410⟩,
  ⟨3068675,3397375⟩,
  ⟨3068634,3397340⟩,
  ⟨3068593,3397305⟩,
  ⟨3068553,3397271⟩,
  ⟨3068512,3397236⟩,
  ⟨3068471,3397201⟩,
  ⟨3068431,3397166⟩,
  ⟨3068390,3397131⟩,
  ⟨3068350,3397096⟩,
  ⟨3068309,3397062⟩,
  ⟨3068268,3397027⟩,
  ⟨3068228,3396992⟩,
  ⟨3068187,3396957⟩,
  ⟨3068146,3396922⟩,
  ⟨3068106,3396888⟩,
  ⟨3068065,3396853⟩,
  ⟨3068024,3396818⟩,
  ⟨3067984,3396783⟩,
  ⟨3067943,3396749⟩,
  ⟨3067903,3396714⟩,
  ⟨3067862,3396679⟩,
  ⟨3067821,3396644⟩,
  ⟨3067781,3396609⟩,
  ⟨3067740,3396575⟩,
  ⟨3067700,3396540⟩,
  ⟨3067659,3396505⟩,
  ⟨3067618,3396470⟩,
  ⟨3067578,3396436⟩
]

theorem screenA130300Block15712_15744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15712 screenA130300Boundary15744 screenA130300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15712 screenA130300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15744_15776 : List CellEndpoint := [
  ⟨3067537,3396401⟩,
  ⟨3067496,3396366⟩,
  ⟨3067456,3396331⟩,
  ⟨3067415,3396296⟩,
  ⟨3067375,3396262⟩,
  ⟨3067334,3396227⟩,
  ⟨3067293,3396192⟩,
  ⟨3067253,3396157⟩,
  ⟨3067212,3396123⟩,
  ⟨3067172,3396088⟩,
  ⟨3067131,3396053⟩,
  ⟨3067090,3396018⟩,
  ⟨3067050,3395984⟩,
  ⟨3067009,3395949⟩,
  ⟨3066969,3395914⟩,
  ⟨3066928,3395879⟩,
  ⟨3066888,3395845⟩,
  ⟨3066847,3395810⟩,
  ⟨3066806,3395775⟩,
  ⟨3066766,3395741⟩,
  ⟨3066725,3395706⟩,
  ⟨3066685,3395671⟩,
  ⟨3066644,3395636⟩,
  ⟨3066604,3395602⟩,
  ⟨3066563,3395567⟩,
  ⟨3066522,3395532⟩,
  ⟨3066482,3395497⟩,
  ⟨3066441,3395463⟩,
  ⟨3066401,3395428⟩,
  ⟨3066360,3395393⟩,
  ⟨3066320,3395359⟩,
  ⟨3066279,3395324⟩
]

theorem screenA130300Block15744_15776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15744 screenA130300Boundary15776 screenA130300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15744 screenA130300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15776_15808 : List CellEndpoint := [
  ⟨3066239,3395289⟩,
  ⟨3066198,3395254⟩,
  ⟨3066158,3395220⟩,
  ⟨3066117,3395185⟩,
  ⟨3066076,3395150⟩,
  ⟨3066036,3395116⟩,
  ⟨3065995,3395081⟩,
  ⟨3065955,3395046⟩,
  ⟨3065914,3395012⟩,
  ⟨3065874,3394977⟩,
  ⟨3065833,3394942⟩,
  ⟨3065793,3394908⟩,
  ⟨3065752,3394873⟩,
  ⟨3065712,3394838⟩,
  ⟨3065671,3394803⟩,
  ⟨3065631,3394769⟩,
  ⟨3065590,3394734⟩,
  ⟨3065550,3394699⟩,
  ⟨3065509,3394665⟩,
  ⟨3065469,3394630⟩,
  ⟨3065428,3394595⟩,
  ⟨3065388,3394561⟩,
  ⟨3065347,3394526⟩,
  ⟨3065307,3394491⟩,
  ⟨3065266,3394457⟩,
  ⟨3065225,3394422⟩,
  ⟨3065185,3394387⟩,
  ⟨3065144,3394353⟩,
  ⟨3065104,3394318⟩,
  ⟨3065063,3394284⟩,
  ⟨3065023,3394249⟩,
  ⟨3064983,3394214⟩
]

theorem screenA130300Block15776_15808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15776 screenA130300Boundary15808 screenA130300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15776 screenA130300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15808_15840 : List CellEndpoint := [
  ⟨3064942,3394180⟩,
  ⟨3064902,3394145⟩,
  ⟨3064861,3394110⟩,
  ⟨3064821,3394076⟩,
  ⟨3064780,3394041⟩,
  ⟨3064740,3394006⟩,
  ⟨3064699,3393972⟩,
  ⟨3064659,3393937⟩,
  ⟨3064618,3393902⟩,
  ⟨3064578,3393868⟩,
  ⟨3064537,3393833⟩,
  ⟨3064497,3393799⟩,
  ⟨3064456,3393764⟩,
  ⟨3064416,3393729⟩,
  ⟨3064375,3393695⟩,
  ⟨3064335,3393660⟩,
  ⟨3064294,3393625⟩,
  ⟨3064254,3393591⟩,
  ⟨3064213,3393556⟩,
  ⟨3064173,3393522⟩,
  ⟨3064133,3393487⟩,
  ⟨3064092,3393452⟩,
  ⟨3064052,3393418⟩,
  ⟨3064011,3393383⟩,
  ⟨3063971,3393349⟩,
  ⟨3063930,3393314⟩,
  ⟨3063890,3393279⟩,
  ⟨3063849,3393245⟩,
  ⟨3063809,3393210⟩,
  ⟨3063769,3393176⟩,
  ⟨3063728,3393141⟩,
  ⟨3063688,3393106⟩
]

theorem screenA130300Block15808_15840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15808 screenA130300Boundary15840 screenA130300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15808 screenA130300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15840_15872 : List CellEndpoint := [
  ⟨3063647,3393072⟩,
  ⟨3063607,3393037⟩,
  ⟨3063566,3393003⟩,
  ⟨3063526,3392968⟩,
  ⟨3063486,3392934⟩,
  ⟨3063445,3392899⟩,
  ⟨3063405,3392864⟩,
  ⟨3063364,3392830⟩,
  ⟨3063324,3392795⟩,
  ⟨3063283,3392761⟩,
  ⟨3063243,3392726⟩,
  ⟨3063203,3392692⟩,
  ⟨3063162,3392657⟩,
  ⟨3063122,3392622⟩,
  ⟨3063081,3392588⟩,
  ⟨3063041,3392553⟩,
  ⟨3063001,3392519⟩,
  ⟨3062960,3392484⟩,
  ⟨3062920,3392450⟩,
  ⟨3062879,3392415⟩,
  ⟨3062839,3392381⟩,
  ⟨3062799,3392346⟩,
  ⟨3062758,3392311⟩,
  ⟨3062718,3392277⟩,
  ⟨3062677,3392242⟩,
  ⟨3062637,3392208⟩,
  ⟨3062597,3392173⟩,
  ⟨3062556,3392139⟩,
  ⟨3062516,3392104⟩,
  ⟨3062476,3392070⟩,
  ⟨3062435,3392035⟩,
  ⟨3062395,3392001⟩
]

theorem screenA130300Block15840_15872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15840 screenA130300Boundary15872 screenA130300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 15840 screenA130300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows15360_15424 : List CellEndpoint := screenA130300Rows15360_15392++screenA130300Rows15392_15424
theorem screenA130300Block15360_15424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary15424 screenA130300Rows15360_15424 :=
  screenA130300Block15360_15392.append screenA130300Block15392_15424

def screenA130300Rows15424_15488 : List CellEndpoint := screenA130300Rows15424_15456++screenA130300Rows15456_15488
theorem screenA130300Block15424_15488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15424 screenA130300Boundary15488 screenA130300Rows15424_15488 :=
  screenA130300Block15424_15456.append screenA130300Block15456_15488

def screenA130300Rows15360_15488 : List CellEndpoint := screenA130300Rows15360_15424++screenA130300Rows15424_15488
theorem screenA130300Block15360_15488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary15488 screenA130300Rows15360_15488 :=
  screenA130300Block15360_15424.append screenA130300Block15424_15488

def screenA130300Rows15488_15552 : List CellEndpoint := screenA130300Rows15488_15520++screenA130300Rows15520_15552
theorem screenA130300Block15488_15552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15488 screenA130300Boundary15552 screenA130300Rows15488_15552 :=
  screenA130300Block15488_15520.append screenA130300Block15520_15552

def screenA130300Rows15552_15616 : List CellEndpoint := screenA130300Rows15552_15584++screenA130300Rows15584_15616
theorem screenA130300Block15552_15616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15552 screenA130300Boundary15616 screenA130300Rows15552_15616 :=
  screenA130300Block15552_15584.append screenA130300Block15584_15616

def screenA130300Rows15488_15616 : List CellEndpoint := screenA130300Rows15488_15552++screenA130300Rows15552_15616
theorem screenA130300Block15488_15616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15488 screenA130300Boundary15616 screenA130300Rows15488_15616 :=
  screenA130300Block15488_15552.append screenA130300Block15552_15616

def screenA130300Rows15360_15616 : List CellEndpoint := screenA130300Rows15360_15488++screenA130300Rows15488_15616
theorem screenA130300Block15360_15616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary15616 screenA130300Rows15360_15616 :=
  screenA130300Block15360_15488.append screenA130300Block15488_15616

def screenA130300Rows15616_15680 : List CellEndpoint := screenA130300Rows15616_15648++screenA130300Rows15648_15680
theorem screenA130300Block15616_15680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15616 screenA130300Boundary15680 screenA130300Rows15616_15680 :=
  screenA130300Block15616_15648.append screenA130300Block15648_15680

def screenA130300Rows15680_15744 : List CellEndpoint := screenA130300Rows15680_15712++screenA130300Rows15712_15744
theorem screenA130300Block15680_15744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15680 screenA130300Boundary15744 screenA130300Rows15680_15744 :=
  screenA130300Block15680_15712.append screenA130300Block15712_15744

def screenA130300Rows15616_15744 : List CellEndpoint := screenA130300Rows15616_15680++screenA130300Rows15680_15744
theorem screenA130300Block15616_15744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15616 screenA130300Boundary15744 screenA130300Rows15616_15744 :=
  screenA130300Block15616_15680.append screenA130300Block15680_15744

def screenA130300Rows15744_15808 : List CellEndpoint := screenA130300Rows15744_15776++screenA130300Rows15776_15808
theorem screenA130300Block15744_15808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15744 screenA130300Boundary15808 screenA130300Rows15744_15808 :=
  screenA130300Block15744_15776.append screenA130300Block15776_15808

def screenA130300Rows15808_15872 : List CellEndpoint := screenA130300Rows15808_15840++screenA130300Rows15840_15872
theorem screenA130300Block15808_15872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15808 screenA130300Boundary15872 screenA130300Rows15808_15872 :=
  screenA130300Block15808_15840.append screenA130300Block15840_15872

def screenA130300Rows15744_15872 : List CellEndpoint := screenA130300Rows15744_15808++screenA130300Rows15808_15872
theorem screenA130300Block15744_15872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15744 screenA130300Boundary15872 screenA130300Rows15744_15872 :=
  screenA130300Block15744_15808.append screenA130300Block15808_15872

def screenA130300Rows15616_15872 : List CellEndpoint := screenA130300Rows15616_15744++screenA130300Rows15744_15872
theorem screenA130300Block15616_15872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15616 screenA130300Boundary15872 screenA130300Rows15616_15872 :=
  screenA130300Block15616_15744.append screenA130300Block15744_15872

def screenA130300Rows15360_15872 : List CellEndpoint := screenA130300Rows15360_15616++screenA130300Rows15616_15872
theorem screenA130300Block15360_15872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary15872 screenA130300Rows15360_15872 :=
  screenA130300Block15360_15616.append screenA130300Block15616_15872

end V8.RealModel.ScreenGrid
