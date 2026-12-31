import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows15360_15392 : List CellEndpoint := [
  ⟨3519747,3809298⟩,
  ⟨3519711,3809265⟩,
  ⟨3519675,3809233⟩,
  ⟨3519639,3809201⟩,
  ⟨3519603,3809169⟩,
  ⟨3519566,3809137⟩,
  ⟨3519530,3809105⟩,
  ⟨3519494,3809072⟩,
  ⟨3519458,3809040⟩,
  ⟨3519421,3809008⟩,
  ⟨3519385,3808976⟩,
  ⟨3519349,3808944⟩,
  ⟨3519313,3808911⟩,
  ⟨3519277,3808879⟩,
  ⟨3519240,3808847⟩,
  ⟨3519204,3808815⟩,
  ⟨3519168,3808783⟩,
  ⟨3519132,3808751⟩,
  ⟨3519095,3808718⟩,
  ⟨3519059,3808686⟩,
  ⟨3519023,3808654⟩,
  ⟨3518987,3808622⟩,
  ⟨3518951,3808590⟩,
  ⟨3518914,3808558⟩,
  ⟨3518878,3808526⟩,
  ⟨3518842,3808493⟩,
  ⟨3518806,3808461⟩,
  ⟨3518770,3808429⟩,
  ⟨3518734,3808397⟩,
  ⟨3518697,3808365⟩,
  ⟨3518661,3808333⟩,
  ⟨3518625,3808300⟩
]

theorem screenB558500Block15360_15392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary15392 screenB558500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15360 screenB558500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15392_15424 : List CellEndpoint := [
  ⟨3518589,3808268⟩,
  ⟨3518553,3808236⟩,
  ⟨3518516,3808204⟩,
  ⟨3518480,3808172⟩,
  ⟨3518444,3808140⟩,
  ⟨3518408,3808108⟩,
  ⟨3518372,3808076⟩,
  ⟨3518336,3808043⟩,
  ⟨3518299,3808011⟩,
  ⟨3518263,3807979⟩,
  ⟨3518227,3807947⟩,
  ⟨3518191,3807915⟩,
  ⟨3518155,3807883⟩,
  ⟨3518119,3807851⟩,
  ⟨3518082,3807819⟩,
  ⟨3518046,3807786⟩,
  ⟨3518010,3807754⟩,
  ⟨3517974,3807722⟩,
  ⟨3517938,3807690⟩,
  ⟨3517902,3807658⟩,
  ⟨3517866,3807626⟩,
  ⟨3517829,3807594⟩,
  ⟨3517793,3807562⟩,
  ⟨3517757,3807530⟩,
  ⟨3517721,3807498⟩,
  ⟨3517685,3807465⟩,
  ⟨3517649,3807433⟩,
  ⟨3517613,3807401⟩,
  ⟨3517577,3807369⟩,
  ⟨3517540,3807337⟩,
  ⟨3517504,3807305⟩,
  ⟨3517468,3807273⟩
]

theorem screenB558500Block15392_15424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15392 screenB558500Boundary15424 screenB558500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15392 screenB558500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15424_15456 : List CellEndpoint := [
  ⟨3517432,3807241⟩,
  ⟨3517396,3807209⟩,
  ⟨3517360,3807177⟩,
  ⟨3517324,3807145⟩,
  ⟨3517288,3807113⟩,
  ⟨3517251,3807081⟩,
  ⟨3517215,3807048⟩,
  ⟨3517179,3807016⟩,
  ⟨3517143,3806984⟩,
  ⟨3517107,3806952⟩,
  ⟨3517071,3806920⟩,
  ⟨3517035,3806888⟩,
  ⟨3516999,3806856⟩,
  ⟨3516963,3806824⟩,
  ⟨3516926,3806792⟩,
  ⟨3516890,3806760⟩,
  ⟨3516854,3806728⟩,
  ⟨3516818,3806696⟩,
  ⟨3516782,3806664⟩,
  ⟨3516746,3806632⟩,
  ⟨3516710,3806600⟩,
  ⟨3516674,3806568⟩,
  ⟨3516638,3806536⟩,
  ⟨3516602,3806504⟩,
  ⟨3516566,3806472⟩,
  ⟨3516529,3806439⟩,
  ⟨3516493,3806407⟩,
  ⟨3516457,3806375⟩,
  ⟨3516421,3806343⟩,
  ⟨3516385,3806311⟩,
  ⟨3516349,3806279⟩,
  ⟨3516313,3806247⟩
]

theorem screenB558500Block15424_15456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15424 screenB558500Boundary15456 screenB558500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15424 screenB558500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15456_15488 : List CellEndpoint := [
  ⟨3516277,3806215⟩,
  ⟨3516241,3806183⟩,
  ⟨3516205,3806151⟩,
  ⟨3516169,3806119⟩,
  ⟨3516133,3806087⟩,
  ⟨3516097,3806055⟩,
  ⟨3516061,3806023⟩,
  ⟨3516025,3805991⟩,
  ⟨3515988,3805959⟩,
  ⟨3515952,3805927⟩,
  ⟨3515916,3805895⟩,
  ⟨3515880,3805863⟩,
  ⟨3515844,3805831⟩,
  ⟨3515808,3805799⟩,
  ⟨3515772,3805767⟩,
  ⟨3515736,3805735⟩,
  ⟨3515700,3805703⟩,
  ⟨3515664,3805671⟩,
  ⟨3515628,3805639⟩,
  ⟨3515592,3805607⟩,
  ⟨3515556,3805575⟩,
  ⟨3515520,3805543⟩,
  ⟨3515484,3805511⟩,
  ⟨3515448,3805479⟩,
  ⟨3515412,3805447⟩,
  ⟨3515376,3805415⟩,
  ⟨3515340,3805383⟩,
  ⟨3515304,3805351⟩,
  ⟨3515268,3805319⟩,
  ⟨3515232,3805287⟩,
  ⟨3515196,3805256⟩,
  ⟨3515160,3805224⟩
]

theorem screenB558500Block15456_15488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15456 screenB558500Boundary15488 screenB558500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15456 screenB558500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15488_15520 : List CellEndpoint := [
  ⟨3515124,3805192⟩,
  ⟨3515088,3805160⟩,
  ⟨3515052,3805128⟩,
  ⟨3515016,3805096⟩,
  ⟨3514980,3805064⟩,
  ⟨3514944,3805032⟩,
  ⟨3514908,3805000⟩,
  ⟨3514872,3804968⟩,
  ⟨3514836,3804936⟩,
  ⟨3514800,3804904⟩,
  ⟨3514764,3804872⟩,
  ⟨3514728,3804840⟩,
  ⟨3514692,3804808⟩,
  ⟨3514656,3804776⟩,
  ⟨3514620,3804744⟩,
  ⟨3514584,3804712⟩,
  ⟨3514548,3804680⟩,
  ⟨3514512,3804649⟩,
  ⟨3514476,3804617⟩,
  ⟨3514440,3804585⟩,
  ⟨3514404,3804553⟩,
  ⟨3514368,3804521⟩,
  ⟨3514332,3804489⟩,
  ⟨3514296,3804457⟩,
  ⟨3514260,3804425⟩,
  ⟨3514224,3804393⟩,
  ⟨3514188,3804361⟩,
  ⟨3514152,3804329⟩,
  ⟨3514116,3804297⟩,
  ⟨3514080,3804265⟩,
  ⟨3514044,3804234⟩,
  ⟨3514008,3804202⟩
]

theorem screenB558500Block15488_15520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15488 screenB558500Boundary15520 screenB558500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15488 screenB558500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15520_15552 : List CellEndpoint := [
  ⟨3513972,3804170⟩,
  ⟨3513937,3804138⟩,
  ⟨3513901,3804106⟩,
  ⟨3513865,3804074⟩,
  ⟨3513829,3804042⟩,
  ⟨3513793,3804010⟩,
  ⟨3513757,3803978⟩,
  ⟨3513721,3803946⟩,
  ⟨3513685,3803915⟩,
  ⟨3513649,3803883⟩,
  ⟨3513613,3803851⟩,
  ⟨3513577,3803819⟩,
  ⟨3513541,3803787⟩,
  ⟨3513505,3803755⟩,
  ⟨3513469,3803723⟩,
  ⟨3513433,3803691⟩,
  ⟨3513398,3803660⟩,
  ⟨3513362,3803628⟩,
  ⟨3513326,3803596⟩,
  ⟨3513290,3803564⟩,
  ⟨3513254,3803532⟩,
  ⟨3513218,3803500⟩,
  ⟨3513182,3803468⟩,
  ⟨3513146,3803436⟩,
  ⟨3513110,3803405⟩,
  ⟨3513074,3803373⟩,
  ⟨3513038,3803341⟩,
  ⟨3513003,3803309⟩,
  ⟨3512967,3803277⟩,
  ⟨3512931,3803245⟩,
  ⟨3512895,3803213⟩,
  ⟨3512859,3803182⟩
]

theorem screenB558500Block15520_15552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15520 screenB558500Boundary15552 screenB558500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15520 screenB558500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15552_15584 : List CellEndpoint := [
  ⟨3512823,3803150⟩,
  ⟨3512787,3803118⟩,
  ⟨3512751,3803086⟩,
  ⟨3512715,3803054⟩,
  ⟨3512680,3803022⟩,
  ⟨3512644,3802991⟩,
  ⟨3512608,3802959⟩,
  ⟨3512572,3802927⟩,
  ⟨3512536,3802895⟩,
  ⟨3512500,3802863⟩,
  ⟨3512464,3802831⟩,
  ⟨3512428,3802800⟩,
  ⟨3512393,3802768⟩,
  ⟨3512357,3802736⟩,
  ⟨3512321,3802704⟩,
  ⟨3512285,3802672⟩,
  ⟨3512249,3802640⟩,
  ⟨3512213,3802609⟩,
  ⟨3512177,3802577⟩,
  ⟨3512142,3802545⟩,
  ⟨3512106,3802513⟩,
  ⟨3512070,3802481⟩,
  ⟨3512034,3802450⟩,
  ⟨3511998,3802418⟩,
  ⟨3511962,3802386⟩,
  ⟨3511926,3802354⟩,
  ⟨3511891,3802322⟩,
  ⟨3511855,3802291⟩,
  ⟨3511819,3802259⟩,
  ⟨3511783,3802227⟩,
  ⟨3511747,3802195⟩,
  ⟨3511711,3802163⟩
]

theorem screenB558500Block15552_15584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15552 screenB558500Boundary15584 screenB558500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15552 screenB558500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15584_15616 : List CellEndpoint := [
  ⟨3511676,3802132⟩,
  ⟨3511640,3802100⟩,
  ⟨3511604,3802068⟩,
  ⟨3511568,3802036⟩,
  ⟨3511532,3802005⟩,
  ⟨3511496,3801973⟩,
  ⟨3511461,3801941⟩,
  ⟨3511425,3801909⟩,
  ⟨3511389,3801877⟩,
  ⟨3511353,3801846⟩,
  ⟨3511317,3801814⟩,
  ⟨3511281,3801782⟩,
  ⟨3511246,3801750⟩,
  ⟨3511210,3801719⟩,
  ⟨3511174,3801687⟩,
  ⟨3511138,3801655⟩,
  ⟨3511102,3801623⟩,
  ⟨3511067,3801592⟩,
  ⟨3511031,3801560⟩,
  ⟨3510995,3801528⟩,
  ⟨3510959,3801496⟩,
  ⟨3510923,3801465⟩,
  ⟨3510888,3801433⟩,
  ⟨3510852,3801401⟩,
  ⟨3510816,3801369⟩,
  ⟨3510780,3801338⟩,
  ⟨3510744,3801306⟩,
  ⟨3510709,3801274⟩,
  ⟨3510673,3801242⟩,
  ⟨3510637,3801211⟩,
  ⟨3510601,3801179⟩,
  ⟨3510565,3801147⟩
]

theorem screenB558500Block15584_15616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15584 screenB558500Boundary15616 screenB558500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15584 screenB558500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15616_15648 : List CellEndpoint := [
  ⟨3510530,3801115⟩,
  ⟨3510494,3801084⟩,
  ⟨3510458,3801052⟩,
  ⟨3510422,3801020⟩,
  ⟨3510387,3800988⟩,
  ⟨3510351,3800957⟩,
  ⟨3510315,3800925⟩,
  ⟨3510279,3800893⟩,
  ⟨3510244,3800862⟩,
  ⟨3510208,3800830⟩,
  ⟨3510172,3800798⟩,
  ⟨3510136,3800766⟩,
  ⟨3510100,3800735⟩,
  ⟨3510065,3800703⟩,
  ⟨3510029,3800671⟩,
  ⟨3509993,3800640⟩,
  ⟨3509957,3800608⟩,
  ⟨3509922,3800576⟩,
  ⟨3509886,3800545⟩,
  ⟨3509850,3800513⟩,
  ⟨3509814,3800481⟩,
  ⟨3509779,3800449⟩,
  ⟨3509743,3800418⟩,
  ⟨3509707,3800386⟩,
  ⟨3509671,3800354⟩,
  ⟨3509636,3800323⟩,
  ⟨3509600,3800291⟩,
  ⟨3509564,3800259⟩,
  ⟨3509528,3800228⟩,
  ⟨3509493,3800196⟩,
  ⟨3509457,3800164⟩,
  ⟨3509421,3800133⟩
]

theorem screenB558500Block15616_15648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15616 screenB558500Boundary15648 screenB558500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15616 screenB558500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15648_15680 : List CellEndpoint := [
  ⟨3509386,3800101⟩,
  ⟨3509350,3800069⟩,
  ⟨3509314,3800038⟩,
  ⟨3509278,3800006⟩,
  ⟨3509243,3799974⟩,
  ⟨3509207,3799943⟩,
  ⟨3509171,3799911⟩,
  ⟨3509136,3799879⟩,
  ⟨3509100,3799848⟩,
  ⟨3509064,3799816⟩,
  ⟨3509028,3799784⟩,
  ⟨3508993,3799753⟩,
  ⟨3508957,3799721⟩,
  ⟨3508921,3799689⟩,
  ⟨3508886,3799658⟩,
  ⟨3508850,3799626⟩,
  ⟨3508814,3799594⟩,
  ⟨3508779,3799563⟩,
  ⟨3508743,3799531⟩,
  ⟨3508707,3799499⟩,
  ⟨3508671,3799468⟩,
  ⟨3508636,3799436⟩,
  ⟨3508600,3799405⟩,
  ⟨3508564,3799373⟩,
  ⟨3508529,3799341⟩,
  ⟨3508493,3799310⟩,
  ⟨3508457,3799278⟩,
  ⟨3508422,3799246⟩,
  ⟨3508386,3799215⟩,
  ⟨3508350,3799183⟩,
  ⟨3508315,3799152⟩,
  ⟨3508279,3799120⟩
]

theorem screenB558500Block15648_15680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15648 screenB558500Boundary15680 screenB558500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15648 screenB558500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15680_15712 : List CellEndpoint := [
  ⟨3508243,3799088⟩,
  ⟨3508208,3799057⟩,
  ⟨3508172,3799025⟩,
  ⟨3508136,3798993⟩,
  ⟨3508101,3798962⟩,
  ⟨3508065,3798930⟩,
  ⟨3508029,3798899⟩,
  ⟨3507994,3798867⟩,
  ⟨3507958,3798835⟩,
  ⟨3507922,3798804⟩,
  ⟨3507887,3798772⟩,
  ⟨3507851,3798741⟩,
  ⟨3507816,3798709⟩,
  ⟨3507780,3798677⟩,
  ⟨3507744,3798646⟩,
  ⟨3507709,3798614⟩,
  ⟨3507673,3798583⟩,
  ⟨3507637,3798551⟩,
  ⟨3507602,3798520⟩,
  ⟨3507566,3798488⟩,
  ⟨3507530,3798456⟩,
  ⟨3507495,3798425⟩,
  ⟨3507459,3798393⟩,
  ⟨3507424,3798362⟩,
  ⟨3507388,3798330⟩,
  ⟨3507352,3798299⟩,
  ⟨3507317,3798267⟩,
  ⟨3507281,3798235⟩,
  ⟨3507245,3798204⟩,
  ⟨3507210,3798172⟩,
  ⟨3507174,3798141⟩,
  ⟨3507139,3798109⟩
]

theorem screenB558500Block15680_15712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15680 screenB558500Boundary15712 screenB558500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15680 screenB558500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15712_15744 : List CellEndpoint := [
  ⟨3507103,3798078⟩,
  ⟨3507067,3798046⟩,
  ⟨3507032,3798014⟩,
  ⟨3506996,3797983⟩,
  ⟨3506961,3797951⟩,
  ⟨3506925,3797920⟩,
  ⟨3506889,3797888⟩,
  ⟨3506854,3797857⟩,
  ⟨3506818,3797825⟩,
  ⟨3506783,3797794⟩,
  ⟨3506747,3797762⟩,
  ⟨3506711,3797731⟩,
  ⟨3506676,3797699⟩,
  ⟨3506640,3797667⟩,
  ⟨3506605,3797636⟩,
  ⟨3506569,3797604⟩,
  ⟨3506534,3797573⟩,
  ⟨3506498,3797541⟩,
  ⟨3506462,3797510⟩,
  ⟨3506427,3797478⟩,
  ⟨3506391,3797447⟩,
  ⟨3506356,3797415⟩,
  ⟨3506320,3797384⟩,
  ⟨3506285,3797352⟩,
  ⟨3506249,3797321⟩,
  ⟨3506213,3797289⟩,
  ⟨3506178,3797258⟩,
  ⟨3506142,3797226⟩,
  ⟨3506107,3797195⟩,
  ⟨3506071,3797163⟩,
  ⟨3506036,3797132⟩,
  ⟨3506000,3797100⟩
]

theorem screenB558500Block15712_15744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15712 screenB558500Boundary15744 screenB558500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15712 screenB558500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15744_15776 : List CellEndpoint := [
  ⟨3505965,3797069⟩,
  ⟨3505929,3797037⟩,
  ⟨3505893,3797006⟩,
  ⟨3505858,3796974⟩,
  ⟨3505822,3796943⟩,
  ⟨3505787,3796911⟩,
  ⟨3505751,3796880⟩,
  ⟨3505716,3796848⟩,
  ⟨3505680,3796817⟩,
  ⟨3505645,3796785⟩,
  ⟨3505609,3796754⟩,
  ⟨3505573,3796722⟩,
  ⟨3505538,3796691⟩,
  ⟨3505502,3796659⟩,
  ⟨3505467,3796628⟩,
  ⟨3505431,3796596⟩,
  ⟨3505396,3796565⟩,
  ⟨3505360,3796533⟩,
  ⟨3505325,3796502⟩,
  ⟨3505289,3796470⟩,
  ⟨3505254,3796439⟩,
  ⟨3505218,3796407⟩,
  ⟨3505183,3796376⟩,
  ⟨3505147,3796345⟩,
  ⟨3505112,3796313⟩,
  ⟨3505076,3796282⟩,
  ⟨3505041,3796250⟩,
  ⟨3505005,3796219⟩,
  ⟨3504970,3796187⟩,
  ⟨3504934,3796156⟩,
  ⟨3504899,3796124⟩,
  ⟨3504863,3796093⟩
]

theorem screenB558500Block15744_15776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15744 screenB558500Boundary15776 screenB558500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15744 screenB558500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15776_15808 : List CellEndpoint := [
  ⟨3504828,3796061⟩,
  ⟨3504792,3796030⟩,
  ⟨3504757,3795999⟩,
  ⟨3504721,3795967⟩,
  ⟨3504686,3795936⟩,
  ⟨3504650,3795904⟩,
  ⟨3504615,3795873⟩,
  ⟨3504579,3795841⟩,
  ⟨3504544,3795810⟩,
  ⟨3504508,3795778⟩,
  ⟨3504473,3795747⟩,
  ⟨3504437,3795716⟩,
  ⟨3504402,3795684⟩,
  ⟨3504366,3795653⟩,
  ⟨3504331,3795621⟩,
  ⟨3504295,3795590⟩,
  ⟨3504260,3795559⟩,
  ⟨3504224,3795527⟩,
  ⟨3504189,3795496⟩,
  ⟨3504153,3795464⟩,
  ⟨3504118,3795433⟩,
  ⟨3504083,3795401⟩,
  ⟨3504047,3795370⟩,
  ⟨3504012,3795339⟩,
  ⟨3503976,3795307⟩,
  ⟨3503941,3795276⟩,
  ⟨3503905,3795244⟩,
  ⟨3503870,3795213⟩,
  ⟨3503834,3795182⟩,
  ⟨3503799,3795150⟩,
  ⟨3503763,3795119⟩,
  ⟨3503728,3795087⟩
]

theorem screenB558500Block15776_15808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15776 screenB558500Boundary15808 screenB558500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15776 screenB558500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15808_15840 : List CellEndpoint := [
  ⟨3503693,3795056⟩,
  ⟨3503657,3795025⟩,
  ⟨3503622,3794993⟩,
  ⟨3503586,3794962⟩,
  ⟨3503551,3794931⟩,
  ⟨3503515,3794899⟩,
  ⟨3503480,3794868⟩,
  ⟨3503444,3794836⟩,
  ⟨3503409,3794805⟩,
  ⟨3503374,3794774⟩,
  ⟨3503338,3794742⟩,
  ⟨3503303,3794711⟩,
  ⟨3503267,3794680⟩,
  ⟨3503232,3794648⟩,
  ⟨3503197,3794617⟩,
  ⟨3503161,3794585⟩,
  ⟨3503126,3794554⟩,
  ⟨3503090,3794523⟩,
  ⟨3503055,3794491⟩,
  ⟨3503019,3794460⟩,
  ⟨3502984,3794429⟩,
  ⟨3502949,3794397⟩,
  ⟨3502913,3794366⟩,
  ⟨3502878,3794335⟩,
  ⟨3502842,3794303⟩,
  ⟨3502807,3794272⟩,
  ⟨3502772,3794241⟩,
  ⟨3502736,3794209⟩,
  ⟨3502701,3794178⟩,
  ⟨3502665,3794147⟩,
  ⟨3502630,3794115⟩,
  ⟨3502595,3794084⟩
]

theorem screenB558500Block15808_15840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15808 screenB558500Boundary15840 screenB558500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15808 screenB558500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15840_15872 : List CellEndpoint := [
  ⟨3502559,3794053⟩,
  ⟨3502524,3794021⟩,
  ⟨3502489,3793990⟩,
  ⟨3502453,3793959⟩,
  ⟨3502418,3793927⟩,
  ⟨3502382,3793896⟩,
  ⟨3502347,3793865⟩,
  ⟨3502312,3793833⟩,
  ⟨3502276,3793802⟩,
  ⟨3502241,3793771⟩,
  ⟨3502206,3793739⟩,
  ⟨3502170,3793708⟩,
  ⟨3502135,3793677⟩,
  ⟨3502099,3793645⟩,
  ⟨3502064,3793614⟩,
  ⟨3502029,3793583⟩,
  ⟨3501993,3793551⟩,
  ⟨3501958,3793520⟩,
  ⟨3501923,3793489⟩,
  ⟨3501887,3793457⟩,
  ⟨3501852,3793426⟩,
  ⟨3501817,3793395⟩,
  ⟨3501781,3793364⟩,
  ⟨3501746,3793332⟩,
  ⟨3501711,3793301⟩,
  ⟨3501675,3793270⟩,
  ⟨3501640,3793238⟩,
  ⟨3501604,3793207⟩,
  ⟨3501569,3793176⟩,
  ⟨3501534,3793145⟩,
  ⟨3501498,3793113⟩,
  ⟨3501463,3793082⟩
]

theorem screenB558500Block15840_15872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15840 screenB558500Boundary15872 screenB558500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15840 screenB558500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15872_15904 : List CellEndpoint := [
  ⟨3501428,3793051⟩,
  ⟨3501392,3793019⟩,
  ⟨3501357,3792988⟩,
  ⟨3501322,3792957⟩,
  ⟨3501287,3792926⟩,
  ⟨3501251,3792894⟩,
  ⟨3501216,3792863⟩,
  ⟨3501181,3792832⟩,
  ⟨3501145,3792801⟩,
  ⟨3501110,3792769⟩,
  ⟨3501075,3792738⟩,
  ⟨3501039,3792707⟩,
  ⟨3501004,3792676⟩,
  ⟨3500969,3792644⟩,
  ⟨3500933,3792613⟩,
  ⟨3500898,3792582⟩,
  ⟨3500863,3792551⟩,
  ⟨3500827,3792519⟩,
  ⟨3500792,3792488⟩,
  ⟨3500757,3792457⟩,
  ⟨3500722,3792426⟩,
  ⟨3500686,3792394⟩,
  ⟨3500651,3792363⟩,
  ⟨3500616,3792332⟩,
  ⟨3500580,3792301⟩,
  ⟨3500545,3792269⟩,
  ⟨3500510,3792238⟩,
  ⟨3500475,3792207⟩,
  ⟨3500439,3792176⟩,
  ⟨3500404,3792144⟩,
  ⟨3500369,3792113⟩,
  ⟨3500333,3792082⟩
]

theorem screenB558500Block15872_15904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15872 screenB558500Boundary15904 screenB558500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15872 screenB558500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15904_15936 : List CellEndpoint := [
  ⟨3500298,3792051⟩,
  ⟨3500263,3792020⟩,
  ⟨3500228,3791988⟩,
  ⟨3500192,3791957⟩,
  ⟨3500157,3791926⟩,
  ⟨3500122,3791895⟩,
  ⟨3500086,3791863⟩,
  ⟨3500051,3791832⟩,
  ⟨3500016,3791801⟩,
  ⟨3499981,3791770⟩,
  ⟨3499945,3791739⟩,
  ⟨3499910,3791707⟩,
  ⟨3499875,3791676⟩,
  ⟨3499840,3791645⟩,
  ⟨3499804,3791614⟩,
  ⟨3499769,3791583⟩,
  ⟨3499734,3791551⟩,
  ⟨3499699,3791520⟩,
  ⟨3499663,3791489⟩,
  ⟨3499628,3791458⟩,
  ⟨3499593,3791427⟩,
  ⟨3499558,3791395⟩,
  ⟨3499522,3791364⟩,
  ⟨3499487,3791333⟩,
  ⟨3499452,3791302⟩,
  ⟨3499417,3791271⟩,
  ⟨3499381,3791240⟩,
  ⟨3499346,3791208⟩,
  ⟨3499311,3791177⟩,
  ⟨3499276,3791146⟩,
  ⟨3499240,3791115⟩,
  ⟨3499205,3791084⟩
]

theorem screenB558500Block15904_15936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15904 screenB558500Boundary15936 screenB558500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15904 screenB558500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15936_15968 : List CellEndpoint := [
  ⟨3499170,3791053⟩,
  ⟨3499135,3791021⟩,
  ⟨3499100,3790990⟩,
  ⟨3499064,3790959⟩,
  ⟨3499029,3790928⟩,
  ⟨3498994,3790897⟩,
  ⟨3498959,3790866⟩,
  ⟨3498923,3790834⟩,
  ⟨3498888,3790803⟩,
  ⟨3498853,3790772⟩,
  ⟨3498818,3790741⟩,
  ⟨3498783,3790710⟩,
  ⟨3498747,3790679⟩,
  ⟨3498712,3790648⟩,
  ⟨3498677,3790616⟩,
  ⟨3498642,3790585⟩,
  ⟨3498607,3790554⟩,
  ⟨3498571,3790523⟩,
  ⟨3498536,3790492⟩,
  ⟨3498501,3790461⟩,
  ⟨3498466,3790430⟩,
  ⟨3498431,3790398⟩,
  ⟨3498395,3790367⟩,
  ⟨3498360,3790336⟩,
  ⟨3498325,3790305⟩,
  ⟨3498290,3790274⟩,
  ⟨3498255,3790243⟩,
  ⟨3498220,3790212⟩,
  ⟨3498184,3790181⟩,
  ⟨3498149,3790149⟩,
  ⟨3498114,3790118⟩,
  ⟨3498079,3790087⟩
]

theorem screenB558500Block15936_15968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15936 screenB558500Boundary15968 screenB558500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15936 screenB558500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15968_16000 : List CellEndpoint := [
  ⟨3498044,3790056⟩,
  ⟨3498009,3790025⟩,
  ⟨3497973,3789994⟩,
  ⟨3497938,3789963⟩,
  ⟨3497903,3789932⟩,
  ⟨3497868,3789901⟩,
  ⟨3497833,3789869⟩,
  ⟨3497798,3789838⟩,
  ⟨3497762,3789807⟩,
  ⟨3497727,3789776⟩,
  ⟨3497692,3789745⟩,
  ⟨3497657,3789714⟩,
  ⟨3497622,3789683⟩,
  ⟨3497587,3789652⟩,
  ⟨3497552,3789621⟩,
  ⟨3497516,3789590⟩,
  ⟨3497481,3789559⟩,
  ⟨3497446,3789527⟩,
  ⟨3497411,3789496⟩,
  ⟨3497376,3789465⟩,
  ⟨3497341,3789434⟩,
  ⟨3497306,3789403⟩,
  ⟨3497270,3789372⟩,
  ⟨3497235,3789341⟩,
  ⟨3497200,3789310⟩,
  ⟨3497165,3789279⟩,
  ⟨3497130,3789248⟩,
  ⟨3497095,3789217⟩,
  ⟨3497060,3789186⟩,
  ⟨3497025,3789155⟩,
  ⟨3496989,3789124⟩,
  ⟨3496954,3789092⟩
]

theorem screenB558500Block15968_16000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15968 screenB558500Boundary16000 screenB558500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15968 screenB558500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16000_16032 : List CellEndpoint := [
  ⟨3496919,3789061⟩,
  ⟨3496884,3789030⟩,
  ⟨3496849,3788999⟩,
  ⟨3496814,3788968⟩,
  ⟨3496779,3788937⟩,
  ⟨3496744,3788906⟩,
  ⟨3496709,3788875⟩,
  ⟨3496673,3788844⟩,
  ⟨3496638,3788813⟩,
  ⟨3496603,3788782⟩,
  ⟨3496568,3788751⟩,
  ⟨3496533,3788720⟩,
  ⟨3496498,3788689⟩,
  ⟨3496463,3788658⟩,
  ⟨3496428,3788627⟩,
  ⟨3496393,3788596⟩,
  ⟨3496358,3788565⟩,
  ⟨3496323,3788534⟩,
  ⟨3496288,3788503⟩,
  ⟨3496252,3788472⟩,
  ⟨3496217,3788441⟩,
  ⟨3496182,3788410⟩,
  ⟨3496147,3788379⟩,
  ⟨3496112,3788348⟩,
  ⟨3496077,3788317⟩,
  ⟨3496042,3788286⟩,
  ⟨3496007,3788255⟩,
  ⟨3495972,3788223⟩,
  ⟨3495937,3788192⟩,
  ⟨3495902,3788161⟩,
  ⟨3495867,3788130⟩,
  ⟨3495832,3788099⟩
]

theorem screenB558500Block16000_16032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16000 screenB558500Boundary16032 screenB558500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16000 screenB558500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16032_16064 : List CellEndpoint := [
  ⟨3495797,3788068⟩,
  ⟨3495761,3788037⟩,
  ⟨3495726,3788006⟩,
  ⟨3495691,3787975⟩,
  ⟨3495656,3787944⟩,
  ⟨3495621,3787913⟩,
  ⟨3495586,3787882⟩,
  ⟨3495551,3787851⟩,
  ⟨3495516,3787821⟩,
  ⟨3495481,3787790⟩,
  ⟨3495446,3787759⟩,
  ⟨3495411,3787728⟩,
  ⟨3495376,3787697⟩,
  ⟨3495341,3787666⟩,
  ⟨3495306,3787635⟩,
  ⟨3495271,3787604⟩,
  ⟨3495236,3787573⟩,
  ⟨3495201,3787542⟩,
  ⟨3495166,3787511⟩,
  ⟨3495131,3787480⟩,
  ⟨3495096,3787449⟩,
  ⟨3495061,3787418⟩,
  ⟨3495026,3787387⟩,
  ⟨3494991,3787356⟩,
  ⟨3494956,3787325⟩,
  ⟨3494921,3787294⟩,
  ⟨3494886,3787263⟩,
  ⟨3494851,3787232⟩,
  ⟨3494816,3787201⟩,
  ⟨3494781,3787170⟩,
  ⟨3494746,3787139⟩,
  ⟨3494710,3787108⟩
]

theorem screenB558500Block16032_16064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16032 screenB558500Boundary16064 screenB558500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16032 screenB558500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16064_16096 : List CellEndpoint := [
  ⟨3494675,3787077⟩,
  ⟨3494640,3787046⟩,
  ⟨3494605,3787015⟩,
  ⟨3494570,3786984⟩,
  ⟨3494535,3786954⟩,
  ⟨3494500,3786923⟩,
  ⟨3494465,3786892⟩,
  ⟨3494430,3786861⟩,
  ⟨3494395,3786830⟩,
  ⟨3494360,3786799⟩,
  ⟨3494325,3786768⟩,
  ⟨3494290,3786737⟩,
  ⟨3494255,3786706⟩,
  ⟨3494220,3786675⟩,
  ⟨3494185,3786644⟩,
  ⟨3494151,3786613⟩,
  ⟨3494116,3786582⟩,
  ⟨3494081,3786551⟩,
  ⟨3494046,3786521⟩,
  ⟨3494011,3786490⟩,
  ⟨3493976,3786459⟩,
  ⟨3493941,3786428⟩,
  ⟨3493906,3786397⟩,
  ⟨3493871,3786366⟩,
  ⟨3493836,3786335⟩,
  ⟨3493801,3786304⟩,
  ⟨3493766,3786273⟩,
  ⟨3493731,3786242⟩,
  ⟨3493696,3786211⟩,
  ⟨3493661,3786181⟩,
  ⟨3493626,3786150⟩,
  ⟨3493591,3786119⟩
]

theorem screenB558500Block16064_16096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16064 screenB558500Boundary16096 screenB558500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16064 screenB558500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16096_16128 : List CellEndpoint := [
  ⟨3493556,3786088⟩,
  ⟨3493521,3786057⟩,
  ⟨3493486,3786026⟩,
  ⟨3493451,3785995⟩,
  ⟨3493416,3785964⟩,
  ⟨3493381,3785933⟩,
  ⟨3493346,3785903⟩,
  ⟨3493311,3785872⟩,
  ⟨3493276,3785841⟩,
  ⟨3493241,3785810⟩,
  ⟨3493207,3785779⟩,
  ⟨3493172,3785748⟩,
  ⟨3493137,3785717⟩,
  ⟨3493102,3785686⟩,
  ⟨3493067,3785656⟩,
  ⟨3493032,3785625⟩,
  ⟨3492997,3785594⟩,
  ⟨3492962,3785563⟩,
  ⟨3492927,3785532⟩,
  ⟨3492892,3785501⟩,
  ⟨3492857,3785470⟩,
  ⟨3492822,3785439⟩,
  ⟨3492787,3785409⟩,
  ⟨3492753,3785378⟩,
  ⟨3492718,3785347⟩,
  ⟨3492683,3785316⟩,
  ⟨3492648,3785285⟩,
  ⟨3492613,3785254⟩,
  ⟨3492578,3785223⟩,
  ⟨3492543,3785193⟩,
  ⟨3492508,3785162⟩,
  ⟨3492473,3785131⟩
]

theorem screenB558500Block16096_16128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16096 screenB558500Boundary16128 screenB558500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16096 screenB558500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16128_16160 : List CellEndpoint := [
  ⟨3492438,3785100⟩,
  ⟨3492403,3785069⟩,
  ⟨3492369,3785038⟩,
  ⟨3492334,3785008⟩,
  ⟨3492299,3784977⟩,
  ⟨3492264,3784946⟩,
  ⟨3492229,3784915⟩,
  ⟨3492194,3784884⟩,
  ⟨3492159,3784853⟩,
  ⟨3492124,3784823⟩,
  ⟨3492089,3784792⟩,
  ⟨3492055,3784761⟩,
  ⟨3492020,3784730⟩,
  ⟨3491985,3784699⟩,
  ⟨3491950,3784669⟩,
  ⟨3491915,3784638⟩,
  ⟨3491880,3784607⟩,
  ⟨3491845,3784576⟩,
  ⟨3491810,3784545⟩,
  ⟨3491776,3784514⟩,
  ⟨3491741,3784484⟩,
  ⟨3491706,3784453⟩,
  ⟨3491671,3784422⟩,
  ⟨3491636,3784391⟩,
  ⟨3491601,3784360⟩,
  ⟨3491566,3784330⟩,
  ⟨3491532,3784299⟩,
  ⟨3491497,3784268⟩,
  ⟨3491462,3784237⟩,
  ⟨3491427,3784207⟩,
  ⟨3491392,3784176⟩,
  ⟨3491357,3784145⟩
]

theorem screenB558500Block16128_16160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16128 screenB558500Boundary16160 screenB558500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16128 screenB558500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16160_16192 : List CellEndpoint := [
  ⟨3491322,3784114⟩,
  ⟨3491288,3784083⟩,
  ⟨3491253,3784053⟩,
  ⟨3491218,3784022⟩,
  ⟨3491183,3783991⟩,
  ⟨3491148,3783960⟩,
  ⟨3491113,3783929⟩,
  ⟨3491079,3783899⟩,
  ⟨3491044,3783868⟩,
  ⟨3491009,3783837⟩,
  ⟨3490974,3783806⟩,
  ⟨3490939,3783776⟩,
  ⟨3490904,3783745⟩,
  ⟨3490870,3783714⟩,
  ⟨3490835,3783683⟩,
  ⟨3490800,3783653⟩,
  ⟨3490765,3783622⟩,
  ⟨3490730,3783591⟩,
  ⟨3490695,3783560⟩,
  ⟨3490661,3783530⟩,
  ⟨3490626,3783499⟩,
  ⟨3490591,3783468⟩,
  ⟨3490556,3783437⟩,
  ⟨3490521,3783407⟩,
  ⟨3490487,3783376⟩,
  ⟨3490452,3783345⟩,
  ⟨3490417,3783314⟩,
  ⟨3490382,3783284⟩,
  ⟨3490347,3783253⟩,
  ⟨3490313,3783222⟩,
  ⟨3490278,3783191⟩,
  ⟨3490243,3783161⟩
]

theorem screenB558500Block16160_16192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16160 screenB558500Boundary16192 screenB558500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16160 screenB558500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16192_16224 : List CellEndpoint := [
  ⟨3490208,3783130⟩,
  ⟨3490173,3783099⟩,
  ⟨3490139,3783068⟩,
  ⟨3490104,3783038⟩,
  ⟨3490069,3783007⟩,
  ⟨3490034,3782976⟩,
  ⟨3490000,3782946⟩,
  ⟨3489965,3782915⟩,
  ⟨3489930,3782884⟩,
  ⟨3489895,3782853⟩,
  ⟨3489860,3782823⟩,
  ⟨3489826,3782792⟩,
  ⟨3489791,3782761⟩,
  ⟨3489756,3782731⟩,
  ⟨3489721,3782700⟩,
  ⟨3489687,3782669⟩,
  ⟨3489652,3782638⟩,
  ⟨3489617,3782608⟩,
  ⟨3489582,3782577⟩,
  ⟨3489548,3782546⟩,
  ⟨3489513,3782516⟩,
  ⟨3489478,3782485⟩,
  ⟨3489443,3782454⟩,
  ⟨3489408,3782424⟩,
  ⟨3489374,3782393⟩,
  ⟨3489339,3782362⟩,
  ⟨3489304,3782331⟩,
  ⟨3489269,3782301⟩,
  ⟨3489235,3782270⟩,
  ⟨3489200,3782239⟩,
  ⟨3489165,3782209⟩,
  ⟨3489131,3782178⟩
]

theorem screenB558500Block16192_16224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16192 screenB558500Boundary16224 screenB558500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16192 screenB558500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16224_16256 : List CellEndpoint := [
  ⟨3489096,3782147⟩,
  ⟨3489061,3782117⟩,
  ⟨3489026,3782086⟩,
  ⟨3488992,3782055⟩,
  ⟨3488957,3782025⟩,
  ⟨3488922,3781994⟩,
  ⟨3488887,3781963⟩,
  ⟨3488853,3781933⟩,
  ⟨3488818,3781902⟩,
  ⟨3488783,3781871⟩,
  ⟨3488748,3781841⟩,
  ⟨3488714,3781810⟩,
  ⟨3488679,3781779⟩,
  ⟨3488644,3781749⟩,
  ⟨3488610,3781718⟩,
  ⟨3488575,3781687⟩,
  ⟨3488540,3781657⟩,
  ⟨3488505,3781626⟩,
  ⟨3488471,3781595⟩,
  ⟨3488436,3781565⟩,
  ⟨3488401,3781534⟩,
  ⟨3488367,3781503⟩,
  ⟨3488332,3781473⟩,
  ⟨3488297,3781442⟩,
  ⟨3488262,3781412⟩,
  ⟨3488228,3781381⟩,
  ⟨3488193,3781350⟩,
  ⟨3488158,3781320⟩,
  ⟨3488124,3781289⟩,
  ⟨3488089,3781258⟩,
  ⟨3488054,3781228⟩,
  ⟨3488020,3781197⟩
]

theorem screenB558500Block16224_16256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16224 screenB558500Boundary16256 screenB558500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16224 screenB558500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16256_16288 : List CellEndpoint := [
  ⟨3487985,3781167⟩,
  ⟨3487950,3781136⟩,
  ⟨3487916,3781105⟩,
  ⟨3487881,3781075⟩,
  ⟨3487846,3781044⟩,
  ⟨3487811,3781013⟩,
  ⟨3487777,3780983⟩,
  ⟨3487742,3780952⟩,
  ⟨3487707,3780922⟩,
  ⟨3487673,3780891⟩,
  ⟨3487638,3780860⟩,
  ⟨3487603,3780830⟩,
  ⟨3487569,3780799⟩,
  ⟨3487534,3780769⟩,
  ⟨3487499,3780738⟩,
  ⟨3487465,3780707⟩,
  ⟨3487430,3780677⟩,
  ⟨3487395,3780646⟩,
  ⟨3487361,3780616⟩,
  ⟨3487326,3780585⟩,
  ⟨3487291,3780554⟩,
  ⟨3487257,3780524⟩,
  ⟨3487222,3780493⟩,
  ⟨3487187,3780463⟩,
  ⟨3487153,3780432⟩,
  ⟨3487118,3780401⟩,
  ⟨3487084,3780371⟩,
  ⟨3487049,3780340⟩,
  ⟨3487014,3780310⟩,
  ⟨3486980,3780279⟩,
  ⟨3486945,3780249⟩,
  ⟨3486910,3780218⟩
]

theorem screenB558500Block16256_16288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16256 screenB558500Boundary16288 screenB558500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16256 screenB558500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16288_16320 : List CellEndpoint := [
  ⟨3486876,3780187⟩,
  ⟨3486841,3780157⟩,
  ⟨3486806,3780126⟩,
  ⟨3486772,3780096⟩,
  ⟨3486737,3780065⟩,
  ⟨3486702,3780035⟩,
  ⟨3486668,3780004⟩,
  ⟨3486633,3779973⟩,
  ⟨3486599,3779943⟩,
  ⟨3486564,3779912⟩,
  ⟨3486529,3779882⟩,
  ⟨3486495,3779851⟩,
  ⟨3486460,3779821⟩,
  ⟨3486426,3779790⟩,
  ⟨3486391,3779760⟩,
  ⟨3486356,3779729⟩,
  ⟨3486322,3779698⟩,
  ⟨3486287,3779668⟩,
  ⟨3486252,3779637⟩,
  ⟨3486218,3779607⟩,
  ⟨3486183,3779576⟩,
  ⟨3486149,3779546⟩,
  ⟨3486114,3779515⟩,
  ⟨3486079,3779485⟩,
  ⟨3486045,3779454⟩,
  ⟨3486010,3779424⟩,
  ⟨3485976,3779393⟩,
  ⟨3485941,3779363⟩,
  ⟨3485906,3779332⟩,
  ⟨3485872,3779302⟩,
  ⟨3485837,3779271⟩,
  ⟨3485803,3779240⟩
]

theorem screenB558500Block16288_16320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16288 screenB558500Boundary16320 screenB558500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16288 screenB558500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16320_16352 : List CellEndpoint := [
  ⟨3485768,3779210⟩,
  ⟨3485734,3779179⟩,
  ⟨3485699,3779149⟩,
  ⟨3485664,3779118⟩,
  ⟨3485630,3779088⟩,
  ⟨3485595,3779057⟩,
  ⟨3485561,3779027⟩,
  ⟨3485526,3778996⟩,
  ⟨3485491,3778966⟩,
  ⟨3485457,3778935⟩,
  ⟨3485422,3778905⟩,
  ⟨3485388,3778874⟩,
  ⟨3485353,3778844⟩,
  ⟨3485319,3778813⟩,
  ⟨3485284,3778783⟩,
  ⟨3485250,3778752⟩,
  ⟨3485215,3778722⟩,
  ⟨3485180,3778691⟩,
  ⟨3485146,3778661⟩,
  ⟨3485111,3778630⟩,
  ⟨3485077,3778600⟩,
  ⟨3485042,3778569⟩,
  ⟨3485008,3778539⟩,
  ⟨3484973,3778508⟩,
  ⟨3484939,3778478⟩,
  ⟨3484904,3778448⟩,
  ⟨3484869,3778417⟩,
  ⟨3484835,3778387⟩,
  ⟨3484800,3778356⟩,
  ⟨3484766,3778326⟩,
  ⟨3484731,3778295⟩,
  ⟨3484697,3778265⟩
]

theorem screenB558500Block16320_16352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16320 screenB558500Boundary16352 screenB558500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16320 screenB558500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows16352_16384 : List CellEndpoint := [
  ⟨3484662,3778234⟩,
  ⟨3484628,3778204⟩,
  ⟨3484593,3778173⟩,
  ⟨3484559,3778143⟩,
  ⟨3484524,3778112⟩,
  ⟨3484490,3778082⟩,
  ⟨3484455,3778051⟩,
  ⟨3484421,3778021⟩,
  ⟨3484386,3777991⟩,
  ⟨3484352,3777960⟩,
  ⟨3484317,3777930⟩,
  ⟨3484283,3777899⟩,
  ⟨3484248,3777869⟩,
  ⟨3484214,3777838⟩,
  ⟨3484179,3777808⟩,
  ⟨3484145,3777777⟩,
  ⟨3484110,3777747⟩,
  ⟨3484076,3777717⟩,
  ⟨3484041,3777686⟩,
  ⟨3484007,3777656⟩,
  ⟨3483972,3777625⟩,
  ⟨3483938,3777595⟩,
  ⟨3483903,3777564⟩,
  ⟨3483869,3777534⟩,
  ⟨3483834,3777503⟩,
  ⟨3483800,3777473⟩,
  ⟨3483765,3777443⟩,
  ⟨3483731,3777412⟩,
  ⟨3483696,3777382⟩,
  ⟨3483662,3777351⟩,
  ⟨3483627,3777321⟩,
  ⟨3483593,3777291⟩
]

theorem screenB558500Block16352_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16352 screenB558500Boundary16384 screenB558500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 16352 screenB558500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15360_15424 : List CellEndpoint := screenB558500Rows15360_15392++screenB558500Rows15392_15424
theorem screenB558500Block15360_15424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary15424 screenB558500Rows15360_15424 :=
  screenB558500Block15360_15392.append screenB558500Block15392_15424

def screenB558500Rows15424_15488 : List CellEndpoint := screenB558500Rows15424_15456++screenB558500Rows15456_15488
theorem screenB558500Block15424_15488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15424 screenB558500Boundary15488 screenB558500Rows15424_15488 :=
  screenB558500Block15424_15456.append screenB558500Block15456_15488

def screenB558500Rows15360_15488 : List CellEndpoint := screenB558500Rows15360_15424++screenB558500Rows15424_15488
theorem screenB558500Block15360_15488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary15488 screenB558500Rows15360_15488 :=
  screenB558500Block15360_15424.append screenB558500Block15424_15488

def screenB558500Rows15488_15552 : List CellEndpoint := screenB558500Rows15488_15520++screenB558500Rows15520_15552
theorem screenB558500Block15488_15552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15488 screenB558500Boundary15552 screenB558500Rows15488_15552 :=
  screenB558500Block15488_15520.append screenB558500Block15520_15552

def screenB558500Rows15552_15616 : List CellEndpoint := screenB558500Rows15552_15584++screenB558500Rows15584_15616
theorem screenB558500Block15552_15616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15552 screenB558500Boundary15616 screenB558500Rows15552_15616 :=
  screenB558500Block15552_15584.append screenB558500Block15584_15616

def screenB558500Rows15488_15616 : List CellEndpoint := screenB558500Rows15488_15552++screenB558500Rows15552_15616
theorem screenB558500Block15488_15616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15488 screenB558500Boundary15616 screenB558500Rows15488_15616 :=
  screenB558500Block15488_15552.append screenB558500Block15552_15616

def screenB558500Rows15360_15616 : List CellEndpoint := screenB558500Rows15360_15488++screenB558500Rows15488_15616
theorem screenB558500Block15360_15616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary15616 screenB558500Rows15360_15616 :=
  screenB558500Block15360_15488.append screenB558500Block15488_15616

def screenB558500Rows15616_15680 : List CellEndpoint := screenB558500Rows15616_15648++screenB558500Rows15648_15680
theorem screenB558500Block15616_15680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15616 screenB558500Boundary15680 screenB558500Rows15616_15680 :=
  screenB558500Block15616_15648.append screenB558500Block15648_15680

def screenB558500Rows15680_15744 : List CellEndpoint := screenB558500Rows15680_15712++screenB558500Rows15712_15744
theorem screenB558500Block15680_15744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15680 screenB558500Boundary15744 screenB558500Rows15680_15744 :=
  screenB558500Block15680_15712.append screenB558500Block15712_15744

def screenB558500Rows15616_15744 : List CellEndpoint := screenB558500Rows15616_15680++screenB558500Rows15680_15744
theorem screenB558500Block15616_15744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15616 screenB558500Boundary15744 screenB558500Rows15616_15744 :=
  screenB558500Block15616_15680.append screenB558500Block15680_15744

def screenB558500Rows15744_15808 : List CellEndpoint := screenB558500Rows15744_15776++screenB558500Rows15776_15808
theorem screenB558500Block15744_15808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15744 screenB558500Boundary15808 screenB558500Rows15744_15808 :=
  screenB558500Block15744_15776.append screenB558500Block15776_15808

def screenB558500Rows15808_15872 : List CellEndpoint := screenB558500Rows15808_15840++screenB558500Rows15840_15872
theorem screenB558500Block15808_15872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15808 screenB558500Boundary15872 screenB558500Rows15808_15872 :=
  screenB558500Block15808_15840.append screenB558500Block15840_15872

def screenB558500Rows15744_15872 : List CellEndpoint := screenB558500Rows15744_15808++screenB558500Rows15808_15872
theorem screenB558500Block15744_15872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15744 screenB558500Boundary15872 screenB558500Rows15744_15872 :=
  screenB558500Block15744_15808.append screenB558500Block15808_15872

def screenB558500Rows15616_15872 : List CellEndpoint := screenB558500Rows15616_15744++screenB558500Rows15744_15872
theorem screenB558500Block15616_15872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15616 screenB558500Boundary15872 screenB558500Rows15616_15872 :=
  screenB558500Block15616_15744.append screenB558500Block15744_15872

def screenB558500Rows15360_15872 : List CellEndpoint := screenB558500Rows15360_15616++screenB558500Rows15616_15872
theorem screenB558500Block15360_15872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary15872 screenB558500Rows15360_15872 :=
  screenB558500Block15360_15616.append screenB558500Block15616_15872

def screenB558500Rows15872_15936 : List CellEndpoint := screenB558500Rows15872_15904++screenB558500Rows15904_15936
theorem screenB558500Block15872_15936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15872 screenB558500Boundary15936 screenB558500Rows15872_15936 :=
  screenB558500Block15872_15904.append screenB558500Block15904_15936

def screenB558500Rows15936_16000 : List CellEndpoint := screenB558500Rows15936_15968++screenB558500Rows15968_16000
theorem screenB558500Block15936_16000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15936 screenB558500Boundary16000 screenB558500Rows15936_16000 :=
  screenB558500Block15936_15968.append screenB558500Block15968_16000

def screenB558500Rows15872_16000 : List CellEndpoint := screenB558500Rows15872_15936++screenB558500Rows15936_16000
theorem screenB558500Block15872_16000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15872 screenB558500Boundary16000 screenB558500Rows15872_16000 :=
  screenB558500Block15872_15936.append screenB558500Block15936_16000

def screenB558500Rows16000_16064 : List CellEndpoint := screenB558500Rows16000_16032++screenB558500Rows16032_16064
theorem screenB558500Block16000_16064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16000 screenB558500Boundary16064 screenB558500Rows16000_16064 :=
  screenB558500Block16000_16032.append screenB558500Block16032_16064

def screenB558500Rows16064_16128 : List CellEndpoint := screenB558500Rows16064_16096++screenB558500Rows16096_16128
theorem screenB558500Block16064_16128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16064 screenB558500Boundary16128 screenB558500Rows16064_16128 :=
  screenB558500Block16064_16096.append screenB558500Block16096_16128

def screenB558500Rows16000_16128 : List CellEndpoint := screenB558500Rows16000_16064++screenB558500Rows16064_16128
theorem screenB558500Block16000_16128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16000 screenB558500Boundary16128 screenB558500Rows16000_16128 :=
  screenB558500Block16000_16064.append screenB558500Block16064_16128

def screenB558500Rows15872_16128 : List CellEndpoint := screenB558500Rows15872_16000++screenB558500Rows16000_16128
theorem screenB558500Block15872_16128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15872 screenB558500Boundary16128 screenB558500Rows15872_16128 :=
  screenB558500Block15872_16000.append screenB558500Block16000_16128

def screenB558500Rows16128_16192 : List CellEndpoint := screenB558500Rows16128_16160++screenB558500Rows16160_16192
theorem screenB558500Block16128_16192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16128 screenB558500Boundary16192 screenB558500Rows16128_16192 :=
  screenB558500Block16128_16160.append screenB558500Block16160_16192

def screenB558500Rows16192_16256 : List CellEndpoint := screenB558500Rows16192_16224++screenB558500Rows16224_16256
theorem screenB558500Block16192_16256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16192 screenB558500Boundary16256 screenB558500Rows16192_16256 :=
  screenB558500Block16192_16224.append screenB558500Block16224_16256

def screenB558500Rows16128_16256 : List CellEndpoint := screenB558500Rows16128_16192++screenB558500Rows16192_16256
theorem screenB558500Block16128_16256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16128 screenB558500Boundary16256 screenB558500Rows16128_16256 :=
  screenB558500Block16128_16192.append screenB558500Block16192_16256

def screenB558500Rows16256_16320 : List CellEndpoint := screenB558500Rows16256_16288++screenB558500Rows16288_16320
theorem screenB558500Block16256_16320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16256 screenB558500Boundary16320 screenB558500Rows16256_16320 :=
  screenB558500Block16256_16288.append screenB558500Block16288_16320

def screenB558500Rows16320_16384 : List CellEndpoint := screenB558500Rows16320_16352++screenB558500Rows16352_16384
theorem screenB558500Block16320_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16320 screenB558500Boundary16384 screenB558500Rows16320_16384 :=
  screenB558500Block16320_16352.append screenB558500Block16352_16384

def screenB558500Rows16256_16384 : List CellEndpoint := screenB558500Rows16256_16320++screenB558500Rows16320_16384
theorem screenB558500Block16256_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16256 screenB558500Boundary16384 screenB558500Rows16256_16384 :=
  screenB558500Block16256_16320.append screenB558500Block16320_16384

def screenB558500Rows16128_16384 : List CellEndpoint := screenB558500Rows16128_16256++screenB558500Rows16256_16384
theorem screenB558500Block16128_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary16128 screenB558500Boundary16384 screenB558500Rows16128_16384 :=
  screenB558500Block16128_16256.append screenB558500Block16256_16384

def screenB558500Rows15872_16384 : List CellEndpoint := screenB558500Rows15872_16128++screenB558500Rows16128_16384
theorem screenB558500Block15872_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15872 screenB558500Boundary16384 screenB558500Rows15872_16384 :=
  screenB558500Block15872_16128.append screenB558500Block16128_16384

def screenB558500Rows15360_16384 : List CellEndpoint := screenB558500Rows15360_15872++screenB558500Rows15872_16384
theorem screenB558500Block15360_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15360 screenB558500Boundary16384 screenB558500Rows15360_16384 :=
  screenB558500Block15360_15872.append screenB558500Block15872_16384

end V8.RealModel.ScreenGrid
