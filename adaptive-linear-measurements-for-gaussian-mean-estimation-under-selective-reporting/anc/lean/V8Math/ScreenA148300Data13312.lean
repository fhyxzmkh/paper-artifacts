import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows13312_13344 : List CellEndpoint := [
  ⟨3212867,3525091⟩,
  ⟨3212821,3525051⟩,
  ⟨3212776,3525011⟩,
  ⟨3212731,3524972⟩,
  ⟨3212685,3524932⟩,
  ⟨3212640,3524892⟩,
  ⟨3212595,3524852⟩,
  ⟨3212549,3524812⟩,
  ⟨3212504,3524773⟩,
  ⟨3212459,3524733⟩,
  ⟨3212413,3524693⟩,
  ⟨3212368,3524653⟩,
  ⟨3212323,3524614⟩,
  ⟨3212277,3524574⟩,
  ⟨3212232,3524534⟩,
  ⟨3212187,3524494⟩,
  ⟨3212142,3524454⟩,
  ⟨3212096,3524415⟩,
  ⟨3212051,3524375⟩,
  ⟨3212006,3524335⟩,
  ⟨3211960,3524295⟩,
  ⟨3211915,3524256⟩,
  ⟨3211870,3524216⟩,
  ⟨3211824,3524176⟩,
  ⟨3211779,3524136⟩,
  ⟨3211734,3524097⟩,
  ⟨3211689,3524057⟩,
  ⟨3211643,3524017⟩,
  ⟨3211598,3523978⟩,
  ⟨3211553,3523938⟩,
  ⟨3211507,3523898⟩,
  ⟨3211462,3523858⟩
]

theorem screenA148300Block13312_13344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary13344 screenA148300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13312 screenA148300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13344_13376 : List CellEndpoint := [
  ⟨3211417,3523819⟩,
  ⟨3211372,3523779⟩,
  ⟨3211326,3523739⟩,
  ⟨3211281,3523700⟩,
  ⟨3211236,3523660⟩,
  ⟨3211190,3523620⟩,
  ⟨3211145,3523580⟩,
  ⟨3211100,3523541⟩,
  ⟨3211055,3523501⟩,
  ⟨3211009,3523461⟩,
  ⟨3210964,3523422⟩,
  ⟨3210919,3523382⟩,
  ⟨3210874,3523342⟩,
  ⟨3210828,3523303⟩,
  ⟨3210783,3523263⟩,
  ⟨3210738,3523223⟩,
  ⟨3210693,3523184⟩,
  ⟨3210648,3523144⟩,
  ⟨3210602,3523104⟩,
  ⟨3210557,3523065⟩,
  ⟨3210512,3523025⟩,
  ⟨3210467,3522985⟩,
  ⟨3210421,3522946⟩,
  ⟨3210376,3522906⟩,
  ⟨3210331,3522866⟩,
  ⟨3210286,3522827⟩,
  ⟨3210240,3522787⟩,
  ⟨3210195,3522747⟩,
  ⟨3210150,3522708⟩,
  ⟨3210105,3522668⟩,
  ⟨3210060,3522628⟩,
  ⟨3210014,3522589⟩
]

theorem screenA148300Block13344_13376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13344 screenA148300Boundary13376 screenA148300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13344 screenA148300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13376_13408 : List CellEndpoint := [
  ⟨3209969,3522549⟩,
  ⟨3209924,3522509⟩,
  ⟨3209879,3522470⟩,
  ⟨3209834,3522430⟩,
  ⟨3209788,3522391⟩,
  ⟨3209743,3522351⟩,
  ⟨3209698,3522311⟩,
  ⟨3209653,3522272⟩,
  ⟨3209608,3522232⟩,
  ⟨3209563,3522193⟩,
  ⟨3209517,3522153⟩,
  ⟨3209472,3522113⟩,
  ⟨3209427,3522074⟩,
  ⟨3209382,3522034⟩,
  ⟨3209337,3521994⟩,
  ⟨3209292,3521955⟩,
  ⟨3209246,3521915⟩,
  ⟨3209201,3521876⟩,
  ⟨3209156,3521836⟩,
  ⟨3209111,3521797⟩,
  ⟨3209066,3521757⟩,
  ⟨3209021,3521717⟩,
  ⟨3208975,3521678⟩,
  ⟨3208930,3521638⟩,
  ⟨3208885,3521599⟩,
  ⟨3208840,3521559⟩,
  ⟨3208795,3521520⟩,
  ⟨3208750,3521480⟩,
  ⟨3208705,3521440⟩,
  ⟨3208659,3521401⟩,
  ⟨3208614,3521361⟩,
  ⟨3208569,3521322⟩
]

theorem screenA148300Block13376_13408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13376 screenA148300Boundary13408 screenA148300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13376 screenA148300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13408_13440 : List CellEndpoint := [
  ⟨3208524,3521282⟩,
  ⟨3208479,3521243⟩,
  ⟨3208434,3521203⟩,
  ⟨3208389,3521164⟩,
  ⟨3208344,3521124⟩,
  ⟨3208299,3521084⟩,
  ⟨3208253,3521045⟩,
  ⟨3208208,3521005⟩,
  ⟨3208163,3520966⟩,
  ⟨3208118,3520926⟩,
  ⟨3208073,3520887⟩,
  ⟨3208028,3520847⟩,
  ⟨3207983,3520808⟩,
  ⟨3207938,3520768⟩,
  ⟨3207893,3520729⟩,
  ⟨3207848,3520689⟩,
  ⟨3207803,3520650⟩,
  ⟨3207758,3520610⟩,
  ⟨3207712,3520571⟩,
  ⟨3207667,3520531⟩,
  ⟨3207622,3520492⟩,
  ⟨3207577,3520452⟩,
  ⟨3207532,3520413⟩,
  ⟨3207487,3520373⟩,
  ⟨3207442,3520334⟩,
  ⟨3207397,3520294⟩,
  ⟨3207352,3520255⟩,
  ⟨3207307,3520215⟩,
  ⟨3207262,3520176⟩,
  ⟨3207217,3520136⟩,
  ⟨3207172,3520097⟩,
  ⟨3207127,3520057⟩
]

theorem screenA148300Block13408_13440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13408 screenA148300Boundary13440 screenA148300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13408 screenA148300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13440_13472 : List CellEndpoint := [
  ⟨3207082,3520018⟩,
  ⟨3207037,3519978⟩,
  ⟨3206992,3519939⟩,
  ⟨3206947,3519899⟩,
  ⟨3206902,3519860⟩,
  ⟨3206857,3519821⟩,
  ⟨3206812,3519781⟩,
  ⟨3206767,3519742⟩,
  ⟨3206722,3519702⟩,
  ⟨3206677,3519663⟩,
  ⟨3206631,3519623⟩,
  ⟨3206586,3519584⟩,
  ⟨3206541,3519544⟩,
  ⟨3206496,3519505⟩,
  ⟨3206451,3519466⟩,
  ⟨3206406,3519426⟩,
  ⟨3206361,3519387⟩,
  ⟨3206317,3519347⟩,
  ⟨3206272,3519308⟩,
  ⟨3206227,3519268⟩,
  ⟨3206182,3519229⟩,
  ⟨3206137,3519190⟩,
  ⟨3206092,3519150⟩,
  ⟨3206047,3519111⟩,
  ⟨3206002,3519071⟩,
  ⟨3205957,3519032⟩,
  ⟨3205912,3518993⟩,
  ⟨3205867,3518953⟩,
  ⟨3205822,3518914⟩,
  ⟨3205777,3518874⟩,
  ⟨3205732,3518835⟩,
  ⟨3205687,3518796⟩
]

theorem screenA148300Block13440_13472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13440 screenA148300Boundary13472 screenA148300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13440 screenA148300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13472_13504 : List CellEndpoint := [
  ⟨3205642,3518756⟩,
  ⟨3205597,3518717⟩,
  ⟨3205552,3518677⟩,
  ⟨3205507,3518638⟩,
  ⟨3205462,3518599⟩,
  ⟨3205417,3518559⟩,
  ⟨3205372,3518520⟩,
  ⟨3205327,3518480⟩,
  ⟨3205282,3518441⟩,
  ⟨3205237,3518402⟩,
  ⟨3205192,3518362⟩,
  ⟨3205147,3518323⟩,
  ⟨3205102,3518284⟩,
  ⟨3205058,3518244⟩,
  ⟨3205013,3518205⟩,
  ⟨3204968,3518166⟩,
  ⟨3204923,3518126⟩,
  ⟨3204878,3518087⟩,
  ⟨3204833,3518048⟩,
  ⟨3204788,3518008⟩,
  ⟨3204743,3517969⟩,
  ⟨3204698,3517930⟩,
  ⟨3204653,3517890⟩,
  ⟨3204608,3517851⟩,
  ⟨3204563,3517812⟩,
  ⟨3204519,3517772⟩,
  ⟨3204474,3517733⟩,
  ⟨3204429,3517694⟩,
  ⟨3204384,3517654⟩,
  ⟨3204339,3517615⟩,
  ⟨3204294,3517576⟩,
  ⟨3204249,3517536⟩
]

theorem screenA148300Block13472_13504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13472 screenA148300Boundary13504 screenA148300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13472 screenA148300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13504_13536 : List CellEndpoint := [
  ⟨3204204,3517497⟩,
  ⟨3204159,3517458⟩,
  ⟨3204115,3517418⟩,
  ⟨3204070,3517379⟩,
  ⟨3204025,3517340⟩,
  ⟨3203980,3517301⟩,
  ⟨3203935,3517261⟩,
  ⟨3203890,3517222⟩,
  ⟨3203845,3517183⟩,
  ⟨3203801,3517143⟩,
  ⟨3203756,3517104⟩,
  ⟨3203711,3517065⟩,
  ⟨3203666,3517026⟩,
  ⟨3203621,3516986⟩,
  ⟨3203576,3516947⟩,
  ⟨3203531,3516908⟩,
  ⟨3203487,3516868⟩,
  ⟨3203442,3516829⟩,
  ⟨3203397,3516790⟩,
  ⟨3203352,3516751⟩,
  ⟨3203307,3516711⟩,
  ⟨3203262,3516672⟩,
  ⟨3203218,3516633⟩,
  ⟨3203173,3516594⟩,
  ⟨3203128,3516554⟩,
  ⟨3203083,3516515⟩,
  ⟨3203038,3516476⟩,
  ⟨3202993,3516437⟩,
  ⟨3202949,3516397⟩,
  ⟨3202904,3516358⟩,
  ⟨3202859,3516319⟩,
  ⟨3202814,3516280⟩
]

theorem screenA148300Block13504_13536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13504 screenA148300Boundary13536 screenA148300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13504 screenA148300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13536_13568 : List CellEndpoint := [
  ⟨3202769,3516240⟩,
  ⟨3202725,3516201⟩,
  ⟨3202680,3516162⟩,
  ⟨3202635,3516123⟩,
  ⟨3202590,3516084⟩,
  ⟨3202545,3516044⟩,
  ⟨3202501,3516005⟩,
  ⟨3202456,3515966⟩,
  ⟨3202411,3515927⟩,
  ⟨3202366,3515888⟩,
  ⟨3202322,3515848⟩,
  ⟨3202277,3515809⟩,
  ⟨3202232,3515770⟩,
  ⟨3202187,3515731⟩,
  ⟨3202142,3515692⟩,
  ⟨3202098,3515652⟩,
  ⟨3202053,3515613⟩,
  ⟨3202008,3515574⟩,
  ⟨3201963,3515535⟩,
  ⟨3201919,3515496⟩,
  ⟨3201874,3515456⟩,
  ⟨3201829,3515417⟩,
  ⟨3201784,3515378⟩,
  ⟨3201740,3515339⟩,
  ⟨3201695,3515300⟩,
  ⟨3201650,3515261⟩,
  ⟨3201605,3515221⟩,
  ⟨3201561,3515182⟩,
  ⟨3201516,3515143⟩,
  ⟨3201471,3515104⟩,
  ⟨3201426,3515065⟩,
  ⟨3201382,3515026⟩
]

theorem screenA148300Block13536_13568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13536 screenA148300Boundary13568 screenA148300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13536 screenA148300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13568_13600 : List CellEndpoint := [
  ⟨3201337,3514987⟩,
  ⟨3201292,3514947⟩,
  ⟨3201248,3514908⟩,
  ⟨3201203,3514869⟩,
  ⟨3201158,3514830⟩,
  ⟨3201113,3514791⟩,
  ⟨3201069,3514752⟩,
  ⟨3201024,3514713⟩,
  ⟨3200979,3514673⟩,
  ⟨3200935,3514634⟩,
  ⟨3200890,3514595⟩,
  ⟨3200845,3514556⟩,
  ⟨3200801,3514517⟩,
  ⟨3200756,3514478⟩,
  ⟨3200711,3514439⟩,
  ⟨3200666,3514400⟩,
  ⟨3200622,3514361⟩,
  ⟨3200577,3514321⟩,
  ⟨3200532,3514282⟩,
  ⟨3200488,3514243⟩,
  ⟨3200443,3514204⟩,
  ⟨3200398,3514165⟩,
  ⟨3200354,3514126⟩,
  ⟨3200309,3514087⟩,
  ⟨3200264,3514048⟩,
  ⟨3200220,3514009⟩,
  ⟨3200175,3513970⟩,
  ⟨3200130,3513930⟩,
  ⟨3200086,3513891⟩,
  ⟨3200041,3513852⟩,
  ⟨3199996,3513813⟩,
  ⟨3199952,3513774⟩
]

theorem screenA148300Block13568_13600 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13568 screenA148300Boundary13600 screenA148300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13568 screenA148300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13600_13632 : List CellEndpoint := [
  ⟨3199907,3513735⟩,
  ⟨3199862,3513696⟩,
  ⟨3199818,3513657⟩,
  ⟨3199773,3513618⟩,
  ⟨3199728,3513579⟩,
  ⟨3199684,3513540⟩,
  ⟨3199639,3513501⟩,
  ⟨3199594,3513462⟩,
  ⟨3199550,3513423⟩,
  ⟨3199505,3513384⟩,
  ⟨3199461,3513345⟩,
  ⟨3199416,3513306⟩,
  ⟨3199371,3513267⟩,
  ⟨3199327,3513227⟩,
  ⟨3199282,3513188⟩,
  ⟨3199237,3513149⟩,
  ⟨3199193,3513110⟩,
  ⟨3199148,3513071⟩,
  ⟨3199104,3513032⟩,
  ⟨3199059,3512993⟩,
  ⟨3199014,3512954⟩,
  ⟨3198970,3512915⟩,
  ⟨3198925,3512876⟩,
  ⟨3198881,3512837⟩,
  ⟨3198836,3512798⟩,
  ⟨3198791,3512759⟩,
  ⟨3198747,3512720⟩,
  ⟨3198702,3512681⟩,
  ⟨3198658,3512642⟩,
  ⟨3198613,3512603⟩,
  ⟨3198569,3512564⟩,
  ⟨3198524,3512525⟩
]

theorem screenA148300Block13600_13632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13600 screenA148300Boundary13632 screenA148300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13600 screenA148300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13632_13664 : List CellEndpoint := [
  ⟨3198479,3512486⟩,
  ⟨3198435,3512447⟩,
  ⟨3198390,3512408⟩,
  ⟨3198346,3512369⟩,
  ⟨3198301,3512330⟩,
  ⟨3198257,3512291⟩,
  ⟨3198212,3512252⟩,
  ⟨3198167,3512213⟩,
  ⟨3198123,3512174⟩,
  ⟨3198078,3512136⟩,
  ⟨3198034,3512097⟩,
  ⟨3197989,3512058⟩,
  ⟨3197945,3512019⟩,
  ⟨3197900,3511980⟩,
  ⟨3197856,3511941⟩,
  ⟨3197811,3511902⟩,
  ⟨3197767,3511863⟩,
  ⟨3197722,3511824⟩,
  ⟨3197678,3511785⟩,
  ⟨3197633,3511746⟩,
  ⟨3197589,3511707⟩,
  ⟨3197544,3511668⟩,
  ⟨3197499,3511629⟩,
  ⟨3197455,3511590⟩,
  ⟨3197410,3511551⟩,
  ⟨3197366,3511512⟩,
  ⟨3197321,3511473⟩,
  ⟨3197277,3511435⟩,
  ⟨3197232,3511396⟩,
  ⟨3197188,3511357⟩,
  ⟨3197143,3511318⟩,
  ⟨3197099,3511279⟩
]

theorem screenA148300Block13632_13664 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13632 screenA148300Boundary13664 screenA148300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13632 screenA148300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13664_13696 : List CellEndpoint := [
  ⟨3197054,3511240⟩,
  ⟨3197010,3511201⟩,
  ⟨3196965,3511162⟩,
  ⟨3196921,3511123⟩,
  ⟨3196876,3511084⟩,
  ⟨3196832,3511045⟩,
  ⟨3196788,3511007⟩,
  ⟨3196743,3510968⟩,
  ⟨3196699,3510929⟩,
  ⟨3196654,3510890⟩,
  ⟨3196610,3510851⟩,
  ⟨3196565,3510812⟩,
  ⟨3196521,3510773⟩,
  ⟨3196476,3510734⟩,
  ⟨3196432,3510696⟩,
  ⟨3196387,3510657⟩,
  ⟨3196343,3510618⟩,
  ⟨3196298,3510579⟩,
  ⟨3196254,3510540⟩,
  ⟨3196210,3510501⟩,
  ⟨3196165,3510462⟩,
  ⟨3196121,3510423⟩,
  ⟨3196076,3510385⟩,
  ⟨3196032,3510346⟩,
  ⟨3195987,3510307⟩,
  ⟨3195943,3510268⟩,
  ⟨3195898,3510229⟩,
  ⟨3195854,3510190⟩,
  ⟨3195810,3510152⟩,
  ⟨3195765,3510113⟩,
  ⟨3195721,3510074⟩,
  ⟨3195676,3510035⟩
]

theorem screenA148300Block13664_13696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13664 screenA148300Boundary13696 screenA148300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13664 screenA148300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13696_13728 : List CellEndpoint := [
  ⟨3195632,3509996⟩,
  ⟨3195588,3509957⟩,
  ⟨3195543,3509919⟩,
  ⟨3195499,3509880⟩,
  ⟨3195454,3509841⟩,
  ⟨3195410,3509802⟩,
  ⟨3195365,3509763⟩,
  ⟨3195321,3509724⟩,
  ⟨3195277,3509686⟩,
  ⟨3195232,3509647⟩,
  ⟨3195188,3509608⟩,
  ⟨3195143,3509569⟩,
  ⟨3195099,3509530⟩,
  ⟨3195055,3509492⟩,
  ⟨3195010,3509453⟩,
  ⟨3194966,3509414⟩,
  ⟨3194922,3509375⟩,
  ⟨3194877,3509336⟩,
  ⟨3194833,3509298⟩,
  ⟨3194788,3509259⟩,
  ⟨3194744,3509220⟩,
  ⟨3194700,3509181⟩,
  ⟨3194655,3509143⟩,
  ⟨3194611,3509104⟩,
  ⟨3194567,3509065⟩,
  ⟨3194522,3509026⟩,
  ⟨3194478,3508987⟩,
  ⟨3194433,3508949⟩,
  ⟨3194389,3508910⟩,
  ⟨3194345,3508871⟩,
  ⟨3194300,3508832⟩,
  ⟨3194256,3508794⟩
]

theorem screenA148300Block13696_13728 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13696 screenA148300Boundary13728 screenA148300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13696 screenA148300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13728_13760 : List CellEndpoint := [
  ⟨3194212,3508755⟩,
  ⟨3194167,3508716⟩,
  ⟨3194123,3508677⟩,
  ⟨3194079,3508639⟩,
  ⟨3194034,3508600⟩,
  ⟨3193990,3508561⟩,
  ⟨3193946,3508522⟩,
  ⟨3193901,3508484⟩,
  ⟨3193857,3508445⟩,
  ⟨3193813,3508406⟩,
  ⟨3193768,3508368⟩,
  ⟨3193724,3508329⟩,
  ⟨3193680,3508290⟩,
  ⟨3193635,3508251⟩,
  ⟨3193591,3508213⟩,
  ⟨3193547,3508174⟩,
  ⟨3193502,3508135⟩,
  ⟨3193458,3508097⟩,
  ⟨3193414,3508058⟩,
  ⟨3193370,3508019⟩,
  ⟨3193325,3507980⟩,
  ⟨3193281,3507942⟩,
  ⟨3193237,3507903⟩,
  ⟨3193192,3507864⟩,
  ⟨3193148,3507826⟩,
  ⟨3193104,3507787⟩,
  ⟨3193059,3507748⟩,
  ⟨3193015,3507710⟩,
  ⟨3192971,3507671⟩,
  ⟨3192927,3507632⟩,
  ⟨3192882,3507594⟩,
  ⟨3192838,3507555⟩
]

theorem screenA148300Block13728_13760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13728 screenA148300Boundary13760 screenA148300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13728 screenA148300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13760_13792 : List CellEndpoint := [
  ⟨3192794,3507516⟩,
  ⟨3192750,3507478⟩,
  ⟨3192705,3507439⟩,
  ⟨3192661,3507400⟩,
  ⟨3192617,3507362⟩,
  ⟨3192573,3507323⟩,
  ⟨3192528,3507284⟩,
  ⟨3192484,3507246⟩,
  ⟨3192440,3507207⟩,
  ⟨3192396,3507168⟩,
  ⟨3192351,3507130⟩,
  ⟨3192307,3507091⟩,
  ⟨3192263,3507052⟩,
  ⟨3192219,3507014⟩,
  ⟨3192174,3506975⟩,
  ⟨3192130,3506936⟩,
  ⟨3192086,3506898⟩,
  ⟨3192042,3506859⟩,
  ⟨3191997,3506820⟩,
  ⟨3191953,3506782⟩,
  ⟨3191909,3506743⟩,
  ⟨3191865,3506705⟩,
  ⟨3191821,3506666⟩,
  ⟨3191776,3506627⟩,
  ⟨3191732,3506589⟩,
  ⟨3191688,3506550⟩,
  ⟨3191644,3506512⟩,
  ⟨3191599,3506473⟩,
  ⟨3191555,3506434⟩,
  ⟨3191511,3506396⟩,
  ⟨3191467,3506357⟩,
  ⟨3191423,3506319⟩
]

theorem screenA148300Block13760_13792 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13760 screenA148300Boundary13792 screenA148300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13760 screenA148300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13792_13824 : List CellEndpoint := [
  ⟨3191378,3506280⟩,
  ⟨3191334,3506241⟩,
  ⟨3191290,3506203⟩,
  ⟨3191246,3506164⟩,
  ⟨3191202,3506126⟩,
  ⟨3191158,3506087⟩,
  ⟨3191113,3506048⟩,
  ⟨3191069,3506010⟩,
  ⟨3191025,3505971⟩,
  ⟨3190981,3505933⟩,
  ⟨3190937,3505894⟩,
  ⟨3190892,3505856⟩,
  ⟨3190848,3505817⟩,
  ⟨3190804,3505778⟩,
  ⟨3190760,3505740⟩,
  ⟨3190716,3505701⟩,
  ⟨3190672,3505663⟩,
  ⟨3190628,3505624⟩,
  ⟨3190583,3505586⟩,
  ⟨3190539,3505547⟩,
  ⟨3190495,3505509⟩,
  ⟨3190451,3505470⟩,
  ⟨3190407,3505431⟩,
  ⟨3190363,3505393⟩,
  ⟨3190319,3505354⟩,
  ⟨3190274,3505316⟩,
  ⟨3190230,3505277⟩,
  ⟨3190186,3505239⟩,
  ⟨3190142,3505200⟩,
  ⟨3190098,3505162⟩,
  ⟨3190054,3505123⟩,
  ⟨3190010,3505085⟩
]

theorem screenA148300Block13792_13824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13792 screenA148300Boundary13824 screenA148300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 13792 screenA148300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows13312_13376 : List CellEndpoint := screenA148300Rows13312_13344++screenA148300Rows13344_13376
theorem screenA148300Block13312_13376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary13376 screenA148300Rows13312_13376 :=
  screenA148300Block13312_13344.append screenA148300Block13344_13376

def screenA148300Rows13376_13440 : List CellEndpoint := screenA148300Rows13376_13408++screenA148300Rows13408_13440
theorem screenA148300Block13376_13440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13376 screenA148300Boundary13440 screenA148300Rows13376_13440 :=
  screenA148300Block13376_13408.append screenA148300Block13408_13440

def screenA148300Rows13312_13440 : List CellEndpoint := screenA148300Rows13312_13376++screenA148300Rows13376_13440
theorem screenA148300Block13312_13440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary13440 screenA148300Rows13312_13440 :=
  screenA148300Block13312_13376.append screenA148300Block13376_13440

def screenA148300Rows13440_13504 : List CellEndpoint := screenA148300Rows13440_13472++screenA148300Rows13472_13504
theorem screenA148300Block13440_13504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13440 screenA148300Boundary13504 screenA148300Rows13440_13504 :=
  screenA148300Block13440_13472.append screenA148300Block13472_13504

def screenA148300Rows13504_13568 : List CellEndpoint := screenA148300Rows13504_13536++screenA148300Rows13536_13568
theorem screenA148300Block13504_13568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13504 screenA148300Boundary13568 screenA148300Rows13504_13568 :=
  screenA148300Block13504_13536.append screenA148300Block13536_13568

def screenA148300Rows13440_13568 : List CellEndpoint := screenA148300Rows13440_13504++screenA148300Rows13504_13568
theorem screenA148300Block13440_13568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13440 screenA148300Boundary13568 screenA148300Rows13440_13568 :=
  screenA148300Block13440_13504.append screenA148300Block13504_13568

def screenA148300Rows13312_13568 : List CellEndpoint := screenA148300Rows13312_13440++screenA148300Rows13440_13568
theorem screenA148300Block13312_13568 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary13568 screenA148300Rows13312_13568 :=
  screenA148300Block13312_13440.append screenA148300Block13440_13568

def screenA148300Rows13568_13632 : List CellEndpoint := screenA148300Rows13568_13600++screenA148300Rows13600_13632
theorem screenA148300Block13568_13632 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13568 screenA148300Boundary13632 screenA148300Rows13568_13632 :=
  screenA148300Block13568_13600.append screenA148300Block13600_13632

def screenA148300Rows13632_13696 : List CellEndpoint := screenA148300Rows13632_13664++screenA148300Rows13664_13696
theorem screenA148300Block13632_13696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13632 screenA148300Boundary13696 screenA148300Rows13632_13696 :=
  screenA148300Block13632_13664.append screenA148300Block13664_13696

def screenA148300Rows13568_13696 : List CellEndpoint := screenA148300Rows13568_13632++screenA148300Rows13632_13696
theorem screenA148300Block13568_13696 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13568 screenA148300Boundary13696 screenA148300Rows13568_13696 :=
  screenA148300Block13568_13632.append screenA148300Block13632_13696

def screenA148300Rows13696_13760 : List CellEndpoint := screenA148300Rows13696_13728++screenA148300Rows13728_13760
theorem screenA148300Block13696_13760 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13696 screenA148300Boundary13760 screenA148300Rows13696_13760 :=
  screenA148300Block13696_13728.append screenA148300Block13728_13760

def screenA148300Rows13760_13824 : List CellEndpoint := screenA148300Rows13760_13792++screenA148300Rows13792_13824
theorem screenA148300Block13760_13824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13760 screenA148300Boundary13824 screenA148300Rows13760_13824 :=
  screenA148300Block13760_13792.append screenA148300Block13792_13824

def screenA148300Rows13696_13824 : List CellEndpoint := screenA148300Rows13696_13760++screenA148300Rows13760_13824
theorem screenA148300Block13696_13824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13696 screenA148300Boundary13824 screenA148300Rows13696_13824 :=
  screenA148300Block13696_13760.append screenA148300Block13760_13824

def screenA148300Rows13568_13824 : List CellEndpoint := screenA148300Rows13568_13696++screenA148300Rows13696_13824
theorem screenA148300Block13568_13824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13568 screenA148300Boundary13824 screenA148300Rows13568_13824 :=
  screenA148300Block13568_13696.append screenA148300Block13696_13824

def screenA148300Rows13312_13824 : List CellEndpoint := screenA148300Rows13312_13568++screenA148300Rows13568_13824
theorem screenA148300Block13312_13824 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary13824 screenA148300Rows13312_13824 :=
  screenA148300Block13312_13568.append screenA148300Block13568_13824

end V8.RealModel.ScreenGrid
