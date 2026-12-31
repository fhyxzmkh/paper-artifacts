import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows15360_15392 : List CellEndpoint := [
  ⟨3017653,3350663⟩,
  ⟨3017610,3350627⟩,
  ⟨3017568,3350591⟩,
  ⟨3017526,3350555⟩,
  ⟨3017484,3350519⟩,
  ⟨3017441,3350483⟩,
  ⟨3017399,3350447⟩,
  ⟨3017357,3350411⟩,
  ⟨3017315,3350374⟩,
  ⟨3017273,3350338⟩,
  ⟨3017230,3350302⟩,
  ⟨3017188,3350266⟩,
  ⟨3017146,3350230⟩,
  ⟨3017104,3350194⟩,
  ⟨3017062,3350158⟩,
  ⟨3017019,3350122⟩,
  ⟨3016977,3350086⟩,
  ⟨3016935,3350050⟩,
  ⟨3016893,3350014⟩,
  ⟨3016851,3349978⟩,
  ⟨3016808,3349942⟩,
  ⟨3016766,3349906⟩,
  ⟨3016724,3349870⟩,
  ⟨3016682,3349834⟩,
  ⟨3016640,3349798⟩,
  ⟨3016597,3349762⟩,
  ⟨3016555,3349726⟩,
  ⟨3016513,3349690⟩,
  ⟨3016471,3349654⟩,
  ⟨3016429,3349618⟩,
  ⟨3016387,3349582⟩,
  ⟨3016344,3349546⟩
]

theorem screenA106600Block15360_15392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary15392 screenA106600Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15360 screenA106600Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15392_15424 : List CellEndpoint := [
  ⟨3016302,3349510⟩,
  ⟨3016260,3349474⟩,
  ⟨3016218,3349438⟩,
  ⟨3016176,3349402⟩,
  ⟨3016134,3349366⟩,
  ⟨3016091,3349330⟩,
  ⟨3016049,3349294⟩,
  ⟨3016007,3349258⟩,
  ⟨3015965,3349222⟩,
  ⟨3015923,3349186⟩,
  ⟨3015881,3349150⟩,
  ⟨3015838,3349114⟩,
  ⟨3015796,3349078⟩,
  ⟨3015754,3349042⟩,
  ⟨3015712,3349006⟩,
  ⟨3015670,3348970⟩,
  ⟨3015628,3348934⟩,
  ⟨3015586,3348898⟩,
  ⟨3015543,3348862⟩,
  ⟨3015501,3348826⟩,
  ⟨3015459,3348790⟩,
  ⟨3015417,3348755⟩,
  ⟨3015375,3348719⟩,
  ⟨3015333,3348683⟩,
  ⟨3015291,3348647⟩,
  ⟨3015249,3348611⟩,
  ⟨3015206,3348575⟩,
  ⟨3015164,3348539⟩,
  ⟨3015122,3348503⟩,
  ⟨3015080,3348467⟩,
  ⟨3015038,3348431⟩,
  ⟨3014996,3348395⟩
]

theorem screenA106600Block15392_15424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15392 screenA106600Boundary15424 screenA106600Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15392 screenA106600Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15424_15456 : List CellEndpoint := [
  ⟨3014954,3348359⟩,
  ⟨3014912,3348323⟩,
  ⟨3014870,3348287⟩,
  ⟨3014827,3348251⟩,
  ⟨3014785,3348215⟩,
  ⟨3014743,3348180⟩,
  ⟨3014701,3348144⟩,
  ⟨3014659,3348108⟩,
  ⟨3014617,3348072⟩,
  ⟨3014575,3348036⟩,
  ⟨3014533,3348000⟩,
  ⟨3014491,3347964⟩,
  ⟨3014449,3347928⟩,
  ⟨3014407,3347892⟩,
  ⟨3014364,3347856⟩,
  ⟨3014322,3347820⟩,
  ⟨3014280,3347784⟩,
  ⟨3014238,3347749⟩,
  ⟨3014196,3347713⟩,
  ⟨3014154,3347677⟩,
  ⟨3014112,3347641⟩,
  ⟨3014070,3347605⟩,
  ⟨3014028,3347569⟩,
  ⟨3013986,3347533⟩,
  ⟨3013944,3347497⟩,
  ⟨3013902,3347461⟩,
  ⟨3013860,3347426⟩,
  ⟨3013818,3347390⟩,
  ⟨3013775,3347354⟩,
  ⟨3013733,3347318⟩,
  ⟨3013691,3347282⟩,
  ⟨3013649,3347246⟩
]

theorem screenA106600Block15424_15456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15424 screenA106600Boundary15456 screenA106600Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15424 screenA106600Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15456_15488 : List CellEndpoint := [
  ⟨3013607,3347210⟩,
  ⟨3013565,3347174⟩,
  ⟨3013523,3347139⟩,
  ⟨3013481,3347103⟩,
  ⟨3013439,3347067⟩,
  ⟨3013397,3347031⟩,
  ⟨3013355,3346995⟩,
  ⟨3013313,3346959⟩,
  ⟨3013271,3346923⟩,
  ⟨3013229,3346888⟩,
  ⟨3013187,3346852⟩,
  ⟨3013145,3346816⟩,
  ⟨3013103,3346780⟩,
  ⟨3013061,3346744⟩,
  ⟨3013019,3346708⟩,
  ⟨3012977,3346673⟩,
  ⟨3012935,3346637⟩,
  ⟨3012893,3346601⟩,
  ⟨3012851,3346565⟩,
  ⟨3012809,3346529⟩,
  ⟨3012767,3346493⟩,
  ⟨3012725,3346458⟩,
  ⟨3012683,3346422⟩,
  ⟨3012641,3346386⟩,
  ⟨3012599,3346350⟩,
  ⟨3012557,3346314⟩,
  ⟨3012515,3346278⟩,
  ⟨3012473,3346243⟩,
  ⟨3012431,3346207⟩,
  ⟨3012389,3346171⟩,
  ⟨3012347,3346135⟩,
  ⟨3012305,3346099⟩
]

theorem screenA106600Block15456_15488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15456 screenA106600Boundary15488 screenA106600Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15456 screenA106600Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15488_15520 : List CellEndpoint := [
  ⟨3012263,3346064⟩,
  ⟨3012221,3346028⟩,
  ⟨3012179,3345992⟩,
  ⟨3012137,3345956⟩,
  ⟨3012095,3345920⟩,
  ⟨3012053,3345885⟩,
  ⟨3012011,3345849⟩,
  ⟨3011969,3345813⟩,
  ⟨3011927,3345777⟩,
  ⟨3011885,3345741⟩,
  ⟨3011843,3345706⟩,
  ⟨3011801,3345670⟩,
  ⟨3011759,3345634⟩,
  ⟨3011717,3345598⟩,
  ⟨3011675,3345562⟩,
  ⟨3011633,3345527⟩,
  ⟨3011591,3345491⟩,
  ⟨3011549,3345455⟩,
  ⟨3011507,3345419⟩,
  ⟨3011465,3345384⟩,
  ⟨3011424,3345348⟩,
  ⟨3011382,3345312⟩,
  ⟨3011340,3345276⟩,
  ⟨3011298,3345241⟩,
  ⟨3011256,3345205⟩,
  ⟨3011214,3345169⟩,
  ⟨3011172,3345133⟩,
  ⟨3011130,3345098⟩,
  ⟨3011088,3345062⟩,
  ⟨3011046,3345026⟩,
  ⟨3011004,3344990⟩,
  ⟨3010962,3344955⟩
]

theorem screenA106600Block15488_15520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15488 screenA106600Boundary15520 screenA106600Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15488 screenA106600Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15520_15552 : List CellEndpoint := [
  ⟨3010920,3344919⟩,
  ⟨3010878,3344883⟩,
  ⟨3010836,3344847⟩,
  ⟨3010795,3344812⟩,
  ⟨3010753,3344776⟩,
  ⟨3010711,3344740⟩,
  ⟨3010669,3344704⟩,
  ⟨3010627,3344669⟩,
  ⟨3010585,3344633⟩,
  ⟨3010543,3344597⟩,
  ⟨3010501,3344561⟩,
  ⟨3010459,3344526⟩,
  ⟨3010417,3344490⟩,
  ⟨3010375,3344454⟩,
  ⟨3010333,3344419⟩,
  ⟨3010292,3344383⟩,
  ⟨3010250,3344347⟩,
  ⟨3010208,3344311⟩,
  ⟨3010166,3344276⟩,
  ⟨3010124,3344240⟩,
  ⟨3010082,3344204⟩,
  ⟨3010040,3344169⟩,
  ⟨3009998,3344133⟩,
  ⟨3009956,3344097⟩,
  ⟨3009914,3344062⟩,
  ⟨3009873,3344026⟩,
  ⟨3009831,3343990⟩,
  ⟨3009789,3343954⟩,
  ⟨3009747,3343919⟩,
  ⟨3009705,3343883⟩,
  ⟨3009663,3343847⟩,
  ⟨3009621,3343812⟩
]

theorem screenA106600Block15520_15552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15520 screenA106600Boundary15552 screenA106600Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15520 screenA106600Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15552_15584 : List CellEndpoint := [
  ⟨3009579,3343776⟩,
  ⟨3009538,3343740⟩,
  ⟨3009496,3343705⟩,
  ⟨3009454,3343669⟩,
  ⟨3009412,3343633⟩,
  ⟨3009370,3343598⟩,
  ⟨3009328,3343562⟩,
  ⟨3009286,3343526⟩,
  ⟨3009245,3343491⟩,
  ⟨3009203,3343455⟩,
  ⟨3009161,3343419⟩,
  ⟨3009119,3343384⟩,
  ⟨3009077,3343348⟩,
  ⟨3009035,3343312⟩,
  ⟨3008993,3343277⟩,
  ⟨3008952,3343241⟩,
  ⟨3008910,3343205⟩,
  ⟨3008868,3343170⟩,
  ⟨3008826,3343134⟩,
  ⟨3008784,3343098⟩,
  ⟨3008742,3343063⟩,
  ⟨3008701,3343027⟩,
  ⟨3008659,3342992⟩,
  ⟨3008617,3342956⟩,
  ⟨3008575,3342920⟩,
  ⟨3008533,3342885⟩,
  ⟨3008491,3342849⟩,
  ⟨3008450,3342813⟩,
  ⟨3008408,3342778⟩,
  ⟨3008366,3342742⟩,
  ⟨3008324,3342707⟩,
  ⟨3008282,3342671⟩
]

theorem screenA106600Block15552_15584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15552 screenA106600Boundary15584 screenA106600Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15552 screenA106600Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15584_15616 : List CellEndpoint := [
  ⟨3008241,3342635⟩,
  ⟨3008199,3342600⟩,
  ⟨3008157,3342564⟩,
  ⟨3008115,3342528⟩,
  ⟨3008073,3342493⟩,
  ⟨3008032,3342457⟩,
  ⟨3007990,3342422⟩,
  ⟨3007948,3342386⟩,
  ⟨3007906,3342350⟩,
  ⟨3007864,3342315⟩,
  ⟨3007823,3342279⟩,
  ⟨3007781,3342244⟩,
  ⟨3007739,3342208⟩,
  ⟨3007697,3342172⟩,
  ⟨3007655,3342137⟩,
  ⟨3007614,3342101⟩,
  ⟨3007572,3342066⟩,
  ⟨3007530,3342030⟩,
  ⟨3007488,3341995⟩,
  ⟨3007447,3341959⟩,
  ⟨3007405,3341923⟩,
  ⟨3007363,3341888⟩,
  ⟨3007321,3341852⟩,
  ⟨3007280,3341817⟩,
  ⟨3007238,3341781⟩,
  ⟨3007196,3341745⟩,
  ⟨3007154,3341710⟩,
  ⟨3007113,3341674⟩,
  ⟨3007071,3341639⟩,
  ⟨3007029,3341603⟩,
  ⟨3006987,3341568⟩,
  ⟨3006946,3341532⟩
]

theorem screenA106600Block15584_15616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15584 screenA106600Boundary15616 screenA106600Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15584 screenA106600Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15616_15648 : List CellEndpoint := [
  ⟨3006904,3341497⟩,
  ⟨3006862,3341461⟩,
  ⟨3006820,3341425⟩,
  ⟨3006779,3341390⟩,
  ⟨3006737,3341354⟩,
  ⟨3006695,3341319⟩,
  ⟨3006653,3341283⟩,
  ⟨3006612,3341248⟩,
  ⟨3006570,3341212⟩,
  ⟨3006528,3341177⟩,
  ⟨3006486,3341141⟩,
  ⟨3006445,3341106⟩,
  ⟨3006403,3341070⟩,
  ⟨3006361,3341035⟩,
  ⟨3006320,3340999⟩,
  ⟨3006278,3340963⟩,
  ⟨3006236,3340928⟩,
  ⟨3006194,3340892⟩,
  ⟨3006153,3340857⟩,
  ⟨3006111,3340821⟩,
  ⟨3006069,3340786⟩,
  ⟨3006028,3340750⟩,
  ⟨3005986,3340715⟩,
  ⟨3005944,3340679⟩,
  ⟨3005902,3340644⟩,
  ⟨3005861,3340608⟩,
  ⟨3005819,3340573⟩,
  ⟨3005777,3340537⟩,
  ⟨3005736,3340502⟩,
  ⟨3005694,3340466⟩,
  ⟨3005652,3340431⟩,
  ⟨3005611,3340395⟩
]

theorem screenA106600Block15616_15648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15616 screenA106600Boundary15648 screenA106600Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15616 screenA106600Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15648_15680 : List CellEndpoint := [
  ⟨3005569,3340360⟩,
  ⟨3005527,3340324⟩,
  ⟨3005485,3340289⟩,
  ⟨3005444,3340253⟩,
  ⟨3005402,3340218⟩,
  ⟨3005360,3340182⟩,
  ⟨3005319,3340147⟩,
  ⟨3005277,3340111⟩,
  ⟨3005235,3340076⟩,
  ⟨3005194,3340040⟩,
  ⟨3005152,3340005⟩,
  ⟨3005110,3339970⟩,
  ⟨3005069,3339934⟩,
  ⟨3005027,3339899⟩,
  ⟨3004985,3339863⟩,
  ⟨3004944,3339828⟩,
  ⟨3004902,3339792⟩,
  ⟨3004860,3339757⟩,
  ⟨3004819,3339721⟩,
  ⟨3004777,3339686⟩,
  ⟨3004735,3339650⟩,
  ⟨3004694,3339615⟩,
  ⟨3004652,3339579⟩,
  ⟨3004610,3339544⟩,
  ⟨3004569,3339509⟩,
  ⟨3004527,3339473⟩,
  ⟨3004486,3339438⟩,
  ⟨3004444,3339402⟩,
  ⟨3004402,3339367⟩,
  ⟨3004361,3339331⟩,
  ⟨3004319,3339296⟩,
  ⟨3004277,3339261⟩
]

theorem screenA106600Block15648_15680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15648 screenA106600Boundary15680 screenA106600Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15648 screenA106600Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15680_15712 : List CellEndpoint := [
  ⟨3004236,3339225⟩,
  ⟨3004194,3339190⟩,
  ⟨3004152,3339154⟩,
  ⟨3004111,3339119⟩,
  ⟨3004069,3339083⟩,
  ⟨3004028,3339048⟩,
  ⟨3003986,3339013⟩,
  ⟨3003944,3338977⟩,
  ⟨3003903,3338942⟩,
  ⟨3003861,3338906⟩,
  ⟨3003819,3338871⟩,
  ⟨3003778,3338835⟩,
  ⟨3003736,3338800⟩,
  ⟨3003695,3338765⟩,
  ⟨3003653,3338729⟩,
  ⟨3003611,3338694⟩,
  ⟨3003570,3338658⟩,
  ⟨3003528,3338623⟩,
  ⟨3003487,3338588⟩,
  ⟨3003445,3338552⟩,
  ⟨3003403,3338517⟩,
  ⟨3003362,3338481⟩,
  ⟨3003320,3338446⟩,
  ⟨3003279,3338411⟩,
  ⟨3003237,3338375⟩,
  ⟨3003195,3338340⟩,
  ⟨3003154,3338305⟩,
  ⟨3003112,3338269⟩,
  ⟨3003071,3338234⟩,
  ⟨3003029,3338198⟩,
  ⟨3002988,3338163⟩,
  ⟨3002946,3338128⟩
]

theorem screenA106600Block15680_15712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15680 screenA106600Boundary15712 screenA106600Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15680 screenA106600Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15712_15744 : List CellEndpoint := [
  ⟨3002904,3338092⟩,
  ⟨3002863,3338057⟩,
  ⟨3002821,3338022⟩,
  ⟨3002780,3337986⟩,
  ⟨3002738,3337951⟩,
  ⟨3002697,3337915⟩,
  ⟨3002655,3337880⟩,
  ⟨3002613,3337845⟩,
  ⟨3002572,3337809⟩,
  ⟨3002530,3337774⟩,
  ⟨3002489,3337739⟩,
  ⟨3002447,3337703⟩,
  ⟨3002406,3337668⟩,
  ⟨3002364,3337633⟩,
  ⟨3002323,3337597⟩,
  ⟨3002281,3337562⟩,
  ⟨3002239,3337527⟩,
  ⟨3002198,3337491⟩,
  ⟨3002156,3337456⟩,
  ⟨3002115,3337421⟩,
  ⟨3002073,3337385⟩,
  ⟨3002032,3337350⟩,
  ⟨3001990,3337315⟩,
  ⟨3001949,3337279⟩,
  ⟨3001907,3337244⟩,
  ⟨3001866,3337209⟩,
  ⟨3001824,3337173⟩,
  ⟨3001783,3337138⟩,
  ⟨3001741,3337103⟩,
  ⟨3001700,3337067⟩,
  ⟨3001658,3337032⟩,
  ⟨3001617,3336997⟩
]

theorem screenA106600Block15712_15744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15712 screenA106600Boundary15744 screenA106600Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15712 screenA106600Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15744_15776 : List CellEndpoint := [
  ⟨3001575,3336962⟩,
  ⟨3001534,3336926⟩,
  ⟨3001492,3336891⟩,
  ⟨3001450,3336856⟩,
  ⟨3001409,3336820⟩,
  ⟨3001367,3336785⟩,
  ⟨3001326,3336750⟩,
  ⟨3001284,3336714⟩,
  ⟨3001243,3336679⟩,
  ⟨3001201,3336644⟩,
  ⟨3001160,3336609⟩,
  ⟨3001118,3336573⟩,
  ⟨3001077,3336538⟩,
  ⟨3001036,3336503⟩,
  ⟨3000994,3336467⟩,
  ⟨3000953,3336432⟩,
  ⟨3000911,3336397⟩,
  ⟨3000870,3336362⟩,
  ⟨3000828,3336326⟩,
  ⟨3000787,3336291⟩,
  ⟨3000745,3336256⟩,
  ⟨3000704,3336220⟩,
  ⟨3000662,3336185⟩,
  ⟨3000621,3336150⟩,
  ⟨3000579,3336115⟩,
  ⟨3000538,3336079⟩,
  ⟨3000496,3336044⟩,
  ⟨3000455,3336009⟩,
  ⟨3000413,3335974⟩,
  ⟨3000372,3335938⟩,
  ⟨3000330,3335903⟩,
  ⟨3000289,3335868⟩
]

theorem screenA106600Block15744_15776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15744 screenA106600Boundary15776 screenA106600Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15744 screenA106600Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15776_15808 : List CellEndpoint := [
  ⟨3000247,3335833⟩,
  ⟨3000206,3335797⟩,
  ⟨3000165,3335762⟩,
  ⟨3000123,3335727⟩,
  ⟨3000082,3335692⟩,
  ⟨3000040,3335656⟩,
  ⟨2999999,3335621⟩,
  ⟨2999957,3335586⟩,
  ⟨2999916,3335551⟩,
  ⟨2999874,3335516⟩,
  ⟨2999833,3335480⟩,
  ⟨2999792,3335445⟩,
  ⟨2999750,3335410⟩,
  ⟨2999709,3335375⟩,
  ⟨2999667,3335339⟩,
  ⟨2999626,3335304⟩,
  ⟨2999584,3335269⟩,
  ⟨2999543,3335234⟩,
  ⟨2999502,3335199⟩,
  ⟨2999460,3335163⟩,
  ⟨2999419,3335128⟩,
  ⟨2999377,3335093⟩,
  ⟨2999336,3335058⟩,
  ⟨2999295,3335023⟩,
  ⟨2999253,3334987⟩,
  ⟨2999212,3334952⟩,
  ⟨2999170,3334917⟩,
  ⟨2999129,3334882⟩,
  ⟨2999087,3334847⟩,
  ⟨2999046,3334811⟩,
  ⟨2999005,3334776⟩,
  ⟨2998963,3334741⟩
]

theorem screenA106600Block15776_15808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15776 screenA106600Boundary15808 screenA106600Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15776 screenA106600Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15808_15840 : List CellEndpoint := [
  ⟨2998922,3334706⟩,
  ⟨2998880,3334671⟩,
  ⟨2998839,3334635⟩,
  ⟨2998798,3334600⟩,
  ⟨2998756,3334565⟩,
  ⟨2998715,3334530⟩,
  ⟨2998674,3334495⟩,
  ⟨2998632,3334460⟩,
  ⟨2998591,3334424⟩,
  ⟨2998549,3334389⟩,
  ⟨2998508,3334354⟩,
  ⟨2998467,3334319⟩,
  ⟨2998425,3334284⟩,
  ⟨2998384,3334249⟩,
  ⟨2998343,3334213⟩,
  ⟨2998301,3334178⟩,
  ⟨2998260,3334143⟩,
  ⟨2998218,3334108⟩,
  ⟨2998177,3334073⟩,
  ⟨2998136,3334038⟩,
  ⟨2998094,3334002⟩,
  ⟨2998053,3333967⟩,
  ⟨2998012,3333932⟩,
  ⟨2997970,3333897⟩,
  ⟨2997929,3333862⟩,
  ⟨2997888,3333827⟩,
  ⟨2997846,3333792⟩,
  ⟨2997805,3333756⟩,
  ⟨2997763,3333721⟩,
  ⟨2997722,3333686⟩,
  ⟨2997681,3333651⟩,
  ⟨2997639,3333616⟩
]

theorem screenA106600Block15808_15840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15808 screenA106600Boundary15840 screenA106600Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15808 screenA106600Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15840_15872 : List CellEndpoint := [
  ⟨2997598,3333581⟩,
  ⟨2997557,3333546⟩,
  ⟨2997515,3333511⟩,
  ⟨2997474,3333475⟩,
  ⟨2997433,3333440⟩,
  ⟨2997391,3333405⟩,
  ⟨2997350,3333370⟩,
  ⟨2997309,3333335⟩,
  ⟨2997267,3333300⟩,
  ⟨2997226,3333265⟩,
  ⟨2997185,3333230⟩,
  ⟨2997143,3333195⟩,
  ⟨2997102,3333159⟩,
  ⟨2997061,3333124⟩,
  ⟨2997019,3333089⟩,
  ⟨2996978,3333054⟩,
  ⟨2996937,3333019⟩,
  ⟨2996896,3332984⟩,
  ⟨2996854,3332949⟩,
  ⟨2996813,3332914⟩,
  ⟨2996772,3332879⟩,
  ⟨2996730,3332844⟩,
  ⟨2996689,3332809⟩,
  ⟨2996648,3332773⟩,
  ⟨2996606,3332738⟩,
  ⟨2996565,3332703⟩,
  ⟨2996524,3332668⟩,
  ⟨2996482,3332633⟩,
  ⟨2996441,3332598⟩,
  ⟨2996400,3332563⟩,
  ⟨2996359,3332528⟩,
  ⟨2996317,3332493⟩
]

theorem screenA106600Block15840_15872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15840 screenA106600Boundary15872 screenA106600Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15840 screenA106600Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15360_15424 : List CellEndpoint := screenA106600Rows15360_15392++screenA106600Rows15392_15424
theorem screenA106600Block15360_15424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary15424 screenA106600Rows15360_15424 :=
  screenA106600Block15360_15392.append screenA106600Block15392_15424

def screenA106600Rows15424_15488 : List CellEndpoint := screenA106600Rows15424_15456++screenA106600Rows15456_15488
theorem screenA106600Block15424_15488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15424 screenA106600Boundary15488 screenA106600Rows15424_15488 :=
  screenA106600Block15424_15456.append screenA106600Block15456_15488

def screenA106600Rows15360_15488 : List CellEndpoint := screenA106600Rows15360_15424++screenA106600Rows15424_15488
theorem screenA106600Block15360_15488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary15488 screenA106600Rows15360_15488 :=
  screenA106600Block15360_15424.append screenA106600Block15424_15488

def screenA106600Rows15488_15552 : List CellEndpoint := screenA106600Rows15488_15520++screenA106600Rows15520_15552
theorem screenA106600Block15488_15552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15488 screenA106600Boundary15552 screenA106600Rows15488_15552 :=
  screenA106600Block15488_15520.append screenA106600Block15520_15552

def screenA106600Rows15552_15616 : List CellEndpoint := screenA106600Rows15552_15584++screenA106600Rows15584_15616
theorem screenA106600Block15552_15616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15552 screenA106600Boundary15616 screenA106600Rows15552_15616 :=
  screenA106600Block15552_15584.append screenA106600Block15584_15616

def screenA106600Rows15488_15616 : List CellEndpoint := screenA106600Rows15488_15552++screenA106600Rows15552_15616
theorem screenA106600Block15488_15616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15488 screenA106600Boundary15616 screenA106600Rows15488_15616 :=
  screenA106600Block15488_15552.append screenA106600Block15552_15616

def screenA106600Rows15360_15616 : List CellEndpoint := screenA106600Rows15360_15488++screenA106600Rows15488_15616
theorem screenA106600Block15360_15616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary15616 screenA106600Rows15360_15616 :=
  screenA106600Block15360_15488.append screenA106600Block15488_15616

def screenA106600Rows15616_15680 : List CellEndpoint := screenA106600Rows15616_15648++screenA106600Rows15648_15680
theorem screenA106600Block15616_15680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15616 screenA106600Boundary15680 screenA106600Rows15616_15680 :=
  screenA106600Block15616_15648.append screenA106600Block15648_15680

def screenA106600Rows15680_15744 : List CellEndpoint := screenA106600Rows15680_15712++screenA106600Rows15712_15744
theorem screenA106600Block15680_15744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15680 screenA106600Boundary15744 screenA106600Rows15680_15744 :=
  screenA106600Block15680_15712.append screenA106600Block15712_15744

def screenA106600Rows15616_15744 : List CellEndpoint := screenA106600Rows15616_15680++screenA106600Rows15680_15744
theorem screenA106600Block15616_15744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15616 screenA106600Boundary15744 screenA106600Rows15616_15744 :=
  screenA106600Block15616_15680.append screenA106600Block15680_15744

def screenA106600Rows15744_15808 : List CellEndpoint := screenA106600Rows15744_15776++screenA106600Rows15776_15808
theorem screenA106600Block15744_15808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15744 screenA106600Boundary15808 screenA106600Rows15744_15808 :=
  screenA106600Block15744_15776.append screenA106600Block15776_15808

def screenA106600Rows15808_15872 : List CellEndpoint := screenA106600Rows15808_15840++screenA106600Rows15840_15872
theorem screenA106600Block15808_15872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15808 screenA106600Boundary15872 screenA106600Rows15808_15872 :=
  screenA106600Block15808_15840.append screenA106600Block15840_15872

def screenA106600Rows15744_15872 : List CellEndpoint := screenA106600Rows15744_15808++screenA106600Rows15808_15872
theorem screenA106600Block15744_15872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15744 screenA106600Boundary15872 screenA106600Rows15744_15872 :=
  screenA106600Block15744_15808.append screenA106600Block15808_15872

def screenA106600Rows15616_15872 : List CellEndpoint := screenA106600Rows15616_15744++screenA106600Rows15744_15872
theorem screenA106600Block15616_15872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15616 screenA106600Boundary15872 screenA106600Rows15616_15872 :=
  screenA106600Block15616_15744.append screenA106600Block15744_15872

def screenA106600Rows15360_15872 : List CellEndpoint := screenA106600Rows15360_15616++screenA106600Rows15616_15872
theorem screenA106600Block15360_15872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary15872 screenA106600Rows15360_15872 :=
  screenA106600Block15360_15616.append screenA106600Block15616_15872

end V8.RealModel.ScreenGrid
