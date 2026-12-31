import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows15360_15392 : List CellEndpoint := [
  ⟨3532799,3820908⟩,
  ⟨3532763,3820876⟩,
  ⟨3532727,3820844⟩,
  ⟨3532691,3820812⟩,
  ⟨3532655,3820779⟩,
  ⟨3532619,3820747⟩,
  ⟨3532583,3820715⟩,
  ⟨3532547,3820683⟩,
  ⟨3532511,3820651⟩,
  ⟨3532475,3820619⟩,
  ⟨3532439,3820587⟩,
  ⟨3532403,3820555⟩,
  ⟨3532367,3820523⟩,
  ⟨3532331,3820491⟩,
  ⟨3532295,3820459⟩,
  ⟨3532259,3820426⟩,
  ⟨3532223,3820394⟩,
  ⟨3532187,3820362⟩,
  ⟨3532151,3820330⟩,
  ⟨3532115,3820298⟩,
  ⟨3532078,3820266⟩,
  ⟨3532042,3820234⟩,
  ⟨3532006,3820202⟩,
  ⟨3531970,3820170⟩,
  ⟨3531934,3820138⟩,
  ⟨3531898,3820106⟩,
  ⟨3531862,3820074⟩,
  ⟨3531826,3820042⟩,
  ⟨3531790,3820010⟩,
  ⟨3531754,3819977⟩,
  ⟨3531718,3819945⟩,
  ⟨3531682,3819913⟩
]

theorem screenB585100Block15360_15392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary15392 screenB585100Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15360 screenB585100Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15392_15424 : List CellEndpoint := [
  ⟨3531647,3819881⟩,
  ⟨3531611,3819849⟩,
  ⟨3531575,3819817⟩,
  ⟨3531539,3819785⟩,
  ⟨3531503,3819753⟩,
  ⟨3531467,3819721⟩,
  ⟨3531431,3819689⟩,
  ⟨3531395,3819657⟩,
  ⟨3531359,3819625⟩,
  ⟨3531323,3819593⟩,
  ⟨3531287,3819561⟩,
  ⟨3531251,3819529⟩,
  ⟨3531215,3819497⟩,
  ⟨3531179,3819465⟩,
  ⟨3531143,3819433⟩,
  ⟨3531107,3819401⟩,
  ⟨3531071,3819369⟩,
  ⟨3531035,3819337⟩,
  ⟨3530999,3819305⟩,
  ⟨3530963,3819273⟩,
  ⟨3530927,3819241⟩,
  ⟨3530891,3819209⟩,
  ⟨3530855,3819177⟩,
  ⟨3530819,3819145⟩,
  ⟨3530783,3819113⟩,
  ⟨3530747,3819081⟩,
  ⟨3530711,3819049⟩,
  ⟨3530676,3819017⟩,
  ⟨3530640,3818985⟩,
  ⟨3530604,3818953⟩,
  ⟨3530568,3818921⟩,
  ⟨3530532,3818889⟩
]

theorem screenB585100Block15392_15424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15392 screenB585100Boundary15424 screenB585100Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15392 screenB585100Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15424_15456 : List CellEndpoint := [
  ⟨3530496,3818857⟩,
  ⟨3530460,3818825⟩,
  ⟨3530424,3818793⟩,
  ⟨3530388,3818761⟩,
  ⟨3530352,3818729⟩,
  ⟨3530316,3818697⟩,
  ⟨3530280,3818665⟩,
  ⟨3530244,3818633⟩,
  ⟨3530208,3818601⟩,
  ⟨3530173,3818569⟩,
  ⟨3530137,3818537⟩,
  ⟨3530101,3818505⟩,
  ⟨3530065,3818473⟩,
  ⟨3530029,3818441⟩,
  ⟨3529993,3818409⟩,
  ⟨3529957,3818377⟩,
  ⟨3529921,3818345⟩,
  ⟨3529885,3818313⟩,
  ⟨3529849,3818281⟩,
  ⟨3529813,3818249⟩,
  ⟨3529778,3818217⟩,
  ⟨3529742,3818185⟩,
  ⟨3529706,3818153⟩,
  ⟨3529670,3818121⟩,
  ⟨3529634,3818089⟩,
  ⟨3529598,3818057⟩,
  ⟨3529562,3818025⟩,
  ⟨3529526,3817994⟩,
  ⟨3529491,3817962⟩,
  ⟨3529455,3817930⟩,
  ⟨3529419,3817898⟩,
  ⟨3529383,3817866⟩
]

theorem screenB585100Block15424_15456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15424 screenB585100Boundary15456 screenB585100Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15424 screenB585100Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15456_15488 : List CellEndpoint := [
  ⟨3529347,3817834⟩,
  ⟨3529311,3817802⟩,
  ⟨3529275,3817770⟩,
  ⟨3529239,3817738⟩,
  ⟨3529204,3817706⟩,
  ⟨3529168,3817674⟩,
  ⟨3529132,3817642⟩,
  ⟨3529096,3817610⟩,
  ⟨3529060,3817578⟩,
  ⟨3529024,3817547⟩,
  ⟨3528988,3817515⟩,
  ⟨3528953,3817483⟩,
  ⟨3528917,3817451⟩,
  ⟨3528881,3817419⟩,
  ⟨3528845,3817387⟩,
  ⟨3528809,3817355⟩,
  ⟨3528773,3817323⟩,
  ⟨3528737,3817291⟩,
  ⟨3528702,3817259⟩,
  ⟨3528666,3817227⟩,
  ⟨3528630,3817196⟩,
  ⟨3528594,3817164⟩,
  ⟨3528558,3817132⟩,
  ⟨3528522,3817100⟩,
  ⟨3528487,3817068⟩,
  ⟨3528451,3817036⟩,
  ⟨3528415,3817004⟩,
  ⟨3528379,3816972⟩,
  ⟨3528343,3816940⟩,
  ⟨3528307,3816909⟩,
  ⟨3528272,3816877⟩,
  ⟨3528236,3816845⟩
]

theorem screenB585100Block15456_15488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15456 screenB585100Boundary15488 screenB585100Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15456 screenB585100Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15488_15520 : List CellEndpoint := [
  ⟨3528200,3816813⟩,
  ⟨3528164,3816781⟩,
  ⟨3528128,3816749⟩,
  ⟨3528092,3816717⟩,
  ⟨3528057,3816685⟩,
  ⟨3528021,3816654⟩,
  ⟨3527985,3816622⟩,
  ⟨3527949,3816590⟩,
  ⟨3527913,3816558⟩,
  ⟨3527878,3816526⟩,
  ⟨3527842,3816494⟩,
  ⟨3527806,3816462⟩,
  ⟨3527770,3816431⟩,
  ⟨3527734,3816399⟩,
  ⟨3527699,3816367⟩,
  ⟨3527663,3816335⟩,
  ⟨3527627,3816303⟩,
  ⟨3527591,3816271⟩,
  ⟨3527556,3816240⟩,
  ⟨3527520,3816208⟩,
  ⟨3527484,3816176⟩,
  ⟨3527448,3816144⟩,
  ⟨3527412,3816112⟩,
  ⟨3527377,3816080⟩,
  ⟨3527341,3816048⟩,
  ⟨3527305,3816017⟩,
  ⟨3527269,3815985⟩,
  ⟨3527234,3815953⟩,
  ⟨3527198,3815921⟩,
  ⟨3527162,3815889⟩,
  ⟨3527126,3815858⟩,
  ⟨3527090,3815826⟩
]

theorem screenB585100Block15488_15520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15488 screenB585100Boundary15520 screenB585100Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15488 screenB585100Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15520_15552 : List CellEndpoint := [
  ⟨3527055,3815794⟩,
  ⟨3527019,3815762⟩,
  ⟨3526983,3815730⟩,
  ⟨3526947,3815698⟩,
  ⟨3526912,3815667⟩,
  ⟨3526876,3815635⟩,
  ⟨3526840,3815603⟩,
  ⟨3526804,3815571⟩,
  ⟨3526769,3815539⟩,
  ⟨3526733,3815508⟩,
  ⟨3526697,3815476⟩,
  ⟨3526661,3815444⟩,
  ⟨3526626,3815412⟩,
  ⟨3526590,3815380⟩,
  ⟨3526554,3815349⟩,
  ⟨3526519,3815317⟩,
  ⟨3526483,3815285⟩,
  ⟨3526447,3815253⟩,
  ⟨3526411,3815222⟩,
  ⟨3526376,3815190⟩,
  ⟨3526340,3815158⟩,
  ⟨3526304,3815126⟩,
  ⟨3526268,3815094⟩,
  ⟨3526233,3815063⟩,
  ⟨3526197,3815031⟩,
  ⟨3526161,3814999⟩,
  ⟨3526126,3814967⟩,
  ⟨3526090,3814936⟩,
  ⟨3526054,3814904⟩,
  ⟨3526019,3814872⟩,
  ⟨3525983,3814840⟩,
  ⟨3525947,3814808⟩
]

theorem screenB585100Block15520_15552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15520 screenB585100Boundary15552 screenB585100Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15520 screenB585100Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15552_15584 : List CellEndpoint := [
  ⟨3525911,3814777⟩,
  ⟨3525876,3814745⟩,
  ⟨3525840,3814713⟩,
  ⟨3525804,3814681⟩,
  ⟨3525769,3814650⟩,
  ⟨3525733,3814618⟩,
  ⟨3525697,3814586⟩,
  ⟨3525662,3814554⟩,
  ⟨3525626,3814523⟩,
  ⟨3525590,3814491⟩,
  ⟨3525554,3814459⟩,
  ⟨3525519,3814427⟩,
  ⟨3525483,3814396⟩,
  ⟨3525447,3814364⟩,
  ⟨3525412,3814332⟩,
  ⟨3525376,3814301⟩,
  ⟨3525340,3814269⟩,
  ⟨3525305,3814237⟩,
  ⟨3525269,3814205⟩,
  ⟨3525233,3814174⟩,
  ⟨3525198,3814142⟩,
  ⟨3525162,3814110⟩,
  ⟨3525126,3814078⟩,
  ⟨3525091,3814047⟩,
  ⟨3525055,3814015⟩,
  ⟨3525019,3813983⟩,
  ⟨3524984,3813952⟩,
  ⟨3524948,3813920⟩,
  ⟨3524912,3813888⟩,
  ⟨3524877,3813856⟩,
  ⟨3524841,3813825⟩,
  ⟨3524805,3813793⟩
]

theorem screenB585100Block15552_15584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15552 screenB585100Boundary15584 screenB585100Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15552 screenB585100Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15584_15616 : List CellEndpoint := [
  ⟨3524770,3813761⟩,
  ⟨3524734,3813730⟩,
  ⟨3524699,3813698⟩,
  ⟨3524663,3813666⟩,
  ⟨3524627,3813635⟩,
  ⟨3524592,3813603⟩,
  ⟨3524556,3813571⟩,
  ⟨3524520,3813539⟩,
  ⟨3524485,3813508⟩,
  ⟨3524449,3813476⟩,
  ⟨3524413,3813444⟩,
  ⟨3524378,3813413⟩,
  ⟨3524342,3813381⟩,
  ⟨3524307,3813349⟩,
  ⟨3524271,3813318⟩,
  ⟨3524235,3813286⟩,
  ⟨3524200,3813254⟩,
  ⟨3524164,3813223⟩,
  ⟨3524129,3813191⟩,
  ⟨3524093,3813159⟩,
  ⟨3524057,3813128⟩,
  ⟨3524022,3813096⟩,
  ⟨3523986,3813064⟩,
  ⟨3523950,3813033⟩,
  ⟨3523915,3813001⟩,
  ⟨3523879,3812969⟩,
  ⟨3523844,3812938⟩,
  ⟨3523808,3812906⟩,
  ⟨3523772,3812874⟩,
  ⟨3523737,3812843⟩,
  ⟨3523701,3812811⟩,
  ⟨3523666,3812780⟩
]

theorem screenB585100Block15584_15616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15584 screenB585100Boundary15616 screenB585100Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15584 screenB585100Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15616_15648 : List CellEndpoint := [
  ⟨3523630,3812748⟩,
  ⟨3523595,3812716⟩,
  ⟨3523559,3812685⟩,
  ⟨3523523,3812653⟩,
  ⟨3523488,3812621⟩,
  ⟨3523452,3812590⟩,
  ⟨3523417,3812558⟩,
  ⟨3523381,3812526⟩,
  ⟨3523345,3812495⟩,
  ⟨3523310,3812463⟩,
  ⟨3523274,3812432⟩,
  ⟨3523239,3812400⟩,
  ⟨3523203,3812368⟩,
  ⟨3523168,3812337⟩,
  ⟨3523132,3812305⟩,
  ⟨3523096,3812273⟩,
  ⟨3523061,3812242⟩,
  ⟨3523025,3812210⟩,
  ⟨3522990,3812179⟩,
  ⟨3522954,3812147⟩,
  ⟨3522919,3812115⟩,
  ⟨3522883,3812084⟩,
  ⟨3522848,3812052⟩,
  ⟨3522812,3812021⟩,
  ⟨3522776,3811989⟩,
  ⟨3522741,3811957⟩,
  ⟨3522705,3811926⟩,
  ⟨3522670,3811894⟩,
  ⟨3522634,3811863⟩,
  ⟨3522599,3811831⟩,
  ⟨3522563,3811799⟩,
  ⟨3522528,3811768⟩
]

theorem screenB585100Block15616_15648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15616 screenB585100Boundary15648 screenB585100Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15616 screenB585100Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15648_15680 : List CellEndpoint := [
  ⟨3522492,3811736⟩,
  ⟨3522457,3811705⟩,
  ⟨3522421,3811673⟩,
  ⟨3522386,3811641⟩,
  ⟨3522350,3811610⟩,
  ⟨3522314,3811578⟩,
  ⟨3522279,3811547⟩,
  ⟨3522243,3811515⟩,
  ⟨3522208,3811484⟩,
  ⟨3522172,3811452⟩,
  ⟨3522137,3811420⟩,
  ⟨3522101,3811389⟩,
  ⟨3522066,3811357⟩,
  ⟨3522030,3811326⟩,
  ⟨3521995,3811294⟩,
  ⟨3521959,3811263⟩,
  ⟨3521924,3811231⟩,
  ⟨3521888,3811199⟩,
  ⟨3521853,3811168⟩,
  ⟨3521817,3811136⟩,
  ⟨3521782,3811105⟩,
  ⟨3521746,3811073⟩,
  ⟨3521711,3811042⟩,
  ⟨3521675,3811010⟩,
  ⟨3521640,3810979⟩,
  ⟨3521604,3810947⟩,
  ⟨3521569,3810916⟩,
  ⟨3521533,3810884⟩,
  ⟨3521498,3810852⟩,
  ⟨3521462,3810821⟩,
  ⟨3521427,3810789⟩,
  ⟨3521391,3810758⟩
]

theorem screenB585100Block15648_15680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15648 screenB585100Boundary15680 screenB585100Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15648 screenB585100Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15680_15712 : List CellEndpoint := [
  ⟨3521356,3810726⟩,
  ⟨3521321,3810695⟩,
  ⟨3521285,3810663⟩,
  ⟨3521250,3810632⟩,
  ⟨3521214,3810600⟩,
  ⟨3521179,3810569⟩,
  ⟨3521143,3810537⟩,
  ⟨3521108,3810506⟩,
  ⟨3521072,3810474⟩,
  ⟨3521037,3810443⟩,
  ⟨3521001,3810411⟩,
  ⟨3520966,3810380⟩,
  ⟨3520930,3810348⟩,
  ⟨3520895,3810317⟩,
  ⟨3520860,3810285⟩,
  ⟨3520824,3810254⟩,
  ⟨3520789,3810222⟩,
  ⟨3520753,3810191⟩,
  ⟨3520718,3810159⟩,
  ⟨3520682,3810128⟩,
  ⟨3520647,3810096⟩,
  ⟨3520611,3810065⟩,
  ⟨3520576,3810033⟩,
  ⟨3520541,3810002⟩,
  ⟨3520505,3809970⟩,
  ⟨3520470,3809939⟩,
  ⟨3520434,3809907⟩,
  ⟨3520399,3809876⟩,
  ⟨3520363,3809844⟩,
  ⟨3520328,3809813⟩,
  ⟨3520293,3809781⟩,
  ⟨3520257,3809750⟩
]

theorem screenB585100Block15680_15712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15680 screenB585100Boundary15712 screenB585100Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15680 screenB585100Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15712_15744 : List CellEndpoint := [
  ⟨3520222,3809718⟩,
  ⟨3520186,3809687⟩,
  ⟨3520151,3809655⟩,
  ⟨3520115,3809624⟩,
  ⟨3520080,3809592⟩,
  ⟨3520045,3809561⟩,
  ⟨3520009,3809530⟩,
  ⟨3519974,3809498⟩,
  ⟨3519938,3809467⟩,
  ⟨3519903,3809435⟩,
  ⟨3519868,3809404⟩,
  ⟨3519832,3809372⟩,
  ⟨3519797,3809341⟩,
  ⟨3519761,3809309⟩,
  ⟨3519726,3809278⟩,
  ⟨3519691,3809246⟩,
  ⟨3519655,3809215⟩,
  ⟨3519620,3809184⟩,
  ⟨3519584,3809152⟩,
  ⟨3519549,3809121⟩,
  ⟨3519514,3809089⟩,
  ⟨3519478,3809058⟩,
  ⟨3519443,3809026⟩,
  ⟨3519408,3808995⟩,
  ⟨3519372,3808963⟩,
  ⟨3519337,3808932⟩,
  ⟨3519301,3808901⟩,
  ⟨3519266,3808869⟩,
  ⟨3519231,3808838⟩,
  ⟨3519195,3808806⟩,
  ⟨3519160,3808775⟩,
  ⟨3519125,3808744⟩
]

theorem screenB585100Block15712_15744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15712 screenB585100Boundary15744 screenB585100Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15712 screenB585100Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15744_15776 : List CellEndpoint := [
  ⟨3519089,3808712⟩,
  ⟨3519054,3808681⟩,
  ⟨3519018,3808649⟩,
  ⟨3518983,3808618⟩,
  ⟨3518948,3808586⟩,
  ⟨3518912,3808555⟩,
  ⟨3518877,3808524⟩,
  ⟨3518842,3808492⟩,
  ⟨3518806,3808461⟩,
  ⟨3518771,3808429⟩,
  ⟨3518736,3808398⟩,
  ⟨3518700,3808367⟩,
  ⟨3518665,3808335⟩,
  ⟨3518630,3808304⟩,
  ⟨3518594,3808272⟩,
  ⟨3518559,3808241⟩,
  ⟨3518524,3808210⟩,
  ⟨3518488,3808178⟩,
  ⟨3518453,3808147⟩,
  ⟨3518418,3808116⟩,
  ⟨3518382,3808084⟩,
  ⟨3518347,3808053⟩,
  ⟨3518312,3808021⟩,
  ⟨3518276,3807990⟩,
  ⟨3518241,3807959⟩,
  ⟨3518206,3807927⟩,
  ⟨3518170,3807896⟩,
  ⟨3518135,3807865⟩,
  ⟨3518100,3807833⟩,
  ⟨3518064,3807802⟩,
  ⟨3518029,3807770⟩,
  ⟨3517994,3807739⟩
]

theorem screenB585100Block15744_15776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15744 screenB585100Boundary15776 screenB585100Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15744 screenB585100Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15776_15808 : List CellEndpoint := [
  ⟨3517958,3807708⟩,
  ⟨3517923,3807676⟩,
  ⟨3517888,3807645⟩,
  ⟨3517853,3807614⟩,
  ⟨3517817,3807582⟩,
  ⟨3517782,3807551⟩,
  ⟨3517747,3807520⟩,
  ⟨3517711,3807488⟩,
  ⟨3517676,3807457⟩,
  ⟨3517641,3807426⟩,
  ⟨3517606,3807394⟩,
  ⟨3517570,3807363⟩,
  ⟨3517535,3807332⟩,
  ⟨3517500,3807300⟩,
  ⟨3517464,3807269⟩,
  ⟨3517429,3807238⟩,
  ⟨3517394,3807206⟩,
  ⟨3517358,3807175⟩,
  ⟨3517323,3807144⟩,
  ⟨3517288,3807112⟩,
  ⟨3517253,3807081⟩,
  ⟨3517217,3807050⟩,
  ⟨3517182,3807018⟩,
  ⟨3517147,3806987⟩,
  ⟨3517112,3806956⟩,
  ⟨3517076,3806924⟩,
  ⟨3517041,3806893⟩,
  ⟨3517006,3806862⟩,
  ⟨3516970,3806830⟩,
  ⟨3516935,3806799⟩,
  ⟨3516900,3806768⟩,
  ⟨3516865,3806736⟩
]

theorem screenB585100Block15776_15808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15776 screenB585100Boundary15808 screenB585100Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15776 screenB585100Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15808_15840 : List CellEndpoint := [
  ⟨3516829,3806705⟩,
  ⟨3516794,3806674⟩,
  ⟨3516759,3806642⟩,
  ⟨3516724,3806611⟩,
  ⟨3516688,3806580⟩,
  ⟨3516653,3806549⟩,
  ⟨3516618,3806517⟩,
  ⟨3516583,3806486⟩,
  ⟨3516547,3806455⟩,
  ⟨3516512,3806423⟩,
  ⟨3516477,3806392⟩,
  ⟨3516442,3806361⟩,
  ⟨3516407,3806330⟩,
  ⟨3516371,3806298⟩,
  ⟨3516336,3806267⟩,
  ⟨3516301,3806236⟩,
  ⟨3516266,3806204⟩,
  ⟨3516230,3806173⟩,
  ⟨3516195,3806142⟩,
  ⟨3516160,3806111⟩,
  ⟨3516125,3806079⟩,
  ⟨3516089,3806048⟩,
  ⟨3516054,3806017⟩,
  ⟨3516019,3805986⟩,
  ⟨3515984,3805954⟩,
  ⟨3515949,3805923⟩,
  ⟨3515913,3805892⟩,
  ⟨3515878,3805861⟩,
  ⟨3515843,3805829⟩,
  ⟨3515808,3805798⟩,
  ⟨3515773,3805767⟩,
  ⟨3515737,3805736⟩
]

theorem screenB585100Block15808_15840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15808 screenB585100Boundary15840 screenB585100Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15808 screenB585100Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15840_15872 : List CellEndpoint := [
  ⟨3515702,3805704⟩,
  ⟨3515667,3805673⟩,
  ⟨3515632,3805642⟩,
  ⟨3515597,3805611⟩,
  ⟨3515561,3805579⟩,
  ⟨3515526,3805548⟩,
  ⟨3515491,3805517⟩,
  ⟨3515456,3805486⟩,
  ⟨3515421,3805454⟩,
  ⟨3515385,3805423⟩,
  ⟨3515350,3805392⟩,
  ⟨3515315,3805361⟩,
  ⟨3515280,3805329⟩,
  ⟨3515245,3805298⟩,
  ⟨3515210,3805267⟩,
  ⟨3515174,3805236⟩,
  ⟨3515139,3805205⟩,
  ⟨3515104,3805173⟩,
  ⟨3515069,3805142⟩,
  ⟨3515034,3805111⟩,
  ⟨3514999,3805080⟩,
  ⟨3514963,3805048⟩,
  ⟨3514928,3805017⟩,
  ⟨3514893,3804986⟩,
  ⟨3514858,3804955⟩,
  ⟨3514823,3804924⟩,
  ⟨3514788,3804892⟩,
  ⟨3514752,3804861⟩,
  ⟨3514717,3804830⟩,
  ⟨3514682,3804799⟩,
  ⟨3514647,3804768⟩,
  ⟨3514612,3804736⟩
]

theorem screenB585100Block15840_15872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15840 screenB585100Boundary15872 screenB585100Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15840 screenB585100Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15872_15904 : List CellEndpoint := [
  ⟨3514577,3804705⟩,
  ⟨3514542,3804674⟩,
  ⟨3514506,3804643⟩,
  ⟨3514471,3804612⟩,
  ⟨3514436,3804581⟩,
  ⟨3514401,3804549⟩,
  ⟨3514366,3804518⟩,
  ⟨3514331,3804487⟩,
  ⟨3514296,3804456⟩,
  ⟨3514260,3804425⟩,
  ⟨3514225,3804393⟩,
  ⟨3514190,3804362⟩,
  ⟨3514155,3804331⟩,
  ⟨3514120,3804300⟩,
  ⟨3514085,3804269⟩,
  ⟨3514050,3804238⟩,
  ⟨3514015,3804206⟩,
  ⟨3513979,3804175⟩,
  ⟨3513944,3804144⟩,
  ⟨3513909,3804113⟩,
  ⟨3513874,3804082⟩,
  ⟨3513839,3804051⟩,
  ⟨3513804,3804019⟩,
  ⟨3513769,3803988⟩,
  ⟨3513734,3803957⟩,
  ⟨3513699,3803926⟩,
  ⟨3513664,3803895⟩,
  ⟨3513628,3803864⟩,
  ⟨3513593,3803833⟩,
  ⟨3513558,3803801⟩,
  ⟨3513523,3803770⟩,
  ⟨3513488,3803739⟩
]

theorem screenB585100Block15872_15904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15872 screenB585100Boundary15904 screenB585100Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15872 screenB585100Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15904_15936 : List CellEndpoint := [
  ⟨3513453,3803708⟩,
  ⟨3513418,3803677⟩,
  ⟨3513383,3803646⟩,
  ⟨3513348,3803615⟩,
  ⟨3513313,3803583⟩,
  ⟨3513278,3803552⟩,
  ⟨3513242,3803521⟩,
  ⟨3513207,3803490⟩,
  ⟨3513172,3803459⟩,
  ⟨3513137,3803428⟩,
  ⟨3513102,3803397⟩,
  ⟨3513067,3803366⟩,
  ⟨3513032,3803334⟩,
  ⟨3512997,3803303⟩,
  ⟨3512962,3803272⟩,
  ⟨3512927,3803241⟩,
  ⟨3512892,3803210⟩,
  ⟨3512857,3803179⟩,
  ⟨3512822,3803148⟩,
  ⟨3512787,3803117⟩,
  ⟨3512752,3803086⟩,
  ⟨3512717,3803055⟩,
  ⟨3512681,3803023⟩,
  ⟨3512646,3802992⟩,
  ⟨3512611,3802961⟩,
  ⟨3512576,3802930⟩,
  ⟨3512541,3802899⟩,
  ⟨3512506,3802868⟩,
  ⟨3512471,3802837⟩,
  ⟨3512436,3802806⟩,
  ⟨3512401,3802775⟩,
  ⟨3512366,3802744⟩
]

theorem screenB585100Block15904_15936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15904 screenB585100Boundary15936 screenB585100Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15904 screenB585100Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15936_15968 : List CellEndpoint := [
  ⟨3512331,3802713⟩,
  ⟨3512296,3802681⟩,
  ⟨3512261,3802650⟩,
  ⟨3512226,3802619⟩,
  ⟨3512191,3802588⟩,
  ⟨3512156,3802557⟩,
  ⟨3512121,3802526⟩,
  ⟨3512086,3802495⟩,
  ⟨3512051,3802464⟩,
  ⟨3512016,3802433⟩,
  ⟨3511981,3802402⟩,
  ⟨3511946,3802371⟩,
  ⟨3511911,3802340⟩,
  ⟨3511876,3802309⟩,
  ⟨3511841,3802278⟩,
  ⟨3511806,3802247⟩,
  ⟨3511771,3802215⟩,
  ⟨3511736,3802184⟩,
  ⟨3511701,3802153⟩,
  ⟨3511666,3802122⟩,
  ⟨3511631,3802091⟩,
  ⟨3511596,3802060⟩,
  ⟨3511561,3802029⟩,
  ⟨3511526,3801998⟩,
  ⟨3511491,3801967⟩,
  ⟨3511456,3801936⟩,
  ⟨3511421,3801905⟩,
  ⟨3511386,3801874⟩,
  ⟨3511351,3801843⟩,
  ⟨3511316,3801812⟩,
  ⟨3511281,3801781⟩,
  ⟨3511246,3801750⟩
]

theorem screenB585100Block15936_15968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15936 screenB585100Boundary15968 screenB585100Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15936 screenB585100Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15968_16000 : List CellEndpoint := [
  ⟨3511211,3801719⟩,
  ⟨3511176,3801688⟩,
  ⟨3511141,3801657⟩,
  ⟨3511106,3801626⟩,
  ⟨3511071,3801595⟩,
  ⟨3511036,3801564⟩,
  ⟨3511001,3801533⟩,
  ⟨3510966,3801502⟩,
  ⟨3510931,3801471⟩,
  ⟨3510896,3801440⟩,
  ⟨3510861,3801409⟩,
  ⟨3510826,3801378⟩,
  ⟨3510791,3801347⟩,
  ⟨3510756,3801316⟩,
  ⟨3510721,3801285⟩,
  ⟨3510686,3801254⟩,
  ⟨3510651,3801223⟩,
  ⟨3510617,3801192⟩,
  ⟨3510582,3801161⟩,
  ⟨3510547,3801130⟩,
  ⟨3510512,3801099⟩,
  ⟨3510477,3801068⟩,
  ⟨3510442,3801037⟩,
  ⟨3510407,3801006⟩,
  ⟨3510372,3800975⟩,
  ⟨3510337,3800944⟩,
  ⟨3510302,3800913⟩,
  ⟨3510267,3800882⟩,
  ⟨3510232,3800851⟩,
  ⟨3510197,3800820⟩,
  ⟨3510162,3800789⟩,
  ⟨3510127,3800758⟩
]

theorem screenB585100Block15968_16000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15968 screenB585100Boundary16000 screenB585100Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 15968 screenB585100Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16000_16032 : List CellEndpoint := [
  ⟨3510092,3800727⟩,
  ⟨3510057,3800696⟩,
  ⟨3510023,3800665⟩,
  ⟨3509988,3800634⟩,
  ⟨3509953,3800603⟩,
  ⟨3509918,3800572⟩,
  ⟨3509883,3800541⟩,
  ⟨3509848,3800510⟩,
  ⟨3509813,3800479⟩,
  ⟨3509778,3800448⟩,
  ⟨3509743,3800417⟩,
  ⟨3509708,3800386⟩,
  ⟨3509673,3800355⟩,
  ⟨3509638,3800324⟩,
  ⟨3509604,3800293⟩,
  ⟨3509569,3800262⟩,
  ⟨3509534,3800232⟩,
  ⟨3509499,3800201⟩,
  ⟨3509464,3800170⟩,
  ⟨3509429,3800139⟩,
  ⟨3509394,3800108⟩,
  ⟨3509359,3800077⟩,
  ⟨3509324,3800046⟩,
  ⟨3509289,3800015⟩,
  ⟨3509255,3799984⟩,
  ⟨3509220,3799953⟩,
  ⟨3509185,3799922⟩,
  ⟨3509150,3799891⟩,
  ⟨3509115,3799860⟩,
  ⟨3509080,3799829⟩,
  ⟨3509045,3799798⟩,
  ⟨3509010,3799768⟩
]

theorem screenB585100Block16000_16032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16000 screenB585100Boundary16032 screenB585100Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16000 screenB585100Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16032_16064 : List CellEndpoint := [
  ⟨3508976,3799737⟩,
  ⟨3508941,3799706⟩,
  ⟨3508906,3799675⟩,
  ⟨3508871,3799644⟩,
  ⟨3508836,3799613⟩,
  ⟨3508801,3799582⟩,
  ⟨3508766,3799551⟩,
  ⟨3508731,3799520⟩,
  ⟨3508697,3799489⟩,
  ⟨3508662,3799458⟩,
  ⟨3508627,3799428⟩,
  ⟨3508592,3799397⟩,
  ⟨3508557,3799366⟩,
  ⟨3508522,3799335⟩,
  ⟨3508487,3799304⟩,
  ⟨3508453,3799273⟩,
  ⟨3508418,3799242⟩,
  ⟨3508383,3799211⟩,
  ⟨3508348,3799180⟩,
  ⟨3508313,3799150⟩,
  ⟨3508278,3799119⟩,
  ⟨3508244,3799088⟩,
  ⟨3508209,3799057⟩,
  ⟨3508174,3799026⟩,
  ⟨3508139,3798995⟩,
  ⟨3508104,3798964⟩,
  ⟨3508069,3798933⟩,
  ⟨3508035,3798903⟩,
  ⟨3508000,3798872⟩,
  ⟨3507965,3798841⟩,
  ⟨3507930,3798810⟩,
  ⟨3507895,3798779⟩
]

theorem screenB585100Block16032_16064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16032 screenB585100Boundary16064 screenB585100Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16032 screenB585100Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16064_16096 : List CellEndpoint := [
  ⟨3507860,3798748⟩,
  ⟨3507826,3798717⟩,
  ⟨3507791,3798686⟩,
  ⟨3507756,3798656⟩,
  ⟨3507721,3798625⟩,
  ⟨3507686,3798594⟩,
  ⟨3507652,3798563⟩,
  ⟨3507617,3798532⟩,
  ⟨3507582,3798501⟩,
  ⟨3507547,3798470⟩,
  ⟨3507512,3798440⟩,
  ⟨3507478,3798409⟩,
  ⟨3507443,3798378⟩,
  ⟨3507408,3798347⟩,
  ⟨3507373,3798316⟩,
  ⟨3507338,3798285⟩,
  ⟨3507304,3798255⟩,
  ⟨3507269,3798224⟩,
  ⟨3507234,3798193⟩,
  ⟨3507199,3798162⟩,
  ⟨3507164,3798131⟩,
  ⟨3507130,3798100⟩,
  ⟨3507095,3798070⟩,
  ⟨3507060,3798039⟩,
  ⟨3507025,3798008⟩,
  ⟨3506991,3797977⟩,
  ⟨3506956,3797946⟩,
  ⟨3506921,3797916⟩,
  ⟨3506886,3797885⟩,
  ⟨3506851,3797854⟩,
  ⟨3506817,3797823⟩,
  ⟨3506782,3797792⟩
]

theorem screenB585100Block16064_16096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16064 screenB585100Boundary16096 screenB585100Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16064 screenB585100Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16096_16128 : List CellEndpoint := [
  ⟨3506747,3797761⟩,
  ⟨3506712,3797731⟩,
  ⟨3506678,3797700⟩,
  ⟨3506643,3797669⟩,
  ⟨3506608,3797638⟩,
  ⟨3506573,3797607⟩,
  ⟨3506539,3797577⟩,
  ⟨3506504,3797546⟩,
  ⟨3506469,3797515⟩,
  ⟨3506434,3797484⟩,
  ⟨3506400,3797453⟩,
  ⟨3506365,3797423⟩,
  ⟨3506330,3797392⟩,
  ⟨3506295,3797361⟩,
  ⟨3506261,3797330⟩,
  ⟨3506226,3797300⟩,
  ⟨3506191,3797269⟩,
  ⟨3506157,3797238⟩,
  ⟨3506122,3797207⟩,
  ⟨3506087,3797176⟩,
  ⟨3506052,3797146⟩,
  ⟨3506018,3797115⟩,
  ⟨3505983,3797084⟩,
  ⟨3505948,3797053⟩,
  ⟨3505913,3797023⟩,
  ⟨3505879,3796992⟩,
  ⟨3505844,3796961⟩,
  ⟨3505809,3796930⟩,
  ⟨3505774,3796900⟩,
  ⟨3505740,3796869⟩,
  ⟨3505705,3796838⟩,
  ⟨3505670,3796807⟩
]

theorem screenB585100Block16096_16128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16096 screenB585100Boundary16128 screenB585100Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16096 screenB585100Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16128_16160 : List CellEndpoint := [
  ⟨3505636,3796776⟩,
  ⟨3505601,3796746⟩,
  ⟨3505566,3796715⟩,
  ⟨3505531,3796684⟩,
  ⟨3505497,3796653⟩,
  ⟨3505462,3796623⟩,
  ⟨3505427,3796592⟩,
  ⟨3505393,3796561⟩,
  ⟨3505358,3796530⟩,
  ⟨3505323,3796500⟩,
  ⟨3505289,3796469⟩,
  ⟨3505254,3796438⟩,
  ⟨3505219,3796408⟩,
  ⟨3505184,3796377⟩,
  ⟨3505150,3796346⟩,
  ⟨3505115,3796315⟩,
  ⟨3505080,3796285⟩,
  ⟨3505046,3796254⟩,
  ⟨3505011,3796223⟩,
  ⟨3504976,3796192⟩,
  ⟨3504942,3796162⟩,
  ⟨3504907,3796131⟩,
  ⟨3504872,3796100⟩,
  ⟨3504838,3796070⟩,
  ⟨3504803,3796039⟩,
  ⟨3504768,3796008⟩,
  ⟨3504734,3795977⟩,
  ⟨3504699,3795947⟩,
  ⟨3504664,3795916⟩,
  ⟨3504630,3795885⟩,
  ⟨3504595,3795855⟩,
  ⟨3504560,3795824⟩
]

theorem screenB585100Block16128_16160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16128 screenB585100Boundary16160 screenB585100Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16128 screenB585100Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16160_16192 : List CellEndpoint := [
  ⟨3504526,3795793⟩,
  ⟨3504491,3795763⟩,
  ⟨3504456,3795732⟩,
  ⟨3504422,3795701⟩,
  ⟨3504387,3795670⟩,
  ⟨3504352,3795640⟩,
  ⟨3504318,3795609⟩,
  ⟨3504283,3795578⟩,
  ⟨3504248,3795548⟩,
  ⟨3504214,3795517⟩,
  ⟨3504179,3795486⟩,
  ⟨3504144,3795456⟩,
  ⟨3504110,3795425⟩,
  ⟨3504075,3795394⟩,
  ⟨3504041,3795364⟩,
  ⟨3504006,3795333⟩,
  ⟨3503971,3795302⟩,
  ⟨3503937,3795272⟩,
  ⟨3503902,3795241⟩,
  ⟨3503867,3795210⟩,
  ⟨3503833,3795180⟩,
  ⟨3503798,3795149⟩,
  ⟨3503764,3795118⟩,
  ⟨3503729,3795088⟩,
  ⟨3503694,3795057⟩,
  ⟨3503660,3795026⟩,
  ⟨3503625,3794996⟩,
  ⟨3503590,3794965⟩,
  ⟨3503556,3794934⟩,
  ⟨3503521,3794904⟩,
  ⟨3503487,3794873⟩,
  ⟨3503452,3794842⟩
]

theorem screenB585100Block16160_16192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16160 screenB585100Boundary16192 screenB585100Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16160 screenB585100Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16192_16224 : List CellEndpoint := [
  ⟨3503417,3794812⟩,
  ⟨3503383,3794781⟩,
  ⟨3503348,3794750⟩,
  ⟨3503314,3794720⟩,
  ⟨3503279,3794689⟩,
  ⟨3503244,3794658⟩,
  ⟨3503210,3794628⟩,
  ⟨3503175,3794597⟩,
  ⟨3503141,3794567⟩,
  ⟨3503106,3794536⟩,
  ⟨3503071,3794505⟩,
  ⟨3503037,3794475⟩,
  ⟨3503002,3794444⟩,
  ⟨3502968,3794413⟩,
  ⟨3502933,3794383⟩,
  ⟨3502899,3794352⟩,
  ⟨3502864,3794322⟩,
  ⟨3502829,3794291⟩,
  ⟨3502795,3794260⟩,
  ⟨3502760,3794230⟩,
  ⟨3502726,3794199⟩,
  ⟨3502691,3794168⟩,
  ⟨3502656,3794138⟩,
  ⟨3502622,3794107⟩,
  ⟨3502587,3794077⟩,
  ⟨3502553,3794046⟩,
  ⟨3502518,3794015⟩,
  ⟨3502484,3793985⟩,
  ⟨3502449,3793954⟩,
  ⟨3502415,3793924⟩,
  ⟨3502380,3793893⟩,
  ⟨3502345,3793862⟩
]

theorem screenB585100Block16192_16224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16192 screenB585100Boundary16224 screenB585100Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16192 screenB585100Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16224_16256 : List CellEndpoint := [
  ⟨3502311,3793832⟩,
  ⟨3502276,3793801⟩,
  ⟨3502242,3793771⟩,
  ⟨3502207,3793740⟩,
  ⟨3502173,3793709⟩,
  ⟨3502138,3793679⟩,
  ⟨3502104,3793648⟩,
  ⟨3502069,3793618⟩,
  ⟨3502034,3793587⟩,
  ⟨3502000,3793557⟩,
  ⟨3501965,3793526⟩,
  ⟨3501931,3793495⟩,
  ⟨3501896,3793465⟩,
  ⟨3501862,3793434⟩,
  ⟨3501827,3793404⟩,
  ⟨3501793,3793373⟩,
  ⟨3501758,3793343⟩,
  ⟨3501724,3793312⟩,
  ⟨3501689,3793281⟩,
  ⟨3501655,3793251⟩,
  ⟨3501620,3793220⟩,
  ⟨3501586,3793190⟩,
  ⟨3501551,3793159⟩,
  ⟨3501517,3793129⟩,
  ⟨3501482,3793098⟩,
  ⟨3501448,3793068⟩,
  ⟨3501413,3793037⟩,
  ⟨3501379,3793006⟩,
  ⟨3501344,3792976⟩,
  ⟨3501310,3792945⟩,
  ⟨3501275,3792915⟩,
  ⟨3501241,3792884⟩
]

theorem screenB585100Block16224_16256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16224 screenB585100Boundary16256 screenB585100Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16224 screenB585100Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16256_16288 : List CellEndpoint := [
  ⟨3501206,3792854⟩,
  ⟨3501172,3792823⟩,
  ⟨3501137,3792793⟩,
  ⟨3501103,3792762⟩,
  ⟨3501068,3792732⟩,
  ⟨3501034,3792701⟩,
  ⟨3500999,3792670⟩,
  ⟨3500965,3792640⟩,
  ⟨3500930,3792609⟩,
  ⟨3500896,3792579⟩,
  ⟨3500861,3792548⟩,
  ⟨3500827,3792518⟩,
  ⟨3500792,3792487⟩,
  ⟨3500758,3792457⟩,
  ⟨3500723,3792426⟩,
  ⟨3500689,3792396⟩,
  ⟨3500654,3792365⟩,
  ⟨3500620,3792335⟩,
  ⟨3500585,3792304⟩,
  ⟨3500551,3792274⟩,
  ⟨3500516,3792243⟩,
  ⟨3500482,3792213⟩,
  ⟨3500447,3792182⟩,
  ⟨3500413,3792152⟩,
  ⟨3500379,3792121⟩,
  ⟨3500344,3792091⟩,
  ⟨3500310,3792060⟩,
  ⟨3500275,3792030⟩,
  ⟨3500241,3791999⟩,
  ⟨3500206,3791969⟩,
  ⟨3500172,3791938⟩,
  ⟨3500137,3791908⟩
]

theorem screenB585100Block16256_16288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16256 screenB585100Boundary16288 screenB585100Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16256 screenB585100Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16288_16320 : List CellEndpoint := [
  ⟨3500103,3791877⟩,
  ⟨3500068,3791847⟩,
  ⟨3500034,3791816⟩,
  ⟨3499999,3791786⟩,
  ⟨3499965,3791755⟩,
  ⟨3499931,3791725⟩,
  ⟨3499896,3791694⟩,
  ⟨3499862,3791664⟩,
  ⟨3499827,3791633⟩,
  ⟨3499793,3791603⟩,
  ⟨3499758,3791572⟩,
  ⟨3499724,3791542⟩,
  ⟨3499690,3791512⟩,
  ⟨3499655,3791481⟩,
  ⟨3499621,3791451⟩,
  ⟨3499586,3791420⟩,
  ⟨3499552,3791390⟩,
  ⟨3499517,3791359⟩,
  ⟨3499483,3791329⟩,
  ⟨3499449,3791298⟩,
  ⟨3499414,3791268⟩,
  ⟨3499380,3791237⟩,
  ⟨3499345,3791207⟩,
  ⟨3499311,3791176⟩,
  ⟨3499276,3791146⟩,
  ⟨3499242,3791116⟩,
  ⟨3499208,3791085⟩,
  ⟨3499173,3791055⟩,
  ⟨3499139,3791024⟩,
  ⟨3499104,3790994⟩,
  ⟨3499070,3790963⟩,
  ⟨3499036,3790933⟩
]

theorem screenB585100Block16288_16320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16288 screenB585100Boundary16320 screenB585100Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16288 screenB585100Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16320_16352 : List CellEndpoint := [
  ⟨3499001,3790903⟩,
  ⟨3498967,3790872⟩,
  ⟨3498932,3790842⟩,
  ⟨3498898,3790811⟩,
  ⟨3498864,3790781⟩,
  ⟨3498829,3790750⟩,
  ⟨3498795,3790720⟩,
  ⟨3498760,3790690⟩,
  ⟨3498726,3790659⟩,
  ⟨3498692,3790629⟩,
  ⟨3498657,3790598⟩,
  ⟨3498623,3790568⟩,
  ⟨3498589,3790537⟩,
  ⟨3498554,3790507⟩,
  ⟨3498520,3790477⟩,
  ⟨3498485,3790446⟩,
  ⟨3498451,3790416⟩,
  ⟨3498417,3790385⟩,
  ⟨3498382,3790355⟩,
  ⟨3498348,3790325⟩,
  ⟨3498314,3790294⟩,
  ⟨3498279,3790264⟩,
  ⟨3498245,3790233⟩,
  ⟨3498211,3790203⟩,
  ⟨3498176,3790173⟩,
  ⟨3498142,3790142⟩,
  ⟨3498107,3790112⟩,
  ⟨3498073,3790081⟩,
  ⟨3498039,3790051⟩,
  ⟨3498004,3790021⟩,
  ⟨3497970,3789990⟩,
  ⟨3497936,3789960⟩
]

theorem screenB585100Block16320_16352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16320 screenB585100Boundary16352 screenB585100Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16320 screenB585100Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows16352_16384 : List CellEndpoint := [
  ⟨3497901,3789929⟩,
  ⟨3497867,3789899⟩,
  ⟨3497833,3789869⟩,
  ⟨3497798,3789838⟩,
  ⟨3497764,3789808⟩,
  ⟨3497730,3789778⟩,
  ⟨3497695,3789747⟩,
  ⟨3497661,3789717⟩,
  ⟨3497627,3789686⟩,
  ⟨3497592,3789656⟩,
  ⟨3497558,3789626⟩,
  ⟨3497524,3789595⟩,
  ⟨3497489,3789565⟩,
  ⟨3497455,3789535⟩,
  ⟨3497421,3789504⟩,
  ⟨3497386,3789474⟩,
  ⟨3497352,3789444⟩,
  ⟨3497318,3789413⟩,
  ⟨3497283,3789383⟩,
  ⟨3497249,3789352⟩,
  ⟨3497215,3789322⟩,
  ⟨3497181,3789292⟩,
  ⟨3497146,3789261⟩,
  ⟨3497112,3789231⟩,
  ⟨3497078,3789201⟩,
  ⟨3497043,3789170⟩,
  ⟨3497009,3789140⟩,
  ⟨3496975,3789110⟩,
  ⟨3496940,3789079⟩,
  ⟨3496906,3789049⟩,
  ⟨3496872,3789019⟩,
  ⟨3496838,3788988⟩
]

theorem screenB585100Block16352_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16352 screenB585100Boundary16384 screenB585100Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 16352 screenB585100Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows15360_15424 : List CellEndpoint := screenB585100Rows15360_15392++screenB585100Rows15392_15424
theorem screenB585100Block15360_15424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary15424 screenB585100Rows15360_15424 :=
  screenB585100Block15360_15392.append screenB585100Block15392_15424

def screenB585100Rows15424_15488 : List CellEndpoint := screenB585100Rows15424_15456++screenB585100Rows15456_15488
theorem screenB585100Block15424_15488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15424 screenB585100Boundary15488 screenB585100Rows15424_15488 :=
  screenB585100Block15424_15456.append screenB585100Block15456_15488

def screenB585100Rows15360_15488 : List CellEndpoint := screenB585100Rows15360_15424++screenB585100Rows15424_15488
theorem screenB585100Block15360_15488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary15488 screenB585100Rows15360_15488 :=
  screenB585100Block15360_15424.append screenB585100Block15424_15488

def screenB585100Rows15488_15552 : List CellEndpoint := screenB585100Rows15488_15520++screenB585100Rows15520_15552
theorem screenB585100Block15488_15552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15488 screenB585100Boundary15552 screenB585100Rows15488_15552 :=
  screenB585100Block15488_15520.append screenB585100Block15520_15552

def screenB585100Rows15552_15616 : List CellEndpoint := screenB585100Rows15552_15584++screenB585100Rows15584_15616
theorem screenB585100Block15552_15616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15552 screenB585100Boundary15616 screenB585100Rows15552_15616 :=
  screenB585100Block15552_15584.append screenB585100Block15584_15616

def screenB585100Rows15488_15616 : List CellEndpoint := screenB585100Rows15488_15552++screenB585100Rows15552_15616
theorem screenB585100Block15488_15616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15488 screenB585100Boundary15616 screenB585100Rows15488_15616 :=
  screenB585100Block15488_15552.append screenB585100Block15552_15616

def screenB585100Rows15360_15616 : List CellEndpoint := screenB585100Rows15360_15488++screenB585100Rows15488_15616
theorem screenB585100Block15360_15616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary15616 screenB585100Rows15360_15616 :=
  screenB585100Block15360_15488.append screenB585100Block15488_15616

def screenB585100Rows15616_15680 : List CellEndpoint := screenB585100Rows15616_15648++screenB585100Rows15648_15680
theorem screenB585100Block15616_15680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15616 screenB585100Boundary15680 screenB585100Rows15616_15680 :=
  screenB585100Block15616_15648.append screenB585100Block15648_15680

def screenB585100Rows15680_15744 : List CellEndpoint := screenB585100Rows15680_15712++screenB585100Rows15712_15744
theorem screenB585100Block15680_15744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15680 screenB585100Boundary15744 screenB585100Rows15680_15744 :=
  screenB585100Block15680_15712.append screenB585100Block15712_15744

def screenB585100Rows15616_15744 : List CellEndpoint := screenB585100Rows15616_15680++screenB585100Rows15680_15744
theorem screenB585100Block15616_15744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15616 screenB585100Boundary15744 screenB585100Rows15616_15744 :=
  screenB585100Block15616_15680.append screenB585100Block15680_15744

def screenB585100Rows15744_15808 : List CellEndpoint := screenB585100Rows15744_15776++screenB585100Rows15776_15808
theorem screenB585100Block15744_15808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15744 screenB585100Boundary15808 screenB585100Rows15744_15808 :=
  screenB585100Block15744_15776.append screenB585100Block15776_15808

def screenB585100Rows15808_15872 : List CellEndpoint := screenB585100Rows15808_15840++screenB585100Rows15840_15872
theorem screenB585100Block15808_15872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15808 screenB585100Boundary15872 screenB585100Rows15808_15872 :=
  screenB585100Block15808_15840.append screenB585100Block15840_15872

def screenB585100Rows15744_15872 : List CellEndpoint := screenB585100Rows15744_15808++screenB585100Rows15808_15872
theorem screenB585100Block15744_15872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15744 screenB585100Boundary15872 screenB585100Rows15744_15872 :=
  screenB585100Block15744_15808.append screenB585100Block15808_15872

def screenB585100Rows15616_15872 : List CellEndpoint := screenB585100Rows15616_15744++screenB585100Rows15744_15872
theorem screenB585100Block15616_15872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15616 screenB585100Boundary15872 screenB585100Rows15616_15872 :=
  screenB585100Block15616_15744.append screenB585100Block15744_15872

def screenB585100Rows15360_15872 : List CellEndpoint := screenB585100Rows15360_15616++screenB585100Rows15616_15872
theorem screenB585100Block15360_15872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary15872 screenB585100Rows15360_15872 :=
  screenB585100Block15360_15616.append screenB585100Block15616_15872

def screenB585100Rows15872_15936 : List CellEndpoint := screenB585100Rows15872_15904++screenB585100Rows15904_15936
theorem screenB585100Block15872_15936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15872 screenB585100Boundary15936 screenB585100Rows15872_15936 :=
  screenB585100Block15872_15904.append screenB585100Block15904_15936

def screenB585100Rows15936_16000 : List CellEndpoint := screenB585100Rows15936_15968++screenB585100Rows15968_16000
theorem screenB585100Block15936_16000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15936 screenB585100Boundary16000 screenB585100Rows15936_16000 :=
  screenB585100Block15936_15968.append screenB585100Block15968_16000

def screenB585100Rows15872_16000 : List CellEndpoint := screenB585100Rows15872_15936++screenB585100Rows15936_16000
theorem screenB585100Block15872_16000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15872 screenB585100Boundary16000 screenB585100Rows15872_16000 :=
  screenB585100Block15872_15936.append screenB585100Block15936_16000

def screenB585100Rows16000_16064 : List CellEndpoint := screenB585100Rows16000_16032++screenB585100Rows16032_16064
theorem screenB585100Block16000_16064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16000 screenB585100Boundary16064 screenB585100Rows16000_16064 :=
  screenB585100Block16000_16032.append screenB585100Block16032_16064

def screenB585100Rows16064_16128 : List CellEndpoint := screenB585100Rows16064_16096++screenB585100Rows16096_16128
theorem screenB585100Block16064_16128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16064 screenB585100Boundary16128 screenB585100Rows16064_16128 :=
  screenB585100Block16064_16096.append screenB585100Block16096_16128

def screenB585100Rows16000_16128 : List CellEndpoint := screenB585100Rows16000_16064++screenB585100Rows16064_16128
theorem screenB585100Block16000_16128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16000 screenB585100Boundary16128 screenB585100Rows16000_16128 :=
  screenB585100Block16000_16064.append screenB585100Block16064_16128

def screenB585100Rows15872_16128 : List CellEndpoint := screenB585100Rows15872_16000++screenB585100Rows16000_16128
theorem screenB585100Block15872_16128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15872 screenB585100Boundary16128 screenB585100Rows15872_16128 :=
  screenB585100Block15872_16000.append screenB585100Block16000_16128

def screenB585100Rows16128_16192 : List CellEndpoint := screenB585100Rows16128_16160++screenB585100Rows16160_16192
theorem screenB585100Block16128_16192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16128 screenB585100Boundary16192 screenB585100Rows16128_16192 :=
  screenB585100Block16128_16160.append screenB585100Block16160_16192

def screenB585100Rows16192_16256 : List CellEndpoint := screenB585100Rows16192_16224++screenB585100Rows16224_16256
theorem screenB585100Block16192_16256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16192 screenB585100Boundary16256 screenB585100Rows16192_16256 :=
  screenB585100Block16192_16224.append screenB585100Block16224_16256

def screenB585100Rows16128_16256 : List CellEndpoint := screenB585100Rows16128_16192++screenB585100Rows16192_16256
theorem screenB585100Block16128_16256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16128 screenB585100Boundary16256 screenB585100Rows16128_16256 :=
  screenB585100Block16128_16192.append screenB585100Block16192_16256

def screenB585100Rows16256_16320 : List CellEndpoint := screenB585100Rows16256_16288++screenB585100Rows16288_16320
theorem screenB585100Block16256_16320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16256 screenB585100Boundary16320 screenB585100Rows16256_16320 :=
  screenB585100Block16256_16288.append screenB585100Block16288_16320

def screenB585100Rows16320_16384 : List CellEndpoint := screenB585100Rows16320_16352++screenB585100Rows16352_16384
theorem screenB585100Block16320_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16320 screenB585100Boundary16384 screenB585100Rows16320_16384 :=
  screenB585100Block16320_16352.append screenB585100Block16352_16384

def screenB585100Rows16256_16384 : List CellEndpoint := screenB585100Rows16256_16320++screenB585100Rows16320_16384
theorem screenB585100Block16256_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16256 screenB585100Boundary16384 screenB585100Rows16256_16384 :=
  screenB585100Block16256_16320.append screenB585100Block16320_16384

def screenB585100Rows16128_16384 : List CellEndpoint := screenB585100Rows16128_16256++screenB585100Rows16256_16384
theorem screenB585100Block16128_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary16128 screenB585100Boundary16384 screenB585100Rows16128_16384 :=
  screenB585100Block16128_16256.append screenB585100Block16256_16384

def screenB585100Rows15872_16384 : List CellEndpoint := screenB585100Rows15872_16128++screenB585100Rows16128_16384
theorem screenB585100Block15872_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15872 screenB585100Boundary16384 screenB585100Rows15872_16384 :=
  screenB585100Block15872_16128.append screenB585100Block16128_16384

def screenB585100Rows15360_16384 : List CellEndpoint := screenB585100Rows15360_15872++screenB585100Rows15872_16384
theorem screenB585100Block15360_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary15360 screenB585100Boundary16384 screenB585100Rows15360_16384 :=
  screenB585100Block15360_15872.append screenB585100Block15872_16384

end V8.RealModel.ScreenGrid
