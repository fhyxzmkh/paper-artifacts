import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows15872_15904 : List CellEndpoint := [
  ⟨3262748,3573413⟩,
  ⟨3262710,3573380⟩,
  ⟨3262672,3573347⟩,
  ⟨3262635,3573314⟩,
  ⟨3262597,3573281⟩,
  ⟨3262559,3573248⟩,
  ⟨3262521,3573215⟩,
  ⟨3262483,3573182⟩,
  ⟨3262445,3573149⟩,
  ⟨3262407,3573116⟩,
  ⟨3262370,3573083⟩,
  ⟨3262332,3573050⟩,
  ⟨3262294,3573017⟩,
  ⟨3262256,3572984⟩,
  ⟨3262218,3572951⟩,
  ⟨3262180,3572919⟩,
  ⟨3262143,3572886⟩,
  ⟨3262105,3572853⟩,
  ⟨3262067,3572820⟩,
  ⟨3262029,3572787⟩,
  ⟨3261991,3572754⟩,
  ⟨3261953,3572721⟩,
  ⟨3261916,3572688⟩,
  ⟨3261878,3572655⟩,
  ⟨3261840,3572622⟩,
  ⟨3261802,3572589⟩,
  ⟨3261764,3572556⟩,
  ⟨3261727,3572523⟩,
  ⟨3261689,3572490⟩,
  ⟨3261651,3572457⟩,
  ⟨3261613,3572424⟩,
  ⟨3261575,3572391⟩
]

theorem screenA247400Block15872_15904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15872 screenA247400Boundary15904 screenA247400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15872 screenA247400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15904_15936 : List CellEndpoint := [
  ⟨3261538,3572359⟩,
  ⟨3261500,3572326⟩,
  ⟨3261462,3572293⟩,
  ⟨3261424,3572260⟩,
  ⟨3261386,3572227⟩,
  ⟨3261348,3572194⟩,
  ⟨3261311,3572161⟩,
  ⟨3261273,3572128⟩,
  ⟨3261235,3572095⟩,
  ⟨3261197,3572062⟩,
  ⟨3261160,3572029⟩,
  ⟨3261122,3571997⟩,
  ⟨3261084,3571964⟩,
  ⟨3261046,3571931⟩,
  ⟨3261008,3571898⟩,
  ⟨3260971,3571865⟩,
  ⟨3260933,3571832⟩,
  ⟨3260895,3571799⟩,
  ⟨3260857,3571766⟩,
  ⟨3260820,3571733⟩,
  ⟨3260782,3571700⟩,
  ⟨3260744,3571668⟩,
  ⟨3260706,3571635⟩,
  ⟨3260668,3571602⟩,
  ⟨3260631,3571569⟩,
  ⟨3260593,3571536⟩,
  ⟨3260555,3571503⟩,
  ⟨3260517,3571470⟩,
  ⟨3260480,3571437⟩,
  ⟨3260442,3571405⟩,
  ⟨3260404,3571372⟩,
  ⟨3260366,3571339⟩
]

theorem screenA247400Block15904_15936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15904 screenA247400Boundary15936 screenA247400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15904 screenA247400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15936_15968 : List CellEndpoint := [
  ⟨3260329,3571306⟩,
  ⟨3260291,3571273⟩,
  ⟨3260253,3571240⟩,
  ⟨3260215,3571207⟩,
  ⟨3260178,3571175⟩,
  ⟨3260140,3571142⟩,
  ⟨3260102,3571109⟩,
  ⟨3260064,3571076⟩,
  ⟨3260027,3571043⟩,
  ⟨3259989,3571010⟩,
  ⟨3259951,3570977⟩,
  ⟨3259914,3570945⟩,
  ⟨3259876,3570912⟩,
  ⟨3259838,3570879⟩,
  ⟨3259800,3570846⟩,
  ⟨3259763,3570813⟩,
  ⟨3259725,3570780⟩,
  ⟨3259687,3570748⟩,
  ⟨3259649,3570715⟩,
  ⟨3259612,3570682⟩,
  ⟨3259574,3570649⟩,
  ⟨3259536,3570616⟩,
  ⟨3259499,3570583⟩,
  ⟨3259461,3570551⟩,
  ⟨3259423,3570518⟩,
  ⟨3259386,3570485⟩,
  ⟨3259348,3570452⟩,
  ⟨3259310,3570419⟩,
  ⟨3259272,3570386⟩,
  ⟨3259235,3570354⟩,
  ⟨3259197,3570321⟩,
  ⟨3259159,3570288⟩
]

theorem screenA247400Block15936_15968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15936 screenA247400Boundary15968 screenA247400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15936 screenA247400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15968_16000 : List CellEndpoint := [
  ⟨3259122,3570255⟩,
  ⟨3259084,3570222⟩,
  ⟨3259046,3570190⟩,
  ⟨3259009,3570157⟩,
  ⟨3258971,3570124⟩,
  ⟨3258933,3570091⟩,
  ⟨3258896,3570058⟩,
  ⟨3258858,3570026⟩,
  ⟨3258820,3569993⟩,
  ⟨3258783,3569960⟩,
  ⟨3258745,3569927⟩,
  ⟨3258707,3569894⟩,
  ⟨3258669,3569862⟩,
  ⟨3258632,3569829⟩,
  ⟨3258594,3569796⟩,
  ⟨3258556,3569763⟩,
  ⟨3258519,3569730⟩,
  ⟨3258481,3569698⟩,
  ⟨3258443,3569665⟩,
  ⟨3258406,3569632⟩,
  ⟨3258368,3569599⟩,
  ⟨3258330,3569567⟩,
  ⟨3258293,3569534⟩,
  ⟨3258255,3569501⟩,
  ⟨3258218,3569468⟩,
  ⟨3258180,3569436⟩,
  ⟨3258142,3569403⟩,
  ⟨3258105,3569370⟩,
  ⟨3258067,3569337⟩,
  ⟨3258029,3569305⟩,
  ⟨3257992,3569272⟩,
  ⟨3257954,3569239⟩
]

theorem screenA247400Block15968_16000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15968 screenA247400Boundary16000 screenA247400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15968 screenA247400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16000_16032 : List CellEndpoint := [
  ⟨3257916,3569206⟩,
  ⟨3257879,3569174⟩,
  ⟨3257841,3569141⟩,
  ⟨3257803,3569108⟩,
  ⟨3257766,3569075⟩,
  ⟨3257728,3569043⟩,
  ⟨3257691,3569010⟩,
  ⟨3257653,3568977⟩,
  ⟨3257615,3568944⟩,
  ⟨3257578,3568912⟩,
  ⟨3257540,3568879⟩,
  ⟨3257502,3568846⟩,
  ⟨3257465,3568813⟩,
  ⟨3257427,3568781⟩,
  ⟨3257390,3568748⟩,
  ⟨3257352,3568715⟩,
  ⟨3257314,3568682⟩,
  ⟨3257277,3568650⟩,
  ⟨3257239,3568617⟩,
  ⟨3257202,3568584⟩,
  ⟨3257164,3568552⟩,
  ⟨3257126,3568519⟩,
  ⟨3257089,3568486⟩,
  ⟨3257051,3568453⟩,
  ⟨3257014,3568421⟩,
  ⟨3256976,3568388⟩,
  ⟨3256938,3568355⟩,
  ⟨3256901,3568323⟩,
  ⟨3256863,3568290⟩,
  ⟨3256826,3568257⟩,
  ⟨3256788,3568225⟩,
  ⟨3256750,3568192⟩
]

theorem screenA247400Block16000_16032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16000 screenA247400Boundary16032 screenA247400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16000 screenA247400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16032_16064 : List CellEndpoint := [
  ⟨3256713,3568159⟩,
  ⟨3256675,3568126⟩,
  ⟨3256638,3568094⟩,
  ⟨3256600,3568061⟩,
  ⟨3256562,3568028⟩,
  ⟨3256525,3567996⟩,
  ⟨3256487,3567963⟩,
  ⟨3256450,3567930⟩,
  ⟨3256412,3567898⟩,
  ⟨3256375,3567865⟩,
  ⟨3256337,3567832⟩,
  ⟨3256299,3567800⟩,
  ⟨3256262,3567767⟩,
  ⟨3256224,3567734⟩,
  ⟨3256187,3567702⟩,
  ⟨3256149,3567669⟩,
  ⟨3256112,3567636⟩,
  ⟨3256074,3567604⟩,
  ⟨3256037,3567571⟩,
  ⟨3255999,3567538⟩,
  ⟨3255961,3567506⟩,
  ⟨3255924,3567473⟩,
  ⟨3255886,3567440⟩,
  ⟨3255849,3567408⟩,
  ⟨3255811,3567375⟩,
  ⟨3255774,3567342⟩,
  ⟨3255736,3567310⟩,
  ⟨3255699,3567277⟩,
  ⟨3255661,3567244⟩,
  ⟨3255624,3567212⟩,
  ⟨3255586,3567179⟩,
  ⟨3255549,3567146⟩
]

theorem screenA247400Block16032_16064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16032 screenA247400Boundary16064 screenA247400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16032 screenA247400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16064_16096 : List CellEndpoint := [
  ⟨3255511,3567114⟩,
  ⟨3255473,3567081⟩,
  ⟨3255436,3567049⟩,
  ⟨3255398,3567016⟩,
  ⟨3255361,3566983⟩,
  ⟨3255323,3566951⟩,
  ⟨3255286,3566918⟩,
  ⟨3255248,3566885⟩,
  ⟨3255211,3566853⟩,
  ⟨3255173,3566820⟩,
  ⟨3255136,3566788⟩,
  ⟨3255098,3566755⟩,
  ⟨3255061,3566722⟩,
  ⟨3255023,3566690⟩,
  ⟨3254986,3566657⟩,
  ⟨3254948,3566624⟩,
  ⟨3254911,3566592⟩,
  ⟨3254873,3566559⟩,
  ⟨3254836,3566527⟩,
  ⟨3254798,3566494⟩,
  ⟨3254761,3566461⟩,
  ⟨3254723,3566429⟩,
  ⟨3254686,3566396⟩,
  ⟨3254648,3566364⟩,
  ⟨3254611,3566331⟩,
  ⟨3254573,3566298⟩,
  ⟨3254536,3566266⟩,
  ⟨3254498,3566233⟩,
  ⟨3254461,3566201⟩,
  ⟨3254423,3566168⟩,
  ⟨3254386,3566136⟩,
  ⟨3254348,3566103⟩
]

theorem screenA247400Block16064_16096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16064 screenA247400Boundary16096 screenA247400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16064 screenA247400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16096_16128 : List CellEndpoint := [
  ⟨3254311,3566070⟩,
  ⟨3254274,3566038⟩,
  ⟨3254236,3566005⟩,
  ⟨3254199,3565973⟩,
  ⟨3254161,3565940⟩,
  ⟨3254124,3565907⟩,
  ⟨3254086,3565875⟩,
  ⟨3254049,3565842⟩,
  ⟨3254011,3565810⟩,
  ⟨3253974,3565777⟩,
  ⟨3253936,3565745⟩,
  ⟨3253899,3565712⟩,
  ⟨3253861,3565680⟩,
  ⟨3253824,3565647⟩,
  ⟨3253787,3565614⟩,
  ⟨3253749,3565582⟩,
  ⟨3253712,3565549⟩,
  ⟨3253674,3565517⟩,
  ⟨3253637,3565484⟩,
  ⟨3253599,3565452⟩,
  ⟨3253562,3565419⟩,
  ⟨3253524,3565387⟩,
  ⟨3253487,3565354⟩,
  ⟨3253450,3565321⟩,
  ⟨3253412,3565289⟩,
  ⟨3253375,3565256⟩,
  ⟨3253337,3565224⟩,
  ⟨3253300,3565191⟩,
  ⟨3253262,3565159⟩,
  ⟨3253225,3565126⟩,
  ⟨3253188,3565094⟩,
  ⟨3253150,3565061⟩
]

theorem screenA247400Block16096_16128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16096 screenA247400Boundary16128 screenA247400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16096 screenA247400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16128_16160 : List CellEndpoint := [
  ⟨3253113,3565029⟩,
  ⟨3253075,3564996⟩,
  ⟨3253038,3564964⟩,
  ⟨3253001,3564931⟩,
  ⟨3252963,3564899⟩,
  ⟨3252926,3564866⟩,
  ⟨3252888,3564834⟩,
  ⟨3252851,3564801⟩,
  ⟨3252814,3564769⟩,
  ⟨3252776,3564736⟩,
  ⟨3252739,3564704⟩,
  ⟨3252701,3564671⟩,
  ⟨3252664,3564639⟩,
  ⟨3252627,3564606⟩,
  ⟨3252589,3564574⟩,
  ⟨3252552,3564541⟩,
  ⟨3252514,3564509⟩,
  ⟨3252477,3564476⟩,
  ⟨3252440,3564444⟩,
  ⟨3252402,3564411⟩,
  ⟨3252365,3564379⟩,
  ⟨3252328,3564346⟩,
  ⟨3252290,3564314⟩,
  ⟨3252253,3564281⟩,
  ⟨3252215,3564249⟩,
  ⟨3252178,3564216⟩,
  ⟨3252141,3564184⟩,
  ⟨3252103,3564151⟩,
  ⟨3252066,3564119⟩,
  ⟨3252029,3564086⟩,
  ⟨3251991,3564054⟩,
  ⟨3251954,3564021⟩
]

theorem screenA247400Block16128_16160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16128 screenA247400Boundary16160 screenA247400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16128 screenA247400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16160_16192 : List CellEndpoint := [
  ⟨3251916,3563989⟩,
  ⟨3251879,3563956⟩,
  ⟨3251842,3563924⟩,
  ⟨3251804,3563891⟩,
  ⟨3251767,3563859⟩,
  ⟨3251730,3563826⟩,
  ⟨3251692,3563794⟩,
  ⟨3251655,3563762⟩,
  ⟨3251618,3563729⟩,
  ⟨3251580,3563697⟩,
  ⟨3251543,3563664⟩,
  ⟨3251506,3563632⟩,
  ⟨3251468,3563599⟩,
  ⟨3251431,3563567⟩,
  ⟨3251394,3563534⟩,
  ⟨3251356,3563502⟩,
  ⟨3251319,3563470⟩,
  ⟨3251282,3563437⟩,
  ⟨3251244,3563405⟩,
  ⟨3251207,3563372⟩,
  ⟨3251169,3563340⟩,
  ⟨3251132,3563307⟩,
  ⟨3251095,3563275⟩,
  ⟨3251058,3563242⟩,
  ⟨3251020,3563210⟩,
  ⟨3250983,3563178⟩,
  ⟨3250946,3563145⟩,
  ⟨3250908,3563113⟩,
  ⟨3250871,3563080⟩,
  ⟨3250834,3563048⟩,
  ⟨3250796,3563016⟩,
  ⟨3250759,3562983⟩
]

theorem screenA247400Block16160_16192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16160 screenA247400Boundary16192 screenA247400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16160 screenA247400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16192_16224 : List CellEndpoint := [
  ⟨3250722,3562951⟩,
  ⟨3250684,3562918⟩,
  ⟨3250647,3562886⟩,
  ⟨3250610,3562853⟩,
  ⟨3250572,3562821⟩,
  ⟨3250535,3562789⟩,
  ⟨3250498,3562756⟩,
  ⟨3250460,3562724⟩,
  ⟨3250423,3562691⟩,
  ⟨3250386,3562659⟩,
  ⟨3250349,3562627⟩,
  ⟨3250311,3562594⟩,
  ⟨3250274,3562562⟩,
  ⟨3250237,3562529⟩,
  ⟨3250199,3562497⟩,
  ⟨3250162,3562465⟩,
  ⟨3250125,3562432⟩,
  ⟨3250088,3562400⟩,
  ⟨3250050,3562368⟩,
  ⟨3250013,3562335⟩,
  ⟨3249976,3562303⟩,
  ⟨3249938,3562270⟩,
  ⟨3249901,3562238⟩,
  ⟨3249864,3562206⟩,
  ⟨3249827,3562173⟩,
  ⟨3249789,3562141⟩,
  ⟨3249752,3562109⟩,
  ⟨3249715,3562076⟩,
  ⟨3249678,3562044⟩,
  ⟨3249640,3562011⟩,
  ⟨3249603,3561979⟩,
  ⟨3249566,3561947⟩
]

theorem screenA247400Block16192_16224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16192 screenA247400Boundary16224 screenA247400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16192 screenA247400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16224_16256 : List CellEndpoint := [
  ⟨3249529,3561914⟩,
  ⟨3249491,3561882⟩,
  ⟨3249454,3561850⟩,
  ⟨3249417,3561817⟩,
  ⟨3249380,3561785⟩,
  ⟨3249342,3561753⟩,
  ⟨3249305,3561720⟩,
  ⟨3249268,3561688⟩,
  ⟨3249231,3561656⟩,
  ⟨3249193,3561623⟩,
  ⟨3249156,3561591⟩,
  ⟨3249119,3561559⟩,
  ⟨3249082,3561526⟩,
  ⟨3249044,3561494⟩,
  ⟨3249007,3561462⟩,
  ⟨3248970,3561429⟩,
  ⟨3248933,3561397⟩,
  ⟨3248895,3561365⟩,
  ⟨3248858,3561332⟩,
  ⟨3248821,3561300⟩,
  ⟨3248784,3561268⟩,
  ⟨3248747,3561235⟩,
  ⟨3248709,3561203⟩,
  ⟨3248672,3561171⟩,
  ⟨3248635,3561138⟩,
  ⟨3248598,3561106⟩,
  ⟨3248560,3561074⟩,
  ⟨3248523,3561041⟩,
  ⟨3248486,3561009⟩,
  ⟨3248449,3560977⟩,
  ⟨3248412,3560944⟩,
  ⟨3248374,3560912⟩
]

theorem screenA247400Block16224_16256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16224 screenA247400Boundary16256 screenA247400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16224 screenA247400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16256_16288 : List CellEndpoint := [
  ⟨3248337,3560880⟩,
  ⟨3248300,3560848⟩,
  ⟨3248263,3560815⟩,
  ⟨3248226,3560783⟩,
  ⟨3248188,3560751⟩,
  ⟨3248151,3560718⟩,
  ⟨3248114,3560686⟩,
  ⟨3248077,3560654⟩,
  ⟨3248040,3560622⟩,
  ⟨3248002,3560589⟩,
  ⟨3247965,3560557⟩,
  ⟨3247928,3560525⟩,
  ⟨3247891,3560492⟩,
  ⟨3247854,3560460⟩,
  ⟨3247817,3560428⟩,
  ⟨3247779,3560396⟩,
  ⟨3247742,3560363⟩,
  ⟨3247705,3560331⟩,
  ⟨3247668,3560299⟩,
  ⟨3247631,3560266⟩,
  ⟨3247594,3560234⟩,
  ⟨3247556,3560202⟩,
  ⟨3247519,3560170⟩,
  ⟨3247482,3560137⟩,
  ⟨3247445,3560105⟩,
  ⟨3247408,3560073⟩,
  ⟨3247371,3560041⟩,
  ⟨3247333,3560008⟩,
  ⟨3247296,3559976⟩,
  ⟨3247259,3559944⟩,
  ⟨3247222,3559912⟩,
  ⟨3247185,3559879⟩
]

theorem screenA247400Block16256_16288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16256 screenA247400Boundary16288 screenA247400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16256 screenA247400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16288_16320 : List CellEndpoint := [
  ⟨3247148,3559847⟩,
  ⟨3247111,3559815⟩,
  ⟨3247073,3559783⟩,
  ⟨3247036,3559750⟩,
  ⟨3246999,3559718⟩,
  ⟨3246962,3559686⟩,
  ⟨3246925,3559654⟩,
  ⟨3246888,3559621⟩,
  ⟨3246851,3559589⟩,
  ⟨3246813,3559557⟩,
  ⟨3246776,3559525⟩,
  ⟨3246739,3559492⟩,
  ⟨3246702,3559460⟩,
  ⟨3246665,3559428⟩,
  ⟨3246628,3559396⟩,
  ⟨3246591,3559364⟩,
  ⟨3246554,3559331⟩,
  ⟨3246516,3559299⟩,
  ⟨3246479,3559267⟩,
  ⟨3246442,3559235⟩,
  ⟨3246405,3559203⟩,
  ⟨3246368,3559170⟩,
  ⟨3246331,3559138⟩,
  ⟨3246294,3559106⟩,
  ⟨3246257,3559074⟩,
  ⟨3246220,3559041⟩,
  ⟨3246183,3559009⟩,
  ⟨3246145,3558977⟩,
  ⟨3246108,3558945⟩,
  ⟨3246071,3558913⟩,
  ⟨3246034,3558880⟩,
  ⟨3245997,3558848⟩
]

theorem screenA247400Block16288_16320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16288 screenA247400Boundary16320 screenA247400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16288 screenA247400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16320_16352 : List CellEndpoint := [
  ⟨3245960,3558816⟩,
  ⟨3245923,3558784⟩,
  ⟨3245886,3558752⟩,
  ⟨3245849,3558720⟩,
  ⟨3245812,3558687⟩,
  ⟨3245774,3558655⟩,
  ⟨3245737,3558623⟩,
  ⟨3245700,3558591⟩,
  ⟨3245663,3558559⟩,
  ⟨3245626,3558526⟩,
  ⟨3245589,3558494⟩,
  ⟨3245552,3558462⟩,
  ⟨3245515,3558430⟩,
  ⟨3245478,3558398⟩,
  ⟨3245441,3558366⟩,
  ⟨3245404,3558333⟩,
  ⟨3245367,3558301⟩,
  ⟨3245330,3558269⟩,
  ⟨3245293,3558237⟩,
  ⟨3245255,3558205⟩,
  ⟨3245218,3558173⟩,
  ⟨3245181,3558140⟩,
  ⟨3245144,3558108⟩,
  ⟨3245107,3558076⟩,
  ⟨3245070,3558044⟩,
  ⟨3245033,3558012⟩,
  ⟨3244996,3557980⟩,
  ⟨3244959,3557948⟩,
  ⟨3244922,3557915⟩,
  ⟨3244885,3557883⟩,
  ⟨3244848,3557851⟩,
  ⟨3244811,3557819⟩
]

theorem screenA247400Block16320_16352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16320 screenA247400Boundary16352 screenA247400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16320 screenA247400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows16352_16384 : List CellEndpoint := [
  ⟨3244774,3557787⟩,
  ⟨3244737,3557755⟩,
  ⟨3244700,3557723⟩,
  ⟨3244663,3557690⟩,
  ⟨3244626,3557658⟩,
  ⟨3244589,3557626⟩,
  ⟨3244552,3557594⟩,
  ⟨3244515,3557562⟩,
  ⟨3244477,3557530⟩,
  ⟨3244440,3557498⟩,
  ⟨3244403,3557466⟩,
  ⟨3244366,3557433⟩,
  ⟨3244329,3557401⟩,
  ⟨3244292,3557369⟩,
  ⟨3244255,3557337⟩,
  ⟨3244218,3557305⟩,
  ⟨3244181,3557273⟩,
  ⟨3244144,3557241⟩,
  ⟨3244107,3557209⟩,
  ⟨3244070,3557177⟩,
  ⟨3244033,3557144⟩,
  ⟨3243996,3557112⟩,
  ⟨3243959,3557080⟩,
  ⟨3243922,3557048⟩,
  ⟨3243885,3557016⟩,
  ⟨3243848,3556984⟩,
  ⟨3243811,3556952⟩,
  ⟨3243774,3556920⟩,
  ⟨3243737,3556888⟩,
  ⟨3243700,3556856⟩,
  ⟨3243663,3556824⟩,
  ⟨3243626,3556791⟩
]

theorem screenA247400Block16352_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16352 screenA247400Boundary16384 screenA247400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 16352 screenA247400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15872_15936 : List CellEndpoint := screenA247400Rows15872_15904++screenA247400Rows15904_15936
theorem screenA247400Block15872_15936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15872 screenA247400Boundary15936 screenA247400Rows15872_15936 :=
  screenA247400Block15872_15904.append screenA247400Block15904_15936

def screenA247400Rows15936_16000 : List CellEndpoint := screenA247400Rows15936_15968++screenA247400Rows15968_16000
theorem screenA247400Block15936_16000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15936 screenA247400Boundary16000 screenA247400Rows15936_16000 :=
  screenA247400Block15936_15968.append screenA247400Block15968_16000

def screenA247400Rows15872_16000 : List CellEndpoint := screenA247400Rows15872_15936++screenA247400Rows15936_16000
theorem screenA247400Block15872_16000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15872 screenA247400Boundary16000 screenA247400Rows15872_16000 :=
  screenA247400Block15872_15936.append screenA247400Block15936_16000

def screenA247400Rows16000_16064 : List CellEndpoint := screenA247400Rows16000_16032++screenA247400Rows16032_16064
theorem screenA247400Block16000_16064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16000 screenA247400Boundary16064 screenA247400Rows16000_16064 :=
  screenA247400Block16000_16032.append screenA247400Block16032_16064

def screenA247400Rows16064_16128 : List CellEndpoint := screenA247400Rows16064_16096++screenA247400Rows16096_16128
theorem screenA247400Block16064_16128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16064 screenA247400Boundary16128 screenA247400Rows16064_16128 :=
  screenA247400Block16064_16096.append screenA247400Block16096_16128

def screenA247400Rows16000_16128 : List CellEndpoint := screenA247400Rows16000_16064++screenA247400Rows16064_16128
theorem screenA247400Block16000_16128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16000 screenA247400Boundary16128 screenA247400Rows16000_16128 :=
  screenA247400Block16000_16064.append screenA247400Block16064_16128

def screenA247400Rows15872_16128 : List CellEndpoint := screenA247400Rows15872_16000++screenA247400Rows16000_16128
theorem screenA247400Block15872_16128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15872 screenA247400Boundary16128 screenA247400Rows15872_16128 :=
  screenA247400Block15872_16000.append screenA247400Block16000_16128

def screenA247400Rows16128_16192 : List CellEndpoint := screenA247400Rows16128_16160++screenA247400Rows16160_16192
theorem screenA247400Block16128_16192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16128 screenA247400Boundary16192 screenA247400Rows16128_16192 :=
  screenA247400Block16128_16160.append screenA247400Block16160_16192

def screenA247400Rows16192_16256 : List CellEndpoint := screenA247400Rows16192_16224++screenA247400Rows16224_16256
theorem screenA247400Block16192_16256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16192 screenA247400Boundary16256 screenA247400Rows16192_16256 :=
  screenA247400Block16192_16224.append screenA247400Block16224_16256

def screenA247400Rows16128_16256 : List CellEndpoint := screenA247400Rows16128_16192++screenA247400Rows16192_16256
theorem screenA247400Block16128_16256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16128 screenA247400Boundary16256 screenA247400Rows16128_16256 :=
  screenA247400Block16128_16192.append screenA247400Block16192_16256

def screenA247400Rows16256_16320 : List CellEndpoint := screenA247400Rows16256_16288++screenA247400Rows16288_16320
theorem screenA247400Block16256_16320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16256 screenA247400Boundary16320 screenA247400Rows16256_16320 :=
  screenA247400Block16256_16288.append screenA247400Block16288_16320

def screenA247400Rows16320_16384 : List CellEndpoint := screenA247400Rows16320_16352++screenA247400Rows16352_16384
theorem screenA247400Block16320_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16320 screenA247400Boundary16384 screenA247400Rows16320_16384 :=
  screenA247400Block16320_16352.append screenA247400Block16352_16384

def screenA247400Rows16256_16384 : List CellEndpoint := screenA247400Rows16256_16320++screenA247400Rows16320_16384
theorem screenA247400Block16256_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16256 screenA247400Boundary16384 screenA247400Rows16256_16384 :=
  screenA247400Block16256_16320.append screenA247400Block16320_16384

def screenA247400Rows16128_16384 : List CellEndpoint := screenA247400Rows16128_16256++screenA247400Rows16256_16384
theorem screenA247400Block16128_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary16128 screenA247400Boundary16384 screenA247400Rows16128_16384 :=
  screenA247400Block16128_16256.append screenA247400Block16256_16384

def screenA247400Rows15872_16384 : List CellEndpoint := screenA247400Rows15872_16128++screenA247400Rows16128_16384
theorem screenA247400Block15872_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15872 screenA247400Boundary16384 screenA247400Rows15872_16384 :=
  screenA247400Block15872_16128.append screenA247400Block16128_16384

end V8.RealModel.ScreenGrid
