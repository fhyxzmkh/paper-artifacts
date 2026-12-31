import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows06656_06688 : List CellEndpoint := [
  ⟨3495530,3779159⟩,
  ⟨3495450,3779084⟩,
  ⟨3495369,3779009⟩,
  ⟨3495289,3778935⟩,
  ⟨3495208,3778860⟩,
  ⟨3495127,3778785⟩,
  ⟨3495047,3778710⟩,
  ⟨3494966,3778635⟩,
  ⟨3494886,3778561⟩,
  ⟨3494805,3778486⟩,
  ⟨3494725,3778411⟩,
  ⟨3494644,3778336⟩,
  ⟨3494564,3778262⟩,
  ⟨3494483,3778187⟩,
  ⟨3494403,3778112⟩,
  ⟨3494322,3778038⟩,
  ⟨3494242,3777963⟩,
  ⟨3494162,3777888⟩,
  ⟨3494081,3777814⟩,
  ⟨3494001,3777739⟩,
  ⟨3493920,3777664⟩,
  ⟨3493840,3777590⟩,
  ⟨3493759,3777515⟩,
  ⟨3493679,3777440⟩,
  ⟨3493599,3777366⟩,
  ⟨3493518,3777291⟩,
  ⟨3493438,3777217⟩,
  ⟨3493358,3777142⟩,
  ⟨3493277,3777068⟩,
  ⟨3493197,3776993⟩,
  ⟨3493117,3776919⟩,
  ⟨3493036,3776844⟩
]

theorem screenA102700Block06656_06688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06656 screenA102700Boundary06688 screenA102700Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6656 screenA102700Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06688_06720 : List CellEndpoint := [
  ⟨3492956,3776769⟩,
  ⟨3492876,3776695⟩,
  ⟨3492796,3776620⟩,
  ⟨3492715,3776546⟩,
  ⟨3492635,3776471⟩,
  ⟨3492555,3776397⟩,
  ⟨3492475,3776323⟩,
  ⟨3492394,3776248⟩,
  ⟨3492314,3776174⟩,
  ⟨3492234,3776099⟩,
  ⟨3492154,3776025⟩,
  ⟨3492074,3775950⟩,
  ⟨3491994,3775876⟩,
  ⟨3491913,3775802⟩,
  ⟨3491833,3775727⟩,
  ⟨3491753,3775653⟩,
  ⟨3491673,3775579⟩,
  ⟨3491593,3775504⟩,
  ⟨3491513,3775430⟩,
  ⟨3491433,3775355⟩,
  ⟨3491352,3775281⟩,
  ⟨3491272,3775207⟩,
  ⟨3491192,3775133⟩,
  ⟨3491112,3775058⟩,
  ⟨3491032,3774984⟩,
  ⟨3490952,3774910⟩,
  ⟨3490872,3774835⟩,
  ⟨3490792,3774761⟩,
  ⟨3490712,3774687⟩,
  ⟨3490632,3774613⟩,
  ⟨3490552,3774538⟩,
  ⟨3490472,3774464⟩
]

theorem screenA102700Block06688_06720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06688 screenA102700Boundary06720 screenA102700Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6688 screenA102700Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06720_06752 : List CellEndpoint := [
  ⟨3490392,3774390⟩,
  ⟨3490312,3774316⟩,
  ⟨3490232,3774242⟩,
  ⟨3490152,3774167⟩,
  ⟨3490072,3774093⟩,
  ⟨3489992,3774019⟩,
  ⟨3489913,3773945⟩,
  ⟨3489833,3773871⟩,
  ⟨3489753,3773797⟩,
  ⟨3489673,3773723⟩,
  ⟨3489593,3773649⟩,
  ⟨3489513,3773574⟩,
  ⟨3489433,3773500⟩,
  ⟨3489353,3773426⟩,
  ⟨3489274,3773352⟩,
  ⟨3489194,3773278⟩,
  ⟨3489114,3773204⟩,
  ⟨3489034,3773130⟩,
  ⟨3488954,3773056⟩,
  ⟨3488875,3772982⟩,
  ⟨3488795,3772908⟩,
  ⟨3488715,3772834⟩,
  ⟨3488635,3772760⟩,
  ⟨3488556,3772686⟩,
  ⟨3488476,3772612⟩,
  ⟨3488396,3772538⟩,
  ⟨3488316,3772464⟩,
  ⟨3488237,3772390⟩,
  ⟨3488157,3772316⟩,
  ⟨3488077,3772242⟩,
  ⟨3487998,3772168⟩,
  ⟨3487918,3772094⟩
]

theorem screenA102700Block06720_06752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06720 screenA102700Boundary06752 screenA102700Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6720 screenA102700Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06752_06784 : List CellEndpoint := [
  ⟨3487838,3772021⟩,
  ⟨3487759,3771947⟩,
  ⟨3487679,3771873⟩,
  ⟨3487599,3771799⟩,
  ⟨3487520,3771725⟩,
  ⟨3487440,3771651⟩,
  ⟨3487361,3771577⟩,
  ⟨3487281,3771504⟩,
  ⟨3487202,3771430⟩,
  ⟨3487122,3771356⟩,
  ⟨3487042,3771282⟩,
  ⟨3486963,3771208⟩,
  ⟨3486883,3771135⟩,
  ⟨3486804,3771061⟩,
  ⟨3486724,3770987⟩,
  ⟨3486645,3770913⟩,
  ⟨3486565,3770840⟩,
  ⟨3486486,3770766⟩,
  ⟨3486406,3770692⟩,
  ⟨3486327,3770618⟩,
  ⟨3486247,3770545⟩,
  ⟨3486168,3770471⟩,
  ⟨3486089,3770397⟩,
  ⟨3486009,3770324⟩,
  ⟨3485930,3770250⟩,
  ⟨3485850,3770176⟩,
  ⟨3485771,3770103⟩,
  ⟨3485692,3770029⟩,
  ⟨3485612,3769955⟩,
  ⟨3485533,3769882⟩,
  ⟨3485453,3769808⟩,
  ⟨3485374,3769735⟩
]

theorem screenA102700Block06752_06784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06752 screenA102700Boundary06784 screenA102700Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6752 screenA102700Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06784_06816 : List CellEndpoint := [
  ⟨3485295,3769661⟩,
  ⟨3485215,3769587⟩,
  ⟨3485136,3769514⟩,
  ⟨3485057,3769440⟩,
  ⟨3484978,3769367⟩,
  ⟨3484898,3769293⟩,
  ⟨3484819,3769220⟩,
  ⟨3484740,3769146⟩,
  ⟨3484661,3769073⟩,
  ⟨3484581,3768999⟩,
  ⟨3484502,3768926⟩,
  ⟨3484423,3768852⟩,
  ⟨3484344,3768779⟩,
  ⟨3484264,3768705⟩,
  ⟨3484185,3768632⟩,
  ⟨3484106,3768558⟩,
  ⟨3484027,3768485⟩,
  ⟨3483948,3768411⟩,
  ⟨3483868,3768338⟩,
  ⟨3483789,3768265⟩,
  ⟨3483710,3768191⟩,
  ⟨3483631,3768118⟩,
  ⟨3483552,3768045⟩,
  ⟨3483473,3767971⟩,
  ⟨3483394,3767898⟩,
  ⟨3483315,3767824⟩,
  ⟨3483235,3767751⟩,
  ⟨3483156,3767678⟩,
  ⟨3483077,3767604⟩,
  ⟨3482998,3767531⟩,
  ⟨3482919,3767458⟩,
  ⟨3482840,3767385⟩
]

theorem screenA102700Block06784_06816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06784 screenA102700Boundary06816 screenA102700Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6784 screenA102700Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06816_06848 : List CellEndpoint := [
  ⟨3482761,3767311⟩,
  ⟨3482682,3767238⟩,
  ⟨3482603,3767165⟩,
  ⟨3482524,3767091⟩,
  ⟨3482445,3767018⟩,
  ⟨3482366,3766945⟩,
  ⟨3482287,3766872⟩,
  ⟨3482208,3766799⟩,
  ⟨3482129,3766725⟩,
  ⟨3482050,3766652⟩,
  ⟨3481971,3766579⟩,
  ⟨3481892,3766506⟩,
  ⟨3481814,3766433⟩,
  ⟨3481735,3766359⟩,
  ⟨3481656,3766286⟩,
  ⟨3481577,3766213⟩,
  ⟨3481498,3766140⟩,
  ⟨3481419,3766067⟩,
  ⟨3481340,3765994⟩,
  ⟨3481261,3765921⟩,
  ⟨3481183,3765848⟩,
  ⟨3481104,3765774⟩,
  ⟨3481025,3765701⟩,
  ⟨3480946,3765628⟩,
  ⟨3480867,3765555⟩,
  ⟨3480789,3765482⟩,
  ⟨3480710,3765409⟩,
  ⟨3480631,3765336⟩,
  ⟨3480552,3765263⟩,
  ⟨3480474,3765190⟩,
  ⟨3480395,3765117⟩,
  ⟨3480316,3765044⟩
]

theorem screenA102700Block06816_06848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06816 screenA102700Boundary06848 screenA102700Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6816 screenA102700Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06848_06880 : List CellEndpoint := [
  ⟨3480237,3764971⟩,
  ⟨3480159,3764898⟩,
  ⟨3480080,3764825⟩,
  ⟨3480001,3764752⟩,
  ⟨3479923,3764679⟩,
  ⟨3479844,3764606⟩,
  ⟨3479765,3764533⟩,
  ⟨3479687,3764461⟩,
  ⟨3479608,3764388⟩,
  ⟨3479529,3764315⟩,
  ⟨3479451,3764242⟩,
  ⟨3479372,3764169⟩,
  ⟨3479294,3764096⟩,
  ⟨3479215,3764023⟩,
  ⟨3479136,3763950⟩,
  ⟨3479058,3763878⟩,
  ⟨3478979,3763805⟩,
  ⟨3478901,3763732⟩,
  ⟨3478822,3763659⟩,
  ⟨3478744,3763586⟩,
  ⟨3478665,3763514⟩,
  ⟨3478587,3763441⟩,
  ⟨3478508,3763368⟩,
  ⟨3478430,3763295⟩,
  ⟨3478351,3763222⟩,
  ⟨3478273,3763150⟩,
  ⟨3478194,3763077⟩,
  ⟨3478116,3763004⟩,
  ⟨3478037,3762932⟩,
  ⟨3477959,3762859⟩,
  ⟨3477880,3762786⟩,
  ⟨3477802,3762713⟩
]

theorem screenA102700Block06848_06880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06848 screenA102700Boundary06880 screenA102700Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6848 screenA102700Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06880_06912 : List CellEndpoint := [
  ⟨3477724,3762641⟩,
  ⟨3477645,3762568⟩,
  ⟨3477567,3762495⟩,
  ⟨3477488,3762423⟩,
  ⟨3477410,3762350⟩,
  ⟨3477332,3762277⟩,
  ⟨3477253,3762205⟩,
  ⟨3477175,3762132⟩,
  ⟨3477097,3762060⟩,
  ⟨3477018,3761987⟩,
  ⟨3476940,3761914⟩,
  ⟨3476862,3761842⟩,
  ⟨3476783,3761769⟩,
  ⟨3476705,3761697⟩,
  ⟨3476627,3761624⟩,
  ⟨3476548,3761552⟩,
  ⟨3476470,3761479⟩,
  ⟨3476392,3761407⟩,
  ⟨3476314,3761334⟩,
  ⟨3476236,3761262⟩,
  ⟨3476157,3761189⟩,
  ⟨3476079,3761117⟩,
  ⟨3476001,3761044⟩,
  ⟨3475923,3760972⟩,
  ⟨3475844,3760899⟩,
  ⟨3475766,3760827⟩,
  ⟨3475688,3760754⟩,
  ⟨3475610,3760682⟩,
  ⟨3475532,3760609⟩,
  ⟨3475454,3760537⟩,
  ⟨3475376,3760465⟩,
  ⟨3475297,3760392⟩
]

theorem screenA102700Block06880_06912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06880 screenA102700Boundary06912 screenA102700Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6880 screenA102700Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06912_06944 : List CellEndpoint := [
  ⟨3475219,3760320⟩,
  ⟨3475141,3760247⟩,
  ⟨3475063,3760175⟩,
  ⟨3474985,3760103⟩,
  ⟨3474907,3760030⟩,
  ⟨3474829,3759958⟩,
  ⟨3474751,3759886⟩,
  ⟨3474673,3759813⟩,
  ⟨3474595,3759741⟩,
  ⟨3474517,3759669⟩,
  ⟨3474439,3759596⟩,
  ⟨3474361,3759524⟩,
  ⟨3474283,3759452⟩,
  ⟨3474205,3759380⟩,
  ⟨3474127,3759307⟩,
  ⟨3474049,3759235⟩,
  ⟨3473971,3759163⟩,
  ⟨3473893,3759091⟩,
  ⟨3473815,3759018⟩,
  ⟨3473737,3758946⟩,
  ⟨3473659,3758874⟩,
  ⟨3473581,3758802⟩,
  ⟨3473503,3758730⟩,
  ⟨3473425,3758657⟩,
  ⟨3473348,3758585⟩,
  ⟨3473270,3758513⟩,
  ⟨3473192,3758441⟩,
  ⟨3473114,3758369⟩,
  ⟨3473036,3758297⟩,
  ⟨3472958,3758225⟩,
  ⟨3472881,3758153⟩,
  ⟨3472803,3758080⟩
]

theorem screenA102700Block06912_06944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06912 screenA102700Boundary06944 screenA102700Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6912 screenA102700Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06944_06976 : List CellEndpoint := [
  ⟨3472725,3758008⟩,
  ⟨3472647,3757936⟩,
  ⟨3472569,3757864⟩,
  ⟨3472491,3757792⟩,
  ⟨3472414,3757720⟩,
  ⟨3472336,3757648⟩,
  ⟨3472258,3757576⟩,
  ⟨3472180,3757504⟩,
  ⟨3472103,3757432⟩,
  ⟨3472025,3757360⟩,
  ⟨3471947,3757288⟩,
  ⟨3471870,3757216⟩,
  ⟨3471792,3757144⟩,
  ⟨3471714,3757072⟩,
  ⟨3471637,3757000⟩,
  ⟨3471559,3756928⟩,
  ⟨3471481,3756856⟩,
  ⟨3471404,3756784⟩,
  ⟨3471326,3756712⟩,
  ⟨3471248,3756640⟩,
  ⟨3471171,3756568⟩,
  ⟨3471093,3756497⟩,
  ⟨3471015,3756425⟩,
  ⟨3470938,3756353⟩,
  ⟨3470860,3756281⟩,
  ⟨3470783,3756209⟩,
  ⟨3470705,3756137⟩,
  ⟨3470627,3756065⟩,
  ⟨3470550,3755994⟩,
  ⟨3470472,3755922⟩,
  ⟨3470395,3755850⟩,
  ⟨3470317,3755778⟩
]

theorem screenA102700Block06944_06976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06944 screenA102700Boundary06976 screenA102700Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6944 screenA102700Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06976_07008 : List CellEndpoint := [
  ⟨3470240,3755706⟩,
  ⟨3470162,3755634⟩,
  ⟨3470085,3755563⟩,
  ⟨3470007,3755491⟩,
  ⟨3469930,3755419⟩,
  ⟨3469852,3755347⟩,
  ⟨3469775,3755276⟩,
  ⟨3469697,3755204⟩,
  ⟨3469620,3755132⟩,
  ⟨3469543,3755060⟩,
  ⟨3469465,3754989⟩,
  ⟨3469388,3754917⟩,
  ⟨3469310,3754845⟩,
  ⟨3469233,3754774⟩,
  ⟨3469156,3754702⟩,
  ⟨3469078,3754630⟩,
  ⟨3469001,3754559⟩,
  ⟨3468924,3754487⟩,
  ⟨3468846,3754415⟩,
  ⟨3468769,3754344⟩,
  ⟨3468692,3754272⟩,
  ⟨3468614,3754201⟩,
  ⟨3468537,3754129⟩,
  ⟨3468460,3754057⟩,
  ⟨3468382,3753986⟩,
  ⟨3468305,3753914⟩,
  ⟨3468228,3753843⟩,
  ⟨3468150,3753771⟩,
  ⟨3468073,3753700⟩,
  ⟨3467996,3753628⟩,
  ⟨3467919,3753556⟩,
  ⟨3467842,3753485⟩
]

theorem screenA102700Block06976_07008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06976 screenA102700Boundary07008 screenA102700Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6976 screenA102700Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07008_07040 : List CellEndpoint := [
  ⟨3467764,3753413⟩,
  ⟨3467687,3753342⟩,
  ⟨3467610,3753270⟩,
  ⟨3467533,3753199⟩,
  ⟨3467456,3753127⟩,
  ⟨3467378,3753056⟩,
  ⟨3467301,3752985⟩,
  ⟨3467224,3752913⟩,
  ⟨3467147,3752842⟩,
  ⟨3467070,3752770⟩,
  ⟨3466993,3752699⟩,
  ⟨3466916,3752627⟩,
  ⟨3466838,3752556⟩,
  ⟨3466761,3752485⟩,
  ⟨3466684,3752413⟩,
  ⟨3466607,3752342⟩,
  ⟨3466530,3752270⟩,
  ⟨3466453,3752199⟩,
  ⟨3466376,3752128⟩,
  ⟨3466299,3752056⟩,
  ⟨3466222,3751985⟩,
  ⟨3466145,3751914⟩,
  ⟨3466068,3751842⟩,
  ⟨3465991,3751771⟩,
  ⟨3465914,3751700⟩,
  ⟨3465837,3751629⟩,
  ⟨3465760,3751557⟩,
  ⟨3465683,3751486⟩,
  ⟨3465606,3751415⟩,
  ⟨3465529,3751344⟩,
  ⟨3465452,3751272⟩,
  ⟨3465375,3751201⟩
]

theorem screenA102700Block07008_07040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07008 screenA102700Boundary07040 screenA102700Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7008 screenA102700Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07040_07072 : List CellEndpoint := [
  ⟨3465298,3751130⟩,
  ⟨3465221,3751059⟩,
  ⟨3465144,3750987⟩,
  ⟨3465068,3750916⟩,
  ⟨3464991,3750845⟩,
  ⟨3464914,3750774⟩,
  ⟨3464837,3750703⟩,
  ⟨3464760,3750632⟩,
  ⟨3464683,3750560⟩,
  ⟨3464606,3750489⟩,
  ⟨3464529,3750418⟩,
  ⟨3464453,3750347⟩,
  ⟨3464376,3750276⟩,
  ⟨3464299,3750205⟩,
  ⟨3464222,3750134⟩,
  ⟨3464145,3750063⟩,
  ⟨3464069,3749991⟩,
  ⟨3463992,3749920⟩,
  ⟨3463915,3749849⟩,
  ⟨3463838,3749778⟩,
  ⟨3463762,3749707⟩,
  ⟨3463685,3749636⟩,
  ⟨3463608,3749565⟩,
  ⟨3463531,3749494⟩,
  ⟨3463455,3749423⟩,
  ⟨3463378,3749352⟩,
  ⟨3463301,3749281⟩,
  ⟨3463225,3749210⟩,
  ⟨3463148,3749139⟩,
  ⟨3463071,3749068⟩,
  ⟨3462995,3748997⟩,
  ⟨3462918,3748926⟩
]

theorem screenA102700Block07040_07072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07040 screenA102700Boundary07072 screenA102700Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7040 screenA102700Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07072_07104 : List CellEndpoint := [
  ⟨3462841,3748855⟩,
  ⟨3462765,3748784⟩,
  ⟨3462688,3748713⟩,
  ⟨3462611,3748643⟩,
  ⟨3462535,3748572⟩,
  ⟨3462458,3748501⟩,
  ⟨3462382,3748430⟩,
  ⟨3462305,3748359⟩,
  ⟨3462229,3748288⟩,
  ⟨3462152,3748217⟩,
  ⟨3462075,3748146⟩,
  ⟨3461999,3748076⟩,
  ⟨3461922,3748005⟩,
  ⟨3461846,3747934⟩,
  ⟨3461769,3747863⟩,
  ⟨3461693,3747792⟩,
  ⟨3461616,3747721⟩,
  ⟨3461540,3747651⟩,
  ⟨3461463,3747580⟩,
  ⟨3461387,3747509⟩,
  ⟨3461310,3747438⟩,
  ⟨3461234,3747368⟩,
  ⟨3461158,3747297⟩,
  ⟨3461081,3747226⟩,
  ⟨3461005,3747155⟩,
  ⟨3460928,3747085⟩,
  ⟨3460852,3747014⟩,
  ⟨3460776,3746943⟩,
  ⟨3460699,3746873⟩,
  ⟨3460623,3746802⟩,
  ⟨3460546,3746731⟩,
  ⟨3460470,3746661⟩
]

theorem screenA102700Block07072_07104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07072 screenA102700Boundary07104 screenA102700Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7072 screenA102700Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07104_07136 : List CellEndpoint := [
  ⟨3460394,3746590⟩,
  ⟨3460317,3746519⟩,
  ⟨3460241,3746449⟩,
  ⟨3460165,3746378⟩,
  ⟨3460088,3746307⟩,
  ⟨3460012,3746237⟩,
  ⟨3459936,3746166⟩,
  ⟨3459859,3746096⟩,
  ⟨3459783,3746025⟩,
  ⟨3459707,3745954⟩,
  ⟨3459631,3745884⟩,
  ⟨3459554,3745813⟩,
  ⟨3459478,3745743⟩,
  ⟨3459402,3745672⟩,
  ⟨3459326,3745602⟩,
  ⟨3459250,3745531⟩,
  ⟨3459173,3745461⟩,
  ⟨3459097,3745390⟩,
  ⟨3459021,3745320⟩,
  ⟨3458945,3745249⟩,
  ⟨3458869,3745179⟩,
  ⟨3458792,3745108⟩,
  ⟨3458716,3745038⟩,
  ⟨3458640,3744967⟩,
  ⟨3458564,3744897⟩,
  ⟨3458488,3744826⟩,
  ⟨3458412,3744756⟩,
  ⟨3458336,3744685⟩,
  ⟨3458260,3744615⟩,
  ⟨3458183,3744545⟩,
  ⟨3458107,3744474⟩,
  ⟨3458031,3744404⟩
]

theorem screenA102700Block07104_07136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07104 screenA102700Boundary07136 screenA102700Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7104 screenA102700Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07136_07168 : List CellEndpoint := [
  ⟨3457955,3744333⟩,
  ⟨3457879,3744263⟩,
  ⟨3457803,3744193⟩,
  ⟨3457727,3744122⟩,
  ⟨3457651,3744052⟩,
  ⟨3457575,3743982⟩,
  ⟨3457499,3743911⟩,
  ⟨3457423,3743841⟩,
  ⟨3457347,3743771⟩,
  ⟨3457271,3743700⟩,
  ⟨3457195,3743630⟩,
  ⟨3457119,3743560⟩,
  ⟨3457043,3743490⟩,
  ⟨3456967,3743419⟩,
  ⟨3456891,3743349⟩,
  ⟨3456815,3743279⟩,
  ⟨3456739,3743209⟩,
  ⟨3456663,3743138⟩,
  ⟨3456587,3743068⟩,
  ⟨3456512,3742998⟩,
  ⟨3456436,3742928⟩,
  ⟨3456360,3742857⟩,
  ⟨3456284,3742787⟩,
  ⟨3456208,3742717⟩,
  ⟨3456132,3742647⟩,
  ⟨3456056,3742577⟩,
  ⟨3455980,3742507⟩,
  ⟨3455905,3742436⟩,
  ⟨3455829,3742366⟩,
  ⟨3455753,3742296⟩,
  ⟨3455677,3742226⟩,
  ⟨3455601,3742156⟩
]

theorem screenA102700Block07136_07168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07136 screenA102700Boundary07168 screenA102700Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7136 screenA102700Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06656_06720 : List CellEndpoint := screenA102700Rows06656_06688++screenA102700Rows06688_06720
theorem screenA102700Block06656_06720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06656 screenA102700Boundary06720 screenA102700Rows06656_06720 :=
  screenA102700Block06656_06688.append screenA102700Block06688_06720

def screenA102700Rows06720_06784 : List CellEndpoint := screenA102700Rows06720_06752++screenA102700Rows06752_06784
theorem screenA102700Block06720_06784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06720 screenA102700Boundary06784 screenA102700Rows06720_06784 :=
  screenA102700Block06720_06752.append screenA102700Block06752_06784

def screenA102700Rows06656_06784 : List CellEndpoint := screenA102700Rows06656_06720++screenA102700Rows06720_06784
theorem screenA102700Block06656_06784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06656 screenA102700Boundary06784 screenA102700Rows06656_06784 :=
  screenA102700Block06656_06720.append screenA102700Block06720_06784

def screenA102700Rows06784_06848 : List CellEndpoint := screenA102700Rows06784_06816++screenA102700Rows06816_06848
theorem screenA102700Block06784_06848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06784 screenA102700Boundary06848 screenA102700Rows06784_06848 :=
  screenA102700Block06784_06816.append screenA102700Block06816_06848

def screenA102700Rows06848_06912 : List CellEndpoint := screenA102700Rows06848_06880++screenA102700Rows06880_06912
theorem screenA102700Block06848_06912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06848 screenA102700Boundary06912 screenA102700Rows06848_06912 :=
  screenA102700Block06848_06880.append screenA102700Block06880_06912

def screenA102700Rows06784_06912 : List CellEndpoint := screenA102700Rows06784_06848++screenA102700Rows06848_06912
theorem screenA102700Block06784_06912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06784 screenA102700Boundary06912 screenA102700Rows06784_06912 :=
  screenA102700Block06784_06848.append screenA102700Block06848_06912

def screenA102700Rows06656_06912 : List CellEndpoint := screenA102700Rows06656_06784++screenA102700Rows06784_06912
theorem screenA102700Block06656_06912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06656 screenA102700Boundary06912 screenA102700Rows06656_06912 :=
  screenA102700Block06656_06784.append screenA102700Block06784_06912

def screenA102700Rows06912_06976 : List CellEndpoint := screenA102700Rows06912_06944++screenA102700Rows06944_06976
theorem screenA102700Block06912_06976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06912 screenA102700Boundary06976 screenA102700Rows06912_06976 :=
  screenA102700Block06912_06944.append screenA102700Block06944_06976

def screenA102700Rows06976_07040 : List CellEndpoint := screenA102700Rows06976_07008++screenA102700Rows07008_07040
theorem screenA102700Block06976_07040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06976 screenA102700Boundary07040 screenA102700Rows06976_07040 :=
  screenA102700Block06976_07008.append screenA102700Block07008_07040

def screenA102700Rows06912_07040 : List CellEndpoint := screenA102700Rows06912_06976++screenA102700Rows06976_07040
theorem screenA102700Block06912_07040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06912 screenA102700Boundary07040 screenA102700Rows06912_07040 :=
  screenA102700Block06912_06976.append screenA102700Block06976_07040

def screenA102700Rows07040_07104 : List CellEndpoint := screenA102700Rows07040_07072++screenA102700Rows07072_07104
theorem screenA102700Block07040_07104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07040 screenA102700Boundary07104 screenA102700Rows07040_07104 :=
  screenA102700Block07040_07072.append screenA102700Block07072_07104

def screenA102700Rows07104_07168 : List CellEndpoint := screenA102700Rows07104_07136++screenA102700Rows07136_07168
theorem screenA102700Block07104_07168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07104 screenA102700Boundary07168 screenA102700Rows07104_07168 :=
  screenA102700Block07104_07136.append screenA102700Block07136_07168

def screenA102700Rows07040_07168 : List CellEndpoint := screenA102700Rows07040_07104++screenA102700Rows07104_07168
theorem screenA102700Block07040_07168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07040 screenA102700Boundary07168 screenA102700Rows07040_07168 :=
  screenA102700Block07040_07104.append screenA102700Block07104_07168

def screenA102700Rows06912_07168 : List CellEndpoint := screenA102700Rows06912_07040++screenA102700Rows07040_07168
theorem screenA102700Block06912_07168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06912 screenA102700Boundary07168 screenA102700Rows06912_07168 :=
  screenA102700Block06912_07040.append screenA102700Block07040_07168

def screenA102700Rows06656_07168 : List CellEndpoint := screenA102700Rows06656_06912++screenA102700Rows06912_07168
theorem screenA102700Block06656_07168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06656 screenA102700Boundary07168 screenA102700Rows06656_07168 :=
  screenA102700Block06656_06912.append screenA102700Block06912_07168

end V8.RealModel.ScreenGrid
