import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows11264_11296 : List CellEndpoint := [
  ⟨3210150,3518773⟩,
  ⟨3210098,3518726⟩,
  ⟨3210045,3518679⟩,
  ⟨3209992,3518632⟩,
  ⟨3209939,3518585⟩,
  ⟨3209886,3518537⟩,
  ⟨3209833,3518490⟩,
  ⟨3209781,3518443⟩,
  ⟨3209728,3518396⟩,
  ⟨3209675,3518349⟩,
  ⟨3209622,3518302⟩,
  ⟨3209569,3518255⟩,
  ⟨3209517,3518208⟩,
  ⟨3209464,3518161⟩,
  ⟨3209411,3518114⟩,
  ⟨3209358,3518067⟩,
  ⟨3209305,3518020⟩,
  ⟨3209253,3517973⟩,
  ⟨3209200,3517926⟩,
  ⟨3209147,3517879⟩,
  ⟨3209094,3517831⟩,
  ⟨3209041,3517784⟩,
  ⟨3208989,3517737⟩,
  ⟨3208936,3517690⟩,
  ⟨3208883,3517643⟩,
  ⟨3208830,3517596⟩,
  ⟨3208778,3517549⟩,
  ⟨3208725,3517502⟩,
  ⟨3208672,3517455⟩,
  ⟨3208619,3517408⟩,
  ⟨3208567,3517361⟩,
  ⟨3208514,3517314⟩
]

theorem screenA106600Block11264_11296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary11296 screenA106600Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11264 screenA106600Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11296_11328 : List CellEndpoint := [
  ⟨3208461,3517267⟩,
  ⟨3208409,3517220⟩,
  ⟨3208356,3517173⟩,
  ⟨3208303,3517126⟩,
  ⟨3208250,3517079⟩,
  ⟨3208198,3517032⟩,
  ⟨3208145,3516985⟩,
  ⟨3208092,3516938⟩,
  ⟨3208040,3516891⟩,
  ⟨3207987,3516845⟩,
  ⟨3207934,3516798⟩,
  ⟨3207881,3516751⟩,
  ⟨3207829,3516704⟩,
  ⟨3207776,3516657⟩,
  ⟨3207723,3516610⟩,
  ⟨3207671,3516563⟩,
  ⟨3207618,3516516⟩,
  ⟨3207565,3516469⟩,
  ⟨3207513,3516422⟩,
  ⟨3207460,3516375⟩,
  ⟨3207407,3516328⟩,
  ⟨3207355,3516281⟩,
  ⟨3207302,3516234⟩,
  ⟨3207249,3516187⟩,
  ⟨3207197,3516141⟩,
  ⟨3207144,3516094⟩,
  ⟨3207092,3516047⟩,
  ⟨3207039,3516000⟩,
  ⟨3206986,3515953⟩,
  ⟨3206934,3515906⟩,
  ⟨3206881,3515859⟩,
  ⟨3206828,3515812⟩
]

theorem screenA106600Block11296_11328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11296 screenA106600Boundary11328 screenA106600Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11296 screenA106600Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11328_11360 : List CellEndpoint := [
  ⟨3206776,3515765⟩,
  ⟨3206723,3515719⟩,
  ⟨3206671,3515672⟩,
  ⟨3206618,3515625⟩,
  ⟨3206565,3515578⟩,
  ⟨3206513,3515531⟩,
  ⟨3206460,3515484⟩,
  ⟨3206408,3515437⟩,
  ⟨3206355,3515390⟩,
  ⟨3206303,3515344⟩,
  ⟨3206250,3515297⟩,
  ⟨3206197,3515250⟩,
  ⟨3206145,3515203⟩,
  ⟨3206092,3515156⟩,
  ⟨3206040,3515109⟩,
  ⟨3205987,3515063⟩,
  ⟨3205935,3515016⟩,
  ⟨3205882,3514969⟩,
  ⟨3205829,3514922⟩,
  ⟨3205777,3514875⟩,
  ⟨3205724,3514829⟩,
  ⟨3205672,3514782⟩,
  ⟨3205619,3514735⟩,
  ⟨3205567,3514688⟩,
  ⟨3205514,3514641⟩,
  ⟨3205462,3514595⟩,
  ⟨3205409,3514548⟩,
  ⟨3205357,3514501⟩,
  ⟨3205304,3514454⟩,
  ⟨3205252,3514407⟩,
  ⟨3205199,3514361⟩,
  ⟨3205147,3514314⟩
]

theorem screenA106600Block11328_11360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11328 screenA106600Boundary11360 screenA106600Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11328 screenA106600Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11360_11392 : List CellEndpoint := [
  ⟨3205094,3514267⟩,
  ⟨3205041,3514220⟩,
  ⟨3204989,3514174⟩,
  ⟨3204936,3514127⟩,
  ⟨3204884,3514080⟩,
  ⟨3204832,3514033⟩,
  ⟨3204779,3513987⟩,
  ⟨3204727,3513940⟩,
  ⟨3204674,3513893⟩,
  ⟨3204622,3513846⟩,
  ⟨3204569,3513800⟩,
  ⟨3204517,3513753⟩,
  ⟨3204464,3513706⟩,
  ⟨3204412,3513660⟩,
  ⟨3204359,3513613⟩,
  ⟨3204307,3513566⟩,
  ⟨3204254,3513519⟩,
  ⟨3204202,3513473⟩,
  ⟨3204149,3513426⟩,
  ⟨3204097,3513379⟩,
  ⟨3204045,3513333⟩,
  ⟨3203992,3513286⟩,
  ⟨3203940,3513239⟩,
  ⟨3203887,3513193⟩,
  ⟨3203835,3513146⟩,
  ⟨3203782,3513099⟩,
  ⟨3203730,3513053⟩,
  ⟨3203678,3513006⟩,
  ⟨3203625,3512959⟩,
  ⟨3203573,3512913⟩,
  ⟨3203520,3512866⟩,
  ⟨3203468,3512819⟩
]

theorem screenA106600Block11360_11392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11360 screenA106600Boundary11392 screenA106600Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11360 screenA106600Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11392_11424 : List CellEndpoint := [
  ⟨3203416,3512773⟩,
  ⟨3203363,3512726⟩,
  ⟨3203311,3512679⟩,
  ⟨3203258,3512633⟩,
  ⟨3203206,3512586⟩,
  ⟨3203154,3512539⟩,
  ⟨3203101,3512493⟩,
  ⟨3203049,3512446⟩,
  ⟨3202996,3512399⟩,
  ⟨3202944,3512353⟩,
  ⟨3202892,3512306⟩,
  ⟨3202839,3512260⟩,
  ⟨3202787,3512213⟩,
  ⟨3202735,3512166⟩,
  ⟨3202682,3512120⟩,
  ⟨3202630,3512073⟩,
  ⟨3202578,3512027⟩,
  ⟨3202525,3511980⟩,
  ⟨3202473,3511933⟩,
  ⟨3202421,3511887⟩,
  ⟨3202368,3511840⟩,
  ⟨3202316,3511794⟩,
  ⟨3202264,3511747⟩,
  ⟨3202211,3511701⟩,
  ⟨3202159,3511654⟩,
  ⟨3202107,3511607⟩,
  ⟨3202054,3511561⟩,
  ⟨3202002,3511514⟩,
  ⟨3201950,3511468⟩,
  ⟨3201898,3511421⟩,
  ⟨3201845,3511375⟩,
  ⟨3201793,3511328⟩
]

theorem screenA106600Block11392_11424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11392 screenA106600Boundary11424 screenA106600Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11392 screenA106600Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11424_11456 : List CellEndpoint := [
  ⟨3201741,3511282⟩,
  ⟨3201688,3511235⟩,
  ⟨3201636,3511189⟩,
  ⟨3201584,3511142⟩,
  ⟨3201532,3511095⟩,
  ⟨3201479,3511049⟩,
  ⟨3201427,3511002⟩,
  ⟨3201375,3510956⟩,
  ⟨3201323,3510909⟩,
  ⟨3201270,3510863⟩,
  ⟨3201218,3510816⟩,
  ⟨3201166,3510770⟩,
  ⟨3201114,3510723⟩,
  ⟨3201061,3510677⟩,
  ⟨3201009,3510630⟩,
  ⟨3200957,3510584⟩,
  ⟨3200905,3510537⟩,
  ⟨3200852,3510491⟩,
  ⟨3200800,3510445⟩,
  ⟨3200748,3510398⟩,
  ⟨3200696,3510352⟩,
  ⟨3200643,3510305⟩,
  ⟨3200591,3510259⟩,
  ⟨3200539,3510212⟩,
  ⟨3200487,3510166⟩,
  ⟨3200435,3510119⟩,
  ⟨3200382,3510073⟩,
  ⟨3200330,3510026⟩,
  ⟨3200278,3509980⟩,
  ⟨3200226,3509934⟩,
  ⟨3200174,3509887⟩,
  ⟨3200121,3509841⟩
]

theorem screenA106600Block11424_11456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11424 screenA106600Boundary11456 screenA106600Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11424 screenA106600Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11456_11488 : List CellEndpoint := [
  ⟨3200069,3509794⟩,
  ⟨3200017,3509748⟩,
  ⟨3199965,3509701⟩,
  ⟨3199913,3509655⟩,
  ⟨3199861,3509609⟩,
  ⟨3199808,3509562⟩,
  ⟨3199756,3509516⟩,
  ⟨3199704,3509469⟩,
  ⟨3199652,3509423⟩,
  ⟨3199600,3509377⟩,
  ⟨3199548,3509330⟩,
  ⟨3199496,3509284⟩,
  ⟨3199443,3509237⟩,
  ⟨3199391,3509191⟩,
  ⟨3199339,3509145⟩,
  ⟨3199287,3509098⟩,
  ⟨3199235,3509052⟩,
  ⟨3199183,3509006⟩,
  ⟨3199131,3508959⟩,
  ⟨3199079,3508913⟩,
  ⟨3199026,3508866⟩,
  ⟨3198974,3508820⟩,
  ⟨3198922,3508774⟩,
  ⟨3198870,3508727⟩,
  ⟨3198818,3508681⟩,
  ⟨3198766,3508635⟩,
  ⟨3198714,3508588⟩,
  ⟨3198662,3508542⟩,
  ⟨3198610,3508496⟩,
  ⟨3198558,3508449⟩,
  ⟨3198506,3508403⟩,
  ⟨3198453,3508357⟩
]

theorem screenA106600Block11456_11488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11456 screenA106600Boundary11488 screenA106600Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11456 screenA106600Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11488_11520 : List CellEndpoint := [
  ⟨3198401,3508310⟩,
  ⟨3198349,3508264⟩,
  ⟨3198297,3508218⟩,
  ⟨3198245,3508172⟩,
  ⟨3198193,3508125⟩,
  ⟨3198141,3508079⟩,
  ⟨3198089,3508033⟩,
  ⟨3198037,3507986⟩,
  ⟨3197985,3507940⟩,
  ⟨3197933,3507894⟩,
  ⟨3197881,3507848⟩,
  ⟨3197829,3507801⟩,
  ⟨3197777,3507755⟩,
  ⟨3197725,3507709⟩,
  ⟨3197673,3507662⟩,
  ⟨3197621,3507616⟩,
  ⟨3197569,3507570⟩,
  ⟨3197517,3507524⟩,
  ⟨3197465,3507477⟩,
  ⟨3197413,3507431⟩,
  ⟨3197361,3507385⟩,
  ⟨3197309,3507339⟩,
  ⟨3197257,3507292⟩,
  ⟨3197205,3507246⟩,
  ⟨3197153,3507200⟩,
  ⟨3197101,3507154⟩,
  ⟨3197049,3507108⟩,
  ⟨3196997,3507061⟩,
  ⟨3196945,3507015⟩,
  ⟨3196893,3506969⟩,
  ⟨3196841,3506923⟩,
  ⟨3196789,3506877⟩
]

theorem screenA106600Block11488_11520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11488 screenA106600Boundary11520 screenA106600Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11488 screenA106600Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11520_11552 : List CellEndpoint := [
  ⟨3196737,3506830⟩,
  ⟨3196685,3506784⟩,
  ⟨3196633,3506738⟩,
  ⟨3196581,3506692⟩,
  ⟨3196529,3506646⟩,
  ⟨3196477,3506599⟩,
  ⟨3196425,3506553⟩,
  ⟨3196373,3506507⟩,
  ⟨3196321,3506461⟩,
  ⟨3196269,3506415⟩,
  ⟨3196218,3506368⟩,
  ⟨3196166,3506322⟩,
  ⟨3196114,3506276⟩,
  ⟨3196062,3506230⟩,
  ⟨3196010,3506184⟩,
  ⟨3195958,3506138⟩,
  ⟨3195906,3506092⟩,
  ⟨3195854,3506045⟩,
  ⟨3195802,3505999⟩,
  ⟨3195750,3505953⟩,
  ⟨3195698,3505907⟩,
  ⟨3195647,3505861⟩,
  ⟨3195595,3505815⟩,
  ⟨3195543,3505769⟩,
  ⟨3195491,3505723⟩,
  ⟨3195439,3505676⟩,
  ⟨3195387,3505630⟩,
  ⟨3195335,3505584⟩,
  ⟨3195283,3505538⟩,
  ⟨3195232,3505492⟩,
  ⟨3195180,3505446⟩,
  ⟨3195128,3505400⟩
]

theorem screenA106600Block11520_11552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11520 screenA106600Boundary11552 screenA106600Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11520 screenA106600Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11552_11584 : List CellEndpoint := [
  ⟨3195076,3505354⟩,
  ⟨3195024,3505308⟩,
  ⟨3194972,3505262⟩,
  ⟨3194920,3505215⟩,
  ⟨3194869,3505169⟩,
  ⟨3194817,3505123⟩,
  ⟨3194765,3505077⟩,
  ⟨3194713,3505031⟩,
  ⟨3194661,3504985⟩,
  ⟨3194609,3504939⟩,
  ⟨3194558,3504893⟩,
  ⟨3194506,3504847⟩,
  ⟨3194454,3504801⟩,
  ⟨3194402,3504755⟩,
  ⟨3194350,3504709⟩,
  ⟨3194299,3504663⟩,
  ⟨3194247,3504617⟩,
  ⟨3194195,3504571⟩,
  ⟨3194143,3504525⟩,
  ⟨3194091,3504479⟩,
  ⟨3194040,3504433⟩,
  ⟨3193988,3504387⟩,
  ⟨3193936,3504341⟩,
  ⟨3193884,3504295⟩,
  ⟨3193833,3504249⟩,
  ⟨3193781,3504203⟩,
  ⟨3193729,3504157⟩,
  ⟨3193677,3504111⟩,
  ⟨3193625,3504065⟩,
  ⟨3193574,3504019⟩,
  ⟨3193522,3503973⟩,
  ⟨3193470,3503927⟩
]

theorem screenA106600Block11552_11584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11552 screenA106600Boundary11584 screenA106600Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11552 screenA106600Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11584_11616 : List CellEndpoint := [
  ⟨3193418,3503881⟩,
  ⟨3193367,3503835⟩,
  ⟨3193315,3503789⟩,
  ⟨3193263,3503743⟩,
  ⟨3193211,3503697⟩,
  ⟨3193160,3503651⟩,
  ⟨3193108,3503605⟩,
  ⟨3193056,3503559⟩,
  ⟨3193005,3503513⟩,
  ⟨3192953,3503467⟩,
  ⟨3192901,3503421⟩,
  ⟨3192849,3503375⟩,
  ⟨3192798,3503329⟩,
  ⟨3192746,3503283⟩,
  ⟨3192694,3503237⟩,
  ⟨3192643,3503191⟩,
  ⟨3192591,3503145⟩,
  ⟨3192539,3503099⟩,
  ⟨3192488,3503054⟩,
  ⟨3192436,3503008⟩,
  ⟨3192384,3502962⟩,
  ⟨3192333,3502916⟩,
  ⟨3192281,3502870⟩,
  ⟨3192229,3502824⟩,
  ⟨3192178,3502778⟩,
  ⟨3192126,3502732⟩,
  ⟨3192074,3502686⟩,
  ⟨3192023,3502640⟩,
  ⟨3191971,3502595⟩,
  ⟨3191919,3502549⟩,
  ⟨3191868,3502503⟩,
  ⟨3191816,3502457⟩
]

theorem screenA106600Block11584_11616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11584 screenA106600Boundary11616 screenA106600Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11584 screenA106600Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11616_11648 : List CellEndpoint := [
  ⟨3191764,3502411⟩,
  ⟨3191713,3502365⟩,
  ⟨3191661,3502319⟩,
  ⟨3191609,3502273⟩,
  ⟨3191558,3502228⟩,
  ⟨3191506,3502182⟩,
  ⟨3191455,3502136⟩,
  ⟨3191403,3502090⟩,
  ⟨3191351,3502044⟩,
  ⟨3191300,3501998⟩,
  ⟨3191248,3501953⟩,
  ⟨3191197,3501907⟩,
  ⟨3191145,3501861⟩,
  ⟨3191093,3501815⟩,
  ⟨3191042,3501769⟩,
  ⟨3190990,3501723⟩,
  ⟨3190939,3501678⟩,
  ⟨3190887,3501632⟩,
  ⟨3190835,3501586⟩,
  ⟨3190784,3501540⟩,
  ⟨3190732,3501494⟩,
  ⟨3190681,3501449⟩,
  ⟨3190629,3501403⟩,
  ⟨3190577,3501357⟩,
  ⟨3190526,3501311⟩,
  ⟨3190474,3501265⟩,
  ⟨3190423,3501220⟩,
  ⟨3190371,3501174⟩,
  ⟨3190320,3501128⟩,
  ⟨3190268,3501082⟩,
  ⟨3190217,3501037⟩,
  ⟨3190165,3500991⟩
]

theorem screenA106600Block11616_11648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11616 screenA106600Boundary11648 screenA106600Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11616 screenA106600Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11648_11680 : List CellEndpoint := [
  ⟨3190114,3500945⟩,
  ⟨3190062,3500899⟩,
  ⟨3190010,3500853⟩,
  ⟨3189959,3500808⟩,
  ⟨3189907,3500762⟩,
  ⟨3189856,3500716⟩,
  ⟨3189804,3500670⟩,
  ⟨3189753,3500625⟩,
  ⟨3189701,3500579⟩,
  ⟨3189650,3500533⟩,
  ⟨3189598,3500488⟩,
  ⟨3189547,3500442⟩,
  ⟨3189495,3500396⟩,
  ⟨3189444,3500350⟩,
  ⟨3189392,3500305⟩,
  ⟨3189341,3500259⟩,
  ⟨3189289,3500213⟩,
  ⟨3189238,3500168⟩,
  ⟨3189186,3500122⟩,
  ⟨3189135,3500076⟩,
  ⟨3189083,3500030⟩,
  ⟨3189032,3499985⟩,
  ⟨3188981,3499939⟩,
  ⟨3188929,3499893⟩,
  ⟨3188878,3499848⟩,
  ⟨3188826,3499802⟩,
  ⟨3188775,3499756⟩,
  ⟨3188723,3499711⟩,
  ⟨3188672,3499665⟩,
  ⟨3188620,3499619⟩,
  ⟨3188569,3499574⟩,
  ⟨3188518,3499528⟩
]

theorem screenA106600Block11648_11680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11648 screenA106600Boundary11680 screenA106600Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11648 screenA106600Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11680_11712 : List CellEndpoint := [
  ⟨3188466,3499482⟩,
  ⟨3188415,3499437⟩,
  ⟨3188363,3499391⟩,
  ⟨3188312,3499345⟩,
  ⟨3188260,3499300⟩,
  ⟨3188209,3499254⟩,
  ⟨3188158,3499209⟩,
  ⟨3188106,3499163⟩,
  ⟨3188055,3499117⟩,
  ⟨3188003,3499072⟩,
  ⟨3187952,3499026⟩,
  ⟨3187901,3498980⟩,
  ⟨3187849,3498935⟩,
  ⟨3187798,3498889⟩,
  ⟨3187746,3498844⟩,
  ⟨3187695,3498798⟩,
  ⟨3187644,3498752⟩,
  ⟨3187592,3498707⟩,
  ⟨3187541,3498661⟩,
  ⟨3187490,3498616⟩,
  ⟨3187438,3498570⟩,
  ⟨3187387,3498524⟩,
  ⟨3187335,3498479⟩,
  ⟨3187284,3498433⟩,
  ⟨3187233,3498388⟩,
  ⟨3187181,3498342⟩,
  ⟨3187130,3498297⟩,
  ⟨3187079,3498251⟩,
  ⟨3187027,3498206⟩,
  ⟨3186976,3498160⟩,
  ⟨3186925,3498114⟩,
  ⟨3186873,3498069⟩
]

theorem screenA106600Block11680_11712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11680 screenA106600Boundary11712 screenA106600Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11680 screenA106600Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11712_11744 : List CellEndpoint := [
  ⟨3186822,3498023⟩,
  ⟨3186771,3497978⟩,
  ⟨3186719,3497932⟩,
  ⟨3186668,3497887⟩,
  ⟨3186617,3497841⟩,
  ⟨3186565,3497796⟩,
  ⟨3186514,3497750⟩,
  ⟨3186463,3497705⟩,
  ⟨3186412,3497659⟩,
  ⟨3186360,3497614⟩,
  ⟨3186309,3497568⟩,
  ⟨3186258,3497523⟩,
  ⟨3186206,3497477⟩,
  ⟨3186155,3497432⟩,
  ⟨3186104,3497386⟩,
  ⟨3186053,3497341⟩,
  ⟨3186001,3497295⟩,
  ⟨3185950,3497250⟩,
  ⟨3185899,3497204⟩,
  ⟨3185848,3497159⟩,
  ⟨3185796,3497113⟩,
  ⟨3185745,3497068⟩,
  ⟨3185694,3497022⟩,
  ⟨3185643,3496977⟩,
  ⟨3185591,3496931⟩,
  ⟨3185540,3496886⟩,
  ⟨3185489,3496840⟩,
  ⟨3185438,3496795⟩,
  ⟨3185386,3496749⟩,
  ⟨3185335,3496704⟩,
  ⟨3185284,3496659⟩,
  ⟨3185233,3496613⟩
]

theorem screenA106600Block11712_11744 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11712 screenA106600Boundary11744 screenA106600Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11712 screenA106600Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11744_11776 : List CellEndpoint := [
  ⟨3185181,3496568⟩,
  ⟨3185130,3496522⟩,
  ⟨3185079,3496477⟩,
  ⟨3185028,3496431⟩,
  ⟨3184977,3496386⟩,
  ⟨3184925,3496341⟩,
  ⟨3184874,3496295⟩,
  ⟨3184823,3496250⟩,
  ⟨3184772,3496204⟩,
  ⟨3184721,3496159⟩,
  ⟨3184669,3496113⟩,
  ⟨3184618,3496068⟩,
  ⟨3184567,3496023⟩,
  ⟨3184516,3495977⟩,
  ⟨3184465,3495932⟩,
  ⟨3184414,3495886⟩,
  ⟨3184362,3495841⟩,
  ⟨3184311,3495796⟩,
  ⟨3184260,3495750⟩,
  ⟨3184209,3495705⟩,
  ⟨3184158,3495660⟩,
  ⟨3184107,3495614⟩,
  ⟨3184055,3495569⟩,
  ⟨3184004,3495524⟩,
  ⟨3183953,3495478⟩,
  ⟨3183902,3495433⟩,
  ⟨3183851,3495387⟩,
  ⟨3183800,3495342⟩,
  ⟨3183749,3495297⟩,
  ⟨3183697,3495251⟩,
  ⟨3183646,3495206⟩,
  ⟨3183595,3495161⟩
]

theorem screenA106600Block11744_11776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11744 screenA106600Boundary11776 screenA106600Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11744 screenA106600Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11264_11328 : List CellEndpoint := screenA106600Rows11264_11296++screenA106600Rows11296_11328
theorem screenA106600Block11264_11328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary11328 screenA106600Rows11264_11328 :=
  screenA106600Block11264_11296.append screenA106600Block11296_11328

def screenA106600Rows11328_11392 : List CellEndpoint := screenA106600Rows11328_11360++screenA106600Rows11360_11392
theorem screenA106600Block11328_11392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11328 screenA106600Boundary11392 screenA106600Rows11328_11392 :=
  screenA106600Block11328_11360.append screenA106600Block11360_11392

def screenA106600Rows11264_11392 : List CellEndpoint := screenA106600Rows11264_11328++screenA106600Rows11328_11392
theorem screenA106600Block11264_11392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary11392 screenA106600Rows11264_11392 :=
  screenA106600Block11264_11328.append screenA106600Block11328_11392

def screenA106600Rows11392_11456 : List CellEndpoint := screenA106600Rows11392_11424++screenA106600Rows11424_11456
theorem screenA106600Block11392_11456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11392 screenA106600Boundary11456 screenA106600Rows11392_11456 :=
  screenA106600Block11392_11424.append screenA106600Block11424_11456

def screenA106600Rows11456_11520 : List CellEndpoint := screenA106600Rows11456_11488++screenA106600Rows11488_11520
theorem screenA106600Block11456_11520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11456 screenA106600Boundary11520 screenA106600Rows11456_11520 :=
  screenA106600Block11456_11488.append screenA106600Block11488_11520

def screenA106600Rows11392_11520 : List CellEndpoint := screenA106600Rows11392_11456++screenA106600Rows11456_11520
theorem screenA106600Block11392_11520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11392 screenA106600Boundary11520 screenA106600Rows11392_11520 :=
  screenA106600Block11392_11456.append screenA106600Block11456_11520

def screenA106600Rows11264_11520 : List CellEndpoint := screenA106600Rows11264_11392++screenA106600Rows11392_11520
theorem screenA106600Block11264_11520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary11520 screenA106600Rows11264_11520 :=
  screenA106600Block11264_11392.append screenA106600Block11392_11520

def screenA106600Rows11520_11584 : List CellEndpoint := screenA106600Rows11520_11552++screenA106600Rows11552_11584
theorem screenA106600Block11520_11584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11520 screenA106600Boundary11584 screenA106600Rows11520_11584 :=
  screenA106600Block11520_11552.append screenA106600Block11552_11584

def screenA106600Rows11584_11648 : List CellEndpoint := screenA106600Rows11584_11616++screenA106600Rows11616_11648
theorem screenA106600Block11584_11648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11584 screenA106600Boundary11648 screenA106600Rows11584_11648 :=
  screenA106600Block11584_11616.append screenA106600Block11616_11648

def screenA106600Rows11520_11648 : List CellEndpoint := screenA106600Rows11520_11584++screenA106600Rows11584_11648
theorem screenA106600Block11520_11648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11520 screenA106600Boundary11648 screenA106600Rows11520_11648 :=
  screenA106600Block11520_11584.append screenA106600Block11584_11648

def screenA106600Rows11648_11712 : List CellEndpoint := screenA106600Rows11648_11680++screenA106600Rows11680_11712
theorem screenA106600Block11648_11712 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11648 screenA106600Boundary11712 screenA106600Rows11648_11712 :=
  screenA106600Block11648_11680.append screenA106600Block11680_11712

def screenA106600Rows11712_11776 : List CellEndpoint := screenA106600Rows11712_11744++screenA106600Rows11744_11776
theorem screenA106600Block11712_11776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11712 screenA106600Boundary11776 screenA106600Rows11712_11776 :=
  screenA106600Block11712_11744.append screenA106600Block11744_11776

def screenA106600Rows11648_11776 : List CellEndpoint := screenA106600Rows11648_11712++screenA106600Rows11712_11776
theorem screenA106600Block11648_11776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11648 screenA106600Boundary11776 screenA106600Rows11648_11776 :=
  screenA106600Block11648_11712.append screenA106600Block11712_11776

def screenA106600Rows11520_11776 : List CellEndpoint := screenA106600Rows11520_11648++screenA106600Rows11648_11776
theorem screenA106600Block11520_11776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11520 screenA106600Boundary11776 screenA106600Rows11520_11776 :=
  screenA106600Block11520_11648.append screenA106600Block11648_11776

def screenA106600Rows11264_11776 : List CellEndpoint := screenA106600Rows11264_11520++screenA106600Rows11520_11776
theorem screenA106600Block11264_11776 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary11776 screenA106600Rows11264_11776 :=
  screenA106600Block11264_11520.append screenA106600Block11520_11776

end V8.RealModel.ScreenGrid
