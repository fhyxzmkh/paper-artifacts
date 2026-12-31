import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows07168_07200 : List CellEndpoint := [
  ⟨3485783,3770110⟩,
  ⟨3485708,3770040⟩,
  ⟨3485633,3769971⟩,
  ⟨3485558,3769901⟩,
  ⟨3485483,3769831⟩,
  ⟨3485408,3769762⟩,
  ⟨3485333,3769692⟩,
  ⟨3485258,3769623⟩,
  ⟨3485183,3769553⟩,
  ⟨3485108,3769484⟩,
  ⟨3485033,3769414⟩,
  ⟨3484958,3769344⟩,
  ⟨3484883,3769275⟩,
  ⟨3484808,3769205⟩,
  ⟨3484733,3769136⟩,
  ⟨3484658,3769066⟩,
  ⟨3484583,3768997⟩,
  ⟨3484508,3768927⟩,
  ⟨3484433,3768858⟩,
  ⟨3484358,3768788⟩,
  ⟨3484283,3768719⟩,
  ⟨3484208,3768649⟩,
  ⟨3484134,3768580⟩,
  ⟨3484059,3768511⟩,
  ⟨3483984,3768441⟩,
  ⟨3483909,3768372⟩,
  ⟨3483834,3768302⟩,
  ⟨3483759,3768233⟩,
  ⟨3483684,3768163⟩,
  ⟨3483610,3768094⟩,
  ⟨3483535,3768025⟩,
  ⟨3483460,3767955⟩
]

theorem screenA114500Block07168_07200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary07200 screenA114500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7168 screenA114500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07200_07232 : List CellEndpoint := [
  ⟨3483385,3767886⟩,
  ⟨3483310,3767817⟩,
  ⟨3483236,3767747⟩,
  ⟨3483161,3767678⟩,
  ⟨3483086,3767609⟩,
  ⟨3483011,3767539⟩,
  ⟨3482937,3767470⟩,
  ⟨3482862,3767401⟩,
  ⟨3482787,3767331⟩,
  ⟨3482712,3767262⟩,
  ⟨3482638,3767193⟩,
  ⟨3482563,3767123⟩,
  ⟨3482488,3767054⟩,
  ⟨3482414,3766985⟩,
  ⟨3482339,3766916⟩,
  ⟨3482264,3766846⟩,
  ⟨3482190,3766777⟩,
  ⟨3482115,3766708⟩,
  ⟨3482040,3766639⟩,
  ⟨3481966,3766570⟩,
  ⟨3481891,3766500⟩,
  ⟨3481816,3766431⟩,
  ⟨3481742,3766362⟩,
  ⟨3481667,3766293⟩,
  ⟨3481593,3766224⟩,
  ⟨3481518,3766155⟩,
  ⟨3481443,3766085⟩,
  ⟨3481369,3766016⟩,
  ⟨3481294,3765947⟩,
  ⟨3481220,3765878⟩,
  ⟨3481145,3765809⟩,
  ⟨3481071,3765740⟩
]

theorem screenA114500Block07200_07232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07200 screenA114500Boundary07232 screenA114500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7200 screenA114500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07232_07264 : List CellEndpoint := [
  ⟨3480996,3765671⟩,
  ⟨3480922,3765602⟩,
  ⟨3480847,3765533⟩,
  ⟨3480773,3765464⟩,
  ⟨3480698,3765394⟩,
  ⟨3480624,3765325⟩,
  ⟨3480549,3765256⟩,
  ⟨3480475,3765187⟩,
  ⟨3480400,3765118⟩,
  ⟨3480326,3765049⟩,
  ⟨3480251,3764980⟩,
  ⟨3480177,3764911⟩,
  ⟨3480103,3764842⟩,
  ⟨3480028,3764773⟩,
  ⟨3479954,3764704⟩,
  ⟨3479879,3764635⟩,
  ⟨3479805,3764566⟩,
  ⟨3479731,3764497⟩,
  ⟨3479656,3764428⟩,
  ⟨3479582,3764360⟩,
  ⟨3479508,3764291⟩,
  ⟨3479433,3764222⟩,
  ⟨3479359,3764153⟩,
  ⟨3479285,3764084⟩,
  ⟨3479210,3764015⟩,
  ⟨3479136,3763946⟩,
  ⟨3479062,3763877⟩,
  ⟨3478987,3763808⟩,
  ⟨3478913,3763740⟩,
  ⟨3478839,3763671⟩,
  ⟨3478765,3763602⟩,
  ⟨3478690,3763533⟩
]

theorem screenA114500Block07232_07264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07232 screenA114500Boundary07264 screenA114500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7232 screenA114500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07264_07296 : List CellEndpoint := [
  ⟨3478616,3763464⟩,
  ⟨3478542,3763395⟩,
  ⟨3478468,3763327⟩,
  ⟨3478393,3763258⟩,
  ⟨3478319,3763189⟩,
  ⟨3478245,3763120⟩,
  ⟨3478171,3763051⟩,
  ⟨3478097,3762983⟩,
  ⟨3478022,3762914⟩,
  ⟨3477948,3762845⟩,
  ⟨3477874,3762776⟩,
  ⟨3477800,3762708⟩,
  ⟨3477726,3762639⟩,
  ⟨3477652,3762570⟩,
  ⟨3477578,3762501⟩,
  ⟨3477503,3762433⟩,
  ⟨3477429,3762364⟩,
  ⟨3477355,3762295⟩,
  ⟨3477281,3762227⟩,
  ⟨3477207,3762158⟩,
  ⟨3477133,3762089⟩,
  ⟨3477059,3762021⟩,
  ⟨3476985,3761952⟩,
  ⟨3476911,3761883⟩,
  ⟨3476837,3761815⟩,
  ⟨3476763,3761746⟩,
  ⟨3476689,3761678⟩,
  ⟨3476615,3761609⟩,
  ⟨3476541,3761540⟩,
  ⟨3476467,3761472⟩,
  ⟨3476393,3761403⟩,
  ⟨3476319,3761335⟩
]

theorem screenA114500Block07264_07296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07264 screenA114500Boundary07296 screenA114500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7264 screenA114500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07296_07328 : List CellEndpoint := [
  ⟨3476245,3761266⟩,
  ⟨3476171,3761198⟩,
  ⟨3476097,3761129⟩,
  ⟨3476023,3761061⟩,
  ⟨3475949,3760992⟩,
  ⟨3475875,3760923⟩,
  ⟨3475801,3760855⟩,
  ⟨3475727,3760786⟩,
  ⟨3475653,3760718⟩,
  ⟨3475579,3760649⟩,
  ⟨3475505,3760581⟩,
  ⟨3475432,3760513⟩,
  ⟨3475358,3760444⟩,
  ⟨3475284,3760376⟩,
  ⟨3475210,3760307⟩,
  ⟨3475136,3760239⟩,
  ⟨3475062,3760170⟩,
  ⟨3474988,3760102⟩,
  ⟨3474915,3760033⟩,
  ⟨3474841,3759965⟩,
  ⟨3474767,3759897⟩,
  ⟨3474693,3759828⟩,
  ⟨3474619,3759760⟩,
  ⟨3474546,3759692⟩,
  ⟨3474472,3759623⟩,
  ⟨3474398,3759555⟩,
  ⟨3474324,3759486⟩,
  ⟨3474251,3759418⟩,
  ⟨3474177,3759350⟩,
  ⟨3474103,3759281⟩,
  ⟨3474029,3759213⟩,
  ⟨3473956,3759145⟩
]

theorem screenA114500Block07296_07328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07296 screenA114500Boundary07328 screenA114500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7296 screenA114500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07328_07360 : List CellEndpoint := [
  ⟨3473882,3759077⟩,
  ⟨3473808,3759008⟩,
  ⟨3473735,3758940⟩,
  ⟨3473661,3758872⟩,
  ⟨3473587,3758803⟩,
  ⟨3473514,3758735⟩,
  ⟨3473440,3758667⟩,
  ⟨3473366,3758599⟩,
  ⟨3473293,3758531⟩,
  ⟨3473219,3758462⟩,
  ⟨3473145,3758394⟩,
  ⟨3473072,3758326⟩,
  ⟨3472998,3758258⟩,
  ⟨3472925,3758189⟩,
  ⟨3472851,3758121⟩,
  ⟨3472777,3758053⟩,
  ⟨3472704,3757985⟩,
  ⟨3472630,3757917⟩,
  ⟨3472557,3757849⟩,
  ⟨3472483,3757781⟩,
  ⟨3472410,3757712⟩,
  ⟨3472336,3757644⟩,
  ⟨3472263,3757576⟩,
  ⟨3472189,3757508⟩,
  ⟨3472116,3757440⟩,
  ⟨3472042,3757372⟩,
  ⟨3471969,3757304⟩,
  ⟨3471895,3757236⟩,
  ⟨3471822,3757168⟩,
  ⟨3471748,3757100⟩,
  ⟨3471675,3757032⟩,
  ⟨3471601,3756963⟩
]

theorem screenA114500Block07328_07360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07328 screenA114500Boundary07360 screenA114500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7328 screenA114500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07360_07392 : List CellEndpoint := [
  ⟨3471528,3756895⟩,
  ⟨3471454,3756827⟩,
  ⟨3471381,3756759⟩,
  ⟨3471308,3756691⟩,
  ⟨3471234,3756623⟩,
  ⟨3471161,3756555⟩,
  ⟨3471087,3756487⟩,
  ⟨3471014,3756419⟩,
  ⟨3470941,3756351⟩,
  ⟨3470867,3756283⟩,
  ⟨3470794,3756216⟩,
  ⟨3470721,3756148⟩,
  ⟨3470647,3756080⟩,
  ⟨3470574,3756012⟩,
  ⟨3470501,3755944⟩,
  ⟨3470427,3755876⟩,
  ⟨3470354,3755808⟩,
  ⟨3470281,3755740⟩,
  ⟨3470207,3755672⟩,
  ⟨3470134,3755604⟩,
  ⟨3470061,3755536⟩,
  ⟨3469987,3755469⟩,
  ⟨3469914,3755401⟩,
  ⟨3469841,3755333⟩,
  ⟨3469768,3755265⟩,
  ⟨3469694,3755197⟩,
  ⟨3469621,3755129⟩,
  ⟨3469548,3755062⟩,
  ⟨3469475,3754994⟩,
  ⟨3469402,3754926⟩,
  ⟨3469328,3754858⟩,
  ⟨3469255,3754790⟩
]

theorem screenA114500Block07360_07392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07360 screenA114500Boundary07392 screenA114500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7360 screenA114500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07392_07424 : List CellEndpoint := [
  ⟨3469182,3754723⟩,
  ⟨3469109,3754655⟩,
  ⟨3469036,3754587⟩,
  ⟨3468963,3754519⟩,
  ⟨3468889,3754452⟩,
  ⟨3468816,3754384⟩,
  ⟨3468743,3754316⟩,
  ⟨3468670,3754248⟩,
  ⟨3468597,3754181⟩,
  ⟨3468524,3754113⟩,
  ⟨3468451,3754045⟩,
  ⟨3468378,3753978⟩,
  ⟨3468305,3753910⟩,
  ⟨3468232,3753842⟩,
  ⟨3468159,3753775⟩,
  ⟨3468085,3753707⟩,
  ⟨3468012,3753639⟩,
  ⟨3467939,3753572⟩,
  ⟨3467866,3753504⟩,
  ⟨3467793,3753436⟩,
  ⟨3467720,3753369⟩,
  ⟨3467647,3753301⟩,
  ⟨3467574,3753234⟩,
  ⟨3467501,3753166⟩,
  ⟨3467428,3753098⟩,
  ⟨3467355,3753031⟩,
  ⟨3467282,3752963⟩,
  ⟨3467210,3752896⟩,
  ⟨3467137,3752828⟩,
  ⟨3467064,3752761⟩,
  ⟨3466991,3752693⟩,
  ⟨3466918,3752626⟩
]

theorem screenA114500Block07392_07424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07392 screenA114500Boundary07424 screenA114500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7392 screenA114500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07424_07456 : List CellEndpoint := [
  ⟨3466845,3752558⟩,
  ⟨3466772,3752491⟩,
  ⟨3466699,3752423⟩,
  ⟨3466626,3752356⟩,
  ⟨3466553,3752288⟩,
  ⟨3466480,3752221⟩,
  ⟨3466408,3752153⟩,
  ⟨3466335,3752086⟩,
  ⟨3466262,3752018⟩,
  ⟨3466189,3751951⟩,
  ⟨3466116,3751883⟩,
  ⟨3466043,3751816⟩,
  ⟨3465971,3751749⟩,
  ⟨3465898,3751681⟩,
  ⟨3465825,3751614⟩,
  ⟨3465752,3751546⟩,
  ⟨3465679,3751479⟩,
  ⟨3465607,3751412⟩,
  ⟨3465534,3751344⟩,
  ⟨3465461,3751277⟩,
  ⟨3465388,3751209⟩,
  ⟨3465316,3751142⟩,
  ⟨3465243,3751075⟩,
  ⟨3465170,3751007⟩,
  ⟨3465097,3750940⟩,
  ⟨3465025,3750873⟩,
  ⟨3464952,3750805⟩,
  ⟨3464879,3750738⟩,
  ⟨3464807,3750671⟩,
  ⟨3464734,3750604⟩,
  ⟨3464661,3750536⟩,
  ⟨3464589,3750469⟩
]

theorem screenA114500Block07424_07456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07424 screenA114500Boundary07456 screenA114500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7424 screenA114500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07456_07488 : List CellEndpoint := [
  ⟨3464516,3750402⟩,
  ⟨3464443,3750335⟩,
  ⟨3464371,3750267⟩,
  ⟨3464298,3750200⟩,
  ⟨3464225,3750133⟩,
  ⟨3464153,3750066⟩,
  ⟨3464080,3749998⟩,
  ⟨3464008,3749931⟩,
  ⟨3463935,3749864⟩,
  ⟨3463862,3749797⟩,
  ⟨3463790,3749730⟩,
  ⟨3463717,3749662⟩,
  ⟨3463645,3749595⟩,
  ⟨3463572,3749528⟩,
  ⟨3463500,3749461⟩,
  ⟨3463427,3749394⟩,
  ⟨3463355,3749327⟩,
  ⟨3463282,3749260⟩,
  ⟨3463210,3749192⟩,
  ⟨3463137,3749125⟩,
  ⟨3463065,3749058⟩,
  ⟨3462992,3748991⟩,
  ⟨3462920,3748924⟩,
  ⟨3462847,3748857⟩,
  ⟨3462775,3748790⟩,
  ⟨3462702,3748723⟩,
  ⟨3462630,3748656⟩,
  ⟨3462557,3748589⟩,
  ⟨3462485,3748522⟩,
  ⟨3462413,3748455⟩,
  ⟨3462340,3748388⟩,
  ⟨3462268,3748321⟩
]

theorem screenA114500Block07456_07488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07456 screenA114500Boundary07488 screenA114500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7456 screenA114500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07488_07520 : List CellEndpoint := [
  ⟨3462195,3748254⟩,
  ⟨3462123,3748187⟩,
  ⟨3462051,3748120⟩,
  ⟨3461978,3748053⟩,
  ⟨3461906,3747986⟩,
  ⟨3461834,3747919⟩,
  ⟨3461761,3747852⟩,
  ⟨3461689,3747785⟩,
  ⟨3461617,3747718⟩,
  ⟨3461544,3747651⟩,
  ⟨3461472,3747584⟩,
  ⟨3461400,3747517⟩,
  ⟨3461327,3747450⟩,
  ⟨3461255,3747383⟩,
  ⟨3461183,3747316⟩,
  ⟨3461110,3747249⟩,
  ⟨3461038,3747183⟩,
  ⟨3460966,3747116⟩,
  ⟨3460894,3747049⟩,
  ⟨3460821,3746982⟩,
  ⟨3460749,3746915⟩,
  ⟨3460677,3746848⟩,
  ⟨3460605,3746781⟩,
  ⟨3460533,3746715⟩,
  ⟨3460460,3746648⟩,
  ⟨3460388,3746581⟩,
  ⟨3460316,3746514⟩,
  ⟨3460244,3746447⟩,
  ⟨3460172,3746381⟩,
  ⟨3460099,3746314⟩,
  ⟨3460027,3746247⟩,
  ⟨3459955,3746180⟩
]

theorem screenA114500Block07488_07520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07488 screenA114500Boundary07520 screenA114500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7488 screenA114500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07520_07552 : List CellEndpoint := [
  ⟨3459883,3746113⟩,
  ⟨3459811,3746047⟩,
  ⟨3459739,3745980⟩,
  ⟨3459667,3745913⟩,
  ⟨3459595,3745846⟩,
  ⟨3459522,3745780⟩,
  ⟨3459450,3745713⟩,
  ⟨3459378,3745646⟩,
  ⟨3459306,3745580⟩,
  ⟨3459234,3745513⟩,
  ⟨3459162,3745446⟩,
  ⟨3459090,3745380⟩,
  ⟨3459018,3745313⟩,
  ⟨3458946,3745246⟩,
  ⟨3458874,3745180⟩,
  ⟨3458802,3745113⟩,
  ⟨3458730,3745046⟩,
  ⟨3458658,3744980⟩,
  ⟨3458586,3744913⟩,
  ⟨3458514,3744847⟩,
  ⟨3458442,3744780⟩,
  ⟨3458370,3744713⟩,
  ⟨3458298,3744647⟩,
  ⟨3458226,3744580⟩,
  ⟨3458154,3744514⟩,
  ⟨3458082,3744447⟩,
  ⟨3458010,3744380⟩,
  ⟨3457938,3744314⟩,
  ⟨3457866,3744247⟩,
  ⟨3457794,3744181⟩,
  ⟨3457723,3744114⟩,
  ⟨3457651,3744048⟩
]

theorem screenA114500Block07520_07552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07520 screenA114500Boundary07552 screenA114500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7520 screenA114500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07552_07584 : List CellEndpoint := [
  ⟨3457579,3743981⟩,
  ⟨3457507,3743915⟩,
  ⟨3457435,3743848⟩,
  ⟨3457363,3743782⟩,
  ⟨3457291,3743715⟩,
  ⟨3457219,3743649⟩,
  ⟨3457148,3743582⟩,
  ⟨3457076,3743516⟩,
  ⟨3457004,3743450⟩,
  ⟨3456932,3743383⟩,
  ⟨3456860,3743317⟩,
  ⟨3456788,3743250⟩,
  ⟨3456717,3743184⟩,
  ⟨3456645,3743117⟩,
  ⟨3456573,3743051⟩,
  ⟨3456501,3742985⟩,
  ⟨3456430,3742918⟩,
  ⟨3456358,3742852⟩,
  ⟨3456286,3742786⟩,
  ⟨3456214,3742719⟩,
  ⟨3456143,3742653⟩,
  ⟨3456071,3742586⟩,
  ⟨3455999,3742520⟩,
  ⟨3455928,3742454⟩,
  ⟨3455856,3742387⟩,
  ⟨3455784,3742321⟩,
  ⟨3455712,3742255⟩,
  ⟨3455641,3742189⟩,
  ⟨3455569,3742122⟩,
  ⟨3455497,3742056⟩,
  ⟨3455426,3741990⟩,
  ⟨3455354,3741923⟩
]

theorem screenA114500Block07552_07584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07552 screenA114500Boundary07584 screenA114500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7552 screenA114500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07584_07616 : List CellEndpoint := [
  ⟨3455282,3741857⟩,
  ⟨3455211,3741791⟩,
  ⟨3455139,3741725⟩,
  ⟨3455068,3741658⟩,
  ⟨3454996,3741592⟩,
  ⟨3454924,3741526⟩,
  ⟨3454853,3741460⟩,
  ⟨3454781,3741394⟩,
  ⟨3454710,3741327⟩,
  ⟨3454638,3741261⟩,
  ⟨3454567,3741195⟩,
  ⟨3454495,3741129⟩,
  ⟨3454423,3741063⟩,
  ⟨3454352,3740996⟩,
  ⟨3454280,3740930⟩,
  ⟨3454209,3740864⟩,
  ⟨3454137,3740798⟩,
  ⟨3454066,3740732⟩,
  ⟨3453994,3740666⟩,
  ⟨3453923,3740600⟩,
  ⟨3453851,3740534⟩,
  ⟨3453780,3740467⟩,
  ⟨3453709,3740401⟩,
  ⟨3453637,3740335⟩,
  ⟨3453566,3740269⟩,
  ⟨3453494,3740203⟩,
  ⟨3453423,3740137⟩,
  ⟨3453351,3740071⟩,
  ⟨3453280,3740005⟩,
  ⟨3453209,3739939⟩,
  ⟨3453137,3739873⟩,
  ⟨3453066,3739807⟩
]

theorem screenA114500Block07584_07616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07584 screenA114500Boundary07616 screenA114500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7584 screenA114500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07616_07648 : List CellEndpoint := [
  ⟨3452994,3739741⟩,
  ⟨3452923,3739675⟩,
  ⟨3452852,3739609⟩,
  ⟨3452780,3739543⟩,
  ⟨3452709,3739477⟩,
  ⟨3452638,3739411⟩,
  ⟨3452566,3739345⟩,
  ⟨3452495,3739279⟩,
  ⟨3452424,3739213⟩,
  ⟨3452352,3739147⟩,
  ⟨3452281,3739081⟩,
  ⟨3452210,3739015⟩,
  ⟨3452138,3738949⟩,
  ⟨3452067,3738883⟩,
  ⟨3451996,3738817⟩,
  ⟨3451925,3738752⟩,
  ⟨3451853,3738686⟩,
  ⟨3451782,3738620⟩,
  ⟨3451711,3738554⟩,
  ⟨3451640,3738488⟩,
  ⟨3451568,3738422⟩,
  ⟨3451497,3738356⟩,
  ⟨3451426,3738290⟩,
  ⟨3451355,3738225⟩,
  ⟨3451284,3738159⟩,
  ⟨3451212,3738093⟩,
  ⟨3451141,3738027⟩,
  ⟨3451070,3737961⟩,
  ⟨3450999,3737895⟩,
  ⟨3450928,3737830⟩,
  ⟨3450856,3737764⟩,
  ⟨3450785,3737698⟩
]

theorem screenA114500Block07616_07648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07616 screenA114500Boundary07648 screenA114500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7616 screenA114500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07648_07680 : List CellEndpoint := [
  ⟨3450714,3737632⟩,
  ⟨3450643,3737567⟩,
  ⟨3450572,3737501⟩,
  ⟨3450501,3737435⟩,
  ⟨3450430,3737369⟩,
  ⟨3450359,3737304⟩,
  ⟨3450287,3737238⟩,
  ⟨3450216,3737172⟩,
  ⟨3450145,3737106⟩,
  ⟨3450074,3737041⟩,
  ⟨3450003,3736975⟩,
  ⟨3449932,3736909⟩,
  ⟨3449861,3736844⟩,
  ⟨3449790,3736778⟩,
  ⟨3449719,3736712⟩,
  ⟨3449648,3736647⟩,
  ⟨3449577,3736581⟩,
  ⟨3449506,3736515⟩,
  ⟨3449435,3736450⟩,
  ⟨3449364,3736384⟩,
  ⟨3449293,3736318⟩,
  ⟨3449222,3736253⟩,
  ⟨3449151,3736187⟩,
  ⟨3449080,3736122⟩,
  ⟨3449009,3736056⟩,
  ⟨3448938,3735990⟩,
  ⟨3448867,3735925⟩,
  ⟨3448796,3735859⟩,
  ⟨3448725,3735794⟩,
  ⟨3448654,3735728⟩,
  ⟨3448583,3735663⟩,
  ⟨3448513,3735597⟩
]

theorem screenA114500Block07648_07680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07648 screenA114500Boundary07680 screenA114500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 7648 screenA114500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows07168_07232 : List CellEndpoint := screenA114500Rows07168_07200++screenA114500Rows07200_07232
theorem screenA114500Block07168_07232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary07232 screenA114500Rows07168_07232 :=
  screenA114500Block07168_07200.append screenA114500Block07200_07232

def screenA114500Rows07232_07296 : List CellEndpoint := screenA114500Rows07232_07264++screenA114500Rows07264_07296
theorem screenA114500Block07232_07296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07232 screenA114500Boundary07296 screenA114500Rows07232_07296 :=
  screenA114500Block07232_07264.append screenA114500Block07264_07296

def screenA114500Rows07168_07296 : List CellEndpoint := screenA114500Rows07168_07232++screenA114500Rows07232_07296
theorem screenA114500Block07168_07296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary07296 screenA114500Rows07168_07296 :=
  screenA114500Block07168_07232.append screenA114500Block07232_07296

def screenA114500Rows07296_07360 : List CellEndpoint := screenA114500Rows07296_07328++screenA114500Rows07328_07360
theorem screenA114500Block07296_07360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07296 screenA114500Boundary07360 screenA114500Rows07296_07360 :=
  screenA114500Block07296_07328.append screenA114500Block07328_07360

def screenA114500Rows07360_07424 : List CellEndpoint := screenA114500Rows07360_07392++screenA114500Rows07392_07424
theorem screenA114500Block07360_07424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07360 screenA114500Boundary07424 screenA114500Rows07360_07424 :=
  screenA114500Block07360_07392.append screenA114500Block07392_07424

def screenA114500Rows07296_07424 : List CellEndpoint := screenA114500Rows07296_07360++screenA114500Rows07360_07424
theorem screenA114500Block07296_07424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07296 screenA114500Boundary07424 screenA114500Rows07296_07424 :=
  screenA114500Block07296_07360.append screenA114500Block07360_07424

def screenA114500Rows07168_07424 : List CellEndpoint := screenA114500Rows07168_07296++screenA114500Rows07296_07424
theorem screenA114500Block07168_07424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary07424 screenA114500Rows07168_07424 :=
  screenA114500Block07168_07296.append screenA114500Block07296_07424

def screenA114500Rows07424_07488 : List CellEndpoint := screenA114500Rows07424_07456++screenA114500Rows07456_07488
theorem screenA114500Block07424_07488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07424 screenA114500Boundary07488 screenA114500Rows07424_07488 :=
  screenA114500Block07424_07456.append screenA114500Block07456_07488

def screenA114500Rows07488_07552 : List CellEndpoint := screenA114500Rows07488_07520++screenA114500Rows07520_07552
theorem screenA114500Block07488_07552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07488 screenA114500Boundary07552 screenA114500Rows07488_07552 :=
  screenA114500Block07488_07520.append screenA114500Block07520_07552

def screenA114500Rows07424_07552 : List CellEndpoint := screenA114500Rows07424_07488++screenA114500Rows07488_07552
theorem screenA114500Block07424_07552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07424 screenA114500Boundary07552 screenA114500Rows07424_07552 :=
  screenA114500Block07424_07488.append screenA114500Block07488_07552

def screenA114500Rows07552_07616 : List CellEndpoint := screenA114500Rows07552_07584++screenA114500Rows07584_07616
theorem screenA114500Block07552_07616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07552 screenA114500Boundary07616 screenA114500Rows07552_07616 :=
  screenA114500Block07552_07584.append screenA114500Block07584_07616

def screenA114500Rows07616_07680 : List CellEndpoint := screenA114500Rows07616_07648++screenA114500Rows07648_07680
theorem screenA114500Block07616_07680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07616 screenA114500Boundary07680 screenA114500Rows07616_07680 :=
  screenA114500Block07616_07648.append screenA114500Block07648_07680

def screenA114500Rows07552_07680 : List CellEndpoint := screenA114500Rows07552_07616++screenA114500Rows07616_07680
theorem screenA114500Block07552_07680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07552 screenA114500Boundary07680 screenA114500Rows07552_07680 :=
  screenA114500Block07552_07616.append screenA114500Block07616_07680

def screenA114500Rows07424_07680 : List CellEndpoint := screenA114500Rows07424_07552++screenA114500Rows07552_07680
theorem screenA114500Block07424_07680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07424 screenA114500Boundary07680 screenA114500Rows07424_07680 :=
  screenA114500Block07424_07552.append screenA114500Block07552_07680

def screenA114500Rows07168_07680 : List CellEndpoint := screenA114500Rows07168_07424++screenA114500Rows07424_07680
theorem screenA114500Block07168_07680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary07680 screenA114500Rows07168_07680 :=
  screenA114500Block07168_07424.append screenA114500Block07424_07680

end V8.RealModel.ScreenGrid
