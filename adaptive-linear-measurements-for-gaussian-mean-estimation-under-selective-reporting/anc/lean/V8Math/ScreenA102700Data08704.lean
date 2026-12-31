import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows08704_08736 : List CellEndpoint := [
  ⟨3348158,3643368⟩,
  ⟨3348093,3643309⟩,
  ⟨3348028,3643250⟩,
  ⟨3347963,3643191⟩,
  ⟨3347899,3643132⟩,
  ⟨3347834,3643073⟩,
  ⟨3347769,3643014⟩,
  ⟨3347704,3642955⟩,
  ⟨3347640,3642896⟩,
  ⟨3347575,3642837⟩,
  ⟨3347510,3642778⟩,
  ⟨3347446,3642719⟩,
  ⟨3347381,3642660⟩,
  ⟨3347316,3642600⟩,
  ⟨3347252,3642541⟩,
  ⟨3347187,3642482⟩,
  ⟨3347122,3642423⟩,
  ⟨3347058,3642364⟩,
  ⟨3346993,3642305⟩,
  ⟨3346928,3642246⟩,
  ⟨3346864,3642187⟩,
  ⟨3346799,3642128⟩,
  ⟨3346735,3642069⟩,
  ⟨3346670,3642010⟩,
  ⟨3346605,3641951⟩,
  ⟨3346541,3641892⟩,
  ⟨3346476,3641833⟩,
  ⟨3346412,3641774⟩,
  ⟨3346347,3641716⟩,
  ⟨3346282,3641657⟩,
  ⟨3346218,3641598⟩,
  ⟨3346153,3641539⟩
]

theorem screenA102700Block08704_08736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08704 screenA102700Boundary08736 screenA102700Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8704 screenA102700Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08736_08768 : List CellEndpoint := [
  ⟨3346089,3641480⟩,
  ⟨3346024,3641421⟩,
  ⟨3345960,3641362⟩,
  ⟨3345895,3641303⟩,
  ⟨3345830,3641244⟩,
  ⟨3345766,3641185⟩,
  ⟨3345701,3641126⟩,
  ⟨3345637,3641067⟩,
  ⟨3345572,3641009⟩,
  ⟨3345508,3640950⟩,
  ⟨3345443,3640891⟩,
  ⟨3345379,3640832⟩,
  ⟨3345314,3640773⟩,
  ⟨3345250,3640714⟩,
  ⟨3345185,3640655⟩,
  ⟨3345121,3640597⟩,
  ⟨3345056,3640538⟩,
  ⟨3344992,3640479⟩,
  ⟨3344928,3640420⟩,
  ⟨3344863,3640361⟩,
  ⟨3344799,3640302⟩,
  ⟨3344734,3640244⟩,
  ⟨3344670,3640185⟩,
  ⟨3344605,3640126⟩,
  ⟨3344541,3640067⟩,
  ⟨3344477,3640008⟩,
  ⟨3344412,3639950⟩,
  ⟨3344348,3639891⟩,
  ⟨3344283,3639832⟩,
  ⟨3344219,3639773⟩,
  ⟨3344155,3639715⟩,
  ⟨3344090,3639656⟩
]

theorem screenA102700Block08736_08768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08736 screenA102700Boundary08768 screenA102700Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8736 screenA102700Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08768_08800 : List CellEndpoint := [
  ⟨3344026,3639597⟩,
  ⟨3343961,3639538⟩,
  ⟨3343897,3639480⟩,
  ⟨3343833,3639421⟩,
  ⟨3343768,3639362⟩,
  ⟨3343704,3639303⟩,
  ⟨3343640,3639245⟩,
  ⟨3343575,3639186⟩,
  ⟨3343511,3639127⟩,
  ⟨3343447,3639069⟩,
  ⟨3343382,3639010⟩,
  ⟨3343318,3638951⟩,
  ⟨3343254,3638893⟩,
  ⟨3343190,3638834⟩,
  ⟨3343125,3638775⟩,
  ⟨3343061,3638717⟩,
  ⟨3342997,3638658⟩,
  ⟨3342932,3638599⟩,
  ⟨3342868,3638541⟩,
  ⟨3342804,3638482⟩,
  ⟨3342740,3638423⟩,
  ⟨3342675,3638365⟩,
  ⟨3342611,3638306⟩,
  ⟨3342547,3638248⟩,
  ⟨3342483,3638189⟩,
  ⟨3342418,3638130⟩,
  ⟨3342354,3638072⟩,
  ⟨3342290,3638013⟩,
  ⟨3342226,3637955⟩,
  ⟨3342162,3637896⟩,
  ⟨3342097,3637838⟩,
  ⟨3342033,3637779⟩
]

theorem screenA102700Block08768_08800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08768 screenA102700Boundary08800 screenA102700Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8768 screenA102700Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08800_08832 : List CellEndpoint := [
  ⟨3341969,3637720⟩,
  ⟨3341905,3637662⟩,
  ⟨3341841,3637603⟩,
  ⟨3341776,3637545⟩,
  ⟨3341712,3637486⟩,
  ⟨3341648,3637428⟩,
  ⟨3341584,3637369⟩,
  ⟨3341520,3637311⟩,
  ⟨3341456,3637252⟩,
  ⟨3341391,3637194⟩,
  ⟨3341327,3637135⟩,
  ⟨3341263,3637077⟩,
  ⟨3341199,3637018⟩,
  ⟨3341135,3636960⟩,
  ⟨3341071,3636901⟩,
  ⟨3341007,3636843⟩,
  ⟨3340943,3636784⟩,
  ⟨3340879,3636726⟩,
  ⟨3340814,3636667⟩,
  ⟨3340750,3636609⟩,
  ⟨3340686,3636551⟩,
  ⟨3340622,3636492⟩,
  ⟨3340558,3636434⟩,
  ⟨3340494,3636375⟩,
  ⟨3340430,3636317⟩,
  ⟨3340366,3636258⟩,
  ⟨3340302,3636200⟩,
  ⟨3340238,3636142⟩,
  ⟨3340174,3636083⟩,
  ⟨3340110,3636025⟩,
  ⟨3340046,3635966⟩,
  ⟨3339982,3635908⟩
]

theorem screenA102700Block08800_08832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08800 screenA102700Boundary08832 screenA102700Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8800 screenA102700Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08832_08864 : List CellEndpoint := [
  ⟨3339918,3635850⟩,
  ⟨3339854,3635791⟩,
  ⟨3339790,3635733⟩,
  ⟨3339726,3635675⟩,
  ⟨3339662,3635616⟩,
  ⟨3339598,3635558⟩,
  ⟨3339534,3635500⟩,
  ⟨3339470,3635441⟩,
  ⟨3339406,3635383⟩,
  ⟨3339342,3635325⟩,
  ⟨3339278,3635266⟩,
  ⟨3339214,3635208⟩,
  ⟨3339150,3635150⟩,
  ⟨3339087,3635091⟩,
  ⟨3339023,3635033⟩,
  ⟨3338959,3634975⟩,
  ⟨3338895,3634917⟩,
  ⟨3338831,3634858⟩,
  ⟨3338767,3634800⟩,
  ⟨3338703,3634742⟩,
  ⟨3338639,3634683⟩,
  ⟨3338575,3634625⟩,
  ⟨3338511,3634567⟩,
  ⟨3338448,3634509⟩,
  ⟨3338384,3634451⟩,
  ⟨3338320,3634392⟩,
  ⟨3338256,3634334⟩,
  ⟨3338192,3634276⟩,
  ⟨3338128,3634218⟩,
  ⟨3338064,3634159⟩,
  ⟨3338001,3634101⟩,
  ⟨3337937,3634043⟩
]

theorem screenA102700Block08832_08864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08832 screenA102700Boundary08864 screenA102700Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8832 screenA102700Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08864_08896 : List CellEndpoint := [
  ⟨3337873,3633985⟩,
  ⟨3337809,3633927⟩,
  ⟨3337745,3633869⟩,
  ⟨3337681,3633810⟩,
  ⟨3337618,3633752⟩,
  ⟨3337554,3633694⟩,
  ⟨3337490,3633636⟩,
  ⟨3337426,3633578⟩,
  ⟨3337363,3633520⟩,
  ⟨3337299,3633461⟩,
  ⟨3337235,3633403⟩,
  ⟨3337171,3633345⟩,
  ⟨3337107,3633287⟩,
  ⟨3337044,3633229⟩,
  ⟨3336980,3633171⟩,
  ⟨3336916,3633113⟩,
  ⟨3336852,3633055⟩,
  ⟨3336789,3632997⟩,
  ⟨3336725,3632939⟩,
  ⟨3336661,3632880⟩,
  ⟨3336598,3632822⟩,
  ⟨3336534,3632764⟩,
  ⟨3336470,3632706⟩,
  ⟨3336406,3632648⟩,
  ⟨3336343,3632590⟩,
  ⟨3336279,3632532⟩,
  ⟨3336215,3632474⟩,
  ⟨3336152,3632416⟩,
  ⟨3336088,3632358⟩,
  ⟨3336024,3632300⟩,
  ⟨3335961,3632242⟩,
  ⟨3335897,3632184⟩
]

theorem screenA102700Block08864_08896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08864 screenA102700Boundary08896 screenA102700Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8864 screenA102700Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08896_08928 : List CellEndpoint := [
  ⟨3335834,3632126⟩,
  ⟨3335770,3632068⟩,
  ⟨3335706,3632010⟩,
  ⟨3335643,3631952⟩,
  ⟨3335579,3631894⟩,
  ⟨3335515,3631836⟩,
  ⟨3335452,3631778⟩,
  ⟨3335388,3631720⟩,
  ⟨3335325,3631662⟩,
  ⟨3335261,3631604⟩,
  ⟨3335197,3631546⟩,
  ⟨3335134,3631488⟩,
  ⟨3335070,3631430⟩,
  ⟨3335007,3631372⟩,
  ⟨3334943,3631314⟩,
  ⟨3334880,3631257⟩,
  ⟨3334816,3631199⟩,
  ⟨3334752,3631141⟩,
  ⟨3334689,3631083⟩,
  ⟨3334625,3631025⟩,
  ⟨3334562,3630967⟩,
  ⟨3334498,3630909⟩,
  ⟨3334435,3630851⟩,
  ⟨3334371,3630793⟩,
  ⟨3334308,3630736⟩,
  ⟨3334244,3630678⟩,
  ⟨3334181,3630620⟩,
  ⟨3334117,3630562⟩,
  ⟨3334054,3630504⟩,
  ⟨3333990,3630446⟩,
  ⟨3333927,3630388⟩,
  ⟨3333863,3630331⟩
]

theorem screenA102700Block08896_08928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08896 screenA102700Boundary08928 screenA102700Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8896 screenA102700Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08928_08960 : List CellEndpoint := [
  ⟨3333800,3630273⟩,
  ⟨3333737,3630215⟩,
  ⟨3333673,3630157⟩,
  ⟨3333610,3630099⟩,
  ⟨3333546,3630042⟩,
  ⟨3333483,3629984⟩,
  ⟨3333419,3629926⟩,
  ⟨3333356,3629868⟩,
  ⟨3333293,3629810⟩,
  ⟨3333229,3629753⟩,
  ⟨3333166,3629695⟩,
  ⟨3333102,3629637⟩,
  ⟨3333039,3629579⟩,
  ⟨3332976,3629522⟩,
  ⟨3332912,3629464⟩,
  ⟨3332849,3629406⟩,
  ⟨3332785,3629348⟩,
  ⟨3332722,3629291⟩,
  ⟨3332659,3629233⟩,
  ⟨3332595,3629175⟩,
  ⟨3332532,3629118⟩,
  ⟨3332469,3629060⟩,
  ⟨3332405,3629002⟩,
  ⟨3332342,3628945⟩,
  ⟨3332279,3628887⟩,
  ⟨3332215,3628829⟩,
  ⟨3332152,3628771⟩,
  ⟨3332089,3628714⟩,
  ⟨3332026,3628656⟩,
  ⟨3331962,3628598⟩,
  ⟨3331899,3628541⟩,
  ⟨3331836,3628483⟩
]

theorem screenA102700Block08928_08960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08928 screenA102700Boundary08960 screenA102700Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8928 screenA102700Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08960_08992 : List CellEndpoint := [
  ⟨3331772,3628426⟩,
  ⟨3331709,3628368⟩,
  ⟨3331646,3628310⟩,
  ⟨3331583,3628253⟩,
  ⟨3331519,3628195⟩,
  ⟨3331456,3628137⟩,
  ⟨3331393,3628080⟩,
  ⟨3331330,3628022⟩,
  ⟨3331266,3627965⟩,
  ⟨3331203,3627907⟩,
  ⟨3331140,3627849⟩,
  ⟨3331077,3627792⟩,
  ⟨3331013,3627734⟩,
  ⟨3330950,3627677⟩,
  ⟨3330887,3627619⟩,
  ⟨3330824,3627562⟩,
  ⟨3330761,3627504⟩,
  ⟨3330697,3627447⟩,
  ⟨3330634,3627389⟩,
  ⟨3330571,3627331⟩,
  ⟨3330508,3627274⟩,
  ⟨3330445,3627216⟩,
  ⟨3330381,3627159⟩,
  ⟨3330318,3627101⟩,
  ⟨3330255,3627044⟩,
  ⟨3330192,3626986⟩,
  ⟨3330129,3626929⟩,
  ⟨3330066,3626871⟩,
  ⟨3330003,3626814⟩,
  ⟨3329940,3626756⟩,
  ⟨3329876,3626699⟩,
  ⟨3329813,3626641⟩
]

theorem screenA102700Block08960_08992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08960 screenA102700Boundary08992 screenA102700Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8960 screenA102700Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08992_09024 : List CellEndpoint := [
  ⟨3329750,3626584⟩,
  ⟨3329687,3626527⟩,
  ⟨3329624,3626469⟩,
  ⟨3329561,3626412⟩,
  ⟨3329498,3626354⟩,
  ⟨3329435,3626297⟩,
  ⟨3329372,3626239⟩,
  ⟨3329309,3626182⟩,
  ⟨3329246,3626125⟩,
  ⟨3329182,3626067⟩,
  ⟨3329119,3626010⟩,
  ⟨3329056,3625952⟩,
  ⟨3328993,3625895⟩,
  ⟨3328930,3625838⟩,
  ⟨3328867,3625780⟩,
  ⟨3328804,3625723⟩,
  ⟨3328741,3625665⟩,
  ⟨3328678,3625608⟩,
  ⟨3328615,3625551⟩,
  ⟨3328552,3625493⟩,
  ⟨3328489,3625436⟩,
  ⟨3328426,3625379⟩,
  ⟨3328363,3625321⟩,
  ⟨3328300,3625264⟩,
  ⟨3328237,3625207⟩,
  ⟨3328174,3625149⟩,
  ⟨3328111,3625092⟩,
  ⟨3328048,3625035⟩,
  ⟨3327985,3624977⟩,
  ⟨3327922,3624920⟩,
  ⟨3327860,3624863⟩,
  ⟨3327797,3624805⟩
]

theorem screenA102700Block08992_09024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08992 screenA102700Boundary09024 screenA102700Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8992 screenA102700Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09024_09056 : List CellEndpoint := [
  ⟨3327734,3624748⟩,
  ⟨3327671,3624691⟩,
  ⟨3327608,3624634⟩,
  ⟨3327545,3624576⟩,
  ⟨3327482,3624519⟩,
  ⟨3327419,3624462⟩,
  ⟨3327356,3624405⟩,
  ⟨3327293,3624347⟩,
  ⟨3327230,3624290⟩,
  ⟨3327168,3624233⟩,
  ⟨3327105,3624176⟩,
  ⟨3327042,3624118⟩,
  ⟨3326979,3624061⟩,
  ⟨3326916,3624004⟩,
  ⟨3326853,3623947⟩,
  ⟨3326790,3623890⟩,
  ⟨3326728,3623832⟩,
  ⟨3326665,3623775⟩,
  ⟨3326602,3623718⟩,
  ⟨3326539,3623661⟩,
  ⟨3326476,3623604⟩,
  ⟨3326414,3623546⟩,
  ⟨3326351,3623489⟩,
  ⟨3326288,3623432⟩,
  ⟨3326225,3623375⟩,
  ⟨3326162,3623318⟩,
  ⟨3326100,3623261⟩,
  ⟨3326037,3623204⟩,
  ⟨3325974,3623146⟩,
  ⟨3325911,3623089⟩,
  ⟨3325848,3623032⟩,
  ⟨3325786,3622975⟩
]

theorem screenA102700Block09024_09056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09024 screenA102700Boundary09056 screenA102700Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9024 screenA102700Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09056_09088 : List CellEndpoint := [
  ⟨3325723,3622918⟩,
  ⟨3325660,3622861⟩,
  ⟨3325597,3622804⟩,
  ⟨3325535,3622747⟩,
  ⟨3325472,3622690⟩,
  ⟨3325409,3622633⟩,
  ⟨3325347,3622575⟩,
  ⟨3325284,3622518⟩,
  ⟨3325221,3622461⟩,
  ⟨3325158,3622404⟩,
  ⟨3325096,3622347⟩,
  ⟨3325033,3622290⟩,
  ⟨3324970,3622233⟩,
  ⟨3324908,3622176⟩,
  ⟨3324845,3622119⟩,
  ⟨3324782,3622062⟩,
  ⟨3324720,3622005⟩,
  ⟨3324657,3621948⟩,
  ⟨3324594,3621891⟩,
  ⟨3324532,3621834⟩,
  ⟨3324469,3621777⟩,
  ⟨3324406,3621720⟩,
  ⟨3324344,3621663⟩,
  ⟨3324281,3621606⟩,
  ⟨3324219,3621549⟩,
  ⟨3324156,3621492⟩,
  ⟨3324093,3621435⟩,
  ⟨3324031,3621378⟩,
  ⟨3323968,3621321⟩,
  ⟨3323905,3621264⟩,
  ⟨3323843,3621207⟩,
  ⟨3323780,3621150⟩
]

theorem screenA102700Block09056_09088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09056 screenA102700Boundary09088 screenA102700Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9056 screenA102700Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09088_09120 : List CellEndpoint := [
  ⟨3323718,3621094⟩,
  ⟨3323655,3621037⟩,
  ⟨3323593,3620980⟩,
  ⟨3323530,3620923⟩,
  ⟨3323467,3620866⟩,
  ⟨3323405,3620809⟩,
  ⟨3323342,3620752⟩,
  ⟨3323280,3620695⟩,
  ⟨3323217,3620638⟩,
  ⟨3323155,3620581⟩,
  ⟨3323092,3620525⟩,
  ⟨3323030,3620468⟩,
  ⟨3322967,3620411⟩,
  ⟨3322905,3620354⟩,
  ⟨3322842,3620297⟩,
  ⟨3322780,3620240⟩,
  ⟨3322717,3620183⟩,
  ⟨3322655,3620127⟩,
  ⟨3322592,3620070⟩,
  ⟨3322530,3620013⟩,
  ⟨3322467,3619956⟩,
  ⟨3322405,3619899⟩,
  ⟨3322342,3619842⟩,
  ⟨3322280,3619786⟩,
  ⟨3322217,3619729⟩,
  ⟨3322155,3619672⟩,
  ⟨3322093,3619615⟩,
  ⟨3322030,3619558⟩,
  ⟨3321968,3619502⟩,
  ⟨3321905,3619445⟩,
  ⟨3321843,3619388⟩,
  ⟨3321780,3619331⟩
]

theorem screenA102700Block09088_09120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09088 screenA102700Boundary09120 screenA102700Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9088 screenA102700Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09120_09152 : List CellEndpoint := [
  ⟨3321718,3619275⟩,
  ⟨3321656,3619218⟩,
  ⟨3321593,3619161⟩,
  ⟨3321531,3619104⟩,
  ⟨3321468,3619048⟩,
  ⟨3321406,3618991⟩,
  ⟨3321344,3618934⟩,
  ⟨3321281,3618877⟩,
  ⟨3321219,3618821⟩,
  ⟨3321157,3618764⟩,
  ⟨3321094,3618707⟩,
  ⟨3321032,3618651⟩,
  ⟨3320969,3618594⟩,
  ⟨3320907,3618537⟩,
  ⟨3320845,3618481⟩,
  ⟨3320782,3618424⟩,
  ⟨3320720,3618367⟩,
  ⟨3320658,3618311⟩,
  ⟨3320596,3618254⟩,
  ⟨3320533,3618197⟩,
  ⟨3320471,3618141⟩,
  ⟨3320409,3618084⟩,
  ⟨3320346,3618027⟩,
  ⟨3320284,3617971⟩,
  ⟨3320222,3617914⟩,
  ⟨3320159,3617857⟩,
  ⟨3320097,3617801⟩,
  ⟨3320035,3617744⟩,
  ⟨3319973,3617688⟩,
  ⟨3319910,3617631⟩,
  ⟨3319848,3617574⟩,
  ⟨3319786,3617518⟩
]

theorem screenA102700Block09120_09152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09120 screenA102700Boundary09152 screenA102700Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9120 screenA102700Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09152_09184 : List CellEndpoint := [
  ⟨3319724,3617461⟩,
  ⟨3319661,3617405⟩,
  ⟨3319599,3617348⟩,
  ⟨3319537,3617292⟩,
  ⟨3319475,3617235⟩,
  ⟨3319413,3617178⟩,
  ⟨3319350,3617122⟩,
  ⟨3319288,3617065⟩,
  ⟨3319226,3617009⟩,
  ⟨3319164,3616952⟩,
  ⟨3319102,3616896⟩,
  ⟨3319039,3616839⟩,
  ⟨3318977,3616783⟩,
  ⟨3318915,3616726⟩,
  ⟨3318853,3616670⟩,
  ⟨3318791,3616613⟩,
  ⟨3318729,3616557⟩,
  ⟨3318667,3616500⟩,
  ⟨3318604,3616444⟩,
  ⟨3318542,3616387⟩,
  ⟨3318480,3616331⟩,
  ⟨3318418,3616274⟩,
  ⟨3318356,3616218⟩,
  ⟨3318294,3616161⟩,
  ⟨3318232,3616105⟩,
  ⟨3318170,3616048⟩,
  ⟨3318108,3615992⟩,
  ⟨3318045,3615936⟩,
  ⟨3317983,3615879⟩,
  ⟨3317921,3615823⟩,
  ⟨3317859,3615766⟩,
  ⟨3317797,3615710⟩
]

theorem screenA102700Block09152_09184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09152 screenA102700Boundary09184 screenA102700Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9152 screenA102700Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows09184_09216 : List CellEndpoint := [
  ⟨3317735,3615653⟩,
  ⟨3317673,3615597⟩,
  ⟨3317611,3615541⟩,
  ⟨3317549,3615484⟩,
  ⟨3317487,3615428⟩,
  ⟨3317425,3615371⟩,
  ⟨3317363,3615315⟩,
  ⟨3317301,3615259⟩,
  ⟨3317239,3615202⟩,
  ⟨3317177,3615146⟩,
  ⟨3317115,3615090⟩,
  ⟨3317053,3615033⟩,
  ⟨3316991,3614977⟩,
  ⟨3316929,3614921⟩,
  ⟨3316867,3614864⟩,
  ⟨3316805,3614808⟩,
  ⟨3316743,3614752⟩,
  ⟨3316681,3614695⟩,
  ⟨3316619,3614639⟩,
  ⟨3316557,3614583⟩,
  ⟨3316495,3614526⟩,
  ⟨3316433,3614470⟩,
  ⟨3316371,3614414⟩,
  ⟨3316309,3614357⟩,
  ⟨3316247,3614301⟩,
  ⟨3316185,3614245⟩,
  ⟨3316123,3614189⟩,
  ⟨3316061,3614132⟩,
  ⟨3315999,3614076⟩,
  ⟨3315937,3614020⟩,
  ⟨3315875,3613964⟩,
  ⟨3315814,3613907⟩
]

theorem screenA102700Block09184_09216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09184 screenA102700Boundary09216 screenA102700Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 9184 screenA102700Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08704_08768 : List CellEndpoint := screenA102700Rows08704_08736++screenA102700Rows08736_08768
theorem screenA102700Block08704_08768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08704 screenA102700Boundary08768 screenA102700Rows08704_08768 :=
  screenA102700Block08704_08736.append screenA102700Block08736_08768

def screenA102700Rows08768_08832 : List CellEndpoint := screenA102700Rows08768_08800++screenA102700Rows08800_08832
theorem screenA102700Block08768_08832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08768 screenA102700Boundary08832 screenA102700Rows08768_08832 :=
  screenA102700Block08768_08800.append screenA102700Block08800_08832

def screenA102700Rows08704_08832 : List CellEndpoint := screenA102700Rows08704_08768++screenA102700Rows08768_08832
theorem screenA102700Block08704_08832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08704 screenA102700Boundary08832 screenA102700Rows08704_08832 :=
  screenA102700Block08704_08768.append screenA102700Block08768_08832

def screenA102700Rows08832_08896 : List CellEndpoint := screenA102700Rows08832_08864++screenA102700Rows08864_08896
theorem screenA102700Block08832_08896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08832 screenA102700Boundary08896 screenA102700Rows08832_08896 :=
  screenA102700Block08832_08864.append screenA102700Block08864_08896

def screenA102700Rows08896_08960 : List CellEndpoint := screenA102700Rows08896_08928++screenA102700Rows08928_08960
theorem screenA102700Block08896_08960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08896 screenA102700Boundary08960 screenA102700Rows08896_08960 :=
  screenA102700Block08896_08928.append screenA102700Block08928_08960

def screenA102700Rows08832_08960 : List CellEndpoint := screenA102700Rows08832_08896++screenA102700Rows08896_08960
theorem screenA102700Block08832_08960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08832 screenA102700Boundary08960 screenA102700Rows08832_08960 :=
  screenA102700Block08832_08896.append screenA102700Block08896_08960

def screenA102700Rows08704_08960 : List CellEndpoint := screenA102700Rows08704_08832++screenA102700Rows08832_08960
theorem screenA102700Block08704_08960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08704 screenA102700Boundary08960 screenA102700Rows08704_08960 :=
  screenA102700Block08704_08832.append screenA102700Block08832_08960

def screenA102700Rows08960_09024 : List CellEndpoint := screenA102700Rows08960_08992++screenA102700Rows08992_09024
theorem screenA102700Block08960_09024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08960 screenA102700Boundary09024 screenA102700Rows08960_09024 :=
  screenA102700Block08960_08992.append screenA102700Block08992_09024

def screenA102700Rows09024_09088 : List CellEndpoint := screenA102700Rows09024_09056++screenA102700Rows09056_09088
theorem screenA102700Block09024_09088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09024 screenA102700Boundary09088 screenA102700Rows09024_09088 :=
  screenA102700Block09024_09056.append screenA102700Block09056_09088

def screenA102700Rows08960_09088 : List CellEndpoint := screenA102700Rows08960_09024++screenA102700Rows09024_09088
theorem screenA102700Block08960_09088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08960 screenA102700Boundary09088 screenA102700Rows08960_09088 :=
  screenA102700Block08960_09024.append screenA102700Block09024_09088

def screenA102700Rows09088_09152 : List CellEndpoint := screenA102700Rows09088_09120++screenA102700Rows09120_09152
theorem screenA102700Block09088_09152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09088 screenA102700Boundary09152 screenA102700Rows09088_09152 :=
  screenA102700Block09088_09120.append screenA102700Block09120_09152

def screenA102700Rows09152_09216 : List CellEndpoint := screenA102700Rows09152_09184++screenA102700Rows09184_09216
theorem screenA102700Block09152_09216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09152 screenA102700Boundary09216 screenA102700Rows09152_09216 :=
  screenA102700Block09152_09184.append screenA102700Block09184_09216

def screenA102700Rows09088_09216 : List CellEndpoint := screenA102700Rows09088_09152++screenA102700Rows09152_09216
theorem screenA102700Block09088_09216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary09088 screenA102700Boundary09216 screenA102700Rows09088_09216 :=
  screenA102700Block09088_09152.append screenA102700Block09152_09216

def screenA102700Rows08960_09216 : List CellEndpoint := screenA102700Rows08960_09088++screenA102700Rows09088_09216
theorem screenA102700Block08960_09216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08960 screenA102700Boundary09216 screenA102700Rows08960_09216 :=
  screenA102700Block08960_09088.append screenA102700Block09088_09216

def screenA102700Rows08704_09216 : List CellEndpoint := screenA102700Rows08704_08960++screenA102700Rows08960_09216
theorem screenA102700Block08704_09216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08704 screenA102700Boundary09216 screenA102700Rows08704_09216 :=
  screenA102700Block08704_08960.append screenA102700Block08960_09216

end V8.RealModel.ScreenGrid
