import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows07168_07200 : List CellEndpoint := [
  ⟨3640159,3914336⟩,
  ⟨3640087,3914269⟩,
  ⟨3640015,3914202⟩,
  ⟨3639943,3914135⟩,
  ⟨3639871,3914067⟩,
  ⟨3639798,3914000⟩,
  ⟨3639726,3913933⟩,
  ⟨3639654,3913865⟩,
  ⟨3639582,3913798⟩,
  ⟨3639510,3913731⟩,
  ⟨3639438,3913664⟩,
  ⟨3639366,3913596⟩,
  ⟨3639294,3913529⟩,
  ⟨3639222,3913462⟩,
  ⟨3639150,3913395⟩,
  ⟨3639078,3913327⟩,
  ⟨3639005,3913260⟩,
  ⟨3638933,3913193⟩,
  ⟨3638861,3913126⟩,
  ⟨3638789,3913059⟩,
  ⟨3638717,3912992⟩,
  ⟨3638645,3912924⟩,
  ⟨3638573,3912857⟩,
  ⟨3638501,3912790⟩,
  ⟨3638429,3912723⟩,
  ⟨3638357,3912656⟩,
  ⟨3638285,3912589⟩,
  ⟨3638214,3912522⟩,
  ⟨3638142,3912454⟩,
  ⟨3638070,3912387⟩,
  ⟨3637998,3912320⟩,
  ⟨3637926,3912253⟩
]

theorem screenA198400Block07168_07200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary07200 screenA198400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7168 screenA198400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07200_07232 : List CellEndpoint := [
  ⟨3637854,3912186⟩,
  ⟨3637782,3912119⟩,
  ⟨3637710,3912052⟩,
  ⟨3637638,3911985⟩,
  ⟨3637566,3911918⟩,
  ⟨3637494,3911851⟩,
  ⟨3637423,3911784⟩,
  ⟨3637351,3911717⟩,
  ⟨3637279,3911650⟩,
  ⟨3637207,3911583⟩,
  ⟨3637135,3911516⟩,
  ⟨3637063,3911449⟩,
  ⟨3636992,3911382⟩,
  ⟨3636920,3911315⟩,
  ⟨3636848,3911248⟩,
  ⟨3636776,3911181⟩,
  ⟨3636704,3911114⟩,
  ⟨3636633,3911047⟩,
  ⟨3636561,3910980⟩,
  ⟨3636489,3910913⟩,
  ⟨3636417,3910847⟩,
  ⟨3636346,3910780⟩,
  ⟨3636274,3910713⟩,
  ⟨3636202,3910646⟩,
  ⟨3636131,3910579⟩,
  ⟨3636059,3910512⟩,
  ⟨3635987,3910445⟩,
  ⟨3635915,3910378⟩,
  ⟨3635844,3910312⟩,
  ⟨3635772,3910245⟩,
  ⟨3635701,3910178⟩,
  ⟨3635629,3910111⟩
]

theorem screenA198400Block07200_07232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07200 screenA198400Boundary07232 screenA198400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7200 screenA198400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07232_07264 : List CellEndpoint := [
  ⟨3635557,3910044⟩,
  ⟨3635486,3909978⟩,
  ⟨3635414,3909911⟩,
  ⟨3635342,3909844⟩,
  ⟨3635271,3909777⟩,
  ⟨3635199,3909710⟩,
  ⟨3635128,3909644⟩,
  ⟨3635056,3909577⟩,
  ⟨3634984,3909510⟩,
  ⟨3634913,3909443⟩,
  ⟨3634841,3909377⟩,
  ⟨3634770,3909310⟩,
  ⟨3634698,3909243⟩,
  ⟨3634627,3909177⟩,
  ⟨3634555,3909110⟩,
  ⟨3634484,3909043⟩,
  ⟨3634412,3908977⟩,
  ⟨3634341,3908910⟩,
  ⟨3634269,3908843⟩,
  ⟨3634198,3908777⟩,
  ⟨3634126,3908710⟩,
  ⟨3634055,3908643⟩,
  ⟨3633983,3908577⟩,
  ⟨3633912,3908510⟩,
  ⟨3633840,3908443⟩,
  ⟨3633769,3908377⟩,
  ⟨3633697,3908310⟩,
  ⟨3633626,3908244⟩,
  ⟨3633555,3908177⟩,
  ⟨3633483,3908111⟩,
  ⟨3633412,3908044⟩,
  ⟨3633340,3907977⟩
]

theorem screenA198400Block07232_07264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07232 screenA198400Boundary07264 screenA198400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7232 screenA198400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07264_07296 : List CellEndpoint := [
  ⟨3633269,3907911⟩,
  ⟨3633198,3907844⟩,
  ⟨3633126,3907778⟩,
  ⟨3633055,3907711⟩,
  ⟨3632984,3907645⟩,
  ⟨3632912,3907578⟩,
  ⟨3632841,3907512⟩,
  ⟨3632770,3907445⟩,
  ⟨3632698,3907379⟩,
  ⟨3632627,3907312⟩,
  ⟨3632556,3907246⟩,
  ⟨3632485,3907179⟩,
  ⟨3632413,3907113⟩,
  ⟨3632342,3907047⟩,
  ⟨3632271,3906980⟩,
  ⟨3632199,3906914⟩,
  ⟨3632128,3906847⟩,
  ⟨3632057,3906781⟩,
  ⟨3631986,3906715⟩,
  ⟨3631915,3906648⟩,
  ⟨3631843,3906582⟩,
  ⟨3631772,3906515⟩,
  ⟨3631701,3906449⟩,
  ⟨3631630,3906383⟩,
  ⟨3631559,3906316⟩,
  ⟨3631487,3906250⟩,
  ⟨3631416,3906184⟩,
  ⟨3631345,3906117⟩,
  ⟨3631274,3906051⟩,
  ⟨3631203,3905985⟩,
  ⟨3631132,3905918⟩,
  ⟨3631061,3905852⟩
]

theorem screenA198400Block07264_07296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07264 screenA198400Boundary07296 screenA198400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7264 screenA198400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07296_07328 : List CellEndpoint := [
  ⟨3630989,3905786⟩,
  ⟨3630918,3905720⟩,
  ⟨3630847,3905653⟩,
  ⟨3630776,3905587⟩,
  ⟨3630705,3905521⟩,
  ⟨3630634,3905455⟩,
  ⟨3630563,3905388⟩,
  ⟨3630492,3905322⟩,
  ⟨3630421,3905256⟩,
  ⟨3630350,3905190⟩,
  ⟨3630279,3905123⟩,
  ⟨3630208,3905057⟩,
  ⟨3630137,3904991⟩,
  ⟨3630066,3904925⟩,
  ⟨3629995,3904859⟩,
  ⟨3629924,3904793⟩,
  ⟨3629853,3904726⟩,
  ⟨3629782,3904660⟩,
  ⟨3629711,3904594⟩,
  ⟨3629640,3904528⟩,
  ⟨3629569,3904462⟩,
  ⟨3629498,3904396⟩,
  ⟨3629427,3904330⟩,
  ⟨3629356,3904264⟩,
  ⟨3629285,3904197⟩,
  ⟨3629214,3904131⟩,
  ⟨3629143,3904065⟩,
  ⟨3629073,3903999⟩,
  ⟨3629002,3903933⟩,
  ⟨3628931,3903867⟩,
  ⟨3628860,3903801⟩,
  ⟨3628789,3903735⟩
]

theorem screenA198400Block07296_07328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07296 screenA198400Boundary07328 screenA198400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7296 screenA198400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07328_07360 : List CellEndpoint := [
  ⟨3628718,3903669⟩,
  ⟨3628647,3903603⟩,
  ⟨3628577,3903537⟩,
  ⟨3628506,3903471⟩,
  ⟨3628435,3903405⟩,
  ⟨3628364,3903339⟩,
  ⟨3628293,3903273⟩,
  ⟨3628223,3903207⟩,
  ⟨3628152,3903141⟩,
  ⟨3628081,3903075⟩,
  ⟨3628010,3903009⟩,
  ⟨3627940,3902943⟩,
  ⟨3627869,3902877⟩,
  ⟨3627798,3902811⟩,
  ⟨3627727,3902745⟩,
  ⟨3627657,3902680⟩,
  ⟨3627586,3902614⟩,
  ⟨3627515,3902548⟩,
  ⟨3627444,3902482⟩,
  ⟨3627374,3902416⟩,
  ⟨3627303,3902350⟩,
  ⟨3627232,3902284⟩,
  ⟨3627162,3902218⟩,
  ⟨3627091,3902153⟩,
  ⟨3627020,3902087⟩,
  ⟨3626950,3902021⟩,
  ⟨3626879,3901955⟩,
  ⟨3626809,3901889⟩,
  ⟨3626738,3901824⟩,
  ⟨3626667,3901758⟩,
  ⟨3626597,3901692⟩,
  ⟨3626526,3901626⟩
]

theorem screenA198400Block07328_07360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07328 screenA198400Boundary07360 screenA198400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7328 screenA198400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07360_07392 : List CellEndpoint := [
  ⟨3626456,3901560⟩,
  ⟨3626385,3901495⟩,
  ⟨3626314,3901429⟩,
  ⟨3626244,3901363⟩,
  ⟨3626173,3901297⟩,
  ⟨3626103,3901232⟩,
  ⟨3626032,3901166⟩,
  ⟨3625962,3901100⟩,
  ⟨3625891,3901035⟩,
  ⟨3625821,3900969⟩,
  ⟨3625750,3900903⟩,
  ⟨3625680,3900837⟩,
  ⟨3625609,3900772⟩,
  ⟨3625539,3900706⟩,
  ⟨3625468,3900640⟩,
  ⟨3625398,3900575⟩,
  ⟨3625327,3900509⟩,
  ⟨3625257,3900443⟩,
  ⟨3625186,3900378⟩,
  ⟨3625116,3900312⟩,
  ⟨3625045,3900247⟩,
  ⟨3624975,3900181⟩,
  ⟨3624905,3900115⟩,
  ⟨3624834,3900050⟩,
  ⟨3624764,3899984⟩,
  ⟨3624693,3899919⟩,
  ⟨3624623,3899853⟩,
  ⟨3624553,3899788⟩,
  ⟨3624482,3899722⟩,
  ⟨3624412,3899656⟩,
  ⟨3624342,3899591⟩,
  ⟨3624271,3899525⟩
]

theorem screenA198400Block07360_07392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07360 screenA198400Boundary07392 screenA198400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7360 screenA198400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07392_07424 : List CellEndpoint := [
  ⟨3624201,3899460⟩,
  ⟨3624131,3899394⟩,
  ⟨3624060,3899329⟩,
  ⟨3623990,3899263⟩,
  ⟨3623920,3899198⟩,
  ⟨3623850,3899132⟩,
  ⟨3623779,3899067⟩,
  ⟨3623709,3899001⟩,
  ⟨3623639,3898936⟩,
  ⟨3623568,3898871⟩,
  ⟨3623498,3898805⟩,
  ⟨3623428,3898740⟩,
  ⟨3623358,3898674⟩,
  ⟨3623288,3898609⟩,
  ⟨3623217,3898543⟩,
  ⟨3623147,3898478⟩,
  ⟨3623077,3898413⟩,
  ⟨3623007,3898347⟩,
  ⟨3622937,3898282⟩,
  ⟨3622866,3898217⟩,
  ⟨3622796,3898151⟩,
  ⟨3622726,3898086⟩,
  ⟨3622656,3898020⟩,
  ⟨3622586,3897955⟩,
  ⟨3622516,3897890⟩,
  ⟨3622445,3897825⟩,
  ⟨3622375,3897759⟩,
  ⟨3622305,3897694⟩,
  ⟨3622235,3897629⟩,
  ⟨3622165,3897563⟩,
  ⟨3622095,3897498⟩,
  ⟨3622025,3897433⟩
]

theorem screenA198400Block07392_07424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07392 screenA198400Boundary07424 screenA198400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7392 screenA198400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07424_07456 : List CellEndpoint := [
  ⟨3621955,3897367⟩,
  ⟨3621885,3897302⟩,
  ⟨3621815,3897237⟩,
  ⟨3621745,3897172⟩,
  ⟨3621675,3897106⟩,
  ⟨3621605,3897041⟩,
  ⟨3621534,3896976⟩,
  ⟨3621464,3896911⟩,
  ⟨3621394,3896846⟩,
  ⟨3621324,3896780⟩,
  ⟨3621254,3896715⟩,
  ⟨3621184,3896650⟩,
  ⟨3621114,3896585⟩,
  ⟨3621045,3896520⟩,
  ⟨3620975,3896455⟩,
  ⟨3620905,3896389⟩,
  ⟨3620835,3896324⟩,
  ⟨3620765,3896259⟩,
  ⟨3620695,3896194⟩,
  ⟨3620625,3896129⟩,
  ⟨3620555,3896064⟩,
  ⟨3620485,3895999⟩,
  ⟨3620415,3895934⟩,
  ⟨3620345,3895868⟩,
  ⟨3620275,3895803⟩,
  ⟨3620205,3895738⟩,
  ⟨3620136,3895673⟩,
  ⟨3620066,3895608⟩,
  ⟨3619996,3895543⟩,
  ⟨3619926,3895478⟩,
  ⟨3619856,3895413⟩,
  ⟨3619786,3895348⟩
]

theorem screenA198400Block07424_07456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07424 screenA198400Boundary07456 screenA198400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7424 screenA198400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07456_07488 : List CellEndpoint := [
  ⟨3619717,3895283⟩,
  ⟨3619647,3895218⟩,
  ⟨3619577,3895153⟩,
  ⟨3619507,3895088⟩,
  ⟨3619437,3895023⟩,
  ⟨3619368,3894958⟩,
  ⟨3619298,3894893⟩,
  ⟨3619228,3894828⟩,
  ⟨3619158,3894763⟩,
  ⟨3619089,3894698⟩,
  ⟨3619019,3894633⟩,
  ⟨3618949,3894568⟩,
  ⟨3618879,3894503⟩,
  ⟨3618810,3894439⟩,
  ⟨3618740,3894374⟩,
  ⟨3618670,3894309⟩,
  ⟨3618601,3894244⟩,
  ⟨3618531,3894179⟩,
  ⟨3618461,3894114⟩,
  ⟨3618392,3894049⟩,
  ⟨3618322,3893984⟩,
  ⟨3618252,3893919⟩,
  ⟨3618183,3893855⟩,
  ⟨3618113,3893790⟩,
  ⟨3618043,3893725⟩,
  ⟨3617974,3893660⟩,
  ⟨3617904,3893595⟩,
  ⟨3617834,3893530⟩,
  ⟨3617765,3893466⟩,
  ⟨3617695,3893401⟩,
  ⟨3617626,3893336⟩,
  ⟨3617556,3893271⟩
]

theorem screenA198400Block07456_07488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07456 screenA198400Boundary07488 screenA198400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7456 screenA198400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07488_07520 : List CellEndpoint := [
  ⟨3617487,3893207⟩,
  ⟨3617417,3893142⟩,
  ⟨3617347,3893077⟩,
  ⟨3617278,3893012⟩,
  ⟨3617208,3892948⟩,
  ⟨3617139,3892883⟩,
  ⟨3617069,3892818⟩,
  ⟨3617000,3892753⟩,
  ⟨3616930,3892689⟩,
  ⟨3616861,3892624⟩,
  ⟨3616791,3892559⟩,
  ⟨3616722,3892495⟩,
  ⟨3616652,3892430⟩,
  ⟨3616583,3892365⟩,
  ⟨3616513,3892301⟩,
  ⟨3616444,3892236⟩,
  ⟨3616375,3892171⟩,
  ⟨3616305,3892107⟩,
  ⟨3616236,3892042⟩,
  ⟨3616166,3891977⟩,
  ⟨3616097,3891913⟩,
  ⟨3616027,3891848⟩,
  ⟨3615958,3891784⟩,
  ⟨3615889,3891719⟩,
  ⟨3615819,3891654⟩,
  ⟨3615750,3891590⟩,
  ⟨3615681,3891525⟩,
  ⟨3615611,3891461⟩,
  ⟨3615542,3891396⟩,
  ⟨3615473,3891332⟩,
  ⟨3615403,3891267⟩,
  ⟨3615334,3891202⟩
]

theorem screenA198400Block07488_07520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07488 screenA198400Boundary07520 screenA198400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7488 screenA198400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07520_07552 : List CellEndpoint := [
  ⟨3615265,3891138⟩,
  ⟨3615195,3891073⟩,
  ⟨3615126,3891009⟩,
  ⟨3615057,3890944⟩,
  ⟨3614987,3890880⟩,
  ⟨3614918,3890815⟩,
  ⟨3614849,3890751⟩,
  ⟨3614780,3890686⟩,
  ⟨3614710,3890622⟩,
  ⟨3614641,3890558⟩,
  ⟨3614572,3890493⟩,
  ⟨3614503,3890429⟩,
  ⟨3614433,3890364⟩,
  ⟨3614364,3890300⟩,
  ⟨3614295,3890235⟩,
  ⟨3614226,3890171⟩,
  ⟨3614156,3890107⟩,
  ⟨3614087,3890042⟩,
  ⟨3614018,3889978⟩,
  ⟨3613949,3889913⟩,
  ⟨3613880,3889849⟩,
  ⟨3613811,3889785⟩,
  ⟨3613741,3889720⟩,
  ⟨3613672,3889656⟩,
  ⟨3613603,3889592⟩,
  ⟨3613534,3889527⟩,
  ⟨3613465,3889463⟩,
  ⟨3613396,3889399⟩,
  ⟨3613327,3889334⟩,
  ⟨3613258,3889270⟩,
  ⟨3613189,3889206⟩,
  ⟨3613119,3889141⟩
]

theorem screenA198400Block07520_07552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07520 screenA198400Boundary07552 screenA198400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7520 screenA198400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07552_07584 : List CellEndpoint := [
  ⟨3613050,3889077⟩,
  ⟨3612981,3889013⟩,
  ⟨3612912,3888949⟩,
  ⟨3612843,3888884⟩,
  ⟨3612774,3888820⟩,
  ⟨3612705,3888756⟩,
  ⟨3612636,3888692⟩,
  ⟨3612567,3888627⟩,
  ⟨3612498,3888563⟩,
  ⟨3612429,3888499⟩,
  ⟨3612360,3888435⟩,
  ⟨3612291,3888370⟩,
  ⟨3612222,3888306⟩,
  ⟨3612153,3888242⟩,
  ⟨3612084,3888178⟩,
  ⟨3612015,3888114⟩,
  ⟨3611946,3888050⟩,
  ⟨3611877,3887985⟩,
  ⟨3611808,3887921⟩,
  ⟨3611739,3887857⟩,
  ⟨3611671,3887793⟩,
  ⟨3611602,3887729⟩,
  ⟨3611533,3887665⟩,
  ⟨3611464,3887601⟩,
  ⟨3611395,3887537⟩,
  ⟨3611326,3887472⟩,
  ⟨3611257,3887408⟩,
  ⟨3611188,3887344⟩,
  ⟨3611120,3887280⟩,
  ⟨3611051,3887216⟩,
  ⟨3610982,3887152⟩,
  ⟨3610913,3887088⟩
]

theorem screenA198400Block07552_07584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07552 screenA198400Boundary07584 screenA198400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7552 screenA198400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07584_07616 : List CellEndpoint := [
  ⟨3610844,3887024⟩,
  ⟨3610775,3886960⟩,
  ⟨3610707,3886896⟩,
  ⟨3610638,3886832⟩,
  ⟨3610569,3886768⟩,
  ⟨3610500,3886704⟩,
  ⟨3610431,3886640⟩,
  ⟨3610363,3886576⟩,
  ⟨3610294,3886512⟩,
  ⟨3610225,3886448⟩,
  ⟨3610156,3886384⟩,
  ⟨3610088,3886320⟩,
  ⟨3610019,3886256⟩,
  ⟨3609950,3886192⟩,
  ⟨3609881,3886128⟩,
  ⟨3609813,3886064⟩,
  ⟨3609744,3886000⟩,
  ⟨3609675,3885936⟩,
  ⟨3609607,3885873⟩,
  ⟨3609538,3885809⟩,
  ⟨3609469,3885745⟩,
  ⟨3609401,3885681⟩,
  ⟨3609332,3885617⟩,
  ⟨3609263,3885553⟩,
  ⟨3609195,3885489⟩,
  ⟨3609126,3885425⟩,
  ⟨3609057,3885362⟩,
  ⟨3608989,3885298⟩,
  ⟨3608920,3885234⟩,
  ⟨3608852,3885170⟩,
  ⟨3608783,3885106⟩,
  ⟨3608714,3885042⟩
]

theorem screenA198400Block07584_07616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07584 screenA198400Boundary07616 screenA198400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7584 screenA198400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07616_07648 : List CellEndpoint := [
  ⟨3608646,3884979⟩,
  ⟨3608577,3884915⟩,
  ⟨3608509,3884851⟩,
  ⟨3608440,3884787⟩,
  ⟨3608372,3884723⟩,
  ⟨3608303,3884660⟩,
  ⟨3608234,3884596⟩,
  ⟨3608166,3884532⟩,
  ⟨3608097,3884468⟩,
  ⟨3608029,3884405⟩,
  ⟨3607960,3884341⟩,
  ⟨3607892,3884277⟩,
  ⟨3607823,3884214⟩,
  ⟨3607755,3884150⟩,
  ⟨3607686,3884086⟩,
  ⟨3607618,3884022⟩,
  ⟨3607549,3883959⟩,
  ⟨3607481,3883895⟩,
  ⟨3607413,3883831⟩,
  ⟨3607344,3883768⟩,
  ⟨3607276,3883704⟩,
  ⟨3607207,3883640⟩,
  ⟨3607139,3883577⟩,
  ⟨3607070,3883513⟩,
  ⟨3607002,3883450⟩,
  ⟨3606934,3883386⟩,
  ⟨3606865,3883322⟩,
  ⟨3606797,3883259⟩,
  ⟨3606728,3883195⟩,
  ⟨3606660,3883132⟩,
  ⟨3606592,3883068⟩,
  ⟨3606523,3883004⟩
]

theorem screenA198400Block07616_07648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07616 screenA198400Boundary07648 screenA198400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7616 screenA198400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07648_07680 : List CellEndpoint := [
  ⟨3606455,3882941⟩,
  ⟨3606387,3882877⟩,
  ⟨3606318,3882814⟩,
  ⟨3606250,3882750⟩,
  ⟨3606182,3882687⟩,
  ⟨3606113,3882623⟩,
  ⟨3606045,3882560⟩,
  ⟨3605977,3882496⟩,
  ⟨3605909,3882433⟩,
  ⟨3605840,3882369⟩,
  ⟨3605772,3882306⟩,
  ⟨3605704,3882242⟩,
  ⟨3605636,3882179⟩,
  ⟨3605567,3882115⟩,
  ⟨3605499,3882052⟩,
  ⟨3605431,3881988⟩,
  ⟨3605363,3881925⟩,
  ⟨3605294,3881861⟩,
  ⟨3605226,3881798⟩,
  ⟨3605158,3881734⟩,
  ⟨3605090,3881671⟩,
  ⟨3605022,3881608⟩,
  ⟨3604953,3881544⟩,
  ⟨3604885,3881481⟩,
  ⟨3604817,3881417⟩,
  ⟨3604749,3881354⟩,
  ⟨3604681,3881291⟩,
  ⟨3604613,3881227⟩,
  ⟨3604544,3881164⟩,
  ⟨3604476,3881101⟩,
  ⟨3604408,3881037⟩,
  ⟨3604340,3880974⟩
]

theorem screenA198400Block07648_07680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07648 screenA198400Boundary07680 screenA198400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 7648 screenA198400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows07168_07232 : List CellEndpoint := screenA198400Rows07168_07200++screenA198400Rows07200_07232
theorem screenA198400Block07168_07232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary07232 screenA198400Rows07168_07232 :=
  screenA198400Block07168_07200.append screenA198400Block07200_07232

def screenA198400Rows07232_07296 : List CellEndpoint := screenA198400Rows07232_07264++screenA198400Rows07264_07296
theorem screenA198400Block07232_07296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07232 screenA198400Boundary07296 screenA198400Rows07232_07296 :=
  screenA198400Block07232_07264.append screenA198400Block07264_07296

def screenA198400Rows07168_07296 : List CellEndpoint := screenA198400Rows07168_07232++screenA198400Rows07232_07296
theorem screenA198400Block07168_07296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary07296 screenA198400Rows07168_07296 :=
  screenA198400Block07168_07232.append screenA198400Block07232_07296

def screenA198400Rows07296_07360 : List CellEndpoint := screenA198400Rows07296_07328++screenA198400Rows07328_07360
theorem screenA198400Block07296_07360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07296 screenA198400Boundary07360 screenA198400Rows07296_07360 :=
  screenA198400Block07296_07328.append screenA198400Block07328_07360

def screenA198400Rows07360_07424 : List CellEndpoint := screenA198400Rows07360_07392++screenA198400Rows07392_07424
theorem screenA198400Block07360_07424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07360 screenA198400Boundary07424 screenA198400Rows07360_07424 :=
  screenA198400Block07360_07392.append screenA198400Block07392_07424

def screenA198400Rows07296_07424 : List CellEndpoint := screenA198400Rows07296_07360++screenA198400Rows07360_07424
theorem screenA198400Block07296_07424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07296 screenA198400Boundary07424 screenA198400Rows07296_07424 :=
  screenA198400Block07296_07360.append screenA198400Block07360_07424

def screenA198400Rows07168_07424 : List CellEndpoint := screenA198400Rows07168_07296++screenA198400Rows07296_07424
theorem screenA198400Block07168_07424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary07424 screenA198400Rows07168_07424 :=
  screenA198400Block07168_07296.append screenA198400Block07296_07424

def screenA198400Rows07424_07488 : List CellEndpoint := screenA198400Rows07424_07456++screenA198400Rows07456_07488
theorem screenA198400Block07424_07488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07424 screenA198400Boundary07488 screenA198400Rows07424_07488 :=
  screenA198400Block07424_07456.append screenA198400Block07456_07488

def screenA198400Rows07488_07552 : List CellEndpoint := screenA198400Rows07488_07520++screenA198400Rows07520_07552
theorem screenA198400Block07488_07552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07488 screenA198400Boundary07552 screenA198400Rows07488_07552 :=
  screenA198400Block07488_07520.append screenA198400Block07520_07552

def screenA198400Rows07424_07552 : List CellEndpoint := screenA198400Rows07424_07488++screenA198400Rows07488_07552
theorem screenA198400Block07424_07552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07424 screenA198400Boundary07552 screenA198400Rows07424_07552 :=
  screenA198400Block07424_07488.append screenA198400Block07488_07552

def screenA198400Rows07552_07616 : List CellEndpoint := screenA198400Rows07552_07584++screenA198400Rows07584_07616
theorem screenA198400Block07552_07616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07552 screenA198400Boundary07616 screenA198400Rows07552_07616 :=
  screenA198400Block07552_07584.append screenA198400Block07584_07616

def screenA198400Rows07616_07680 : List CellEndpoint := screenA198400Rows07616_07648++screenA198400Rows07648_07680
theorem screenA198400Block07616_07680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07616 screenA198400Boundary07680 screenA198400Rows07616_07680 :=
  screenA198400Block07616_07648.append screenA198400Block07648_07680

def screenA198400Rows07552_07680 : List CellEndpoint := screenA198400Rows07552_07616++screenA198400Rows07616_07680
theorem screenA198400Block07552_07680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07552 screenA198400Boundary07680 screenA198400Rows07552_07680 :=
  screenA198400Block07552_07616.append screenA198400Block07616_07680

def screenA198400Rows07424_07680 : List CellEndpoint := screenA198400Rows07424_07552++screenA198400Rows07552_07680
theorem screenA198400Block07424_07680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07424 screenA198400Boundary07680 screenA198400Rows07424_07680 :=
  screenA198400Block07424_07552.append screenA198400Block07552_07680

def screenA198400Rows07168_07680 : List CellEndpoint := screenA198400Rows07168_07424++screenA198400Rows07424_07680
theorem screenA198400Block07168_07680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary07680 screenA198400Rows07168_07680 :=
  screenA198400Block07168_07424.append screenA198400Block07424_07680

end V8.RealModel.ScreenGrid
