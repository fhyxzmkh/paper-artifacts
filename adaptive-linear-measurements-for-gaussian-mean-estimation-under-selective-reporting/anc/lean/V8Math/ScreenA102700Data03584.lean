import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows03584_03616 : List CellEndpoint := [
  ⟨3813601,4076978⟩,
  ⟨3813463,4076848⟩,
  ⟨3813325,4076719⟩,
  ⟨3813188,4076589⟩,
  ⟨3813050,4076459⟩,
  ⟨3812912,4076330⟩,
  ⟨3812775,4076200⟩,
  ⟨3812637,4076070⟩,
  ⟨3812500,4075941⟩,
  ⟨3812362,4075811⟩,
  ⟨3812224,4075682⟩,
  ⟨3812087,4075552⟩,
  ⟨3811950,4075423⟩,
  ⟨3811812,4075293⟩,
  ⟨3811675,4075164⟩,
  ⟨3811537,4075035⟩,
  ⟨3811400,4074905⟩,
  ⟨3811263,4074776⟩,
  ⟨3811126,4074647⟩,
  ⟨3810988,4074518⟩,
  ⟨3810851,4074389⟩,
  ⟨3810714,4074259⟩,
  ⟨3810577,4074130⟩,
  ⟨3810440,4074001⟩,
  ⟨3810303,4073872⟩,
  ⟨3810166,4073743⟩,
  ⟨3810029,4073614⟩,
  ⟨3809892,4073485⟩,
  ⟨3809755,4073356⟩,
  ⟨3809618,4073227⟩,
  ⟨3809482,4073099⟩,
  ⟨3809345,4072970⟩
]

theorem screenA102700Block03584_03616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03584 screenA102700Boundary03616 screenA102700Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3584 screenA102700Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03616_03648 : List CellEndpoint := [
  ⟨3809208,4072841⟩,
  ⟨3809071,4072712⟩,
  ⟨3808935,4072584⟩,
  ⟨3808798,4072455⟩,
  ⟨3808661,4072326⟩,
  ⟨3808525,4072198⟩,
  ⟨3808388,4072069⟩,
  ⟨3808252,4071940⟩,
  ⟨3808115,4071812⟩,
  ⟨3807979,4071683⟩,
  ⟨3807842,4071555⟩,
  ⟨3807706,4071426⟩,
  ⟨3807569,4071298⟩,
  ⟨3807433,4071170⟩,
  ⟨3807297,4071041⟩,
  ⟨3807161,4070913⟩,
  ⟨3807024,4070785⟩,
  ⟨3806888,4070656⟩,
  ⟨3806752,4070528⟩,
  ⟨3806616,4070400⟩,
  ⟨3806480,4070272⟩,
  ⟨3806344,4070144⟩,
  ⟨3806208,4070016⟩,
  ⟨3806072,4069888⟩,
  ⟨3805936,4069760⟩,
  ⟨3805800,4069632⟩,
  ⟨3805664,4069504⟩,
  ⟨3805528,4069376⟩,
  ⟨3805392,4069248⟩,
  ⟨3805256,4069120⟩,
  ⟨3805121,4068992⟩,
  ⟨3804985,4068864⟩
]

theorem screenA102700Block03616_03648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03616 screenA102700Boundary03648 screenA102700Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3616 screenA102700Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03648_03680 : List CellEndpoint := [
  ⟨3804849,4068736⟩,
  ⟨3804713,4068609⟩,
  ⟨3804578,4068481⟩,
  ⟨3804442,4068353⟩,
  ⟨3804307,4068226⟩,
  ⟨3804171,4068098⟩,
  ⟨3804036,4067970⟩,
  ⟨3803900,4067843⟩,
  ⟨3803765,4067715⟩,
  ⟨3803629,4067588⟩,
  ⟨3803494,4067460⟩,
  ⟨3803359,4067333⟩,
  ⟨3803223,4067206⟩,
  ⟨3803088,4067078⟩,
  ⟨3802953,4066951⟩,
  ⟨3802817,4066824⟩,
  ⟨3802682,4066696⟩,
  ⟨3802547,4066569⟩,
  ⟨3802412,4066442⟩,
  ⟨3802277,4066315⟩,
  ⟨3802142,4066188⟩,
  ⟨3802007,4066060⟩,
  ⟨3801872,4065933⟩,
  ⟨3801737,4065806⟩,
  ⟨3801602,4065679⟩,
  ⟨3801467,4065552⟩,
  ⟨3801332,4065425⟩,
  ⟨3801197,4065298⟩,
  ⟨3801063,4065171⟩,
  ⟨3800928,4065045⟩,
  ⟨3800793,4064918⟩,
  ⟨3800659,4064791⟩
]

theorem screenA102700Block03648_03680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03648 screenA102700Boundary03680 screenA102700Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3648 screenA102700Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03680_03712 : List CellEndpoint := [
  ⟨3800524,4064664⟩,
  ⟨3800389,4064537⟩,
  ⟨3800255,4064411⟩,
  ⟨3800120,4064284⟩,
  ⟨3799986,4064157⟩,
  ⟨3799851,4064031⟩,
  ⟨3799717,4063904⟩,
  ⟨3799582,4063778⟩,
  ⟨3799448,4063651⟩,
  ⟨3799313,4063524⟩,
  ⟨3799179,4063398⟩,
  ⟨3799045,4063272⟩,
  ⟨3798910,4063145⟩,
  ⟨3798776,4063019⟩,
  ⟨3798642,4062892⟩,
  ⟨3798508,4062766⟩,
  ⟨3798374,4062640⟩,
  ⟨3798240,4062514⟩,
  ⟨3798105,4062387⟩,
  ⟨3797971,4062261⟩,
  ⟨3797837,4062135⟩,
  ⟨3797703,4062009⟩,
  ⟨3797569,4061883⟩,
  ⟨3797436,4061757⟩,
  ⟨3797302,4061631⟩,
  ⟨3797168,4061505⟩,
  ⟨3797034,4061379⟩,
  ⟨3796900,4061253⟩,
  ⟨3796766,4061127⟩,
  ⟨3796633,4061001⟩,
  ⟨3796499,4060875⟩,
  ⟨3796365,4060749⟩
]

theorem screenA102700Block03680_03712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03680 screenA102700Boundary03712 screenA102700Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3680 screenA102700Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03712_03744 : List CellEndpoint := [
  ⟨3796232,4060623⟩,
  ⟨3796098,4060498⟩,
  ⟨3795964,4060372⟩,
  ⟨3795831,4060246⟩,
  ⟨3795697,4060120⟩,
  ⟨3795564,4059995⟩,
  ⟨3795430,4059869⟩,
  ⟨3795297,4059744⟩,
  ⟨3795164,4059618⟩,
  ⟨3795030,4059493⟩,
  ⟨3794897,4059367⟩,
  ⟨3794764,4059242⟩,
  ⟨3794630,4059116⟩,
  ⟨3794497,4058991⟩,
  ⟨3794364,4058865⟩,
  ⟨3794231,4058740⟩,
  ⟨3794098,4058615⟩,
  ⟨3793965,4058489⟩,
  ⟨3793832,4058364⟩,
  ⟨3793699,4058239⟩,
  ⟨3793566,4058114⟩,
  ⟨3793433,4057989⟩,
  ⟨3793300,4057863⟩,
  ⟨3793167,4057738⟩,
  ⟨3793034,4057613⟩,
  ⟨3792901,4057488⟩,
  ⟨3792768,4057363⟩,
  ⟨3792635,4057238⟩,
  ⟨3792503,4057113⟩,
  ⟨3792370,4056988⟩,
  ⟨3792237,4056863⟩,
  ⟨3792105,4056739⟩
]

theorem screenA102700Block03712_03744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03712 screenA102700Boundary03744 screenA102700Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3712 screenA102700Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03744_03776 : List CellEndpoint := [
  ⟨3791972,4056614⟩,
  ⟨3791839,4056489⟩,
  ⟨3791707,4056364⟩,
  ⟨3791574,4056239⟩,
  ⟨3791442,4056115⟩,
  ⟨3791309,4055990⟩,
  ⟨3791177,4055865⟩,
  ⟨3791044,4055741⟩,
  ⟨3790912,4055616⟩,
  ⟨3790780,4055491⟩,
  ⟨3790647,4055367⟩,
  ⟨3790515,4055242⟩,
  ⟨3790383,4055118⟩,
  ⟨3790251,4054994⟩,
  ⟨3790118,4054869⟩,
  ⟨3789986,4054745⟩,
  ⟨3789854,4054620⟩,
  ⟨3789722,4054496⟩,
  ⟨3789590,4054372⟩,
  ⟨3789458,4054247⟩,
  ⟨3789326,4054123⟩,
  ⟨3789194,4053999⟩,
  ⟨3789062,4053875⟩,
  ⟨3788930,4053751⟩,
  ⟨3788798,4053627⟩,
  ⟨3788666,4053502⟩,
  ⟨3788535,4053378⟩,
  ⟨3788403,4053254⟩,
  ⟨3788271,4053130⟩,
  ⟨3788139,4053006⟩,
  ⟨3788008,4052882⟩,
  ⟨3787876,4052758⟩
]

theorem screenA102700Block03744_03776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03744 screenA102700Boundary03776 screenA102700Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3744 screenA102700Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03776_03808 : List CellEndpoint := [
  ⟨3787744,4052635⟩,
  ⟨3787613,4052511⟩,
  ⟨3787481,4052387⟩,
  ⟨3787350,4052263⟩,
  ⟨3787218,4052139⟩,
  ⟨3787087,4052016⟩,
  ⟨3786955,4051892⟩,
  ⟨3786824,4051768⟩,
  ⟨3786692,4051645⟩,
  ⟨3786561,4051521⟩,
  ⟨3786430,4051397⟩,
  ⟨3786298,4051274⟩,
  ⟨3786167,4051150⟩,
  ⟨3786036,4051027⟩,
  ⟨3785905,4050903⟩,
  ⟨3785773,4050780⟩,
  ⟨3785642,4050656⟩,
  ⟨3785511,4050533⟩,
  ⟨3785380,4050410⟩,
  ⟨3785249,4050286⟩,
  ⟨3785118,4050163⟩,
  ⟨3784987,4050040⟩,
  ⟨3784856,4049916⟩,
  ⟨3784725,4049793⟩,
  ⟨3784594,4049670⟩,
  ⟨3784463,4049547⟩,
  ⟨3784332,4049424⟩,
  ⟨3784202,4049301⟩,
  ⟨3784071,4049178⟩,
  ⟨3783940,4049055⟩,
  ⟨3783809,4048932⟩,
  ⟨3783679,4048809⟩
]

theorem screenA102700Block03776_03808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03776 screenA102700Boundary03808 screenA102700Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3776 screenA102700Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03808_03840 : List CellEndpoint := [
  ⟨3783548,4048686⟩,
  ⟨3783417,4048563⟩,
  ⟨3783287,4048440⟩,
  ⟨3783156,4048317⟩,
  ⟨3783026,4048194⟩,
  ⟨3782895,4048071⟩,
  ⟨3782765,4047948⟩,
  ⟨3782634,4047826⟩,
  ⟨3782504,4047703⟩,
  ⟨3782373,4047580⟩,
  ⟨3782243,4047458⟩,
  ⟨3782113,4047335⟩,
  ⟨3781982,4047212⟩,
  ⟨3781852,4047090⟩,
  ⟨3781722,4046967⟩,
  ⟨3781592,4046845⟩,
  ⟨3781462,4046722⟩,
  ⟨3781331,4046600⟩,
  ⟨3781201,4046477⟩,
  ⟨3781071,4046355⟩,
  ⟨3780941,4046233⟩,
  ⟨3780811,4046110⟩,
  ⟨3780681,4045988⟩,
  ⟨3780551,4045866⟩,
  ⟨3780421,4045743⟩,
  ⟨3780291,4045621⟩,
  ⟨3780161,4045499⟩,
  ⟨3780032,4045377⟩,
  ⟨3779902,4045255⟩,
  ⟨3779772,4045132⟩,
  ⟨3779642,4045010⟩,
  ⟨3779512,4044888⟩
]

theorem screenA102700Block03808_03840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03808 screenA102700Boundary03840 screenA102700Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3808 screenA102700Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03840_03872 : List CellEndpoint := [
  ⟨3779383,4044766⟩,
  ⟨3779253,4044644⟩,
  ⟨3779123,4044522⟩,
  ⟨3778994,4044400⟩,
  ⟨3778864,4044278⟩,
  ⟨3778735,4044156⟩,
  ⟨3778605,4044035⟩,
  ⟨3778476,4043913⟩,
  ⟨3778346,4043791⟩,
  ⟨3778217,4043669⟩,
  ⟨3778087,4043547⟩,
  ⟨3777958,4043426⟩,
  ⟨3777829,4043304⟩,
  ⟨3777699,4043182⟩,
  ⟨3777570,4043061⟩,
  ⟨3777441,4042939⟩,
  ⟨3777312,4042817⟩,
  ⟨3777182,4042696⟩,
  ⟨3777053,4042574⟩,
  ⟨3776924,4042453⟩,
  ⟨3776795,4042331⟩,
  ⟨3776666,4042210⟩,
  ⟨3776537,4042089⟩,
  ⟨3776408,4041967⟩,
  ⟨3776279,4041846⟩,
  ⟨3776150,4041724⟩,
  ⟨3776021,4041603⟩,
  ⟨3775892,4041482⟩,
  ⟨3775763,4041361⟩,
  ⟨3775634,4041239⟩,
  ⟨3775505,4041118⟩,
  ⟨3775377,4040997⟩
]

theorem screenA102700Block03840_03872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03840 screenA102700Boundary03872 screenA102700Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3840 screenA102700Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03872_03904 : List CellEndpoint := [
  ⟨3775248,4040876⟩,
  ⟨3775119,4040755⟩,
  ⟨3774990,4040634⟩,
  ⟨3774862,4040513⟩,
  ⟨3774733,4040392⟩,
  ⟨3774605,4040271⟩,
  ⟨3774476,4040150⟩,
  ⟨3774347,4040029⟩,
  ⟨3774219,4039908⟩,
  ⟨3774090,4039787⟩,
  ⟨3773962,4039666⟩,
  ⟨3773833,4039545⟩,
  ⟨3773705,4039424⟩,
  ⟨3773577,4039304⟩,
  ⟨3773448,4039183⟩,
  ⟨3773320,4039062⟩,
  ⟨3773192,4038942⟩,
  ⟨3773063,4038821⟩,
  ⟨3772935,4038700⟩,
  ⟨3772807,4038580⟩,
  ⟨3772679,4038459⟩,
  ⟨3772551,4038339⟩,
  ⟨3772423,4038218⟩,
  ⟨3772294,4038098⟩,
  ⟨3772166,4037977⟩,
  ⟨3772038,4037857⟩,
  ⟨3771910,4037736⟩,
  ⟨3771782,4037616⟩,
  ⟨3771654,4037495⟩,
  ⟨3771527,4037375⟩,
  ⟨3771399,4037255⟩,
  ⟨3771271,4037135⟩
]

theorem screenA102700Block03872_03904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03872 screenA102700Boundary03904 screenA102700Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3872 screenA102700Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03904_03936 : List CellEndpoint := [
  ⟨3771143,4037014⟩,
  ⟨3771015,4036894⟩,
  ⟨3770887,4036774⟩,
  ⟨3770760,4036654⟩,
  ⟨3770632,4036534⟩,
  ⟨3770504,4036414⟩,
  ⟨3770377,4036293⟩,
  ⟨3770249,4036173⟩,
  ⟨3770121,4036053⟩,
  ⟨3769994,4035933⟩,
  ⟨3769866,4035813⟩,
  ⟨3769739,4035693⟩,
  ⟨3769611,4035574⟩,
  ⟨3769484,4035454⟩,
  ⟨3769356,4035334⟩,
  ⟨3769229,4035214⟩,
  ⟨3769102,4035094⟩,
  ⟨3768974,4034974⟩,
  ⟨3768847,4034855⟩,
  ⟨3768720,4034735⟩,
  ⟨3768592,4034615⟩,
  ⟨3768465,4034496⟩,
  ⟨3768338,4034376⟩,
  ⟨3768211,4034256⟩,
  ⟨3768084,4034137⟩,
  ⟨3767957,4034017⟩,
  ⟨3767830,4033898⟩,
  ⟨3767703,4033778⟩,
  ⟨3767575,4033659⟩,
  ⟨3767448,4033539⟩,
  ⟨3767322,4033420⟩,
  ⟨3767195,4033300⟩
]

theorem screenA102700Block03904_03936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03904 screenA102700Boundary03936 screenA102700Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3904 screenA102700Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03936_03968 : List CellEndpoint := [
  ⟨3767068,4033181⟩,
  ⟨3766941,4033062⟩,
  ⟨3766814,4032942⟩,
  ⟨3766687,4032823⟩,
  ⟨3766560,4032704⟩,
  ⟨3766434,4032585⟩,
  ⟨3766307,4032465⟩,
  ⟨3766180,4032346⟩,
  ⟨3766053,4032227⟩,
  ⟨3765927,4032108⟩,
  ⟨3765800,4031989⟩,
  ⟨3765674,4031870⟩,
  ⟨3765547,4031751⟩,
  ⟨3765420,4031632⟩,
  ⟨3765294,4031513⟩,
  ⟨3765167,4031394⟩,
  ⟨3765041,4031275⟩,
  ⟨3764914,4031156⟩,
  ⟨3764788,4031037⟩,
  ⟨3764662,4030918⟩,
  ⟨3764535,4030799⟩,
  ⟨3764409,4030680⟩,
  ⟨3764283,4030562⟩,
  ⟨3764156,4030443⟩,
  ⟨3764030,4030324⟩,
  ⟨3763904,4030205⟩,
  ⟨3763778,4030087⟩,
  ⟨3763652,4029968⟩,
  ⟨3763526,4029850⟩,
  ⟨3763399,4029731⟩,
  ⟨3763273,4029612⟩,
  ⟨3763147,4029494⟩
]

theorem screenA102700Block03936_03968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03936 screenA102700Boundary03968 screenA102700Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3936 screenA102700Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03968_04000 : List CellEndpoint := [
  ⟨3763021,4029375⟩,
  ⟨3762895,4029257⟩,
  ⟨3762769,4029138⟩,
  ⟨3762643,4029020⟩,
  ⟨3762518,4028902⟩,
  ⟨3762392,4028783⟩,
  ⟨3762266,4028665⟩,
  ⟨3762140,4028547⟩,
  ⟨3762014,4028428⟩,
  ⟨3761889,4028310⟩,
  ⟨3761763,4028192⟩,
  ⟨3761637,4028074⟩,
  ⟨3761511,4027955⟩,
  ⟨3761386,4027837⟩,
  ⟨3761260,4027719⟩,
  ⟨3761135,4027601⟩,
  ⟨3761009,4027483⟩,
  ⟨3760883,4027365⟩,
  ⟨3760758,4027247⟩,
  ⟨3760632,4027129⟩,
  ⟨3760507,4027011⟩,
  ⟨3760382,4026893⟩,
  ⟨3760256,4026775⟩,
  ⟨3760131,4026657⟩,
  ⟨3760005,4026539⟩,
  ⟨3759880,4026421⟩,
  ⟨3759755,4026303⟩,
  ⟨3759630,4026186⟩,
  ⟨3759504,4026068⟩,
  ⟨3759379,4025950⟩,
  ⟨3759254,4025832⟩,
  ⟨3759129,4025715⟩
]

theorem screenA102700Block03968_04000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03968 screenA102700Boundary04000 screenA102700Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3968 screenA102700Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04000_04032 : List CellEndpoint := [
  ⟨3759004,4025597⟩,
  ⟨3758879,4025479⟩,
  ⟨3758753,4025362⟩,
  ⟨3758628,4025244⟩,
  ⟨3758503,4025127⟩,
  ⟨3758378,4025009⟩,
  ⟨3758253,4024892⟩,
  ⟨3758129,4024774⟩,
  ⟨3758004,4024657⟩,
  ⟨3757879,4024539⟩,
  ⟨3757754,4024422⟩,
  ⟨3757629,4024305⟩,
  ⟨3757504,4024187⟩,
  ⟨3757380,4024070⟩,
  ⟨3757255,4023953⟩,
  ⟨3757130,4023835⟩,
  ⟨3757005,4023718⟩,
  ⟨3756881,4023601⟩,
  ⟨3756756,4023484⟩,
  ⟨3756631,4023367⟩,
  ⟨3756507,4023249⟩,
  ⟨3756382,4023132⟩,
  ⟨3756258,4023015⟩,
  ⟨3756133,4022898⟩,
  ⟨3756009,4022781⟩,
  ⟨3755884,4022664⟩,
  ⟨3755760,4022547⟩,
  ⟨3755636,4022430⟩,
  ⟨3755511,4022313⟩,
  ⟨3755387,4022196⟩,
  ⟨3755263,4022080⟩,
  ⟨3755138,4021963⟩
]

theorem screenA102700Block04000_04032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04000 screenA102700Boundary04032 screenA102700Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4000 screenA102700Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04032_04064 : List CellEndpoint := [
  ⟨3755014,4021846⟩,
  ⟨3754890,4021729⟩,
  ⟨3754766,4021612⟩,
  ⟨3754642,4021496⟩,
  ⟨3754517,4021379⟩,
  ⟨3754393,4021262⟩,
  ⟨3754269,4021145⟩,
  ⟨3754145,4021029⟩,
  ⟨3754021,4020912⟩,
  ⟨3753897,4020796⟩,
  ⟨3753773,4020679⟩,
  ⟨3753649,4020562⟩,
  ⟨3753525,4020446⟩,
  ⟨3753401,4020329⟩,
  ⟨3753277,4020213⟩,
  ⟨3753154,4020097⟩,
  ⟨3753030,4019980⟩,
  ⟨3752906,4019864⟩,
  ⟨3752782,4019747⟩,
  ⟨3752658,4019631⟩,
  ⟨3752535,4019515⟩,
  ⟨3752411,4019398⟩,
  ⟨3752287,4019282⟩,
  ⟨3752164,4019166⟩,
  ⟨3752040,4019050⟩,
  ⟨3751917,4018934⟩,
  ⟨3751793,4018817⟩,
  ⟨3751670,4018701⟩,
  ⟨3751546,4018585⟩,
  ⟨3751423,4018469⟩,
  ⟨3751299,4018353⟩,
  ⟨3751176,4018237⟩
]

theorem screenA102700Block04032_04064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04032 screenA102700Boundary04064 screenA102700Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4032 screenA102700Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04064_04096 : List CellEndpoint := [
  ⟨3751052,4018121⟩,
  ⟨3750929,4018005⟩,
  ⟨3750806,4017889⟩,
  ⟨3750682,4017773⟩,
  ⟨3750559,4017657⟩,
  ⟨3750436,4017541⟩,
  ⟨3750313,4017426⟩,
  ⟨3750189,4017310⟩,
  ⟨3750066,4017194⟩,
  ⟨3749943,4017078⟩,
  ⟨3749820,4016962⟩,
  ⟨3749697,4016847⟩,
  ⟨3749574,4016731⟩,
  ⟨3749451,4016615⟩,
  ⟨3749328,4016500⟩,
  ⟨3749205,4016384⟩,
  ⟨3749082,4016269⟩,
  ⟨3748959,4016153⟩,
  ⟨3748836,4016037⟩,
  ⟨3748713,4015922⟩,
  ⟨3748590,4015806⟩,
  ⟨3748467,4015691⟩,
  ⟨3748344,4015575⟩,
  ⟨3748222,4015460⟩,
  ⟨3748099,4015345⟩,
  ⟨3747976,4015229⟩,
  ⟨3747853,4015114⟩,
  ⟨3747731,4014999⟩,
  ⟨3747608,4014883⟩,
  ⟨3747486,4014768⟩,
  ⟨3747363,4014653⟩,
  ⟨3747240,4014538⟩
]

theorem screenA102700Block04064_04096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04064 screenA102700Boundary04096 screenA102700Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4064 screenA102700Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03584_03648 : List CellEndpoint := screenA102700Rows03584_03616++screenA102700Rows03616_03648
theorem screenA102700Block03584_03648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03584 screenA102700Boundary03648 screenA102700Rows03584_03648 :=
  screenA102700Block03584_03616.append screenA102700Block03616_03648

def screenA102700Rows03648_03712 : List CellEndpoint := screenA102700Rows03648_03680++screenA102700Rows03680_03712
theorem screenA102700Block03648_03712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03648 screenA102700Boundary03712 screenA102700Rows03648_03712 :=
  screenA102700Block03648_03680.append screenA102700Block03680_03712

def screenA102700Rows03584_03712 : List CellEndpoint := screenA102700Rows03584_03648++screenA102700Rows03648_03712
theorem screenA102700Block03584_03712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03584 screenA102700Boundary03712 screenA102700Rows03584_03712 :=
  screenA102700Block03584_03648.append screenA102700Block03648_03712

def screenA102700Rows03712_03776 : List CellEndpoint := screenA102700Rows03712_03744++screenA102700Rows03744_03776
theorem screenA102700Block03712_03776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03712 screenA102700Boundary03776 screenA102700Rows03712_03776 :=
  screenA102700Block03712_03744.append screenA102700Block03744_03776

def screenA102700Rows03776_03840 : List CellEndpoint := screenA102700Rows03776_03808++screenA102700Rows03808_03840
theorem screenA102700Block03776_03840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03776 screenA102700Boundary03840 screenA102700Rows03776_03840 :=
  screenA102700Block03776_03808.append screenA102700Block03808_03840

def screenA102700Rows03712_03840 : List CellEndpoint := screenA102700Rows03712_03776++screenA102700Rows03776_03840
theorem screenA102700Block03712_03840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03712 screenA102700Boundary03840 screenA102700Rows03712_03840 :=
  screenA102700Block03712_03776.append screenA102700Block03776_03840

def screenA102700Rows03584_03840 : List CellEndpoint := screenA102700Rows03584_03712++screenA102700Rows03712_03840
theorem screenA102700Block03584_03840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03584 screenA102700Boundary03840 screenA102700Rows03584_03840 :=
  screenA102700Block03584_03712.append screenA102700Block03712_03840

def screenA102700Rows03840_03904 : List CellEndpoint := screenA102700Rows03840_03872++screenA102700Rows03872_03904
theorem screenA102700Block03840_03904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03840 screenA102700Boundary03904 screenA102700Rows03840_03904 :=
  screenA102700Block03840_03872.append screenA102700Block03872_03904

def screenA102700Rows03904_03968 : List CellEndpoint := screenA102700Rows03904_03936++screenA102700Rows03936_03968
theorem screenA102700Block03904_03968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03904 screenA102700Boundary03968 screenA102700Rows03904_03968 :=
  screenA102700Block03904_03936.append screenA102700Block03936_03968

def screenA102700Rows03840_03968 : List CellEndpoint := screenA102700Rows03840_03904++screenA102700Rows03904_03968
theorem screenA102700Block03840_03968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03840 screenA102700Boundary03968 screenA102700Rows03840_03968 :=
  screenA102700Block03840_03904.append screenA102700Block03904_03968

def screenA102700Rows03968_04032 : List CellEndpoint := screenA102700Rows03968_04000++screenA102700Rows04000_04032
theorem screenA102700Block03968_04032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03968 screenA102700Boundary04032 screenA102700Rows03968_04032 :=
  screenA102700Block03968_04000.append screenA102700Block04000_04032

def screenA102700Rows04032_04096 : List CellEndpoint := screenA102700Rows04032_04064++screenA102700Rows04064_04096
theorem screenA102700Block04032_04096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04032 screenA102700Boundary04096 screenA102700Rows04032_04096 :=
  screenA102700Block04032_04064.append screenA102700Block04064_04096

def screenA102700Rows03968_04096 : List CellEndpoint := screenA102700Rows03968_04032++screenA102700Rows04032_04096
theorem screenA102700Block03968_04096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03968 screenA102700Boundary04096 screenA102700Rows03968_04096 :=
  screenA102700Block03968_04032.append screenA102700Block04032_04096

def screenA102700Rows03840_04096 : List CellEndpoint := screenA102700Rows03840_03968++screenA102700Rows03968_04096
theorem screenA102700Block03840_04096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03840 screenA102700Boundary04096 screenA102700Rows03840_04096 :=
  screenA102700Block03840_03968.append screenA102700Block03968_04096

def screenA102700Rows03584_04096 : List CellEndpoint := screenA102700Rows03584_03840++screenA102700Rows03840_04096
theorem screenA102700Block03584_04096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03584 screenA102700Boundary04096 screenA102700Rows03584_04096 :=
  screenA102700Block03584_03840.append screenA102700Block03840_04096

end V8.RealModel.ScreenGrid
