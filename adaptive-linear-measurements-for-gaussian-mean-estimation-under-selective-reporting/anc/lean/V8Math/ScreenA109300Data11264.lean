import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows11264_11296 : List CellEndpoint := [
  ⟨3217580,3525401⟩,
  ⟨3217527,3525354⟩,
  ⟨3217474,3525307⟩,
  ⟨3217422,3525260⟩,
  ⟨3217369,3525213⟩,
  ⟨3217316,3525166⟩,
  ⟨3217264,3525119⟩,
  ⟨3217211,3525072⟩,
  ⟨3217158,3525025⟩,
  ⟨3217106,3524978⟩,
  ⟨3217053,3524931⟩,
  ⟨3217001,3524884⟩,
  ⟨3216948,3524837⟩,
  ⟨3216895,3524790⟩,
  ⟨3216843,3524743⟩,
  ⟨3216790,3524696⟩,
  ⟨3216737,3524649⟩,
  ⟨3216685,3524602⟩,
  ⟨3216632,3524555⟩,
  ⟨3216580,3524508⟩,
  ⟨3216527,3524461⟩,
  ⟨3216474,3524414⟩,
  ⟨3216422,3524367⟩,
  ⟨3216369,3524320⟩,
  ⟨3216317,3524273⟩,
  ⟨3216264,3524226⟩,
  ⟨3216211,3524179⟩,
  ⟨3216159,3524132⟩,
  ⟨3216106,3524085⟩,
  ⟨3216054,3524038⟩,
  ⟨3216001,3523991⟩,
  ⟨3215948,3523944⟩
]

theorem screenA109300Block11264_11296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary11296 screenA109300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11264 screenA109300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11296_11328 : List CellEndpoint := [
  ⟨3215896,3523898⟩,
  ⟨3215843,3523851⟩,
  ⟨3215791,3523804⟩,
  ⟨3215738,3523757⟩,
  ⟨3215686,3523710⟩,
  ⟨3215633,3523663⟩,
  ⟨3215581,3523616⟩,
  ⟨3215528,3523569⟩,
  ⟨3215475,3523522⟩,
  ⟨3215423,3523475⟩,
  ⟨3215370,3523429⟩,
  ⟨3215318,3523382⟩,
  ⟨3215265,3523335⟩,
  ⟨3215213,3523288⟩,
  ⟨3215160,3523241⟩,
  ⟨3215108,3523194⟩,
  ⟨3215055,3523147⟩,
  ⟨3215003,3523101⟩,
  ⟨3214950,3523054⟩,
  ⟨3214898,3523007⟩,
  ⟨3214845,3522960⟩,
  ⟨3214793,3522913⟩,
  ⟨3214740,3522866⟩,
  ⟨3214688,3522819⟩,
  ⟨3214635,3522773⟩,
  ⟨3214583,3522726⟩,
  ⟨3214530,3522679⟩,
  ⟨3214478,3522632⟩,
  ⟨3214425,3522585⟩,
  ⟨3214373,3522539⟩,
  ⟨3214320,3522492⟩,
  ⟨3214268,3522445⟩
]

theorem screenA109300Block11296_11328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11296 screenA109300Boundary11328 screenA109300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11296 screenA109300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11328_11360 : List CellEndpoint := [
  ⟨3214216,3522398⟩,
  ⟨3214163,3522351⟩,
  ⟨3214111,3522305⟩,
  ⟨3214058,3522258⟩,
  ⟨3214006,3522211⟩,
  ⟨3213953,3522164⟩,
  ⟨3213901,3522117⟩,
  ⟨3213849,3522071⟩,
  ⟨3213796,3522024⟩,
  ⟨3213744,3521977⟩,
  ⟨3213691,3521930⟩,
  ⟨3213639,3521884⟩,
  ⟨3213586,3521837⟩,
  ⟨3213534,3521790⟩,
  ⟨3213482,3521743⟩,
  ⟨3213429,3521697⟩,
  ⟨3213377,3521650⟩,
  ⟨3213324,3521603⟩,
  ⟨3213272,3521556⟩,
  ⟨3213220,3521510⟩,
  ⟨3213167,3521463⟩,
  ⟨3213115,3521416⟩,
  ⟨3213063,3521369⟩,
  ⟨3213010,3521323⟩,
  ⟨3212958,3521276⟩,
  ⟨3212905,3521229⟩,
  ⟨3212853,3521183⟩,
  ⟨3212801,3521136⟩,
  ⟨3212748,3521089⟩,
  ⟨3212696,3521042⟩,
  ⟨3212644,3520996⟩,
  ⟨3212591,3520949⟩
]

theorem screenA109300Block11328_11360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11328 screenA109300Boundary11360 screenA109300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11328 screenA109300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11360_11392 : List CellEndpoint := [
  ⟨3212539,3520902⟩,
  ⟨3212487,3520856⟩,
  ⟨3212434,3520809⟩,
  ⟨3212382,3520762⟩,
  ⟨3212330,3520716⟩,
  ⟨3212277,3520669⟩,
  ⟨3212225,3520622⟩,
  ⟨3212173,3520576⟩,
  ⟨3212120,3520529⟩,
  ⟨3212068,3520482⟩,
  ⟨3212016,3520436⟩,
  ⟨3211964,3520389⟩,
  ⟨3211911,3520342⟩,
  ⟨3211859,3520296⟩,
  ⟨3211807,3520249⟩,
  ⟨3211754,3520202⟩,
  ⟨3211702,3520156⟩,
  ⟨3211650,3520109⟩,
  ⟨3211598,3520063⟩,
  ⟨3211545,3520016⟩,
  ⟨3211493,3519969⟩,
  ⟨3211441,3519923⟩,
  ⟨3211389,3519876⟩,
  ⟨3211336,3519830⟩,
  ⟨3211284,3519783⟩,
  ⟨3211232,3519736⟩,
  ⟨3211179,3519690⟩,
  ⟨3211127,3519643⟩,
  ⟨3211075,3519597⟩,
  ⟨3211023,3519550⟩,
  ⟨3210970,3519503⟩,
  ⟨3210918,3519457⟩
]

theorem screenA109300Block11360_11392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11360 screenA109300Boundary11392 screenA109300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11360 screenA109300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11392_11424 : List CellEndpoint := [
  ⟨3210866,3519410⟩,
  ⟨3210814,3519364⟩,
  ⟨3210762,3519317⟩,
  ⟨3210709,3519271⟩,
  ⟨3210657,3519224⟩,
  ⟨3210605,3519177⟩,
  ⟨3210553,3519131⟩,
  ⟨3210500,3519084⟩,
  ⟨3210448,3519038⟩,
  ⟨3210396,3518991⟩,
  ⟨3210344,3518945⟩,
  ⟨3210292,3518898⟩,
  ⟨3210239,3518852⟩,
  ⟨3210187,3518805⟩,
  ⟨3210135,3518759⟩,
  ⟨3210083,3518712⟩,
  ⟨3210031,3518666⟩,
  ⟨3209978,3518619⟩,
  ⟨3209926,3518573⟩,
  ⟨3209874,3518526⟩,
  ⟨3209822,3518480⟩,
  ⟨3209770,3518433⟩,
  ⟨3209718,3518387⟩,
  ⟨3209665,3518340⟩,
  ⟨3209613,3518294⟩,
  ⟨3209561,3518247⟩,
  ⟨3209509,3518201⟩,
  ⟨3209457,3518154⟩,
  ⟨3209405,3518108⟩,
  ⟨3209353,3518061⟩,
  ⟨3209300,3518015⟩,
  ⟨3209248,3517968⟩
]

theorem screenA109300Block11392_11424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11392 screenA109300Boundary11424 screenA109300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11392 screenA109300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11424_11456 : List CellEndpoint := [
  ⟨3209196,3517922⟩,
  ⟨3209144,3517875⟩,
  ⟨3209092,3517829⟩,
  ⟨3209040,3517782⟩,
  ⟨3208988,3517736⟩,
  ⟨3208936,3517689⟩,
  ⟨3208883,3517643⟩,
  ⟨3208831,3517597⟩,
  ⟨3208779,3517550⟩,
  ⟨3208727,3517504⟩,
  ⟨3208675,3517457⟩,
  ⟨3208623,3517411⟩,
  ⟨3208571,3517364⟩,
  ⟨3208519,3517318⟩,
  ⟨3208467,3517272⟩,
  ⟨3208415,3517225⟩,
  ⟨3208363,3517179⟩,
  ⟨3208311,3517132⟩,
  ⟨3208259,3517086⟩,
  ⟨3208206,3517040⟩,
  ⟨3208154,3516993⟩,
  ⟨3208102,3516947⟩,
  ⟨3208050,3516901⟩,
  ⟨3207998,3516854⟩,
  ⟨3207946,3516808⟩,
  ⟨3207894,3516761⟩,
  ⟨3207842,3516715⟩,
  ⟨3207790,3516669⟩,
  ⟨3207738,3516622⟩,
  ⟨3207686,3516576⟩,
  ⟨3207634,3516530⟩,
  ⟨3207582,3516483⟩
]

theorem screenA109300Block11424_11456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11424 screenA109300Boundary11456 screenA109300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11424 screenA109300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11456_11488 : List CellEndpoint := [
  ⟨3207530,3516437⟩,
  ⟨3207478,3516391⟩,
  ⟨3207426,3516344⟩,
  ⟨3207374,3516298⟩,
  ⟨3207322,3516252⟩,
  ⟨3207270,3516205⟩,
  ⟨3207218,3516159⟩,
  ⟨3207166,3516113⟩,
  ⟨3207114,3516066⟩,
  ⟨3207062,3516020⟩,
  ⟨3207010,3515974⟩,
  ⟨3206958,3515927⟩,
  ⟨3206906,3515881⟩,
  ⟨3206854,3515835⟩,
  ⟨3206802,3515788⟩,
  ⟨3206750,3515742⟩,
  ⟨3206698,3515696⟩,
  ⟨3206646,3515649⟩,
  ⟨3206594,3515603⟩,
  ⟨3206543,3515557⟩,
  ⟨3206491,3515511⟩,
  ⟨3206439,3515464⟩,
  ⟨3206387,3515418⟩,
  ⟨3206335,3515372⟩,
  ⟨3206283,3515326⟩,
  ⟨3206231,3515279⟩,
  ⟨3206179,3515233⟩,
  ⟨3206127,3515187⟩,
  ⟨3206075,3515141⟩,
  ⟨3206023,3515094⟩,
  ⟨3205971,3515048⟩,
  ⟨3205919,3515002⟩
]

theorem screenA109300Block11456_11488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11456 screenA109300Boundary11488 screenA109300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11456 screenA109300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11488_11520 : List CellEndpoint := [
  ⟨3205868,3514956⟩,
  ⟨3205816,3514909⟩,
  ⟨3205764,3514863⟩,
  ⟨3205712,3514817⟩,
  ⟨3205660,3514771⟩,
  ⟨3205608,3514724⟩,
  ⟨3205556,3514678⟩,
  ⟨3205504,3514632⟩,
  ⟨3205452,3514586⟩,
  ⟨3205401,3514540⟩,
  ⟨3205349,3514493⟩,
  ⟨3205297,3514447⟩,
  ⟨3205245,3514401⟩,
  ⟨3205193,3514355⟩,
  ⟨3205141,3514309⟩,
  ⟨3205089,3514262⟩,
  ⟨3205038,3514216⟩,
  ⟨3204986,3514170⟩,
  ⟨3204934,3514124⟩,
  ⟨3204882,3514078⟩,
  ⟨3204830,3514032⟩,
  ⟨3204778,3513985⟩,
  ⟨3204727,3513939⟩,
  ⟨3204675,3513893⟩,
  ⟨3204623,3513847⟩,
  ⟨3204571,3513801⟩,
  ⟨3204519,3513755⟩,
  ⟨3204467,3513709⟩,
  ⟨3204416,3513662⟩,
  ⟨3204364,3513616⟩,
  ⟨3204312,3513570⟩,
  ⟨3204260,3513524⟩
]

theorem screenA109300Block11488_11520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11488 screenA109300Boundary11520 screenA109300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11488 screenA109300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11520_11552 : List CellEndpoint := [
  ⟨3204208,3513478⟩,
  ⟨3204157,3513432⟩,
  ⟨3204105,3513386⟩,
  ⟨3204053,3513340⟩,
  ⟨3204001,3513293⟩,
  ⟨3203949,3513247⟩,
  ⟨3203898,3513201⟩,
  ⟨3203846,3513155⟩,
  ⟨3203794,3513109⟩,
  ⟨3203742,3513063⟩,
  ⟨3203691,3513017⟩,
  ⟨3203639,3512971⟩,
  ⟨3203587,3512925⟩,
  ⟨3203535,3512879⟩,
  ⟨3203484,3512832⟩,
  ⟨3203432,3512786⟩,
  ⟨3203380,3512740⟩,
  ⟨3203328,3512694⟩,
  ⟨3203277,3512648⟩,
  ⟨3203225,3512602⟩,
  ⟨3203173,3512556⟩,
  ⟨3203121,3512510⟩,
  ⟨3203070,3512464⟩,
  ⟨3203018,3512418⟩,
  ⟨3202966,3512372⟩,
  ⟨3202914,3512326⟩,
  ⟨3202863,3512280⟩,
  ⟨3202811,3512234⟩,
  ⟨3202759,3512188⟩,
  ⟨3202708,3512142⟩,
  ⟨3202656,3512096⟩,
  ⟨3202604,3512050⟩
]

theorem screenA109300Block11520_11552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11520 screenA109300Boundary11552 screenA109300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11520 screenA109300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11552_11584 : List CellEndpoint := [
  ⟨3202553,3512004⟩,
  ⟨3202501,3511958⟩,
  ⟨3202449,3511912⟩,
  ⟨3202398,3511866⟩,
  ⟨3202346,3511820⟩,
  ⟨3202294,3511774⟩,
  ⟨3202243,3511728⟩,
  ⟨3202191,3511682⟩,
  ⟨3202139,3511636⟩,
  ⟨3202088,3511590⟩,
  ⟨3202036,3511544⟩,
  ⟨3201984,3511498⟩,
  ⟨3201933,3511452⟩,
  ⟨3201881,3511406⟩,
  ⟨3201829,3511360⟩,
  ⟨3201778,3511314⟩,
  ⟨3201726,3511268⟩,
  ⟨3201674,3511222⟩,
  ⟨3201623,3511176⟩,
  ⟨3201571,3511130⟩,
  ⟨3201520,3511084⟩,
  ⟨3201468,3511038⟩,
  ⟨3201416,3510992⟩,
  ⟨3201365,3510946⟩,
  ⟨3201313,3510900⟩,
  ⟨3201261,3510854⟩,
  ⟨3201210,3510809⟩,
  ⟨3201158,3510763⟩,
  ⟨3201107,3510717⟩,
  ⟨3201055,3510671⟩,
  ⟨3201003,3510625⟩,
  ⟨3200952,3510579⟩
]

theorem screenA109300Block11552_11584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11552 screenA109300Boundary11584 screenA109300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11552 screenA109300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11584_11616 : List CellEndpoint := [
  ⟨3200900,3510533⟩,
  ⟨3200849,3510487⟩,
  ⟨3200797,3510441⟩,
  ⟨3200746,3510395⟩,
  ⟨3200694,3510350⟩,
  ⟨3200642,3510304⟩,
  ⟨3200591,3510258⟩,
  ⟨3200539,3510212⟩,
  ⟨3200488,3510166⟩,
  ⟨3200436,3510120⟩,
  ⟨3200385,3510074⟩,
  ⟨3200333,3510028⟩,
  ⟨3200282,3509983⟩,
  ⟨3200230,3509937⟩,
  ⟨3200178,3509891⟩,
  ⟨3200127,3509845⟩,
  ⟨3200075,3509799⟩,
  ⟨3200024,3509753⟩,
  ⟨3199972,3509707⟩,
  ⟨3199921,3509662⟩,
  ⟨3199869,3509616⟩,
  ⟨3199818,3509570⟩,
  ⟨3199766,3509524⟩,
  ⟨3199715,3509478⟩,
  ⟨3199663,3509432⟩,
  ⟨3199612,3509387⟩,
  ⟨3199560,3509341⟩,
  ⟨3199509,3509295⟩,
  ⟨3199457,3509249⟩,
  ⟨3199406,3509203⟩,
  ⟨3199354,3509158⟩,
  ⟨3199303,3509112⟩
]

theorem screenA109300Block11584_11616 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11584 screenA109300Boundary11616 screenA109300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11584 screenA109300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11616_11648 : List CellEndpoint := [
  ⟨3199251,3509066⟩,
  ⟨3199200,3509020⟩,
  ⟨3199148,3508974⟩,
  ⟨3199097,3508929⟩,
  ⟨3199045,3508883⟩,
  ⟨3198994,3508837⟩,
  ⟨3198943,3508791⟩,
  ⟨3198891,3508746⟩,
  ⟨3198840,3508700⟩,
  ⟨3198788,3508654⟩,
  ⟨3198737,3508608⟩,
  ⟨3198685,3508562⟩,
  ⟨3198634,3508517⟩,
  ⟨3198582,3508471⟩,
  ⟨3198531,3508425⟩,
  ⟨3198480,3508379⟩,
  ⟨3198428,3508334⟩,
  ⟨3198377,3508288⟩,
  ⟨3198325,3508242⟩,
  ⟨3198274,3508197⟩,
  ⟨3198223,3508151⟩,
  ⟨3198171,3508105⟩,
  ⟨3198120,3508059⟩,
  ⟨3198068,3508014⟩,
  ⟨3198017,3507968⟩,
  ⟨3197966,3507922⟩,
  ⟨3197914,3507877⟩,
  ⟨3197863,3507831⟩,
  ⟨3197811,3507785⟩,
  ⟨3197760,3507739⟩,
  ⟨3197709,3507694⟩,
  ⟨3197657,3507648⟩
]

theorem screenA109300Block11616_11648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11616 screenA109300Boundary11648 screenA109300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11616 screenA109300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11648_11680 : List CellEndpoint := [
  ⟨3197606,3507602⟩,
  ⟨3197555,3507557⟩,
  ⟨3197503,3507511⟩,
  ⟨3197452,3507465⟩,
  ⟨3197400,3507420⟩,
  ⟨3197349,3507374⟩,
  ⟨3197298,3507328⟩,
  ⟨3197246,3507283⟩,
  ⟨3197195,3507237⟩,
  ⟨3197144,3507191⟩,
  ⟨3197092,3507146⟩,
  ⟨3197041,3507100⟩,
  ⟨3196990,3507054⟩,
  ⟨3196938,3507009⟩,
  ⟨3196887,3506963⟩,
  ⟨3196836,3506918⟩,
  ⟨3196784,3506872⟩,
  ⟨3196733,3506826⟩,
  ⟨3196682,3506781⟩,
  ⟨3196630,3506735⟩,
  ⟨3196579,3506689⟩,
  ⟨3196528,3506644⟩,
  ⟨3196477,3506598⟩,
  ⟨3196425,3506553⟩,
  ⟨3196374,3506507⟩,
  ⟨3196323,3506461⟩,
  ⟨3196271,3506416⟩,
  ⟨3196220,3506370⟩,
  ⟨3196169,3506325⟩,
  ⟨3196118,3506279⟩,
  ⟨3196066,3506233⟩,
  ⟨3196015,3506188⟩
]

theorem screenA109300Block11648_11680 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11648 screenA109300Boundary11680 screenA109300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11648 screenA109300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11680_11712 : List CellEndpoint := [
  ⟨3195964,3506142⟩,
  ⟨3195912,3506097⟩,
  ⟨3195861,3506051⟩,
  ⟨3195810,3506006⟩,
  ⟨3195759,3505960⟩,
  ⟨3195707,3505914⟩,
  ⟨3195656,3505869⟩,
  ⟨3195605,3505823⟩,
  ⟨3195554,3505778⟩,
  ⟨3195503,3505732⟩,
  ⟨3195451,3505687⟩,
  ⟨3195400,3505641⟩,
  ⟨3195349,3505596⟩,
  ⟨3195298,3505550⟩,
  ⟨3195246,3505505⟩,
  ⟨3195195,3505459⟩,
  ⟨3195144,3505413⟩,
  ⟨3195093,3505368⟩,
  ⟨3195042,3505322⟩,
  ⟨3194990,3505277⟩,
  ⟨3194939,3505231⟩,
  ⟨3194888,3505186⟩,
  ⟨3194837,3505140⟩,
  ⟨3194786,3505095⟩,
  ⟨3194734,3505049⟩,
  ⟨3194683,3505004⟩,
  ⟨3194632,3504958⟩,
  ⟨3194581,3504913⟩,
  ⟨3194530,3504867⟩,
  ⟨3194478,3504822⟩,
  ⟨3194427,3504777⟩,
  ⟨3194376,3504731⟩
]

theorem screenA109300Block11680_11712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11680 screenA109300Boundary11712 screenA109300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11680 screenA109300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11712_11744 : List CellEndpoint := [
  ⟨3194325,3504686⟩,
  ⟨3194274,3504640⟩,
  ⟨3194223,3504595⟩,
  ⟨3194171,3504549⟩,
  ⟨3194120,3504504⟩,
  ⟨3194069,3504458⟩,
  ⟨3194018,3504413⟩,
  ⟨3193967,3504367⟩,
  ⟨3193916,3504322⟩,
  ⟨3193865,3504277⟩,
  ⟨3193814,3504231⟩,
  ⟨3193762,3504186⟩,
  ⟨3193711,3504140⟩,
  ⟨3193660,3504095⟩,
  ⟨3193609,3504049⟩,
  ⟨3193558,3504004⟩,
  ⟨3193507,3503959⟩,
  ⟨3193456,3503913⟩,
  ⟨3193405,3503868⟩,
  ⟨3193353,3503822⟩,
  ⟨3193302,3503777⟩,
  ⟨3193251,3503732⟩,
  ⟨3193200,3503686⟩,
  ⟨3193149,3503641⟩,
  ⟨3193098,3503595⟩,
  ⟨3193047,3503550⟩,
  ⟨3192996,3503505⟩,
  ⟨3192945,3503459⟩,
  ⟨3192894,3503414⟩,
  ⟨3192843,3503368⟩,
  ⟨3192792,3503323⟩,
  ⟨3192741,3503278⟩
]

theorem screenA109300Block11712_11744 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11712 screenA109300Boundary11744 screenA109300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11712 screenA109300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11744_11776 : List CellEndpoint := [
  ⟨3192689,3503232⟩,
  ⟨3192638,3503187⟩,
  ⟨3192587,3503142⟩,
  ⟨3192536,3503096⟩,
  ⟨3192485,3503051⟩,
  ⟨3192434,3503006⟩,
  ⟨3192383,3502960⟩,
  ⟨3192332,3502915⟩,
  ⟨3192281,3502870⟩,
  ⟨3192230,3502824⟩,
  ⟨3192179,3502779⟩,
  ⟨3192128,3502734⟩,
  ⟨3192077,3502688⟩,
  ⟨3192026,3502643⟩,
  ⟨3191975,3502598⟩,
  ⟨3191924,3502552⟩,
  ⟨3191873,3502507⟩,
  ⟨3191822,3502462⟩,
  ⟨3191771,3502416⟩,
  ⟨3191720,3502371⟩,
  ⟨3191669,3502326⟩,
  ⟨3191618,3502281⟩,
  ⟨3191567,3502235⟩,
  ⟨3191516,3502190⟩,
  ⟨3191465,3502145⟩,
  ⟨3191414,3502099⟩,
  ⟨3191363,3502054⟩,
  ⟨3191312,3502009⟩,
  ⟨3191261,3501964⟩,
  ⟨3191210,3501918⟩,
  ⟨3191159,3501873⟩,
  ⟨3191108,3501828⟩
]

theorem screenA109300Block11744_11776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11744 screenA109300Boundary11776 screenA109300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11744 screenA109300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11264_11328 : List CellEndpoint := screenA109300Rows11264_11296++screenA109300Rows11296_11328
theorem screenA109300Block11264_11328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary11328 screenA109300Rows11264_11328 :=
  screenA109300Block11264_11296.append screenA109300Block11296_11328

def screenA109300Rows11328_11392 : List CellEndpoint := screenA109300Rows11328_11360++screenA109300Rows11360_11392
theorem screenA109300Block11328_11392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11328 screenA109300Boundary11392 screenA109300Rows11328_11392 :=
  screenA109300Block11328_11360.append screenA109300Block11360_11392

def screenA109300Rows11264_11392 : List CellEndpoint := screenA109300Rows11264_11328++screenA109300Rows11328_11392
theorem screenA109300Block11264_11392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary11392 screenA109300Rows11264_11392 :=
  screenA109300Block11264_11328.append screenA109300Block11328_11392

def screenA109300Rows11392_11456 : List CellEndpoint := screenA109300Rows11392_11424++screenA109300Rows11424_11456
theorem screenA109300Block11392_11456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11392 screenA109300Boundary11456 screenA109300Rows11392_11456 :=
  screenA109300Block11392_11424.append screenA109300Block11424_11456

def screenA109300Rows11456_11520 : List CellEndpoint := screenA109300Rows11456_11488++screenA109300Rows11488_11520
theorem screenA109300Block11456_11520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11456 screenA109300Boundary11520 screenA109300Rows11456_11520 :=
  screenA109300Block11456_11488.append screenA109300Block11488_11520

def screenA109300Rows11392_11520 : List CellEndpoint := screenA109300Rows11392_11456++screenA109300Rows11456_11520
theorem screenA109300Block11392_11520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11392 screenA109300Boundary11520 screenA109300Rows11392_11520 :=
  screenA109300Block11392_11456.append screenA109300Block11456_11520

def screenA109300Rows11264_11520 : List CellEndpoint := screenA109300Rows11264_11392++screenA109300Rows11392_11520
theorem screenA109300Block11264_11520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary11520 screenA109300Rows11264_11520 :=
  screenA109300Block11264_11392.append screenA109300Block11392_11520

def screenA109300Rows11520_11584 : List CellEndpoint := screenA109300Rows11520_11552++screenA109300Rows11552_11584
theorem screenA109300Block11520_11584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11520 screenA109300Boundary11584 screenA109300Rows11520_11584 :=
  screenA109300Block11520_11552.append screenA109300Block11552_11584

def screenA109300Rows11584_11648 : List CellEndpoint := screenA109300Rows11584_11616++screenA109300Rows11616_11648
theorem screenA109300Block11584_11648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11584 screenA109300Boundary11648 screenA109300Rows11584_11648 :=
  screenA109300Block11584_11616.append screenA109300Block11616_11648

def screenA109300Rows11520_11648 : List CellEndpoint := screenA109300Rows11520_11584++screenA109300Rows11584_11648
theorem screenA109300Block11520_11648 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11520 screenA109300Boundary11648 screenA109300Rows11520_11648 :=
  screenA109300Block11520_11584.append screenA109300Block11584_11648

def screenA109300Rows11648_11712 : List CellEndpoint := screenA109300Rows11648_11680++screenA109300Rows11680_11712
theorem screenA109300Block11648_11712 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11648 screenA109300Boundary11712 screenA109300Rows11648_11712 :=
  screenA109300Block11648_11680.append screenA109300Block11680_11712

def screenA109300Rows11712_11776 : List CellEndpoint := screenA109300Rows11712_11744++screenA109300Rows11744_11776
theorem screenA109300Block11712_11776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11712 screenA109300Boundary11776 screenA109300Rows11712_11776 :=
  screenA109300Block11712_11744.append screenA109300Block11744_11776

def screenA109300Rows11648_11776 : List CellEndpoint := screenA109300Rows11648_11712++screenA109300Rows11712_11776
theorem screenA109300Block11648_11776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11648 screenA109300Boundary11776 screenA109300Rows11648_11776 :=
  screenA109300Block11648_11712.append screenA109300Block11712_11776

def screenA109300Rows11520_11776 : List CellEndpoint := screenA109300Rows11520_11648++screenA109300Rows11648_11776
theorem screenA109300Block11520_11776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11520 screenA109300Boundary11776 screenA109300Rows11520_11776 :=
  screenA109300Block11520_11648.append screenA109300Block11648_11776

def screenA109300Rows11264_11776 : List CellEndpoint := screenA109300Rows11264_11520++screenA109300Rows11520_11776
theorem screenA109300Block11264_11776 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary11776 screenA109300Rows11264_11776 :=
  screenA109300Block11264_11520.append screenA109300Block11520_11776

end V8.RealModel.ScreenGrid
