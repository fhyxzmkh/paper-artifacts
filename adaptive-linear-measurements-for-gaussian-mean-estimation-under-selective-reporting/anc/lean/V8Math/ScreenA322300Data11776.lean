import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows11776_11808 : List CellEndpoint := [
  ⟨3511047,3796417⟩,
  ⟨3511000,3796375⟩,
  ⟨3510954,3796333⟩,
  ⟨3510907,3796290⟩,
  ⟨3510861,3796248⟩,
  ⟨3510815,3796206⟩,
  ⟨3510768,3796164⟩,
  ⟨3510722,3796122⟩,
  ⟨3510676,3796080⟩,
  ⟨3510629,3796038⟩,
  ⟨3510583,3795996⟩,
  ⟨3510537,3795954⟩,
  ⟨3510490,3795912⟩,
  ⟨3510444,3795869⟩,
  ⟨3510398,3795827⟩,
  ⟨3510351,3795785⟩,
  ⟨3510305,3795743⟩,
  ⟨3510259,3795701⟩,
  ⟨3510212,3795659⟩,
  ⟨3510166,3795617⟩,
  ⟨3510120,3795575⟩,
  ⟨3510073,3795533⟩,
  ⟨3510027,3795491⟩,
  ⟨3509981,3795449⟩,
  ⟨3509935,3795407⟩,
  ⟨3509888,3795365⟩,
  ⟨3509842,3795323⟩,
  ⟨3509796,3795281⟩,
  ⟨3509749,3795239⟩,
  ⟨3509703,3795197⟩,
  ⟨3509657,3795154⟩,
  ⟨3509611,3795112⟩
]

theorem screenA322300Block11776_11808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11776 screenA322300Boundary11808 screenA322300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11776 screenA322300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11808_11840 : List CellEndpoint := [
  ⟨3509564,3795070⟩,
  ⟨3509518,3795028⟩,
  ⟨3509472,3794986⟩,
  ⟨3509425,3794944⟩,
  ⟨3509379,3794902⟩,
  ⟨3509333,3794860⟩,
  ⟨3509287,3794818⟩,
  ⟨3509240,3794776⟩,
  ⟨3509194,3794734⟩,
  ⟨3509148,3794692⟩,
  ⟨3509102,3794650⟩,
  ⟨3509055,3794608⟩,
  ⟨3509009,3794566⟩,
  ⟨3508963,3794524⟩,
  ⟨3508917,3794482⟩,
  ⟨3508870,3794440⟩,
  ⟨3508824,3794398⟩,
  ⟨3508778,3794357⟩,
  ⟨3508732,3794315⟩,
  ⟨3508685,3794273⟩,
  ⟨3508639,3794231⟩,
  ⟨3508593,3794189⟩,
  ⟨3508547,3794147⟩,
  ⟨3508501,3794105⟩,
  ⟨3508454,3794063⟩,
  ⟨3508408,3794021⟩,
  ⟨3508362,3793979⟩,
  ⟨3508316,3793937⟩,
  ⟨3508270,3793895⟩,
  ⟨3508223,3793853⟩,
  ⟨3508177,3793811⟩,
  ⟨3508131,3793769⟩
]

theorem screenA322300Block11808_11840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11808 screenA322300Boundary11840 screenA322300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11808 screenA322300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11840_11872 : List CellEndpoint := [
  ⟨3508085,3793727⟩,
  ⟨3508039,3793685⟩,
  ⟨3507993,3793643⟩,
  ⟨3507946,3793602⟩,
  ⟨3507900,3793560⟩,
  ⟨3507854,3793518⟩,
  ⟨3507808,3793476⟩,
  ⟨3507762,3793434⟩,
  ⟨3507716,3793392⟩,
  ⟨3507669,3793350⟩,
  ⟨3507623,3793308⟩,
  ⟨3507577,3793266⟩,
  ⟨3507531,3793224⟩,
  ⟨3507485,3793183⟩,
  ⟨3507439,3793141⟩,
  ⟨3507393,3793099⟩,
  ⟨3507346,3793057⟩,
  ⟨3507300,3793015⟩,
  ⟨3507254,3792973⟩,
  ⟨3507208,3792931⟩,
  ⟨3507162,3792890⟩,
  ⟨3507116,3792848⟩,
  ⟨3507070,3792806⟩,
  ⟨3507024,3792764⟩,
  ⟨3506977,3792722⟩,
  ⟨3506931,3792680⟩,
  ⟨3506885,3792638⟩,
  ⟨3506839,3792597⟩,
  ⟨3506793,3792555⟩,
  ⟨3506747,3792513⟩,
  ⟨3506701,3792471⟩,
  ⟨3506655,3792429⟩
]

theorem screenA322300Block11840_11872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11840 screenA322300Boundary11872 screenA322300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11840 screenA322300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11872_11904 : List CellEndpoint := [
  ⟨3506609,3792387⟩,
  ⟨3506563,3792346⟩,
  ⟨3506517,3792304⟩,
  ⟨3506471,3792262⟩,
  ⟨3506424,3792220⟩,
  ⟨3506378,3792178⟩,
  ⟨3506332,3792137⟩,
  ⟨3506286,3792095⟩,
  ⟨3506240,3792053⟩,
  ⟨3506194,3792011⟩,
  ⟨3506148,3791969⟩,
  ⟨3506102,3791928⟩,
  ⟨3506056,3791886⟩,
  ⟨3506010,3791844⟩,
  ⟨3505964,3791802⟩,
  ⟨3505918,3791760⟩,
  ⟨3505872,3791719⟩,
  ⟨3505826,3791677⟩,
  ⟨3505780,3791635⟩,
  ⟨3505734,3791593⟩,
  ⟨3505688,3791552⟩,
  ⟨3505642,3791510⟩,
  ⟨3505596,3791468⟩,
  ⟨3505550,3791426⟩,
  ⟨3505504,3791385⟩,
  ⟨3505458,3791343⟩,
  ⟨3505412,3791301⟩,
  ⟨3505366,3791259⟩,
  ⟨3505320,3791218⟩,
  ⟨3505274,3791176⟩,
  ⟨3505228,3791134⟩,
  ⟨3505182,3791092⟩
]

theorem screenA322300Block11872_11904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11872 screenA322300Boundary11904 screenA322300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11872 screenA322300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11904_11936 : List CellEndpoint := [
  ⟨3505136,3791051⟩,
  ⟨3505090,3791009⟩,
  ⟨3505044,3790967⟩,
  ⟨3504998,3790926⟩,
  ⟨3504952,3790884⟩,
  ⟨3504906,3790842⟩,
  ⟨3504860,3790800⟩,
  ⟨3504814,3790759⟩,
  ⟨3504768,3790717⟩,
  ⟨3504722,3790675⟩,
  ⟨3504676,3790634⟩,
  ⟨3504630,3790592⟩,
  ⟨3504584,3790550⟩,
  ⟨3504538,3790509⟩,
  ⟨3504492,3790467⟩,
  ⟨3504447,3790425⟩,
  ⟨3504401,3790384⟩,
  ⟨3504355,3790342⟩,
  ⟨3504309,3790300⟩,
  ⟨3504263,3790259⟩,
  ⟨3504217,3790217⟩,
  ⟨3504171,3790175⟩,
  ⟨3504125,3790134⟩,
  ⟨3504079,3790092⟩,
  ⟨3504033,3790050⟩,
  ⟨3503987,3790009⟩,
  ⟨3503942,3789967⟩,
  ⟨3503896,3789925⟩,
  ⟨3503850,3789884⟩,
  ⟨3503804,3789842⟩,
  ⟨3503758,3789800⟩,
  ⟨3503712,3789759⟩
]

theorem screenA322300Block11904_11936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11904 screenA322300Boundary11936 screenA322300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11904 screenA322300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11936_11968 : List CellEndpoint := [
  ⟨3503666,3789717⟩,
  ⟨3503620,3789676⟩,
  ⟨3503574,3789634⟩,
  ⟨3503529,3789592⟩,
  ⟨3503483,3789551⟩,
  ⟨3503437,3789509⟩,
  ⟨3503391,3789467⟩,
  ⟨3503345,3789426⟩,
  ⟨3503299,3789384⟩,
  ⟨3503253,3789343⟩,
  ⟨3503208,3789301⟩,
  ⟨3503162,3789259⟩,
  ⟨3503116,3789218⟩,
  ⟨3503070,3789176⟩,
  ⟨3503024,3789135⟩,
  ⟨3502978,3789093⟩,
  ⟨3502932,3789052⟩,
  ⟨3502887,3789010⟩,
  ⟨3502841,3788968⟩,
  ⟨3502795,3788927⟩,
  ⟨3502749,3788885⟩,
  ⟨3502703,3788844⟩,
  ⟨3502657,3788802⟩,
  ⟨3502612,3788761⟩,
  ⟨3502566,3788719⟩,
  ⟨3502520,3788677⟩,
  ⟨3502474,3788636⟩,
  ⟨3502428,3788594⟩,
  ⟨3502383,3788553⟩,
  ⟨3502337,3788511⟩,
  ⟨3502291,3788470⟩,
  ⟨3502245,3788428⟩
]

theorem screenA322300Block11936_11968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11936 screenA322300Boundary11968 screenA322300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11936 screenA322300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11968_12000 : List CellEndpoint := [
  ⟨3502199,3788387⟩,
  ⟨3502154,3788345⟩,
  ⟨3502108,3788304⟩,
  ⟨3502062,3788262⟩,
  ⟨3502016,3788221⟩,
  ⟨3501970,3788179⟩,
  ⟨3501925,3788138⟩,
  ⟨3501879,3788096⟩,
  ⟨3501833,3788055⟩,
  ⟨3501787,3788013⟩,
  ⟨3501742,3787972⟩,
  ⟨3501696,3787930⟩,
  ⟨3501650,3787889⟩,
  ⟨3501604,3787847⟩,
  ⟨3501559,3787806⟩,
  ⟨3501513,3787764⟩,
  ⟨3501467,3787723⟩,
  ⟨3501421,3787681⟩,
  ⟨3501376,3787640⟩,
  ⟨3501330,3787598⟩,
  ⟨3501284,3787557⟩,
  ⟨3501238,3787515⟩,
  ⟨3501193,3787474⟩,
  ⟨3501147,3787432⟩,
  ⟨3501101,3787391⟩,
  ⟨3501056,3787350⟩,
  ⟨3501010,3787308⟩,
  ⟨3500964,3787267⟩,
  ⟨3500918,3787225⟩,
  ⟨3500873,3787184⟩,
  ⟨3500827,3787142⟩,
  ⟨3500781,3787101⟩
]

theorem screenA322300Block11968_12000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11968 screenA322300Boundary12000 screenA322300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11968 screenA322300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12000_12032 : List CellEndpoint := [
  ⟨3500736,3787059⟩,
  ⟨3500690,3787018⟩,
  ⟨3500644,3786977⟩,
  ⟨3500598,3786935⟩,
  ⟨3500553,3786894⟩,
  ⟨3500507,3786852⟩,
  ⟨3500461,3786811⟩,
  ⟨3500416,3786770⟩,
  ⟨3500370,3786728⟩,
  ⟨3500324,3786687⟩,
  ⟨3500279,3786645⟩,
  ⟨3500233,3786604⟩,
  ⟨3500187,3786563⟩,
  ⟨3500142,3786521⟩,
  ⟨3500096,3786480⟩,
  ⟨3500050,3786438⟩,
  ⟨3500005,3786397⟩,
  ⟨3499959,3786356⟩,
  ⟨3499914,3786314⟩,
  ⟨3499868,3786273⟩,
  ⟨3499822,3786232⟩,
  ⟨3499777,3786190⟩,
  ⟨3499731,3786149⟩,
  ⟨3499685,3786107⟩,
  ⟨3499640,3786066⟩,
  ⟨3499594,3786025⟩,
  ⟨3499549,3785983⟩,
  ⟨3499503,3785942⟩,
  ⟨3499457,3785901⟩,
  ⟨3499412,3785859⟩,
  ⟨3499366,3785818⟩,
  ⟨3499320,3785777⟩
]

theorem screenA322300Block12000_12032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12000 screenA322300Boundary12032 screenA322300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12000 screenA322300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12032_12064 : List CellEndpoint := [
  ⟨3499275,3785735⟩,
  ⟨3499229,3785694⟩,
  ⟨3499184,3785653⟩,
  ⟨3499138,3785611⟩,
  ⟨3499093,3785570⟩,
  ⟨3499047,3785529⟩,
  ⟨3499001,3785487⟩,
  ⟨3498956,3785446⟩,
  ⟨3498910,3785405⟩,
  ⟨3498865,3785363⟩,
  ⟨3498819,3785322⟩,
  ⟨3498774,3785281⟩,
  ⟨3498728,3785240⟩,
  ⟨3498682,3785198⟩,
  ⟨3498637,3785157⟩,
  ⟨3498591,3785116⟩,
  ⟨3498546,3785074⟩,
  ⟨3498500,3785033⟩,
  ⟨3498455,3784992⟩,
  ⟨3498409,3784951⟩,
  ⟨3498364,3784909⟩,
  ⟨3498318,3784868⟩,
  ⟨3498273,3784827⟩,
  ⟨3498227,3784786⟩,
  ⟨3498181,3784744⟩,
  ⟨3498136,3784703⟩,
  ⟨3498090,3784662⟩,
  ⟨3498045,3784620⟩,
  ⟨3497999,3784579⟩,
  ⟨3497954,3784538⟩,
  ⟨3497908,3784497⟩,
  ⟨3497863,3784456⟩
]

theorem screenA322300Block12032_12064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12032 screenA322300Boundary12064 screenA322300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12032 screenA322300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12064_12096 : List CellEndpoint := [
  ⟨3497817,3784414⟩,
  ⟨3497772,3784373⟩,
  ⟨3497726,3784332⟩,
  ⟨3497681,3784291⟩,
  ⟨3497635,3784249⟩,
  ⟨3497590,3784208⟩,
  ⟨3497544,3784167⟩,
  ⟨3497499,3784126⟩,
  ⟨3497453,3784085⟩,
  ⟨3497408,3784043⟩,
  ⟨3497363,3784002⟩,
  ⟨3497317,3783961⟩,
  ⟨3497272,3783920⟩,
  ⟨3497226,3783878⟩,
  ⟨3497181,3783837⟩,
  ⟨3497135,3783796⟩,
  ⟨3497090,3783755⟩,
  ⟨3497044,3783714⟩,
  ⟨3496999,3783673⟩,
  ⟨3496953,3783631⟩,
  ⟨3496908,3783590⟩,
  ⟨3496863,3783549⟩,
  ⟨3496817,3783508⟩,
  ⟨3496772,3783467⟩,
  ⟨3496726,3783426⟩,
  ⟨3496681,3783384⟩,
  ⟨3496635,3783343⟩,
  ⟨3496590,3783302⟩,
  ⟨3496545,3783261⟩,
  ⟨3496499,3783220⟩,
  ⟨3496454,3783179⟩,
  ⟨3496408,3783137⟩
]

theorem screenA322300Block12064_12096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12064 screenA322300Boundary12096 screenA322300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12064 screenA322300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12096_12128 : List CellEndpoint := [
  ⟨3496363,3783096⟩,
  ⟨3496317,3783055⟩,
  ⟨3496272,3783014⟩,
  ⟨3496227,3782973⟩,
  ⟨3496181,3782932⟩,
  ⟨3496136,3782891⟩,
  ⟨3496090,3782850⟩,
  ⟨3496045,3782808⟩,
  ⟨3496000,3782767⟩,
  ⟨3495954,3782726⟩,
  ⟨3495909,3782685⟩,
  ⟨3495864,3782644⟩,
  ⟨3495818,3782603⟩,
  ⟨3495773,3782562⟩,
  ⟨3495727,3782521⟩,
  ⟨3495682,3782480⟩,
  ⟨3495637,3782439⟩,
  ⟨3495591,3782397⟩,
  ⟨3495546,3782356⟩,
  ⟨3495501,3782315⟩,
  ⟨3495455,3782274⟩,
  ⟨3495410,3782233⟩,
  ⟨3495364,3782192⟩,
  ⟨3495319,3782151⟩,
  ⟨3495274,3782110⟩,
  ⟨3495228,3782069⟩,
  ⟨3495183,3782028⟩,
  ⟨3495138,3781987⟩,
  ⟨3495092,3781946⟩,
  ⟨3495047,3781905⟩,
  ⟨3495002,3781864⟩,
  ⟨3494956,3781822⟩
]

theorem screenA322300Block12096_12128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12096 screenA322300Boundary12128 screenA322300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12096 screenA322300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12128_12160 : List CellEndpoint := [
  ⟨3494911,3781781⟩,
  ⟨3494866,3781740⟩,
  ⟨3494821,3781699⟩,
  ⟨3494775,3781658⟩,
  ⟨3494730,3781617⟩,
  ⟨3494685,3781576⟩,
  ⟨3494639,3781535⟩,
  ⟨3494594,3781494⟩,
  ⟨3494549,3781453⟩,
  ⟨3494503,3781412⟩,
  ⟨3494458,3781371⟩,
  ⟨3494413,3781330⟩,
  ⟨3494368,3781289⟩,
  ⟨3494322,3781248⟩,
  ⟨3494277,3781207⟩,
  ⟨3494232,3781166⟩,
  ⟨3494186,3781125⟩,
  ⟨3494141,3781084⟩,
  ⟨3494096,3781043⟩,
  ⟨3494051,3781002⟩,
  ⟨3494005,3780961⟩,
  ⟨3493960,3780920⟩,
  ⟨3493915,3780879⟩,
  ⟨3493870,3780838⟩,
  ⟨3493824,3780797⟩,
  ⟨3493779,3780756⟩,
  ⟨3493734,3780715⟩,
  ⟨3493689,3780674⟩,
  ⟨3493643,3780633⟩,
  ⟨3493598,3780592⟩,
  ⟨3493553,3780552⟩,
  ⟨3493508,3780511⟩
]

theorem screenA322300Block12128_12160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12128 screenA322300Boundary12160 screenA322300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12128 screenA322300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12160_12192 : List CellEndpoint := [
  ⟨3493463,3780470⟩,
  ⟨3493417,3780429⟩,
  ⟨3493372,3780388⟩,
  ⟨3493327,3780347⟩,
  ⟨3493282,3780306⟩,
  ⟨3493236,3780265⟩,
  ⟨3493191,3780224⟩,
  ⟨3493146,3780183⟩,
  ⟨3493101,3780142⟩,
  ⟨3493056,3780101⟩,
  ⟨3493010,3780060⟩,
  ⟨3492965,3780019⟩,
  ⟨3492920,3779978⟩,
  ⟨3492875,3779938⟩,
  ⟨3492830,3779897⟩,
  ⟨3492785,3779856⟩,
  ⟨3492739,3779815⟩,
  ⟨3492694,3779774⟩,
  ⟨3492649,3779733⟩,
  ⟨3492604,3779692⟩,
  ⟨3492559,3779651⟩,
  ⟨3492514,3779610⟩,
  ⟨3492468,3779570⟩,
  ⟨3492423,3779529⟩,
  ⟨3492378,3779488⟩,
  ⟨3492333,3779447⟩,
  ⟨3492288,3779406⟩,
  ⟨3492243,3779365⟩,
  ⟨3492198,3779324⟩,
  ⟨3492152,3779283⟩,
  ⟨3492107,3779243⟩,
  ⟨3492062,3779202⟩
]

theorem screenA322300Block12160_12192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12160 screenA322300Boundary12192 screenA322300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12160 screenA322300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12192_12224 : List CellEndpoint := [
  ⟨3492017,3779161⟩,
  ⟨3491972,3779120⟩,
  ⟨3491927,3779079⟩,
  ⟨3491882,3779038⟩,
  ⟨3491837,3778997⟩,
  ⟨3491791,3778957⟩,
  ⟨3491746,3778916⟩,
  ⟨3491701,3778875⟩,
  ⟨3491656,3778834⟩,
  ⟨3491611,3778793⟩,
  ⟨3491566,3778752⟩,
  ⟨3491521,3778712⟩,
  ⟨3491476,3778671⟩,
  ⟨3491431,3778630⟩,
  ⟨3491386,3778589⟩,
  ⟨3491340,3778548⟩,
  ⟨3491295,3778508⟩,
  ⟨3491250,3778467⟩,
  ⟨3491205,3778426⟩,
  ⟨3491160,3778385⟩,
  ⟨3491115,3778344⟩,
  ⟨3491070,3778304⟩,
  ⟨3491025,3778263⟩,
  ⟨3490980,3778222⟩,
  ⟨3490935,3778181⟩,
  ⟨3490890,3778140⟩,
  ⟨3490845,3778100⟩,
  ⟨3490800,3778059⟩,
  ⟨3490755,3778018⟩,
  ⟨3490710,3777977⟩,
  ⟨3490664,3777937⟩,
  ⟨3490619,3777896⟩
]

theorem screenA322300Block12192_12224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12192 screenA322300Boundary12224 screenA322300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12192 screenA322300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12224_12256 : List CellEndpoint := [
  ⟨3490574,3777855⟩,
  ⟨3490529,3777814⟩,
  ⟨3490484,3777774⟩,
  ⟨3490439,3777733⟩,
  ⟨3490394,3777692⟩,
  ⟨3490349,3777651⟩,
  ⟨3490304,3777611⟩,
  ⟨3490259,3777570⟩,
  ⟨3490214,3777529⟩,
  ⟨3490169,3777488⟩,
  ⟨3490124,3777448⟩,
  ⟨3490079,3777407⟩,
  ⟨3490034,3777366⟩,
  ⟨3489989,3777326⟩,
  ⟨3489944,3777285⟩,
  ⟨3489899,3777244⟩,
  ⟨3489854,3777203⟩,
  ⟨3489809,3777163⟩,
  ⟨3489764,3777122⟩,
  ⟨3489719,3777081⟩,
  ⟨3489674,3777041⟩,
  ⟨3489629,3777000⟩,
  ⟨3489584,3776959⟩,
  ⟨3489539,3776918⟩,
  ⟨3489494,3776878⟩,
  ⟨3489449,3776837⟩,
  ⟨3489404,3776796⟩,
  ⟨3489359,3776756⟩,
  ⟨3489314,3776715⟩,
  ⟨3489269,3776674⟩,
  ⟨3489225,3776634⟩,
  ⟨3489180,3776593⟩
]

theorem screenA322300Block12224_12256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12224 screenA322300Boundary12256 screenA322300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12224 screenA322300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows12256_12288 : List CellEndpoint := [
  ⟨3489135,3776552⟩,
  ⟨3489090,3776512⟩,
  ⟨3489045,3776471⟩,
  ⟨3489000,3776430⟩,
  ⟨3488955,3776390⟩,
  ⟨3488910,3776349⟩,
  ⟨3488865,3776308⟩,
  ⟨3488820,3776268⟩,
  ⟨3488775,3776227⟩,
  ⟨3488730,3776187⟩,
  ⟨3488685,3776146⟩,
  ⟨3488640,3776105⟩,
  ⟨3488595,3776065⟩,
  ⟨3488551,3776024⟩,
  ⟨3488506,3775983⟩,
  ⟨3488461,3775943⟩,
  ⟨3488416,3775902⟩,
  ⟨3488371,3775862⟩,
  ⟨3488326,3775821⟩,
  ⟨3488281,3775780⟩,
  ⟨3488236,3775740⟩,
  ⟨3488191,3775699⟩,
  ⟨3488147,3775658⟩,
  ⟨3488102,3775618⟩,
  ⟨3488057,3775577⟩,
  ⟨3488012,3775537⟩,
  ⟨3487967,3775496⟩,
  ⟨3487922,3775456⟩,
  ⟨3487877,3775415⟩,
  ⟨3487832,3775374⟩,
  ⟨3487788,3775334⟩,
  ⟨3487743,3775293⟩
]

theorem screenA322300Block12256_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12256 screenA322300Boundary12288 screenA322300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 12256 screenA322300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11776_11840 : List CellEndpoint := screenA322300Rows11776_11808++screenA322300Rows11808_11840
theorem screenA322300Block11776_11840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11776 screenA322300Boundary11840 screenA322300Rows11776_11840 :=
  screenA322300Block11776_11808.append screenA322300Block11808_11840

def screenA322300Rows11840_11904 : List CellEndpoint := screenA322300Rows11840_11872++screenA322300Rows11872_11904
theorem screenA322300Block11840_11904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11840 screenA322300Boundary11904 screenA322300Rows11840_11904 :=
  screenA322300Block11840_11872.append screenA322300Block11872_11904

def screenA322300Rows11776_11904 : List CellEndpoint := screenA322300Rows11776_11840++screenA322300Rows11840_11904
theorem screenA322300Block11776_11904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11776 screenA322300Boundary11904 screenA322300Rows11776_11904 :=
  screenA322300Block11776_11840.append screenA322300Block11840_11904

def screenA322300Rows11904_11968 : List CellEndpoint := screenA322300Rows11904_11936++screenA322300Rows11936_11968
theorem screenA322300Block11904_11968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11904 screenA322300Boundary11968 screenA322300Rows11904_11968 :=
  screenA322300Block11904_11936.append screenA322300Block11936_11968

def screenA322300Rows11968_12032 : List CellEndpoint := screenA322300Rows11968_12000++screenA322300Rows12000_12032
theorem screenA322300Block11968_12032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11968 screenA322300Boundary12032 screenA322300Rows11968_12032 :=
  screenA322300Block11968_12000.append screenA322300Block12000_12032

def screenA322300Rows11904_12032 : List CellEndpoint := screenA322300Rows11904_11968++screenA322300Rows11968_12032
theorem screenA322300Block11904_12032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11904 screenA322300Boundary12032 screenA322300Rows11904_12032 :=
  screenA322300Block11904_11968.append screenA322300Block11968_12032

def screenA322300Rows11776_12032 : List CellEndpoint := screenA322300Rows11776_11904++screenA322300Rows11904_12032
theorem screenA322300Block11776_12032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11776 screenA322300Boundary12032 screenA322300Rows11776_12032 :=
  screenA322300Block11776_11904.append screenA322300Block11904_12032

def screenA322300Rows12032_12096 : List CellEndpoint := screenA322300Rows12032_12064++screenA322300Rows12064_12096
theorem screenA322300Block12032_12096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12032 screenA322300Boundary12096 screenA322300Rows12032_12096 :=
  screenA322300Block12032_12064.append screenA322300Block12064_12096

def screenA322300Rows12096_12160 : List CellEndpoint := screenA322300Rows12096_12128++screenA322300Rows12128_12160
theorem screenA322300Block12096_12160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12096 screenA322300Boundary12160 screenA322300Rows12096_12160 :=
  screenA322300Block12096_12128.append screenA322300Block12128_12160

def screenA322300Rows12032_12160 : List CellEndpoint := screenA322300Rows12032_12096++screenA322300Rows12096_12160
theorem screenA322300Block12032_12160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12032 screenA322300Boundary12160 screenA322300Rows12032_12160 :=
  screenA322300Block12032_12096.append screenA322300Block12096_12160

def screenA322300Rows12160_12224 : List CellEndpoint := screenA322300Rows12160_12192++screenA322300Rows12192_12224
theorem screenA322300Block12160_12224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12160 screenA322300Boundary12224 screenA322300Rows12160_12224 :=
  screenA322300Block12160_12192.append screenA322300Block12192_12224

def screenA322300Rows12224_12288 : List CellEndpoint := screenA322300Rows12224_12256++screenA322300Rows12256_12288
theorem screenA322300Block12224_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12224 screenA322300Boundary12288 screenA322300Rows12224_12288 :=
  screenA322300Block12224_12256.append screenA322300Block12256_12288

def screenA322300Rows12160_12288 : List CellEndpoint := screenA322300Rows12160_12224++screenA322300Rows12224_12288
theorem screenA322300Block12160_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12160 screenA322300Boundary12288 screenA322300Rows12160_12288 :=
  screenA322300Block12160_12224.append screenA322300Block12224_12288

def screenA322300Rows12032_12288 : List CellEndpoint := screenA322300Rows12032_12160++screenA322300Rows12160_12288
theorem screenA322300Block12032_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12032 screenA322300Boundary12288 screenA322300Rows12032_12288 :=
  screenA322300Block12032_12160.append screenA322300Block12160_12288

def screenA322300Rows11776_12288 : List CellEndpoint := screenA322300Rows11776_12032++screenA322300Rows12032_12288
theorem screenA322300Block11776_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11776 screenA322300Boundary12288 screenA322300Rows11776_12288 :=
  screenA322300Block11776_12032.append screenA322300Block12032_12288

end V8.RealModel.ScreenGrid
