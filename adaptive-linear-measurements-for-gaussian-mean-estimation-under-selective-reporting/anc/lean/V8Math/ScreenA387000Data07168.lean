import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows07168_07200 : List CellEndpoint := [
  ⟨3818284,4081522⟩,
  ⟨3818215,4081457⟩,
  ⟨3818145,4081393⟩,
  ⟨3818076,4081328⟩,
  ⟨3818007,4081263⟩,
  ⟨3817938,4081198⟩,
  ⟨3817869,4081133⟩,
  ⟨3817800,4081069⟩,
  ⟨3817731,4081004⟩,
  ⟨3817662,4080939⟩,
  ⟨3817593,4080874⟩,
  ⟨3817525,4080809⟩,
  ⟨3817456,4080745⟩,
  ⟨3817387,4080680⟩,
  ⟨3817318,4080615⟩,
  ⟨3817249,4080551⟩,
  ⟨3817180,4080486⟩,
  ⟨3817111,4080421⟩,
  ⟨3817042,4080356⟩,
  ⟨3816973,4080292⟩,
  ⟨3816904,4080227⟩,
  ⟨3816835,4080162⟩,
  ⟨3816766,4080098⟩,
  ⟨3816698,4080033⟩,
  ⟨3816629,4079968⟩,
  ⟨3816560,4079904⟩,
  ⟨3816491,4079839⟩,
  ⟨3816422,4079775⟩,
  ⟨3816353,4079710⟩,
  ⟨3816285,4079645⟩,
  ⟨3816216,4079581⟩,
  ⟨3816147,4079516⟩
]

theorem screenA387000Block07168_07200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary07200 screenA387000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7168 screenA387000Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07200_07232 : List CellEndpoint := [
  ⟨3816078,4079452⟩,
  ⟨3816009,4079387⟩,
  ⟨3815941,4079322⟩,
  ⟨3815872,4079258⟩,
  ⟨3815803,4079193⟩,
  ⟨3815734,4079129⟩,
  ⟨3815666,4079064⟩,
  ⟨3815597,4079000⟩,
  ⟨3815528,4078935⟩,
  ⟨3815459,4078871⟩,
  ⟨3815391,4078806⟩,
  ⟨3815322,4078742⟩,
  ⟨3815253,4078677⟩,
  ⟨3815185,4078613⟩,
  ⟨3815116,4078548⟩,
  ⟨3815047,4078484⟩,
  ⟨3814979,4078419⟩,
  ⟨3814910,4078355⟩,
  ⟨3814841,4078290⟩,
  ⟨3814773,4078226⟩,
  ⟨3814704,4078162⟩,
  ⟨3814636,4078097⟩,
  ⟨3814567,4078033⟩,
  ⟨3814498,4077968⟩,
  ⟨3814430,4077904⟩,
  ⟨3814361,4077840⟩,
  ⟨3814293,4077775⟩,
  ⟨3814224,4077711⟩,
  ⟨3814156,4077647⟩,
  ⟨3814087,4077582⟩,
  ⟨3814018,4077518⟩,
  ⟨3813950,4077453⟩
]

theorem screenA387000Block07200_07232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07200 screenA387000Boundary07232 screenA387000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7200 screenA387000Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07232_07264 : List CellEndpoint := [
  ⟨3813881,4077389⟩,
  ⟨3813813,4077325⟩,
  ⟨3813744,4077261⟩,
  ⟨3813676,4077196⟩,
  ⟨3813607,4077132⟩,
  ⟨3813539,4077068⟩,
  ⟨3813470,4077003⟩,
  ⟨3813402,4076939⟩,
  ⟨3813334,4076875⟩,
  ⟨3813265,4076811⟩,
  ⟨3813197,4076746⟩,
  ⟨3813128,4076682⟩,
  ⟨3813060,4076618⟩,
  ⟨3812991,4076554⟩,
  ⟨3812923,4076489⟩,
  ⟨3812855,4076425⟩,
  ⟨3812786,4076361⟩,
  ⟨3812718,4076297⟩,
  ⟨3812649,4076233⟩,
  ⟨3812581,4076168⟩,
  ⟨3812513,4076104⟩,
  ⟨3812444,4076040⟩,
  ⟨3812376,4075976⟩,
  ⟨3812308,4075912⟩,
  ⟨3812239,4075848⟩,
  ⟨3812171,4075784⟩,
  ⟨3812103,4075719⟩,
  ⟨3812034,4075655⟩,
  ⟨3811966,4075591⟩,
  ⟨3811898,4075527⟩,
  ⟨3811830,4075463⟩,
  ⟨3811761,4075399⟩
]

theorem screenA387000Block07232_07264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07232 screenA387000Boundary07264 screenA387000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7232 screenA387000Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07264_07296 : List CellEndpoint := [
  ⟨3811693,4075335⟩,
  ⟨3811625,4075271⟩,
  ⟨3811557,4075207⟩,
  ⟨3811488,4075143⟩,
  ⟨3811420,4075079⟩,
  ⟨3811352,4075015⟩,
  ⟨3811284,4074951⟩,
  ⟨3811215,4074887⟩,
  ⟨3811147,4074823⟩,
  ⟨3811079,4074759⟩,
  ⟨3811011,4074695⟩,
  ⟨3810943,4074631⟩,
  ⟨3810875,4074567⟩,
  ⟨3810806,4074503⟩,
  ⟨3810738,4074439⟩,
  ⟨3810670,4074375⟩,
  ⟨3810602,4074311⟩,
  ⟨3810534,4074247⟩,
  ⟨3810466,4074183⟩,
  ⟨3810398,4074119⟩,
  ⟨3810329,4074055⟩,
  ⟨3810261,4073991⟩,
  ⟨3810193,4073927⟩,
  ⟨3810125,4073863⟩,
  ⟨3810057,4073800⟩,
  ⟨3809989,4073736⟩,
  ⟨3809921,4073672⟩,
  ⟨3809853,4073608⟩,
  ⟨3809785,4073544⟩,
  ⟨3809717,4073480⟩,
  ⟨3809649,4073416⟩,
  ⟨3809581,4073353⟩
]

theorem screenA387000Block07264_07296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07264 screenA387000Boundary07296 screenA387000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7264 screenA387000Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07296_07328 : List CellEndpoint := [
  ⟨3809513,4073289⟩,
  ⟨3809445,4073225⟩,
  ⟨3809377,4073161⟩,
  ⟨3809309,4073097⟩,
  ⟨3809241,4073034⟩,
  ⟨3809173,4072970⟩,
  ⟨3809105,4072906⟩,
  ⟨3809037,4072842⟩,
  ⟨3808969,4072779⟩,
  ⟨3808901,4072715⟩,
  ⟨3808833,4072651⟩,
  ⟨3808765,4072587⟩,
  ⟨3808697,4072524⟩,
  ⟨3808630,4072460⟩,
  ⟨3808562,4072396⟩,
  ⟨3808494,4072332⟩,
  ⟨3808426,4072269⟩,
  ⟨3808358,4072205⟩,
  ⟨3808290,4072141⟩,
  ⟨3808222,4072078⟩,
  ⟨3808154,4072014⟩,
  ⟨3808087,4071950⟩,
  ⟨3808019,4071887⟩,
  ⟨3807951,4071823⟩,
  ⟨3807883,4071759⟩,
  ⟨3807815,4071696⟩,
  ⟨3807748,4071632⟩,
  ⟨3807680,4071569⟩,
  ⟨3807612,4071505⟩,
  ⟨3807544,4071441⟩,
  ⟨3807476,4071378⟩,
  ⟨3807409,4071314⟩
]

theorem screenA387000Block07296_07328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07296 screenA387000Boundary07328 screenA387000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7296 screenA387000Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07328_07360 : List CellEndpoint := [
  ⟨3807341,4071251⟩,
  ⟨3807273,4071187⟩,
  ⟨3807206,4071124⟩,
  ⟨3807138,4071060⟩,
  ⟨3807070,4070996⟩,
  ⟨3807002,4070933⟩,
  ⟨3806935,4070869⟩,
  ⟨3806867,4070806⟩,
  ⟨3806799,4070742⟩,
  ⟨3806732,4070679⟩,
  ⟨3806664,4070615⟩,
  ⟨3806596,4070552⟩,
  ⟨3806529,4070488⟩,
  ⟨3806461,4070425⟩,
  ⟨3806393,4070362⟩,
  ⟨3806326,4070298⟩,
  ⟨3806258,4070235⟩,
  ⟨3806191,4070171⟩,
  ⟨3806123,4070108⟩,
  ⟨3806055,4070044⟩,
  ⟨3805988,4069981⟩,
  ⟨3805920,4069917⟩,
  ⟨3805853,4069854⟩,
  ⟨3805785,4069791⟩,
  ⟨3805717,4069727⟩,
  ⟨3805650,4069664⟩,
  ⟨3805582,4069601⟩,
  ⟨3805515,4069537⟩,
  ⟨3805447,4069474⟩,
  ⟨3805380,4069411⟩,
  ⟨3805312,4069347⟩,
  ⟨3805245,4069284⟩
]

theorem screenA387000Block07328_07360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07328 screenA387000Boundary07360 screenA387000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7328 screenA387000Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07360_07392 : List CellEndpoint := [
  ⟨3805177,4069221⟩,
  ⟨3805110,4069157⟩,
  ⟨3805042,4069094⟩,
  ⟨3804975,4069031⟩,
  ⟨3804907,4068967⟩,
  ⟨3804840,4068904⟩,
  ⟨3804772,4068841⟩,
  ⟨3804705,4068777⟩,
  ⟨3804638,4068714⟩,
  ⟨3804570,4068651⟩,
  ⟨3804503,4068588⟩,
  ⟨3804435,4068524⟩,
  ⟨3804368,4068461⟩,
  ⟨3804301,4068398⟩,
  ⟨3804233,4068335⟩,
  ⟨3804166,4068272⟩,
  ⟨3804098,4068208⟩,
  ⟨3804031,4068145⟩,
  ⟨3803964,4068082⟩,
  ⟨3803896,4068019⟩,
  ⟨3803829,4067956⟩,
  ⟨3803762,4067893⟩,
  ⟨3803694,4067829⟩,
  ⟨3803627,4067766⟩,
  ⟨3803560,4067703⟩,
  ⟨3803493,4067640⟩,
  ⟨3803425,4067577⟩,
  ⟨3803358,4067514⟩,
  ⟨3803291,4067451⟩,
  ⟨3803223,4067388⟩,
  ⟨3803156,4067324⟩,
  ⟨3803089,4067261⟩
]

theorem screenA387000Block07360_07392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07360 screenA387000Boundary07392 screenA387000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7360 screenA387000Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07392_07424 : List CellEndpoint := [
  ⟨3803022,4067198⟩,
  ⟨3802954,4067135⟩,
  ⟨3802887,4067072⟩,
  ⟨3802820,4067009⟩,
  ⟨3802753,4066946⟩,
  ⟨3802686,4066883⟩,
  ⟨3802618,4066820⟩,
  ⟨3802551,4066757⟩,
  ⟨3802484,4066694⟩,
  ⟨3802417,4066631⟩,
  ⟨3802350,4066568⟩,
  ⟨3802283,4066505⟩,
  ⟨3802215,4066442⟩,
  ⟨3802148,4066379⟩,
  ⟨3802081,4066316⟩,
  ⟨3802014,4066253⟩,
  ⟨3801947,4066190⟩,
  ⟨3801880,4066127⟩,
  ⟨3801813,4066064⟩,
  ⟨3801746,4066001⟩,
  ⟨3801679,4065938⟩,
  ⟨3801611,4065875⟩,
  ⟨3801544,4065813⟩,
  ⟨3801477,4065750⟩,
  ⟨3801410,4065687⟩,
  ⟨3801343,4065624⟩,
  ⟨3801276,4065561⟩,
  ⟨3801209,4065498⟩,
  ⟨3801142,4065435⟩,
  ⟨3801075,4065372⟩,
  ⟨3801008,4065310⟩,
  ⟨3800941,4065247⟩
]

theorem screenA387000Block07392_07424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07392 screenA387000Boundary07424 screenA387000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7392 screenA387000Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07424_07456 : List CellEndpoint := [
  ⟨3800874,4065184⟩,
  ⟨3800807,4065121⟩,
  ⟨3800740,4065058⟩,
  ⟨3800673,4064995⟩,
  ⟨3800606,4064933⟩,
  ⟨3800539,4064870⟩,
  ⟨3800472,4064807⟩,
  ⟨3800405,4064744⟩,
  ⟨3800338,4064681⟩,
  ⟨3800272,4064619⟩,
  ⟨3800205,4064556⟩,
  ⟨3800138,4064493⟩,
  ⟨3800071,4064430⟩,
  ⟨3800004,4064368⟩,
  ⟨3799937,4064305⟩,
  ⟨3799870,4064242⟩,
  ⟨3799803,4064180⟩,
  ⟨3799736,4064117⟩,
  ⟨3799670,4064054⟩,
  ⟨3799603,4063991⟩,
  ⟨3799536,4063929⟩,
  ⟨3799469,4063866⟩,
  ⟨3799402,4063803⟩,
  ⟨3799335,4063741⟩,
  ⟨3799269,4063678⟩,
  ⟨3799202,4063616⟩,
  ⟨3799135,4063553⟩,
  ⟨3799068,4063490⟩,
  ⟨3799002,4063428⟩,
  ⟨3798935,4063365⟩,
  ⟨3798868,4063302⟩,
  ⟨3798801,4063240⟩
]

theorem screenA387000Block07424_07456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07424 screenA387000Boundary07456 screenA387000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7424 screenA387000Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07456_07488 : List CellEndpoint := [
  ⟨3798734,4063177⟩,
  ⟨3798668,4063115⟩,
  ⟨3798601,4063052⟩,
  ⟨3798534,4062989⟩,
  ⟨3798468,4062927⟩,
  ⟨3798401,4062864⟩,
  ⟨3798334,4062802⟩,
  ⟨3798267,4062739⟩,
  ⟨3798201,4062677⟩,
  ⟨3798134,4062614⟩,
  ⟨3798067,4062552⟩,
  ⟨3798001,4062489⟩,
  ⟨3797934,4062427⟩,
  ⟨3797867,4062364⟩,
  ⟨3797801,4062302⟩,
  ⟨3797734,4062239⟩,
  ⟨3797668,4062177⟩,
  ⟨3797601,4062114⟩,
  ⟨3797534,4062052⟩,
  ⟨3797468,4061989⟩,
  ⟨3797401,4061927⟩,
  ⟨3797335,4061865⟩,
  ⟨3797268,4061802⟩,
  ⟨3797201,4061740⟩,
  ⟨3797135,4061677⟩,
  ⟨3797068,4061615⟩,
  ⟨3797002,4061552⟩,
  ⟨3796935,4061490⟩,
  ⟨3796869,4061428⟩,
  ⟨3796802,4061365⟩,
  ⟨3796736,4061303⟩,
  ⟨3796669,4061241⟩
]

theorem screenA387000Block07456_07488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07456 screenA387000Boundary07488 screenA387000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7456 screenA387000Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07488_07520 : List CellEndpoint := [
  ⟨3796603,4061178⟩,
  ⟨3796536,4061116⟩,
  ⟨3796470,4061054⟩,
  ⟨3796403,4060991⟩,
  ⟨3796337,4060929⟩,
  ⟨3796270,4060867⟩,
  ⟨3796204,4060804⟩,
  ⟨3796137,4060742⟩,
  ⟨3796071,4060680⟩,
  ⟨3796005,4060617⟩,
  ⟨3795938,4060555⟩,
  ⟨3795872,4060493⟩,
  ⟨3795805,4060431⟩,
  ⟨3795739,4060368⟩,
  ⟨3795673,4060306⟩,
  ⟨3795606,4060244⟩,
  ⟨3795540,4060182⟩,
  ⟨3795473,4060119⟩,
  ⟨3795407,4060057⟩,
  ⟨3795341,4059995⟩,
  ⟨3795274,4059933⟩,
  ⟨3795208,4059871⟩,
  ⟨3795142,4059808⟩,
  ⟨3795075,4059746⟩,
  ⟨3795009,4059684⟩,
  ⟨3794943,4059622⟩,
  ⟨3794876,4059560⟩,
  ⟨3794810,4059498⟩,
  ⟨3794744,4059435⟩,
  ⟨3794678,4059373⟩,
  ⟨3794611,4059311⟩,
  ⟨3794545,4059249⟩
]

theorem screenA387000Block07488_07520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07488 screenA387000Boundary07520 screenA387000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7488 screenA387000Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07520_07552 : List CellEndpoint := [
  ⟨3794479,4059187⟩,
  ⟨3794413,4059125⟩,
  ⟨3794346,4059063⟩,
  ⟨3794280,4059001⟩,
  ⟨3794214,4058939⟩,
  ⟨3794148,4058876⟩,
  ⟨3794081,4058814⟩,
  ⟨3794015,4058752⟩,
  ⟨3793949,4058690⟩,
  ⟨3793883,4058628⟩,
  ⟨3793817,4058566⟩,
  ⟨3793751,4058504⟩,
  ⟨3793684,4058442⟩,
  ⟨3793618,4058380⟩,
  ⟨3793552,4058318⟩,
  ⟨3793486,4058256⟩,
  ⟨3793420,4058194⟩,
  ⟨3793354,4058132⟩,
  ⟨3793288,4058070⟩,
  ⟨3793221,4058008⟩,
  ⟨3793155,4057946⟩,
  ⟨3793089,4057884⟩,
  ⟨3793023,4057822⟩,
  ⟨3792957,4057760⟩,
  ⟨3792891,4057698⟩,
  ⟨3792825,4057637⟩,
  ⟨3792759,4057575⟩,
  ⟨3792693,4057513⟩,
  ⟨3792627,4057451⟩,
  ⟨3792561,4057389⟩,
  ⟨3792495,4057327⟩,
  ⟨3792429,4057265⟩
]

theorem screenA387000Block07520_07552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07520 screenA387000Boundary07552 screenA387000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7520 screenA387000Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07552_07584 : List CellEndpoint := [
  ⟨3792363,4057203⟩,
  ⟨3792297,4057141⟩,
  ⟨3792231,4057079⟩,
  ⟨3792165,4057018⟩,
  ⟨3792099,4056956⟩,
  ⟨3792033,4056894⟩,
  ⟨3791967,4056832⟩,
  ⟨3791901,4056770⟩,
  ⟨3791835,4056708⟩,
  ⟨3791769,4056647⟩,
  ⟨3791703,4056585⟩,
  ⟨3791637,4056523⟩,
  ⟨3791571,4056461⟩,
  ⟨3791505,4056399⟩,
  ⟨3791439,4056338⟩,
  ⟨3791373,4056276⟩,
  ⟨3791307,4056214⟩,
  ⟨3791242,4056152⟩,
  ⟨3791176,4056091⟩,
  ⟨3791110,4056029⟩,
  ⟨3791044,4055967⟩,
  ⟨3790978,4055905⟩,
  ⟨3790912,4055844⟩,
  ⟨3790846,4055782⟩,
  ⟨3790781,4055720⟩,
  ⟨3790715,4055659⟩,
  ⟨3790649,4055597⟩,
  ⟨3790583,4055535⟩,
  ⟨3790517,4055474⟩,
  ⟨3790452,4055412⟩,
  ⟨3790386,4055350⟩,
  ⟨3790320,4055289⟩
]

theorem screenA387000Block07552_07584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07552 screenA387000Boundary07584 screenA387000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7552 screenA387000Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07584_07616 : List CellEndpoint := [
  ⟨3790254,4055227⟩,
  ⟨3790188,4055165⟩,
  ⟨3790123,4055104⟩,
  ⟨3790057,4055042⟩,
  ⟨3789991,4054981⟩,
  ⟨3789925,4054919⟩,
  ⟨3789860,4054857⟩,
  ⟨3789794,4054796⟩,
  ⟨3789728,4054734⟩,
  ⟨3789663,4054673⟩,
  ⟨3789597,4054611⟩,
  ⟨3789531,4054549⟩,
  ⟨3789465,4054488⟩,
  ⟨3789400,4054426⟩,
  ⟨3789334,4054365⟩,
  ⟨3789268,4054303⟩,
  ⟨3789203,4054242⟩,
  ⟨3789137,4054180⟩,
  ⟨3789071,4054119⟩,
  ⟨3789006,4054057⟩,
  ⟨3788940,4053996⟩,
  ⟨3788875,4053934⟩,
  ⟨3788809,4053873⟩,
  ⟨3788743,4053811⟩,
  ⟨3788678,4053750⟩,
  ⟨3788612,4053688⟩,
  ⟨3788547,4053627⟩,
  ⟨3788481,4053565⟩,
  ⟨3788415,4053504⟩,
  ⟨3788350,4053443⟩,
  ⟨3788284,4053381⟩,
  ⟨3788219,4053320⟩
]

theorem screenA387000Block07584_07616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07584 screenA387000Boundary07616 screenA387000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7584 screenA387000Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07616_07648 : List CellEndpoint := [
  ⟨3788153,4053258⟩,
  ⟨3788088,4053197⟩,
  ⟨3788022,4053135⟩,
  ⟨3787957,4053074⟩,
  ⟨3787891,4053013⟩,
  ⟨3787826,4052951⟩,
  ⟨3787760,4052890⟩,
  ⟨3787695,4052829⟩,
  ⟨3787629,4052767⟩,
  ⟨3787564,4052706⟩,
  ⟨3787498,4052645⟩,
  ⟨3787433,4052583⟩,
  ⟨3787367,4052522⟩,
  ⟨3787302,4052461⟩,
  ⟨3787237,4052399⟩,
  ⟨3787171,4052338⟩,
  ⟨3787106,4052277⟩,
  ⟨3787040,4052215⟩,
  ⟨3786975,4052154⟩,
  ⟨3786910,4052093⟩,
  ⟨3786844,4052032⟩,
  ⟨3786779,4051970⟩,
  ⟨3786713,4051909⟩,
  ⟨3786648,4051848⟩,
  ⟨3786583,4051787⟩,
  ⟨3786517,4051725⟩,
  ⟨3786452,4051664⟩,
  ⟨3786387,4051603⟩,
  ⟨3786321,4051542⟩,
  ⟨3786256,4051480⟩,
  ⟨3786191,4051419⟩,
  ⟨3786125,4051358⟩
]

theorem screenA387000Block07616_07648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07616 screenA387000Boundary07648 screenA387000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7616 screenA387000Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07648_07680 : List CellEndpoint := [
  ⟨3786060,4051297⟩,
  ⟨3785995,4051236⟩,
  ⟨3785929,4051175⟩,
  ⟨3785864,4051113⟩,
  ⟨3785799,4051052⟩,
  ⟨3785734,4050991⟩,
  ⟨3785668,4050930⟩,
  ⟨3785603,4050869⟩,
  ⟨3785538,4050808⟩,
  ⟨3785473,4050747⟩,
  ⟨3785407,4050685⟩,
  ⟨3785342,4050624⟩,
  ⟨3785277,4050563⟩,
  ⟨3785212,4050502⟩,
  ⟨3785147,4050441⟩,
  ⟨3785081,4050380⟩,
  ⟨3785016,4050319⟩,
  ⟨3784951,4050258⟩,
  ⟨3784886,4050197⟩,
  ⟨3784821,4050136⟩,
  ⟨3784756,4050075⟩,
  ⟨3784690,4050014⟩,
  ⟨3784625,4049953⟩,
  ⟨3784560,4049892⟩,
  ⟨3784495,4049831⟩,
  ⟨3784430,4049770⟩,
  ⟨3784365,4049709⟩,
  ⟨3784300,4049648⟩,
  ⟨3784235,4049587⟩,
  ⟨3784170,4049526⟩,
  ⟨3784104,4049465⟩,
  ⟨3784039,4049404⟩
]

theorem screenA387000Block07648_07680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07648 screenA387000Boundary07680 screenA387000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7648 screenA387000Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07168_07232 : List CellEndpoint := screenA387000Rows07168_07200++screenA387000Rows07200_07232
theorem screenA387000Block07168_07232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary07232 screenA387000Rows07168_07232 :=
  screenA387000Block07168_07200.append screenA387000Block07200_07232

def screenA387000Rows07232_07296 : List CellEndpoint := screenA387000Rows07232_07264++screenA387000Rows07264_07296
theorem screenA387000Block07232_07296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07232 screenA387000Boundary07296 screenA387000Rows07232_07296 :=
  screenA387000Block07232_07264.append screenA387000Block07264_07296

def screenA387000Rows07168_07296 : List CellEndpoint := screenA387000Rows07168_07232++screenA387000Rows07232_07296
theorem screenA387000Block07168_07296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary07296 screenA387000Rows07168_07296 :=
  screenA387000Block07168_07232.append screenA387000Block07232_07296

def screenA387000Rows07296_07360 : List CellEndpoint := screenA387000Rows07296_07328++screenA387000Rows07328_07360
theorem screenA387000Block07296_07360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07296 screenA387000Boundary07360 screenA387000Rows07296_07360 :=
  screenA387000Block07296_07328.append screenA387000Block07328_07360

def screenA387000Rows07360_07424 : List CellEndpoint := screenA387000Rows07360_07392++screenA387000Rows07392_07424
theorem screenA387000Block07360_07424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07360 screenA387000Boundary07424 screenA387000Rows07360_07424 :=
  screenA387000Block07360_07392.append screenA387000Block07392_07424

def screenA387000Rows07296_07424 : List CellEndpoint := screenA387000Rows07296_07360++screenA387000Rows07360_07424
theorem screenA387000Block07296_07424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07296 screenA387000Boundary07424 screenA387000Rows07296_07424 :=
  screenA387000Block07296_07360.append screenA387000Block07360_07424

def screenA387000Rows07168_07424 : List CellEndpoint := screenA387000Rows07168_07296++screenA387000Rows07296_07424
theorem screenA387000Block07168_07424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary07424 screenA387000Rows07168_07424 :=
  screenA387000Block07168_07296.append screenA387000Block07296_07424

def screenA387000Rows07424_07488 : List CellEndpoint := screenA387000Rows07424_07456++screenA387000Rows07456_07488
theorem screenA387000Block07424_07488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07424 screenA387000Boundary07488 screenA387000Rows07424_07488 :=
  screenA387000Block07424_07456.append screenA387000Block07456_07488

def screenA387000Rows07488_07552 : List CellEndpoint := screenA387000Rows07488_07520++screenA387000Rows07520_07552
theorem screenA387000Block07488_07552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07488 screenA387000Boundary07552 screenA387000Rows07488_07552 :=
  screenA387000Block07488_07520.append screenA387000Block07520_07552

def screenA387000Rows07424_07552 : List CellEndpoint := screenA387000Rows07424_07488++screenA387000Rows07488_07552
theorem screenA387000Block07424_07552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07424 screenA387000Boundary07552 screenA387000Rows07424_07552 :=
  screenA387000Block07424_07488.append screenA387000Block07488_07552

def screenA387000Rows07552_07616 : List CellEndpoint := screenA387000Rows07552_07584++screenA387000Rows07584_07616
theorem screenA387000Block07552_07616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07552 screenA387000Boundary07616 screenA387000Rows07552_07616 :=
  screenA387000Block07552_07584.append screenA387000Block07584_07616

def screenA387000Rows07616_07680 : List CellEndpoint := screenA387000Rows07616_07648++screenA387000Rows07648_07680
theorem screenA387000Block07616_07680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07616 screenA387000Boundary07680 screenA387000Rows07616_07680 :=
  screenA387000Block07616_07648.append screenA387000Block07648_07680

def screenA387000Rows07552_07680 : List CellEndpoint := screenA387000Rows07552_07616++screenA387000Rows07616_07680
theorem screenA387000Block07552_07680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07552 screenA387000Boundary07680 screenA387000Rows07552_07680 :=
  screenA387000Block07552_07616.append screenA387000Block07616_07680

def screenA387000Rows07424_07680 : List CellEndpoint := screenA387000Rows07424_07552++screenA387000Rows07552_07680
theorem screenA387000Block07424_07680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07424 screenA387000Boundary07680 screenA387000Rows07424_07680 :=
  screenA387000Block07424_07552.append screenA387000Block07552_07680

def screenA387000Rows07168_07680 : List CellEndpoint := screenA387000Rows07168_07424++screenA387000Rows07424_07680
theorem screenA387000Block07168_07680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary07680 screenA387000Rows07168_07680 :=
  screenA387000Block07168_07424.append screenA387000Block07424_07680

end V8.RealModel.ScreenGrid
