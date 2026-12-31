import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows11264_11296 : List CellEndpoint := [
  ⟨3683820,3957385⟩,
  ⟨3683774,3957342⟩,
  ⟨3683728,3957300⟩,
  ⟨3683681,3957257⟩,
  ⟨3683635,3957215⟩,
  ⟨3683589,3957173⟩,
  ⟨3683542,3957130⟩,
  ⟨3683496,3957088⟩,
  ⟨3683450,3957045⟩,
  ⟨3683404,3957003⟩,
  ⟨3683357,3956961⟩,
  ⟨3683311,3956918⟩,
  ⟨3683265,3956876⟩,
  ⟨3683219,3956833⟩,
  ⟨3683172,3956791⟩,
  ⟨3683126,3956749⟩,
  ⟨3683080,3956706⟩,
  ⟨3683034,3956664⟩,
  ⟨3682987,3956621⟩,
  ⟨3682941,3956579⟩,
  ⟨3682895,3956537⟩,
  ⟨3682849,3956494⟩,
  ⟨3682802,3956452⟩,
  ⟨3682756,3956410⟩,
  ⟨3682710,3956367⟩,
  ⟨3682664,3956325⟩,
  ⟨3682617,3956283⟩,
  ⟨3682571,3956240⟩,
  ⟨3682525,3956198⟩,
  ⟨3682479,3956156⟩,
  ⟨3682433,3956113⟩,
  ⟨3682386,3956071⟩
]

theorem screenB552400Block11264_11296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary11296 screenB552400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11264 screenB552400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11296_11328 : List CellEndpoint := [
  ⟨3682340,3956029⟩,
  ⟨3682294,3955986⟩,
  ⟨3682248,3955944⟩,
  ⟨3682202,3955902⟩,
  ⟨3682155,3955859⟩,
  ⟨3682109,3955817⟩,
  ⟨3682063,3955775⟩,
  ⟨3682017,3955733⟩,
  ⟨3681971,3955690⟩,
  ⟨3681925,3955648⟩,
  ⟨3681878,3955606⟩,
  ⟨3681832,3955563⟩,
  ⟨3681786,3955521⟩,
  ⟨3681740,3955479⟩,
  ⟨3681694,3955437⟩,
  ⟨3681648,3955394⟩,
  ⟨3681601,3955352⟩,
  ⟨3681555,3955310⟩,
  ⟨3681509,3955267⟩,
  ⟨3681463,3955225⟩,
  ⟨3681417,3955183⟩,
  ⟨3681371,3955141⟩,
  ⟨3681325,3955098⟩,
  ⟨3681278,3955056⟩,
  ⟨3681232,3955014⟩,
  ⟨3681186,3954972⟩,
  ⟨3681140,3954929⟩,
  ⟨3681094,3954887⟩,
  ⟨3681048,3954845⟩,
  ⟨3681002,3954803⟩,
  ⟨3680956,3954761⟩,
  ⟨3680910,3954718⟩
]

theorem screenB552400Block11296_11328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11296 screenB552400Boundary11328 screenB552400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11296 screenB552400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11328_11360 : List CellEndpoint := [
  ⟨3680863,3954676⟩,
  ⟨3680817,3954634⟩,
  ⟨3680771,3954592⟩,
  ⟨3680725,3954550⟩,
  ⟨3680679,3954507⟩,
  ⟨3680633,3954465⟩,
  ⟨3680587,3954423⟩,
  ⟨3680541,3954381⟩,
  ⟨3680495,3954339⟩,
  ⟨3680449,3954296⟩,
  ⟨3680403,3954254⟩,
  ⟨3680357,3954212⟩,
  ⟨3680310,3954170⟩,
  ⟨3680264,3954128⟩,
  ⟨3680218,3954085⟩,
  ⟨3680172,3954043⟩,
  ⟨3680126,3954001⟩,
  ⟨3680080,3953959⟩,
  ⟨3680034,3953917⟩,
  ⟨3679988,3953875⟩,
  ⟨3679942,3953833⟩,
  ⟨3679896,3953790⟩,
  ⟨3679850,3953748⟩,
  ⟨3679804,3953706⟩,
  ⟨3679758,3953664⟩,
  ⟨3679712,3953622⟩,
  ⟨3679666,3953580⟩,
  ⟨3679620,3953538⟩,
  ⟨3679574,3953495⟩,
  ⟨3679528,3953453⟩,
  ⟨3679482,3953411⟩,
  ⟨3679436,3953369⟩
]

theorem screenB552400Block11328_11360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11328 screenB552400Boundary11360 screenB552400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11328 screenB552400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11360_11392 : List CellEndpoint := [
  ⟨3679390,3953327⟩,
  ⟨3679344,3953285⟩,
  ⟨3679298,3953243⟩,
  ⟨3679252,3953201⟩,
  ⟨3679206,3953159⟩,
  ⟨3679160,3953117⟩,
  ⟨3679114,3953074⟩,
  ⟨3679068,3953032⟩,
  ⟨3679022,3952990⟩,
  ⟨3678976,3952948⟩,
  ⟨3678930,3952906⟩,
  ⟨3678884,3952864⟩,
  ⟨3678838,3952822⟩,
  ⟨3678792,3952780⟩,
  ⟨3678746,3952738⟩,
  ⟨3678701,3952696⟩,
  ⟨3678655,3952654⟩,
  ⟨3678609,3952612⟩,
  ⟨3678563,3952570⟩,
  ⟨3678517,3952528⟩,
  ⟨3678471,3952486⟩,
  ⟨3678425,3952444⟩,
  ⟨3678379,3952401⟩,
  ⟨3678333,3952359⟩,
  ⟨3678287,3952317⟩,
  ⟨3678241,3952275⟩,
  ⟨3678195,3952233⟩,
  ⟨3678149,3952191⟩,
  ⟨3678104,3952149⟩,
  ⟨3678058,3952107⟩,
  ⟨3678012,3952065⟩,
  ⟨3677966,3952023⟩
]

theorem screenB552400Block11360_11392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11360 screenB552400Boundary11392 screenB552400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11360 screenB552400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11392_11424 : List CellEndpoint := [
  ⟨3677920,3951981⟩,
  ⟨3677874,3951939⟩,
  ⟨3677828,3951897⟩,
  ⟨3677782,3951855⟩,
  ⟨3677736,3951813⟩,
  ⟨3677691,3951771⟩,
  ⟨3677645,3951729⟩,
  ⟨3677599,3951687⟩,
  ⟨3677553,3951645⟩,
  ⟨3677507,3951603⟩,
  ⟨3677461,3951561⟩,
  ⟨3677415,3951519⟩,
  ⟨3677370,3951477⟩,
  ⟨3677324,3951436⟩,
  ⟨3677278,3951394⟩,
  ⟨3677232,3951352⟩,
  ⟨3677186,3951310⟩,
  ⟨3677140,3951268⟩,
  ⟨3677095,3951226⟩,
  ⟨3677049,3951184⟩,
  ⟨3677003,3951142⟩,
  ⟨3676957,3951100⟩,
  ⟨3676911,3951058⟩,
  ⟨3676865,3951016⟩,
  ⟨3676820,3950974⟩,
  ⟨3676774,3950932⟩,
  ⟨3676728,3950890⟩,
  ⟨3676682,3950848⟩,
  ⟨3676636,3950807⟩,
  ⟨3676591,3950765⟩,
  ⟨3676545,3950723⟩,
  ⟨3676499,3950681⟩
]

theorem screenB552400Block11392_11424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11392 screenB552400Boundary11424 screenB552400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11392 screenB552400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11424_11456 : List CellEndpoint := [
  ⟨3676453,3950639⟩,
  ⟨3676408,3950597⟩,
  ⟨3676362,3950555⟩,
  ⟨3676316,3950513⟩,
  ⟨3676270,3950471⟩,
  ⟨3676224,3950429⟩,
  ⟨3676179,3950388⟩,
  ⟨3676133,3950346⟩,
  ⟨3676087,3950304⟩,
  ⟨3676041,3950262⟩,
  ⟨3675996,3950220⟩,
  ⟨3675950,3950178⟩,
  ⟨3675904,3950136⟩,
  ⟨3675858,3950095⟩,
  ⟨3675813,3950053⟩,
  ⟨3675767,3950011⟩,
  ⟨3675721,3949969⟩,
  ⟨3675675,3949927⟩,
  ⟨3675630,3949885⟩,
  ⟨3675584,3949843⟩,
  ⟨3675538,3949802⟩,
  ⟨3675493,3949760⟩,
  ⟨3675447,3949718⟩,
  ⟨3675401,3949676⟩,
  ⟨3675355,3949634⟩,
  ⟨3675310,3949592⟩,
  ⟨3675264,3949551⟩,
  ⟨3675218,3949509⟩,
  ⟨3675173,3949467⟩,
  ⟨3675127,3949425⟩,
  ⟨3675081,3949383⟩,
  ⟨3675035,3949342⟩
]

theorem screenB552400Block11424_11456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11424 screenB552400Boundary11456 screenB552400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11424 screenB552400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11456_11488 : List CellEndpoint := [
  ⟨3674990,3949300⟩,
  ⟨3674944,3949258⟩,
  ⟨3674898,3949216⟩,
  ⟨3674853,3949174⟩,
  ⟨3674807,3949133⟩,
  ⟨3674761,3949091⟩,
  ⟨3674716,3949049⟩,
  ⟨3674670,3949007⟩,
  ⟨3674624,3948966⟩,
  ⟨3674579,3948924⟩,
  ⟨3674533,3948882⟩,
  ⟨3674487,3948840⟩,
  ⟨3674442,3948799⟩,
  ⟨3674396,3948757⟩,
  ⟨3674350,3948715⟩,
  ⟨3674305,3948673⟩,
  ⟨3674259,3948632⟩,
  ⟨3674214,3948590⟩,
  ⟨3674168,3948548⟩,
  ⟨3674122,3948506⟩,
  ⟨3674077,3948465⟩,
  ⟨3674031,3948423⟩,
  ⟨3673985,3948381⟩,
  ⟨3673940,3948339⟩,
  ⟨3673894,3948298⟩,
  ⟨3673849,3948256⟩,
  ⟨3673803,3948214⟩,
  ⟨3673757,3948173⟩,
  ⟨3673712,3948131⟩,
  ⟨3673666,3948089⟩,
  ⟨3673621,3948048⟩,
  ⟨3673575,3948006⟩
]

theorem screenB552400Block11456_11488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11456 screenB552400Boundary11488 screenB552400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11456 screenB552400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11488_11520 : List CellEndpoint := [
  ⟨3673529,3947964⟩,
  ⟨3673484,3947922⟩,
  ⟨3673438,3947881⟩,
  ⟨3673393,3947839⟩,
  ⟨3673347,3947797⟩,
  ⟨3673302,3947756⟩,
  ⟨3673256,3947714⟩,
  ⟨3673210,3947672⟩,
  ⟨3673165,3947631⟩,
  ⟨3673119,3947589⟩,
  ⟨3673074,3947547⟩,
  ⟨3673028,3947506⟩,
  ⟨3672983,3947464⟩,
  ⟨3672937,3947422⟩,
  ⟨3672892,3947381⟩,
  ⟨3672846,3947339⟩,
  ⟨3672801,3947298⟩,
  ⟨3672755,3947256⟩,
  ⟨3672710,3947214⟩,
  ⟨3672664,3947173⟩,
  ⟨3672618,3947131⟩,
  ⟨3672573,3947089⟩,
  ⟨3672527,3947048⟩,
  ⟨3672482,3947006⟩,
  ⟨3672436,3946965⟩,
  ⟨3672391,3946923⟩,
  ⟨3672345,3946881⟩,
  ⟨3672300,3946840⟩,
  ⟨3672254,3946798⟩,
  ⟨3672209,3946757⟩,
  ⟨3672164,3946715⟩,
  ⟨3672118,3946673⟩
]

theorem screenB552400Block11488_11520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11488 screenB552400Boundary11520 screenB552400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11488 screenB552400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11520_11552 : List CellEndpoint := [
  ⟨3672073,3946632⟩,
  ⟨3672027,3946590⟩,
  ⟨3671982,3946549⟩,
  ⟨3671936,3946507⟩,
  ⟨3671891,3946465⟩,
  ⟨3671845,3946424⟩,
  ⟨3671800,3946382⟩,
  ⟨3671754,3946341⟩,
  ⟨3671709,3946299⟩,
  ⟨3671663,3946258⟩,
  ⟨3671618,3946216⟩,
  ⟨3671573,3946175⟩,
  ⟨3671527,3946133⟩,
  ⟨3671482,3946091⟩,
  ⟨3671436,3946050⟩,
  ⟨3671391,3946008⟩,
  ⟨3671345,3945967⟩,
  ⟨3671300,3945925⟩,
  ⟨3671254,3945884⟩,
  ⟨3671209,3945842⟩,
  ⟨3671164,3945801⟩,
  ⟨3671118,3945759⟩,
  ⟨3671073,3945718⟩,
  ⟨3671027,3945676⟩,
  ⟨3670982,3945635⟩,
  ⟨3670937,3945593⟩,
  ⟨3670891,3945552⟩,
  ⟨3670846,3945510⟩,
  ⟨3670800,3945469⟩,
  ⟨3670755,3945427⟩,
  ⟨3670710,3945386⟩,
  ⟨3670664,3945344⟩
]

theorem screenB552400Block11520_11552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11520 screenB552400Boundary11552 screenB552400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11520 screenB552400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11552_11584 : List CellEndpoint := [
  ⟨3670619,3945303⟩,
  ⟨3670573,3945261⟩,
  ⟨3670528,3945220⟩,
  ⟨3670483,3945178⟩,
  ⟨3670437,3945137⟩,
  ⟨3670392,3945095⟩,
  ⟨3670347,3945054⟩,
  ⟨3670301,3945012⟩,
  ⟨3670256,3944971⟩,
  ⟨3670211,3944929⟩,
  ⟨3670165,3944888⟩,
  ⟨3670120,3944847⟩,
  ⟨3670074,3944805⟩,
  ⟨3670029,3944764⟩,
  ⟨3669984,3944722⟩,
  ⟨3669938,3944681⟩,
  ⟨3669893,3944639⟩,
  ⟨3669848,3944598⟩,
  ⟨3669802,3944556⟩,
  ⟨3669757,3944515⟩,
  ⟨3669712,3944474⟩,
  ⟨3669666,3944432⟩,
  ⟨3669621,3944391⟩,
  ⟨3669576,3944349⟩,
  ⟨3669531,3944308⟩,
  ⟨3669485,3944267⟩,
  ⟨3669440,3944225⟩,
  ⟨3669395,3944184⟩,
  ⟨3669349,3944142⟩,
  ⟨3669304,3944101⟩,
  ⟨3669259,3944060⟩,
  ⟨3669213,3944018⟩
]

theorem screenB552400Block11552_11584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11552 screenB552400Boundary11584 screenB552400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11552 screenB552400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11584_11616 : List CellEndpoint := [
  ⟨3669168,3943977⟩,
  ⟨3669123,3943935⟩,
  ⟨3669078,3943894⟩,
  ⟨3669032,3943853⟩,
  ⟨3668987,3943811⟩,
  ⟨3668942,3943770⟩,
  ⟨3668897,3943729⟩,
  ⟨3668851,3943687⟩,
  ⟨3668806,3943646⟩,
  ⟨3668761,3943605⟩,
  ⟨3668716,3943563⟩,
  ⟨3668670,3943522⟩,
  ⟨3668625,3943480⟩,
  ⟨3668580,3943439⟩,
  ⟨3668535,3943398⟩,
  ⟨3668489,3943356⟩,
  ⟨3668444,3943315⟩,
  ⟨3668399,3943274⟩,
  ⟨3668354,3943232⟩,
  ⟨3668308,3943191⟩,
  ⟨3668263,3943150⟩,
  ⟨3668218,3943109⟩,
  ⟨3668173,3943067⟩,
  ⟨3668128,3943026⟩,
  ⟨3668082,3942985⟩,
  ⟨3668037,3942943⟩,
  ⟨3667992,3942902⟩,
  ⟨3667947,3942861⟩,
  ⟨3667902,3942819⟩,
  ⟨3667856,3942778⟩,
  ⟨3667811,3942737⟩,
  ⟨3667766,3942696⟩
]

theorem screenB552400Block11584_11616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11584 screenB552400Boundary11616 screenB552400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11584 screenB552400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11616_11648 : List CellEndpoint := [
  ⟨3667721,3942654⟩,
  ⟨3667676,3942613⟩,
  ⟨3667631,3942572⟩,
  ⟨3667585,3942530⟩,
  ⟨3667540,3942489⟩,
  ⟨3667495,3942448⟩,
  ⟨3667450,3942407⟩,
  ⟨3667405,3942365⟩,
  ⟨3667360,3942324⟩,
  ⟨3667314,3942283⟩,
  ⟨3667269,3942242⟩,
  ⟨3667224,3942200⟩,
  ⟨3667179,3942159⟩,
  ⟨3667134,3942118⟩,
  ⟨3667089,3942077⟩,
  ⟨3667044,3942035⟩,
  ⟨3666998,3941994⟩,
  ⟨3666953,3941953⟩,
  ⟨3666908,3941912⟩,
  ⟨3666863,3941870⟩,
  ⟨3666818,3941829⟩,
  ⟨3666773,3941788⟩,
  ⟨3666728,3941747⟩,
  ⟨3666683,3941706⟩,
  ⟨3666637,3941664⟩,
  ⟨3666592,3941623⟩,
  ⟨3666547,3941582⟩,
  ⟨3666502,3941541⟩,
  ⟨3666457,3941500⟩,
  ⟨3666412,3941458⟩,
  ⟨3666367,3941417⟩,
  ⟨3666322,3941376⟩
]

theorem screenB552400Block11616_11648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11616 screenB552400Boundary11648 screenB552400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11616 screenB552400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11648_11680 : List CellEndpoint := [
  ⟨3666277,3941335⟩,
  ⟨3666232,3941294⟩,
  ⟨3666187,3941253⟩,
  ⟨3666142,3941211⟩,
  ⟨3666096,3941170⟩,
  ⟨3666051,3941129⟩,
  ⟨3666006,3941088⟩,
  ⟨3665961,3941047⟩,
  ⟨3665916,3941006⟩,
  ⟨3665871,3940964⟩,
  ⟨3665826,3940923⟩,
  ⟨3665781,3940882⟩,
  ⟨3665736,3940841⟩,
  ⟨3665691,3940800⟩,
  ⟨3665646,3940759⟩,
  ⟨3665601,3940718⟩,
  ⟨3665556,3940676⟩,
  ⟨3665511,3940635⟩,
  ⟨3665466,3940594⟩,
  ⟨3665421,3940553⟩,
  ⟨3665376,3940512⟩,
  ⟨3665331,3940471⟩,
  ⟨3665286,3940430⟩,
  ⟨3665241,3940389⟩,
  ⟨3665196,3940348⟩,
  ⟨3665151,3940306⟩,
  ⟨3665106,3940265⟩,
  ⟨3665061,3940224⟩,
  ⟨3665016,3940183⟩,
  ⟨3664971,3940142⟩,
  ⟨3664926,3940101⟩,
  ⟨3664881,3940060⟩
]

theorem screenB552400Block11648_11680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11648 screenB552400Boundary11680 screenB552400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11648 screenB552400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11680_11712 : List CellEndpoint := [
  ⟨3664836,3940019⟩,
  ⟨3664791,3939978⟩,
  ⟨3664746,3939937⟩,
  ⟨3664701,3939896⟩,
  ⟨3664656,3939855⟩,
  ⟨3664611,3939813⟩,
  ⟨3664566,3939772⟩,
  ⟨3664521,3939731⟩,
  ⟨3664476,3939690⟩,
  ⟨3664431,3939649⟩,
  ⟨3664386,3939608⟩,
  ⟨3664341,3939567⟩,
  ⟨3664296,3939526⟩,
  ⟨3664251,3939485⟩,
  ⟨3664206,3939444⟩,
  ⟨3664161,3939403⟩,
  ⟨3664116,3939362⟩,
  ⟨3664071,3939321⟩,
  ⟨3664026,3939280⟩,
  ⟨3663981,3939239⟩,
  ⟨3663937,3939198⟩,
  ⟨3663892,3939157⟩,
  ⟨3663847,3939116⟩,
  ⟨3663802,3939075⟩,
  ⟨3663757,3939034⟩,
  ⟨3663712,3938993⟩,
  ⟨3663667,3938952⟩,
  ⟨3663622,3938911⟩,
  ⟨3663577,3938870⟩,
  ⟨3663532,3938829⟩,
  ⟨3663487,3938788⟩,
  ⟨3663443,3938747⟩
]

theorem screenB552400Block11680_11712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11680 screenB552400Boundary11712 screenB552400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11680 screenB552400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11712_11744 : List CellEndpoint := [
  ⟨3663398,3938706⟩,
  ⟨3663353,3938665⟩,
  ⟨3663308,3938624⟩,
  ⟨3663263,3938583⟩,
  ⟨3663218,3938542⟩,
  ⟨3663173,3938501⟩,
  ⟨3663128,3938460⟩,
  ⟨3663084,3938419⟩,
  ⟨3663039,3938378⟩,
  ⟨3662994,3938337⟩,
  ⟨3662949,3938296⟩,
  ⟨3662904,3938255⟩,
  ⟨3662859,3938214⟩,
  ⟨3662814,3938173⟩,
  ⟨3662770,3938133⟩,
  ⟨3662725,3938092⟩,
  ⟨3662680,3938051⟩,
  ⟨3662635,3938010⟩,
  ⟨3662590,3937969⟩,
  ⟨3662545,3937928⟩,
  ⟨3662501,3937887⟩,
  ⟨3662456,3937846⟩,
  ⟨3662411,3937805⟩,
  ⟨3662366,3937764⟩,
  ⟨3662321,3937723⟩,
  ⟨3662277,3937682⟩,
  ⟨3662232,3937642⟩,
  ⟨3662187,3937601⟩,
  ⟨3662142,3937560⟩,
  ⟨3662097,3937519⟩,
  ⟨3662053,3937478⟩,
  ⟨3662008,3937437⟩
]

theorem screenB552400Block11712_11744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11712 screenB552400Boundary11744 screenB552400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11712 screenB552400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11744_11776 : List CellEndpoint := [
  ⟨3661963,3937396⟩,
  ⟨3661918,3937355⟩,
  ⟨3661873,3937314⟩,
  ⟨3661829,3937274⟩,
  ⟨3661784,3937233⟩,
  ⟨3661739,3937192⟩,
  ⟨3661694,3937151⟩,
  ⟨3661650,3937110⟩,
  ⟨3661605,3937069⟩,
  ⟨3661560,3937028⟩,
  ⟨3661515,3936988⟩,
  ⟨3661471,3936947⟩,
  ⟨3661426,3936906⟩,
  ⟨3661381,3936865⟩,
  ⟨3661336,3936824⟩,
  ⟨3661292,3936783⟩,
  ⟨3661247,3936743⟩,
  ⟨3661202,3936702⟩,
  ⟨3661157,3936661⟩,
  ⟨3661113,3936620⟩,
  ⟨3661068,3936579⟩,
  ⟨3661023,3936538⟩,
  ⟨3660979,3936498⟩,
  ⟨3660934,3936457⟩,
  ⟨3660889,3936416⟩,
  ⟨3660844,3936375⟩,
  ⟨3660800,3936334⟩,
  ⟨3660755,3936294⟩,
  ⟨3660710,3936253⟩,
  ⟨3660666,3936212⟩,
  ⟨3660621,3936171⟩,
  ⟨3660576,3936130⟩
]

theorem screenB552400Block11744_11776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11744 screenB552400Boundary11776 screenB552400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11744 screenB552400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11776_11808 : List CellEndpoint := [
  ⟨3660532,3936090⟩,
  ⟨3660487,3936049⟩,
  ⟨3660442,3936008⟩,
  ⟨3660397,3935967⟩,
  ⟨3660353,3935927⟩,
  ⟨3660308,3935886⟩,
  ⟨3660263,3935845⟩,
  ⟨3660219,3935804⟩,
  ⟨3660174,3935763⟩,
  ⟨3660129,3935723⟩,
  ⟨3660085,3935682⟩,
  ⟨3660040,3935641⟩,
  ⟨3659995,3935601⟩,
  ⟨3659951,3935560⟩,
  ⟨3659906,3935519⟩,
  ⟨3659862,3935478⟩,
  ⟨3659817,3935438⟩,
  ⟨3659772,3935397⟩,
  ⟨3659728,3935356⟩,
  ⟨3659683,3935315⟩,
  ⟨3659638,3935275⟩,
  ⟨3659594,3935234⟩,
  ⟨3659549,3935193⟩,
  ⟨3659504,3935153⟩,
  ⟨3659460,3935112⟩,
  ⟨3659415,3935071⟩,
  ⟨3659371,3935030⟩,
  ⟨3659326,3934990⟩,
  ⟨3659281,3934949⟩,
  ⟨3659237,3934908⟩,
  ⟨3659192,3934868⟩,
  ⟨3659148,3934827⟩
]

theorem screenB552400Block11776_11808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11776 screenB552400Boundary11808 screenB552400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11776 screenB552400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11808_11840 : List CellEndpoint := [
  ⟨3659103,3934786⟩,
  ⟨3659058,3934746⟩,
  ⟨3659014,3934705⟩,
  ⟨3658969,3934664⟩,
  ⟨3658925,3934624⟩,
  ⟨3658880,3934583⟩,
  ⟨3658835,3934542⟩,
  ⟨3658791,3934502⟩,
  ⟨3658746,3934461⟩,
  ⟨3658702,3934420⟩,
  ⟨3658657,3934380⟩,
  ⟨3658613,3934339⟩,
  ⟨3658568,3934298⟩,
  ⟨3658523,3934258⟩,
  ⟨3658479,3934217⟩,
  ⟨3658434,3934176⟩,
  ⟨3658390,3934136⟩,
  ⟨3658345,3934095⟩,
  ⟨3658301,3934054⟩,
  ⟨3658256,3934014⟩,
  ⟨3658212,3933973⟩,
  ⟨3658167,3933933⟩,
  ⟨3658122,3933892⟩,
  ⟨3658078,3933851⟩,
  ⟨3658033,3933811⟩,
  ⟨3657989,3933770⟩,
  ⟨3657944,3933730⟩,
  ⟨3657900,3933689⟩,
  ⟨3657855,3933648⟩,
  ⟨3657811,3933608⟩,
  ⟨3657766,3933567⟩,
  ⟨3657722,3933527⟩
]

theorem screenB552400Block11808_11840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11808 screenB552400Boundary11840 screenB552400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11808 screenB552400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11840_11872 : List CellEndpoint := [
  ⟨3657677,3933486⟩,
  ⟨3657633,3933445⟩,
  ⟨3657588,3933405⟩,
  ⟨3657544,3933364⟩,
  ⟨3657499,3933324⟩,
  ⟨3657455,3933283⟩,
  ⟨3657410,3933243⟩,
  ⟨3657366,3933202⟩,
  ⟨3657321,3933161⟩,
  ⟨3657277,3933121⟩,
  ⟨3657232,3933080⟩,
  ⟨3657188,3933040⟩,
  ⟨3657144,3932999⟩,
  ⟨3657099,3932959⟩,
  ⟨3657055,3932918⟩,
  ⟨3657010,3932878⟩,
  ⟨3656966,3932837⟩,
  ⟨3656921,3932797⟩,
  ⟨3656877,3932756⟩,
  ⟨3656832,3932715⟩,
  ⟨3656788,3932675⟩,
  ⟨3656744,3932634⟩,
  ⟨3656699,3932594⟩,
  ⟨3656655,3932553⟩,
  ⟨3656610,3932513⟩,
  ⟨3656566,3932472⟩,
  ⟨3656521,3932432⟩,
  ⟨3656477,3932391⟩,
  ⟨3656433,3932351⟩,
  ⟨3656388,3932310⟩,
  ⟨3656344,3932270⟩,
  ⟨3656299,3932229⟩
]

theorem screenB552400Block11840_11872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11840 screenB552400Boundary11872 screenB552400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11840 screenB552400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11872_11904 : List CellEndpoint := [
  ⟨3656255,3932189⟩,
  ⟨3656211,3932148⟩,
  ⟨3656166,3932108⟩,
  ⟨3656122,3932067⟩,
  ⟨3656077,3932027⟩,
  ⟨3656033,3931987⟩,
  ⟨3655989,3931946⟩,
  ⟨3655944,3931906⟩,
  ⟨3655900,3931865⟩,
  ⟨3655855,3931825⟩,
  ⟨3655811,3931784⟩,
  ⟨3655767,3931744⟩,
  ⟨3655722,3931703⟩,
  ⟨3655678,3931663⟩,
  ⟨3655634,3931622⟩,
  ⟨3655589,3931582⟩,
  ⟨3655545,3931542⟩,
  ⟨3655501,3931501⟩,
  ⟨3655456,3931461⟩,
  ⟨3655412,3931420⟩,
  ⟨3655367,3931380⟩,
  ⟨3655323,3931339⟩,
  ⟨3655279,3931299⟩,
  ⟨3655234,3931259⟩,
  ⟨3655190,3931218⟩,
  ⟨3655146,3931178⟩,
  ⟨3655101,3931137⟩,
  ⟨3655057,3931097⟩,
  ⟨3655013,3931056⟩,
  ⟨3654969,3931016⟩,
  ⟨3654924,3930976⟩,
  ⟨3654880,3930935⟩
]

theorem screenB552400Block11872_11904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11872 screenB552400Boundary11904 screenB552400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11872 screenB552400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11904_11936 : List CellEndpoint := [
  ⟨3654836,3930895⟩,
  ⟨3654791,3930854⟩,
  ⟨3654747,3930814⟩,
  ⟨3654703,3930774⟩,
  ⟨3654658,3930733⟩,
  ⟨3654614,3930693⟩,
  ⟨3654570,3930653⟩,
  ⟨3654526,3930612⟩,
  ⟨3654481,3930572⟩,
  ⟨3654437,3930532⟩,
  ⟨3654393,3930491⟩,
  ⟨3654348,3930451⟩,
  ⟨3654304,3930410⟩,
  ⟨3654260,3930370⟩,
  ⟨3654216,3930330⟩,
  ⟨3654171,3930289⟩,
  ⟨3654127,3930249⟩,
  ⟨3654083,3930209⟩,
  ⟨3654039,3930168⟩,
  ⟨3653994,3930128⟩,
  ⟨3653950,3930088⟩,
  ⟨3653906,3930047⟩,
  ⟨3653862,3930007⟩,
  ⟨3653817,3929967⟩,
  ⟨3653773,3929926⟩,
  ⟨3653729,3929886⟩,
  ⟨3653685,3929846⟩,
  ⟨3653641,3929805⟩,
  ⟨3653596,3929765⟩,
  ⟨3653552,3929725⟩,
  ⟨3653508,3929685⟩,
  ⟨3653464,3929644⟩
]

theorem screenB552400Block11904_11936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11904 screenB552400Boundary11936 screenB552400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11904 screenB552400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11936_11968 : List CellEndpoint := [
  ⟨3653419,3929604⟩,
  ⟨3653375,3929564⟩,
  ⟨3653331,3929523⟩,
  ⟨3653287,3929483⟩,
  ⟨3653243,3929443⟩,
  ⟨3653198,3929403⟩,
  ⟨3653154,3929362⟩,
  ⟨3653110,3929322⟩,
  ⟨3653066,3929282⟩,
  ⟨3653022,3929241⟩,
  ⟨3652977,3929201⟩,
  ⟨3652933,3929161⟩,
  ⟨3652889,3929121⟩,
  ⟨3652845,3929080⟩,
  ⟨3652801,3929040⟩,
  ⟨3652757,3929000⟩,
  ⟨3652712,3928960⟩,
  ⟨3652668,3928919⟩,
  ⟨3652624,3928879⟩,
  ⟨3652580,3928839⟩,
  ⟨3652536,3928799⟩,
  ⟨3652492,3928758⟩,
  ⟨3652447,3928718⟩,
  ⟨3652403,3928678⟩,
  ⟨3652359,3928638⟩,
  ⟨3652315,3928598⟩,
  ⟨3652271,3928557⟩,
  ⟨3652227,3928517⟩,
  ⟨3652182,3928477⟩,
  ⟨3652138,3928437⟩,
  ⟨3652094,3928397⟩,
  ⟨3652050,3928356⟩
]

theorem screenB552400Block11936_11968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11936 screenB552400Boundary11968 screenB552400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11936 screenB552400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11968_12000 : List CellEndpoint := [
  ⟨3652006,3928316⟩,
  ⟨3651962,3928276⟩,
  ⟨3651918,3928236⟩,
  ⟨3651874,3928196⟩,
  ⟨3651830,3928155⟩,
  ⟨3651785,3928115⟩,
  ⟨3651741,3928075⟩,
  ⟨3651697,3928035⟩,
  ⟨3651653,3927995⟩,
  ⟨3651609,3927954⟩,
  ⟨3651565,3927914⟩,
  ⟨3651521,3927874⟩,
  ⟨3651477,3927834⟩,
  ⟨3651433,3927794⟩,
  ⟨3651389,3927754⟩,
  ⟨3651344,3927713⟩,
  ⟨3651300,3927673⟩,
  ⟨3651256,3927633⟩,
  ⟨3651212,3927593⟩,
  ⟨3651168,3927553⟩,
  ⟨3651124,3927513⟩,
  ⟨3651080,3927473⟩,
  ⟨3651036,3927433⟩,
  ⟨3650992,3927392⟩,
  ⟨3650948,3927352⟩,
  ⟨3650904,3927312⟩,
  ⟨3650860,3927272⟩,
  ⟨3650816,3927232⟩,
  ⟨3650772,3927192⟩,
  ⟨3650728,3927152⟩,
  ⟨3650684,3927112⟩,
  ⟨3650640,3927071⟩
]

theorem screenB552400Block11968_12000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11968 screenB552400Boundary12000 screenB552400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11968 screenB552400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12000_12032 : List CellEndpoint := [
  ⟨3650596,3927031⟩,
  ⟨3650552,3926991⟩,
  ⟨3650508,3926951⟩,
  ⟨3650464,3926911⟩,
  ⟨3650419,3926871⟩,
  ⟨3650375,3926831⟩,
  ⟨3650331,3926791⟩,
  ⟨3650287,3926751⟩,
  ⟨3650243,3926711⟩,
  ⟨3650199,3926671⟩,
  ⟨3650155,3926630⟩,
  ⟨3650111,3926590⟩,
  ⟨3650067,3926550⟩,
  ⟨3650023,3926510⟩,
  ⟨3649979,3926470⟩,
  ⟨3649935,3926430⟩,
  ⟨3649892,3926390⟩,
  ⟨3649848,3926350⟩,
  ⟨3649804,3926310⟩,
  ⟨3649760,3926270⟩,
  ⟨3649716,3926230⟩,
  ⟨3649672,3926190⟩,
  ⟨3649628,3926150⟩,
  ⟨3649584,3926110⟩,
  ⟨3649540,3926070⟩,
  ⟨3649496,3926030⟩,
  ⟨3649452,3925990⟩,
  ⟨3649408,3925950⟩,
  ⟨3649364,3925910⟩,
  ⟨3649320,3925870⟩,
  ⟨3649276,3925830⟩,
  ⟨3649232,3925790⟩
]

theorem screenB552400Block12000_12032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12000 screenB552400Boundary12032 screenB552400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12000 screenB552400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12032_12064 : List CellEndpoint := [
  ⟨3649188,3925750⟩,
  ⟨3649144,3925710⟩,
  ⟨3649100,3925670⟩,
  ⟨3649056,3925630⟩,
  ⟨3649013,3925590⟩,
  ⟨3648969,3925550⟩,
  ⟨3648925,3925510⟩,
  ⟨3648881,3925470⟩,
  ⟨3648837,3925430⟩,
  ⟨3648793,3925390⟩,
  ⟨3648749,3925350⟩,
  ⟨3648705,3925310⟩,
  ⟨3648661,3925270⟩,
  ⟨3648617,3925230⟩,
  ⟨3648574,3925190⟩,
  ⟨3648530,3925150⟩,
  ⟨3648486,3925110⟩,
  ⟨3648442,3925070⟩,
  ⟨3648398,3925030⟩,
  ⟨3648354,3924990⟩,
  ⟨3648310,3924950⟩,
  ⟨3648266,3924910⟩,
  ⟨3648223,3924870⟩,
  ⟨3648179,3924830⟩,
  ⟨3648135,3924790⟩,
  ⟨3648091,3924750⟩,
  ⟨3648047,3924710⟩,
  ⟨3648003,3924670⟩,
  ⟨3647959,3924631⟩,
  ⟨3647916,3924591⟩,
  ⟨3647872,3924551⟩,
  ⟨3647828,3924511⟩
]

theorem screenB552400Block12032_12064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12032 screenB552400Boundary12064 screenB552400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12032 screenB552400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12064_12096 : List CellEndpoint := [
  ⟨3647784,3924471⟩,
  ⟨3647740,3924431⟩,
  ⟨3647696,3924391⟩,
  ⟨3647652,3924351⟩,
  ⟨3647609,3924311⟩,
  ⟨3647565,3924271⟩,
  ⟨3647521,3924231⟩,
  ⟨3647477,3924192⟩,
  ⟨3647433,3924152⟩,
  ⟨3647390,3924112⟩,
  ⟨3647346,3924072⟩,
  ⟨3647302,3924032⟩,
  ⟨3647258,3923992⟩,
  ⟨3647214,3923952⟩,
  ⟨3647171,3923912⟩,
  ⟨3647127,3923873⟩,
  ⟨3647083,3923833⟩,
  ⟨3647039,3923793⟩,
  ⟨3646995,3923753⟩,
  ⟨3646952,3923713⟩,
  ⟨3646908,3923673⟩,
  ⟨3646864,3923633⟩,
  ⟨3646820,3923594⟩,
  ⟨3646776,3923554⟩,
  ⟨3646733,3923514⟩,
  ⟨3646689,3923474⟩,
  ⟨3646645,3923434⟩,
  ⟨3646601,3923394⟩,
  ⟨3646558,3923354⟩,
  ⟨3646514,3923315⟩,
  ⟨3646470,3923275⟩,
  ⟨3646426,3923235⟩
]

theorem screenB552400Block12064_12096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12064 screenB552400Boundary12096 screenB552400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12064 screenB552400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12096_12128 : List CellEndpoint := [
  ⟨3646383,3923195⟩,
  ⟨3646339,3923155⟩,
  ⟨3646295,3923116⟩,
  ⟨3646251,3923076⟩,
  ⟨3646208,3923036⟩,
  ⟨3646164,3922996⟩,
  ⟨3646120,3922956⟩,
  ⟨3646076,3922917⟩,
  ⟨3646033,3922877⟩,
  ⟨3645989,3922837⟩,
  ⟨3645945,3922797⟩,
  ⟨3645902,3922757⟩,
  ⟨3645858,3922718⟩,
  ⟨3645814,3922678⟩,
  ⟨3645770,3922638⟩,
  ⟨3645727,3922598⟩,
  ⟨3645683,3922558⟩,
  ⟨3645639,3922519⟩,
  ⟨3645596,3922479⟩,
  ⟨3645552,3922439⟩,
  ⟨3645508,3922399⟩,
  ⟨3645464,3922360⟩,
  ⟨3645421,3922320⟩,
  ⟨3645377,3922280⟩,
  ⟨3645333,3922240⟩,
  ⟨3645290,3922201⟩,
  ⟨3645246,3922161⟩,
  ⟨3645202,3922121⟩,
  ⟨3645159,3922081⟩,
  ⟨3645115,3922042⟩,
  ⟨3645071,3922002⟩,
  ⟨3645028,3921962⟩
]

theorem screenB552400Block12096_12128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12096 screenB552400Boundary12128 screenB552400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12096 screenB552400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12128_12160 : List CellEndpoint := [
  ⟨3644984,3921923⟩,
  ⟨3644940,3921883⟩,
  ⟨3644897,3921843⟩,
  ⟨3644853,3921803⟩,
  ⟨3644809,3921764⟩,
  ⟨3644766,3921724⟩,
  ⟨3644722,3921684⟩,
  ⟨3644678,3921645⟩,
  ⟨3644635,3921605⟩,
  ⟨3644591,3921565⟩,
  ⟨3644548,3921525⟩,
  ⟨3644504,3921486⟩,
  ⟨3644460,3921446⟩,
  ⟨3644417,3921406⟩,
  ⟨3644373,3921367⟩,
  ⟨3644329,3921327⟩,
  ⟨3644286,3921287⟩,
  ⟨3644242,3921248⟩,
  ⟨3644199,3921208⟩,
  ⟨3644155,3921168⟩,
  ⟨3644111,3921129⟩,
  ⟨3644068,3921089⟩,
  ⟨3644024,3921049⟩,
  ⟨3643981,3921010⟩,
  ⟨3643937,3920970⟩,
  ⟨3643893,3920930⟩,
  ⟨3643850,3920891⟩,
  ⟨3643806,3920851⟩,
  ⟨3643763,3920811⟩,
  ⟨3643719,3920772⟩,
  ⟨3643676,3920732⟩,
  ⟨3643632,3920692⟩
]

theorem screenB552400Block12128_12160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12128 screenB552400Boundary12160 screenB552400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12128 screenB552400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12160_12192 : List CellEndpoint := [
  ⟨3643588,3920653⟩,
  ⟨3643545,3920613⟩,
  ⟨3643501,3920574⟩,
  ⟨3643458,3920534⟩,
  ⟨3643414,3920494⟩,
  ⟨3643371,3920455⟩,
  ⟨3643327,3920415⟩,
  ⟨3643284,3920375⟩,
  ⟨3643240,3920336⟩,
  ⟨3643196,3920296⟩,
  ⟨3643153,3920257⟩,
  ⟨3643109,3920217⟩,
  ⟨3643066,3920177⟩,
  ⟨3643022,3920138⟩,
  ⟨3642979,3920098⟩,
  ⟨3642935,3920059⟩,
  ⟨3642892,3920019⟩,
  ⟨3642848,3919979⟩,
  ⟨3642805,3919940⟩,
  ⟨3642761,3919900⟩,
  ⟨3642718,3919861⟩,
  ⟨3642674,3919821⟩,
  ⟨3642631,3919782⟩,
  ⟨3642587,3919742⟩,
  ⟨3642544,3919702⟩,
  ⟨3642500,3919663⟩,
  ⟨3642457,3919623⟩,
  ⟨3642413,3919584⟩,
  ⟨3642370,3919544⟩,
  ⟨3642326,3919505⟩,
  ⟨3642283,3919465⟩,
  ⟨3642239,3919426⟩
]

theorem screenB552400Block12160_12192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12160 screenB552400Boundary12192 screenB552400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12160 screenB552400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12192_12224 : List CellEndpoint := [
  ⟨3642196,3919386⟩,
  ⟨3642152,3919347⟩,
  ⟨3642109,3919307⟩,
  ⟨3642065,3919267⟩,
  ⟨3642022,3919228⟩,
  ⟨3641978,3919188⟩,
  ⟨3641935,3919149⟩,
  ⟨3641892,3919109⟩,
  ⟨3641848,3919070⟩,
  ⟨3641805,3919030⟩,
  ⟨3641761,3918991⟩,
  ⟨3641718,3918951⟩,
  ⟨3641674,3918912⟩,
  ⟨3641631,3918872⟩,
  ⟨3641587,3918833⟩,
  ⟨3641544,3918793⟩,
  ⟨3641501,3918754⟩,
  ⟨3641457,3918714⟩,
  ⟨3641414,3918675⟩,
  ⟨3641370,3918635⟩,
  ⟨3641327,3918596⟩,
  ⟨3641284,3918556⟩,
  ⟨3641240,3918517⟩,
  ⟨3641197,3918477⟩,
  ⟨3641153,3918438⟩,
  ⟨3641110,3918398⟩,
  ⟨3641066,3918359⟩,
  ⟨3641023,3918320⟩,
  ⟨3640980,3918280⟩,
  ⟨3640936,3918241⟩,
  ⟨3640893,3918201⟩,
  ⟨3640850,3918162⟩
]

theorem screenB552400Block12192_12224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12192 screenB552400Boundary12224 screenB552400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12192 screenB552400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12224_12256 : List CellEndpoint := [
  ⟨3640806,3918122⟩,
  ⟨3640763,3918083⟩,
  ⟨3640719,3918043⟩,
  ⟨3640676,3918004⟩,
  ⟨3640633,3917964⟩,
  ⟨3640589,3917925⟩,
  ⟨3640546,3917886⟩,
  ⟨3640502,3917846⟩,
  ⟨3640459,3917807⟩,
  ⟨3640416,3917767⟩,
  ⟨3640372,3917728⟩,
  ⟨3640329,3917689⟩,
  ⟨3640286,3917649⟩,
  ⟨3640242,3917610⟩,
  ⟨3640199,3917570⟩,
  ⟨3640156,3917531⟩,
  ⟨3640112,3917491⟩,
  ⟨3640069,3917452⟩,
  ⟨3640026,3917413⟩,
  ⟨3639982,3917373⟩,
  ⟨3639939,3917334⟩,
  ⟨3639896,3917294⟩,
  ⟨3639852,3917255⟩,
  ⟨3639809,3917216⟩,
  ⟨3639766,3917176⟩,
  ⟨3639722,3917137⟩,
  ⟨3639679,3917098⟩,
  ⟨3639636,3917058⟩,
  ⟨3639592,3917019⟩,
  ⟨3639549,3916979⟩,
  ⟨3639506,3916940⟩,
  ⟨3639462,3916901⟩
]

theorem screenB552400Block12224_12256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12224 screenB552400Boundary12256 screenB552400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12224 screenB552400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12256_12288 : List CellEndpoint := [
  ⟨3639419,3916861⟩,
  ⟨3639376,3916822⟩,
  ⟨3639333,3916783⟩,
  ⟨3639289,3916743⟩,
  ⟨3639246,3916704⟩,
  ⟨3639203,3916665⟩,
  ⟨3639159,3916625⟩,
  ⟨3639116,3916586⟩,
  ⟨3639073,3916547⟩,
  ⟨3639030,3916507⟩,
  ⟨3638986,3916468⟩,
  ⟨3638943,3916429⟩,
  ⟨3638900,3916389⟩,
  ⟨3638857,3916350⟩,
  ⟨3638813,3916311⟩,
  ⟨3638770,3916271⟩,
  ⟨3638727,3916232⟩,
  ⟨3638684,3916193⟩,
  ⟨3638640,3916153⟩,
  ⟨3638597,3916114⟩,
  ⟨3638554,3916075⟩,
  ⟨3638511,3916036⟩,
  ⟨3638467,3915996⟩,
  ⟨3638424,3915957⟩,
  ⟨3638381,3915918⟩,
  ⟨3638338,3915878⟩,
  ⟨3638294,3915839⟩,
  ⟨3638251,3915800⟩,
  ⟨3638208,3915761⟩,
  ⟨3638165,3915721⟩,
  ⟨3638122,3915682⟩,
  ⟨3638078,3915643⟩
]

theorem screenB552400Block12256_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12256 screenB552400Boundary12288 screenB552400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12256 screenB552400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11264_11328 : List CellEndpoint := screenB552400Rows11264_11296++screenB552400Rows11296_11328
theorem screenB552400Block11264_11328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary11328 screenB552400Rows11264_11328 :=
  screenB552400Block11264_11296.append screenB552400Block11296_11328

def screenB552400Rows11328_11392 : List CellEndpoint := screenB552400Rows11328_11360++screenB552400Rows11360_11392
theorem screenB552400Block11328_11392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11328 screenB552400Boundary11392 screenB552400Rows11328_11392 :=
  screenB552400Block11328_11360.append screenB552400Block11360_11392

def screenB552400Rows11264_11392 : List CellEndpoint := screenB552400Rows11264_11328++screenB552400Rows11328_11392
theorem screenB552400Block11264_11392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary11392 screenB552400Rows11264_11392 :=
  screenB552400Block11264_11328.append screenB552400Block11328_11392

def screenB552400Rows11392_11456 : List CellEndpoint := screenB552400Rows11392_11424++screenB552400Rows11424_11456
theorem screenB552400Block11392_11456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11392 screenB552400Boundary11456 screenB552400Rows11392_11456 :=
  screenB552400Block11392_11424.append screenB552400Block11424_11456

def screenB552400Rows11456_11520 : List CellEndpoint := screenB552400Rows11456_11488++screenB552400Rows11488_11520
theorem screenB552400Block11456_11520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11456 screenB552400Boundary11520 screenB552400Rows11456_11520 :=
  screenB552400Block11456_11488.append screenB552400Block11488_11520

def screenB552400Rows11392_11520 : List CellEndpoint := screenB552400Rows11392_11456++screenB552400Rows11456_11520
theorem screenB552400Block11392_11520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11392 screenB552400Boundary11520 screenB552400Rows11392_11520 :=
  screenB552400Block11392_11456.append screenB552400Block11456_11520

def screenB552400Rows11264_11520 : List CellEndpoint := screenB552400Rows11264_11392++screenB552400Rows11392_11520
theorem screenB552400Block11264_11520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary11520 screenB552400Rows11264_11520 :=
  screenB552400Block11264_11392.append screenB552400Block11392_11520

def screenB552400Rows11520_11584 : List CellEndpoint := screenB552400Rows11520_11552++screenB552400Rows11552_11584
theorem screenB552400Block11520_11584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11520 screenB552400Boundary11584 screenB552400Rows11520_11584 :=
  screenB552400Block11520_11552.append screenB552400Block11552_11584

def screenB552400Rows11584_11648 : List CellEndpoint := screenB552400Rows11584_11616++screenB552400Rows11616_11648
theorem screenB552400Block11584_11648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11584 screenB552400Boundary11648 screenB552400Rows11584_11648 :=
  screenB552400Block11584_11616.append screenB552400Block11616_11648

def screenB552400Rows11520_11648 : List CellEndpoint := screenB552400Rows11520_11584++screenB552400Rows11584_11648
theorem screenB552400Block11520_11648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11520 screenB552400Boundary11648 screenB552400Rows11520_11648 :=
  screenB552400Block11520_11584.append screenB552400Block11584_11648

def screenB552400Rows11648_11712 : List CellEndpoint := screenB552400Rows11648_11680++screenB552400Rows11680_11712
theorem screenB552400Block11648_11712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11648 screenB552400Boundary11712 screenB552400Rows11648_11712 :=
  screenB552400Block11648_11680.append screenB552400Block11680_11712

def screenB552400Rows11712_11776 : List CellEndpoint := screenB552400Rows11712_11744++screenB552400Rows11744_11776
theorem screenB552400Block11712_11776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11712 screenB552400Boundary11776 screenB552400Rows11712_11776 :=
  screenB552400Block11712_11744.append screenB552400Block11744_11776

def screenB552400Rows11648_11776 : List CellEndpoint := screenB552400Rows11648_11712++screenB552400Rows11712_11776
theorem screenB552400Block11648_11776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11648 screenB552400Boundary11776 screenB552400Rows11648_11776 :=
  screenB552400Block11648_11712.append screenB552400Block11712_11776

def screenB552400Rows11520_11776 : List CellEndpoint := screenB552400Rows11520_11648++screenB552400Rows11648_11776
theorem screenB552400Block11520_11776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11520 screenB552400Boundary11776 screenB552400Rows11520_11776 :=
  screenB552400Block11520_11648.append screenB552400Block11648_11776

def screenB552400Rows11264_11776 : List CellEndpoint := screenB552400Rows11264_11520++screenB552400Rows11520_11776
theorem screenB552400Block11264_11776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary11776 screenB552400Rows11264_11776 :=
  screenB552400Block11264_11520.append screenB552400Block11520_11776

def screenB552400Rows11776_11840 : List CellEndpoint := screenB552400Rows11776_11808++screenB552400Rows11808_11840
theorem screenB552400Block11776_11840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11776 screenB552400Boundary11840 screenB552400Rows11776_11840 :=
  screenB552400Block11776_11808.append screenB552400Block11808_11840

def screenB552400Rows11840_11904 : List CellEndpoint := screenB552400Rows11840_11872++screenB552400Rows11872_11904
theorem screenB552400Block11840_11904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11840 screenB552400Boundary11904 screenB552400Rows11840_11904 :=
  screenB552400Block11840_11872.append screenB552400Block11872_11904

def screenB552400Rows11776_11904 : List CellEndpoint := screenB552400Rows11776_11840++screenB552400Rows11840_11904
theorem screenB552400Block11776_11904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11776 screenB552400Boundary11904 screenB552400Rows11776_11904 :=
  screenB552400Block11776_11840.append screenB552400Block11840_11904

def screenB552400Rows11904_11968 : List CellEndpoint := screenB552400Rows11904_11936++screenB552400Rows11936_11968
theorem screenB552400Block11904_11968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11904 screenB552400Boundary11968 screenB552400Rows11904_11968 :=
  screenB552400Block11904_11936.append screenB552400Block11936_11968

def screenB552400Rows11968_12032 : List CellEndpoint := screenB552400Rows11968_12000++screenB552400Rows12000_12032
theorem screenB552400Block11968_12032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11968 screenB552400Boundary12032 screenB552400Rows11968_12032 :=
  screenB552400Block11968_12000.append screenB552400Block12000_12032

def screenB552400Rows11904_12032 : List CellEndpoint := screenB552400Rows11904_11968++screenB552400Rows11968_12032
theorem screenB552400Block11904_12032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11904 screenB552400Boundary12032 screenB552400Rows11904_12032 :=
  screenB552400Block11904_11968.append screenB552400Block11968_12032

def screenB552400Rows11776_12032 : List CellEndpoint := screenB552400Rows11776_11904++screenB552400Rows11904_12032
theorem screenB552400Block11776_12032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11776 screenB552400Boundary12032 screenB552400Rows11776_12032 :=
  screenB552400Block11776_11904.append screenB552400Block11904_12032

def screenB552400Rows12032_12096 : List CellEndpoint := screenB552400Rows12032_12064++screenB552400Rows12064_12096
theorem screenB552400Block12032_12096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12032 screenB552400Boundary12096 screenB552400Rows12032_12096 :=
  screenB552400Block12032_12064.append screenB552400Block12064_12096

def screenB552400Rows12096_12160 : List CellEndpoint := screenB552400Rows12096_12128++screenB552400Rows12128_12160
theorem screenB552400Block12096_12160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12096 screenB552400Boundary12160 screenB552400Rows12096_12160 :=
  screenB552400Block12096_12128.append screenB552400Block12128_12160

def screenB552400Rows12032_12160 : List CellEndpoint := screenB552400Rows12032_12096++screenB552400Rows12096_12160
theorem screenB552400Block12032_12160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12032 screenB552400Boundary12160 screenB552400Rows12032_12160 :=
  screenB552400Block12032_12096.append screenB552400Block12096_12160

def screenB552400Rows12160_12224 : List CellEndpoint := screenB552400Rows12160_12192++screenB552400Rows12192_12224
theorem screenB552400Block12160_12224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12160 screenB552400Boundary12224 screenB552400Rows12160_12224 :=
  screenB552400Block12160_12192.append screenB552400Block12192_12224

def screenB552400Rows12224_12288 : List CellEndpoint := screenB552400Rows12224_12256++screenB552400Rows12256_12288
theorem screenB552400Block12224_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12224 screenB552400Boundary12288 screenB552400Rows12224_12288 :=
  screenB552400Block12224_12256.append screenB552400Block12256_12288

def screenB552400Rows12160_12288 : List CellEndpoint := screenB552400Rows12160_12224++screenB552400Rows12224_12288
theorem screenB552400Block12160_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12160 screenB552400Boundary12288 screenB552400Rows12160_12288 :=
  screenB552400Block12160_12224.append screenB552400Block12224_12288

def screenB552400Rows12032_12288 : List CellEndpoint := screenB552400Rows12032_12160++screenB552400Rows12160_12288
theorem screenB552400Block12032_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12032 screenB552400Boundary12288 screenB552400Rows12032_12288 :=
  screenB552400Block12032_12160.append screenB552400Block12160_12288

def screenB552400Rows11776_12288 : List CellEndpoint := screenB552400Rows11776_12032++screenB552400Rows12032_12288
theorem screenB552400Block11776_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11776 screenB552400Boundary12288 screenB552400Rows11776_12288 :=
  screenB552400Block11776_12032.append screenB552400Block12032_12288

def screenB552400Rows11264_12288 : List CellEndpoint := screenB552400Rows11264_11776++screenB552400Rows11776_12288
theorem screenB552400Block11264_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11264 screenB552400Boundary12288 screenB552400Rows11264_12288 :=
  screenB552400Block11264_11776.append screenB552400Block11776_12288

end V8.RealModel.ScreenGrid
