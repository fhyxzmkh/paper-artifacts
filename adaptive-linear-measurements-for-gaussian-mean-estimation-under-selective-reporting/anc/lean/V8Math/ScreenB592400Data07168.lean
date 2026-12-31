import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows07168_07200 : List CellEndpoint := [
  ⟨3927423,4184354⟩,
  ⟨3927355,4184291⟩,
  ⟨3927288,4184227⟩,
  ⟨3927221,4184164⟩,
  ⟨3927154,4184101⟩,
  ⟨3927086,4184037⟩,
  ⟨3927019,4183974⟩,
  ⟨3926952,4183911⟩,
  ⟨3926885,4183847⟩,
  ⟨3926818,4183784⟩,
  ⟨3926750,4183721⟩,
  ⟨3926683,4183657⟩,
  ⟨3926616,4183594⟩,
  ⟨3926549,4183531⟩,
  ⟨3926482,4183468⟩,
  ⟨3926415,4183404⟩,
  ⟨3926348,4183341⟩,
  ⟨3926280,4183278⟩,
  ⟨3926213,4183215⟩,
  ⟨3926146,4183151⟩,
  ⟨3926079,4183088⟩,
  ⟨3926012,4183025⟩,
  ⟨3925945,4182962⟩,
  ⟨3925878,4182898⟩,
  ⟨3925811,4182835⟩,
  ⟨3925744,4182772⟩,
  ⟨3925677,4182709⟩,
  ⟨3925610,4182646⟩,
  ⟨3925543,4182582⟩,
  ⟨3925476,4182519⟩,
  ⟨3925409,4182456⟩,
  ⟨3925342,4182393⟩
]

theorem screenB592400Block07168_07200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary07200 screenB592400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7168 screenB592400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07200_07232 : List CellEndpoint := [
  ⟨3925275,4182330⟩,
  ⟨3925208,4182267⟩,
  ⟨3925141,4182204⟩,
  ⟨3925074,4182140⟩,
  ⟨3925007,4182077⟩,
  ⟨3924940,4182014⟩,
  ⟨3924873,4181951⟩,
  ⟨3924806,4181888⟩,
  ⟨3924739,4181825⟩,
  ⟨3924672,4181762⟩,
  ⟨3924605,4181699⟩,
  ⟨3924538,4181636⟩,
  ⟨3924471,4181573⟩,
  ⟨3924404,4181510⟩,
  ⟨3924337,4181447⟩,
  ⟨3924271,4181384⟩,
  ⟨3924204,4181321⟩,
  ⟨3924137,4181258⟩,
  ⟨3924070,4181195⟩,
  ⟨3924003,4181132⟩,
  ⟨3923936,4181069⟩,
  ⟨3923870,4181006⟩,
  ⟨3923803,4180943⟩,
  ⟨3923736,4180880⟩,
  ⟨3923669,4180817⟩,
  ⟨3923602,4180754⟩,
  ⟨3923535,4180691⟩,
  ⟨3923469,4180628⟩,
  ⟨3923402,4180565⟩,
  ⟨3923335,4180502⟩,
  ⟨3923268,4180439⟩,
  ⟨3923202,4180376⟩
]

theorem screenB592400Block07200_07232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07200 screenB592400Boundary07232 screenB592400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7200 screenB592400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07232_07264 : List CellEndpoint := [
  ⟨3923135,4180314⟩,
  ⟨3923068,4180251⟩,
  ⟨3923001,4180188⟩,
  ⟨3922935,4180125⟩,
  ⟨3922868,4180062⟩,
  ⟨3922801,4179999⟩,
  ⟨3922735,4179936⟩,
  ⟨3922668,4179874⟩,
  ⟨3922601,4179811⟩,
  ⟨3922535,4179748⟩,
  ⟨3922468,4179685⟩,
  ⟨3922401,4179622⟩,
  ⟨3922335,4179560⟩,
  ⟨3922268,4179497⟩,
  ⟨3922201,4179434⟩,
  ⟨3922135,4179371⟩,
  ⟨3922068,4179308⟩,
  ⟨3922002,4179246⟩,
  ⟨3921935,4179183⟩,
  ⟨3921868,4179120⟩,
  ⟨3921802,4179057⟩,
  ⟨3921735,4178995⟩,
  ⟨3921669,4178932⟩,
  ⟨3921602,4178869⟩,
  ⟨3921536,4178807⟩,
  ⟨3921469,4178744⟩,
  ⟨3921403,4178681⟩,
  ⟨3921336,4178619⟩,
  ⟨3921270,4178556⟩,
  ⟨3921203,4178493⟩,
  ⟨3921137,4178431⟩,
  ⟨3921070,4178368⟩
]

theorem screenB592400Block07232_07264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07232 screenB592400Boundary07264 screenB592400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7232 screenB592400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07264_07296 : List CellEndpoint := [
  ⟨3921004,4178305⟩,
  ⟨3920937,4178243⟩,
  ⟨3920871,4178180⟩,
  ⟨3920804,4178117⟩,
  ⟨3920738,4178055⟩,
  ⟨3920671,4177992⟩,
  ⟨3920605,4177930⟩,
  ⟨3920539,4177867⟩,
  ⟨3920472,4177804⟩,
  ⟨3920406,4177742⟩,
  ⟨3920339,4177679⟩,
  ⟨3920273,4177617⟩,
  ⟨3920207,4177554⟩,
  ⟨3920140,4177492⟩,
  ⟨3920074,4177429⟩,
  ⟨3920007,4177367⟩,
  ⟨3919941,4177304⟩,
  ⟨3919875,4177242⟩,
  ⟨3919808,4177179⟩,
  ⟨3919742,4177117⟩,
  ⟨3919676,4177054⟩,
  ⟨3919609,4176992⟩,
  ⟨3919543,4176929⟩,
  ⟨3919477,4176867⟩,
  ⟨3919411,4176804⟩,
  ⟨3919344,4176742⟩,
  ⟨3919278,4176679⟩,
  ⟨3919212,4176617⟩,
  ⟨3919145,4176555⟩,
  ⟨3919079,4176492⟩,
  ⟨3919013,4176430⟩,
  ⟨3918947,4176367⟩
]

theorem screenB592400Block07264_07296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07264 screenB592400Boundary07296 screenB592400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7264 screenB592400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07296_07328 : List CellEndpoint := [
  ⟨3918880,4176305⟩,
  ⟨3918814,4176243⟩,
  ⟨3918748,4176180⟩,
  ⟨3918682,4176118⟩,
  ⟨3918616,4176055⟩,
  ⟨3918549,4175993⟩,
  ⟨3918483,4175931⟩,
  ⟨3918417,4175868⟩,
  ⟨3918351,4175806⟩,
  ⟨3918285,4175744⟩,
  ⟨3918219,4175681⟩,
  ⟨3918153,4175619⟩,
  ⟨3918086,4175557⟩,
  ⟨3918020,4175495⟩,
  ⟨3917954,4175432⟩,
  ⟨3917888,4175370⟩,
  ⟨3917822,4175308⟩,
  ⟨3917756,4175245⟩,
  ⟨3917690,4175183⟩,
  ⟨3917624,4175121⟩,
  ⟨3917558,4175059⟩,
  ⟨3917492,4174997⟩,
  ⟨3917425,4174934⟩,
  ⟨3917359,4174872⟩,
  ⟨3917293,4174810⟩,
  ⟨3917227,4174748⟩,
  ⟨3917161,4174686⟩,
  ⟨3917095,4174623⟩,
  ⟨3917029,4174561⟩,
  ⟨3916963,4174499⟩,
  ⟨3916897,4174437⟩,
  ⟨3916831,4174375⟩
]

theorem screenB592400Block07296_07328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07296 screenB592400Boundary07328 screenB592400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7296 screenB592400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07328_07360 : List CellEndpoint := [
  ⟨3916765,4174313⟩,
  ⟨3916699,4174250⟩,
  ⟨3916633,4174188⟩,
  ⟨3916567,4174126⟩,
  ⟨3916502,4174064⟩,
  ⟨3916436,4174002⟩,
  ⟨3916370,4173940⟩,
  ⟨3916304,4173878⟩,
  ⟨3916238,4173816⟩,
  ⟨3916172,4173754⟩,
  ⟨3916106,4173691⟩,
  ⟨3916040,4173629⟩,
  ⟨3915974,4173567⟩,
  ⟨3915908,4173505⟩,
  ⟨3915843,4173443⟩,
  ⟨3915777,4173381⟩,
  ⟨3915711,4173319⟩,
  ⟨3915645,4173257⟩,
  ⟨3915579,4173195⟩,
  ⟨3915513,4173133⟩,
  ⟨3915447,4173071⟩,
  ⟨3915382,4173009⟩,
  ⟨3915316,4172947⟩,
  ⟨3915250,4172885⟩,
  ⟨3915184,4172823⟩,
  ⟨3915119,4172761⟩,
  ⟨3915053,4172699⟩,
  ⟨3914987,4172637⟩,
  ⟨3914921,4172576⟩,
  ⟨3914856,4172514⟩,
  ⟨3914790,4172452⟩,
  ⟨3914724,4172390⟩
]

theorem screenB592400Block07328_07360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07328 screenB592400Boundary07360 screenB592400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7328 screenB592400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07360_07392 : List CellEndpoint := [
  ⟨3914658,4172328⟩,
  ⟨3914593,4172266⟩,
  ⟨3914527,4172204⟩,
  ⟨3914461,4172142⟩,
  ⟨3914396,4172080⟩,
  ⟨3914330,4172019⟩,
  ⟨3914264,4171957⟩,
  ⟨3914198,4171895⟩,
  ⟨3914133,4171833⟩,
  ⟨3914067,4171771⟩,
  ⟨3914002,4171709⟩,
  ⟨3913936,4171648⟩,
  ⟨3913870,4171586⟩,
  ⟨3913805,4171524⟩,
  ⟨3913739,4171462⟩,
  ⟨3913673,4171400⟩,
  ⟨3913608,4171339⟩,
  ⟨3913542,4171277⟩,
  ⟨3913477,4171215⟩,
  ⟨3913411,4171153⟩,
  ⟨3913346,4171091⟩,
  ⟨3913280,4171030⟩,
  ⟨3913214,4170968⟩,
  ⟨3913149,4170906⟩,
  ⟨3913083,4170845⟩,
  ⟨3913018,4170783⟩,
  ⟨3912952,4170721⟩,
  ⟨3912887,4170659⟩,
  ⟨3912821,4170598⟩,
  ⟨3912756,4170536⟩,
  ⟨3912690,4170474⟩,
  ⟨3912625,4170413⟩
]

theorem screenB592400Block07360_07392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07360 screenB592400Boundary07392 screenB592400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7360 screenB592400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07392_07424 : List CellEndpoint := [
  ⟨3912559,4170351⟩,
  ⟨3912494,4170289⟩,
  ⟨3912428,4170228⟩,
  ⟨3912363,4170166⟩,
  ⟨3912297,4170104⟩,
  ⟨3912232,4170043⟩,
  ⟨3912167,4169981⟩,
  ⟨3912101,4169920⟩,
  ⟨3912036,4169858⟩,
  ⟨3911970,4169796⟩,
  ⟨3911905,4169735⟩,
  ⟨3911840,4169673⟩,
  ⟨3911774,4169612⟩,
  ⟨3911709,4169550⟩,
  ⟨3911643,4169489⟩,
  ⟨3911578,4169427⟩,
  ⟨3911513,4169366⟩,
  ⟨3911447,4169304⟩,
  ⟨3911382,4169242⟩,
  ⟨3911317,4169181⟩,
  ⟨3911251,4169119⟩,
  ⟨3911186,4169058⟩,
  ⟨3911121,4168996⟩,
  ⟨3911056,4168935⟩,
  ⟨3910990,4168873⟩,
  ⟨3910925,4168812⟩,
  ⟨3910860,4168751⟩,
  ⟨3910794,4168689⟩,
  ⟨3910729,4168628⟩,
  ⟨3910664,4168566⟩,
  ⟨3910599,4168505⟩,
  ⟨3910533,4168443⟩
]

theorem screenB592400Block07392_07424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07392 screenB592400Boundary07424 screenB592400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7392 screenB592400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07424_07456 : List CellEndpoint := [
  ⟨3910468,4168382⟩,
  ⟨3910403,4168320⟩,
  ⟨3910338,4168259⟩,
  ⟨3910273,4168198⟩,
  ⟨3910207,4168136⟩,
  ⟨3910142,4168075⟩,
  ⟨3910077,4168014⟩,
  ⟨3910012,4167952⟩,
  ⟨3909947,4167891⟩,
  ⟨3909881,4167829⟩,
  ⟨3909816,4167768⟩,
  ⟨3909751,4167707⟩,
  ⟨3909686,4167645⟩,
  ⟨3909621,4167584⟩,
  ⟨3909556,4167523⟩,
  ⟨3909491,4167461⟩,
  ⟨3909426,4167400⟩,
  ⟨3909360,4167339⟩,
  ⟨3909295,4167278⟩,
  ⟨3909230,4167216⟩,
  ⟨3909165,4167155⟩,
  ⟨3909100,4167094⟩,
  ⟨3909035,4167033⟩,
  ⟨3908970,4166971⟩,
  ⟨3908905,4166910⟩,
  ⟨3908840,4166849⟩,
  ⟨3908775,4166788⟩,
  ⟨3908710,4166726⟩,
  ⟨3908645,4166665⟩,
  ⟨3908580,4166604⟩,
  ⟨3908515,4166543⟩,
  ⟨3908450,4166482⟩
]

theorem screenB592400Block07424_07456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07424 screenB592400Boundary07456 screenB592400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7424 screenB592400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07456_07488 : List CellEndpoint := [
  ⟨3908385,4166420⟩,
  ⟨3908320,4166359⟩,
  ⟨3908255,4166298⟩,
  ⟨3908190,4166237⟩,
  ⟨3908125,4166176⟩,
  ⟨3908060,4166115⟩,
  ⟨3907995,4166053⟩,
  ⟨3907930,4165992⟩,
  ⟨3907865,4165931⟩,
  ⟨3907800,4165870⟩,
  ⟨3907735,4165809⟩,
  ⟨3907670,4165748⟩,
  ⟨3907606,4165687⟩,
  ⟨3907541,4165626⟩,
  ⟨3907476,4165565⟩,
  ⟨3907411,4165504⟩,
  ⟨3907346,4165442⟩,
  ⟨3907281,4165381⟩,
  ⟨3907216,4165320⟩,
  ⟨3907152,4165259⟩,
  ⟨3907087,4165198⟩,
  ⟨3907022,4165137⟩,
  ⟨3906957,4165076⟩,
  ⟨3906892,4165015⟩,
  ⟨3906827,4164954⟩,
  ⟨3906763,4164893⟩,
  ⟨3906698,4164832⟩,
  ⟨3906633,4164771⟩,
  ⟨3906568,4164710⟩,
  ⟨3906504,4164649⟩,
  ⟨3906439,4164588⟩,
  ⟨3906374,4164527⟩
]

theorem screenB592400Block07456_07488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07456 screenB592400Boundary07488 screenB592400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7456 screenB592400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07488_07520 : List CellEndpoint := [
  ⟨3906309,4164466⟩,
  ⟨3906245,4164405⟩,
  ⟨3906180,4164345⟩,
  ⟨3906115,4164284⟩,
  ⟨3906050,4164223⟩,
  ⟨3905986,4164162⟩,
  ⟨3905921,4164101⟩,
  ⟨3905856,4164040⟩,
  ⟨3905792,4163979⟩,
  ⟨3905727,4163918⟩,
  ⟨3905662,4163857⟩,
  ⟨3905598,4163796⟩,
  ⟨3905533,4163736⟩,
  ⟨3905468,4163675⟩,
  ⟨3905404,4163614⟩,
  ⟨3905339,4163553⟩,
  ⟨3905274,4163492⟩,
  ⟨3905210,4163431⟩,
  ⟨3905145,4163371⟩,
  ⟨3905081,4163310⟩,
  ⟨3905016,4163249⟩,
  ⟨3904951,4163188⟩,
  ⟨3904887,4163127⟩,
  ⟨3904822,4163067⟩,
  ⟨3904758,4163006⟩,
  ⟨3904693,4162945⟩,
  ⟨3904629,4162884⟩,
  ⟨3904564,4162824⟩,
  ⟨3904499,4162763⟩,
  ⟨3904435,4162702⟩,
  ⟨3904370,4162641⟩,
  ⟨3904306,4162581⟩
]

theorem screenB592400Block07488_07520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07488 screenB592400Boundary07520 screenB592400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7488 screenB592400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07520_07552 : List CellEndpoint := [
  ⟨3904241,4162520⟩,
  ⟨3904177,4162459⟩,
  ⟨3904112,4162399⟩,
  ⟨3904048,4162338⟩,
  ⟨3903983,4162277⟩,
  ⟨3903919,4162216⟩,
  ⟨3903855,4162156⟩,
  ⟨3903790,4162095⟩,
  ⟨3903726,4162035⟩,
  ⟨3903661,4161974⟩,
  ⟨3903597,4161913⟩,
  ⟨3903532,4161853⟩,
  ⟨3903468,4161792⟩,
  ⟨3903404,4161731⟩,
  ⟨3903339,4161671⟩,
  ⟨3903275,4161610⟩,
  ⟨3903210,4161550⟩,
  ⟨3903146,4161489⟩,
  ⟨3903082,4161428⟩,
  ⟨3903017,4161368⟩,
  ⟨3902953,4161307⟩,
  ⟨3902889,4161247⟩,
  ⟨3902824,4161186⟩,
  ⟨3902760,4161126⟩,
  ⟨3902696,4161065⟩,
  ⟨3902631,4161004⟩,
  ⟨3902567,4160944⟩,
  ⟨3902503,4160883⟩,
  ⟨3902438,4160823⟩,
  ⟨3902374,4160762⟩,
  ⟨3902310,4160702⟩,
  ⟨3902245,4160641⟩
]

theorem screenB592400Block07520_07552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07520 screenB592400Boundary07552 screenB592400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7520 screenB592400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07552_07584 : List CellEndpoint := [
  ⟨3902181,4160581⟩,
  ⟨3902117,4160520⟩,
  ⟨3902053,4160460⟩,
  ⟨3901988,4160400⟩,
  ⟨3901924,4160339⟩,
  ⟨3901860,4160279⟩,
  ⟨3901796,4160218⟩,
  ⟨3901732,4160158⟩,
  ⟨3901667,4160097⟩,
  ⟨3901603,4160037⟩,
  ⟨3901539,4159977⟩,
  ⟨3901475,4159916⟩,
  ⟨3901411,4159856⟩,
  ⟨3901346,4159795⟩,
  ⟨3901282,4159735⟩,
  ⟨3901218,4159675⟩,
  ⟨3901154,4159614⟩,
  ⟨3901090,4159554⟩,
  ⟨3901026,4159493⟩,
  ⟨3900962,4159433⟩,
  ⟨3900897,4159373⟩,
  ⟨3900833,4159312⟩,
  ⟨3900769,4159252⟩,
  ⟨3900705,4159192⟩,
  ⟨3900641,4159132⟩,
  ⟨3900577,4159071⟩,
  ⟨3900513,4159011⟩,
  ⟨3900449,4158951⟩,
  ⟨3900385,4158890⟩,
  ⟨3900321,4158830⟩,
  ⟨3900257,4158770⟩,
  ⟨3900193,4158710⟩
]

theorem screenB592400Block07552_07584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07552 screenB592400Boundary07584 screenB592400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7552 screenB592400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07584_07616 : List CellEndpoint := [
  ⟨3900129,4158649⟩,
  ⟨3900065,4158589⟩,
  ⟨3900001,4158529⟩,
  ⟨3899937,4158469⟩,
  ⟨3899873,4158408⟩,
  ⟨3899809,4158348⟩,
  ⟨3899745,4158288⟩,
  ⟨3899681,4158228⟩,
  ⟨3899617,4158168⟩,
  ⟨3899553,4158107⟩,
  ⟨3899489,4158047⟩,
  ⟨3899425,4157987⟩,
  ⟨3899361,4157927⟩,
  ⟨3899297,4157867⟩,
  ⟨3899233,4157807⟩,
  ⟨3899169,4157746⟩,
  ⟨3899105,4157686⟩,
  ⟨3899041,4157626⟩,
  ⟨3898977,4157566⟩,
  ⟨3898913,4157506⟩,
  ⟨3898850,4157446⟩,
  ⟨3898786,4157386⟩,
  ⟨3898722,4157326⟩,
  ⟨3898658,4157265⟩,
  ⟨3898594,4157205⟩,
  ⟨3898530,4157145⟩,
  ⟨3898466,4157085⟩,
  ⟨3898403,4157025⟩,
  ⟨3898339,4156965⟩,
  ⟨3898275,4156905⟩,
  ⟨3898211,4156845⟩,
  ⟨3898147,4156785⟩
]

theorem screenB592400Block07584_07616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07584 screenB592400Boundary07616 screenB592400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7584 screenB592400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07616_07648 : List CellEndpoint := [
  ⟨3898083,4156725⟩,
  ⟨3898020,4156665⟩,
  ⟨3897956,4156605⟩,
  ⟨3897892,4156545⟩,
  ⟨3897828,4156485⟩,
  ⟨3897765,4156425⟩,
  ⟨3897701,4156365⟩,
  ⟨3897637,4156305⟩,
  ⟨3897573,4156245⟩,
  ⟨3897510,4156185⟩,
  ⟨3897446,4156125⟩,
  ⟨3897382,4156065⟩,
  ⟨3897318,4156005⟩,
  ⟨3897255,4155945⟩,
  ⟨3897191,4155885⟩,
  ⟨3897127,4155825⟩,
  ⟨3897064,4155766⟩,
  ⟨3897000,4155706⟩,
  ⟨3896936,4155646⟩,
  ⟨3896873,4155586⟩,
  ⟨3896809,4155526⟩,
  ⟨3896745,4155466⟩,
  ⟨3896682,4155406⟩,
  ⟨3896618,4155346⟩,
  ⟨3896554,4155287⟩,
  ⟨3896491,4155227⟩,
  ⟨3896427,4155167⟩,
  ⟨3896364,4155107⟩,
  ⟨3896300,4155047⟩,
  ⟨3896236,4154987⟩,
  ⟨3896173,4154928⟩,
  ⟨3896109,4154868⟩
]

theorem screenB592400Block07616_07648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07616 screenB592400Boundary07648 screenB592400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7616 screenB592400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07648_07680 : List CellEndpoint := [
  ⟨3896046,4154808⟩,
  ⟨3895982,4154748⟩,
  ⟨3895919,4154688⟩,
  ⟨3895855,4154629⟩,
  ⟨3895792,4154569⟩,
  ⟨3895728,4154509⟩,
  ⟨3895664,4154449⟩,
  ⟨3895601,4154390⟩,
  ⟨3895537,4154330⟩,
  ⟨3895474,4154270⟩,
  ⟨3895410,4154210⟩,
  ⟨3895347,4154151⟩,
  ⟨3895284,4154091⟩,
  ⟨3895220,4154031⟩,
  ⟨3895157,4153972⟩,
  ⟨3895093,4153912⟩,
  ⟨3895030,4153852⟩,
  ⟨3894966,4153792⟩,
  ⟨3894903,4153733⟩,
  ⟨3894839,4153673⟩,
  ⟨3894776,4153613⟩,
  ⟨3894713,4153554⟩,
  ⟨3894649,4153494⟩,
  ⟨3894586,4153435⟩,
  ⟨3894522,4153375⟩,
  ⟨3894459,4153315⟩,
  ⟨3894396,4153256⟩,
  ⟨3894332,4153196⟩,
  ⟨3894269,4153136⟩,
  ⟨3894205,4153077⟩,
  ⟨3894142,4153017⟩,
  ⟨3894079,4152958⟩
]

theorem screenB592400Block07648_07680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07648 screenB592400Boundary07680 screenB592400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7648 screenB592400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07680_07712 : List CellEndpoint := [
  ⟨3894015,4152898⟩,
  ⟨3893952,4152839⟩,
  ⟨3893889,4152779⟩,
  ⟨3893825,4152719⟩,
  ⟨3893762,4152660⟩,
  ⟨3893699,4152600⟩,
  ⟨3893636,4152541⟩,
  ⟨3893572,4152481⟩,
  ⟨3893509,4152422⟩,
  ⟨3893446,4152362⟩,
  ⟨3893382,4152303⟩,
  ⟨3893319,4152243⟩,
  ⟨3893256,4152184⟩,
  ⟨3893193,4152124⟩,
  ⟨3893130,4152065⟩,
  ⟨3893066,4152005⟩,
  ⟨3893003,4151946⟩,
  ⟨3892940,4151886⟩,
  ⟨3892877,4151827⟩,
  ⟨3892813,4151768⟩,
  ⟨3892750,4151708⟩,
  ⟨3892687,4151649⟩,
  ⟨3892624,4151589⟩,
  ⟨3892561,4151530⟩,
  ⟨3892498,4151470⟩,
  ⟨3892434,4151411⟩,
  ⟨3892371,4151352⟩,
  ⟨3892308,4151292⟩,
  ⟨3892245,4151233⟩,
  ⟨3892182,4151173⟩,
  ⟨3892119,4151114⟩,
  ⟨3892056,4151055⟩
]

theorem screenB592400Block07680_07712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07680 screenB592400Boundary07712 screenB592400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7680 screenB592400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07712_07744 : List CellEndpoint := [
  ⟨3891993,4150995⟩,
  ⟨3891929,4150936⟩,
  ⟨3891866,4150877⟩,
  ⟨3891803,4150817⟩,
  ⟨3891740,4150758⟩,
  ⟨3891677,4150699⟩,
  ⟨3891614,4150639⟩,
  ⟨3891551,4150580⟩,
  ⟨3891488,4150521⟩,
  ⟨3891425,4150462⟩,
  ⟨3891362,4150402⟩,
  ⟨3891299,4150343⟩,
  ⟨3891236,4150284⟩,
  ⟨3891173,4150224⟩,
  ⟨3891110,4150165⟩,
  ⟨3891047,4150106⟩,
  ⟨3890984,4150047⟩,
  ⟨3890921,4149988⟩,
  ⟨3890858,4149928⟩,
  ⟨3890795,4149869⟩,
  ⟨3890732,4149810⟩,
  ⟨3890669,4149751⟩,
  ⟨3890606,4149691⟩,
  ⟨3890543,4149632⟩,
  ⟨3890480,4149573⟩,
  ⟨3890417,4149514⟩,
  ⟨3890354,4149455⟩,
  ⟨3890291,4149396⟩,
  ⟨3890228,4149336⟩,
  ⟨3890165,4149277⟩,
  ⟨3890102,4149218⟩,
  ⟨3890040,4149159⟩
]

theorem screenB592400Block07712_07744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07712 screenB592400Boundary07744 screenB592400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7712 screenB592400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07744_07776 : List CellEndpoint := [
  ⟨3889977,4149100⟩,
  ⟨3889914,4149041⟩,
  ⟨3889851,4148982⟩,
  ⟨3889788,4148922⟩,
  ⟨3889725,4148863⟩,
  ⟨3889662,4148804⟩,
  ⟨3889599,4148745⟩,
  ⟨3889537,4148686⟩,
  ⟨3889474,4148627⟩,
  ⟨3889411,4148568⟩,
  ⟨3889348,4148509⟩,
  ⟨3889285,4148450⟩,
  ⟨3889223,4148391⟩,
  ⟨3889160,4148332⟩,
  ⟨3889097,4148273⟩,
  ⟨3889034,4148214⟩,
  ⟨3888971,4148155⟩,
  ⟨3888909,4148096⟩,
  ⟨3888846,4148037⟩,
  ⟨3888783,4147978⟩,
  ⟨3888720,4147919⟩,
  ⟨3888658,4147860⟩,
  ⟨3888595,4147801⟩,
  ⟨3888532,4147742⟩,
  ⟨3888470,4147683⟩,
  ⟨3888407,4147624⟩,
  ⟨3888344,4147565⟩,
  ⟨3888281,4147506⟩,
  ⟨3888219,4147447⟩,
  ⟨3888156,4147388⟩,
  ⟨3888093,4147329⟩,
  ⟨3888031,4147270⟩
]

theorem screenB592400Block07744_07776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07744 screenB592400Boundary07776 screenB592400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7744 screenB592400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07776_07808 : List CellEndpoint := [
  ⟨3887968,4147211⟩,
  ⟨3887905,4147152⟩,
  ⟨3887843,4147093⟩,
  ⟨3887780,4147035⟩,
  ⟨3887718,4146976⟩,
  ⟨3887655,4146917⟩,
  ⟨3887592,4146858⟩,
  ⟨3887530,4146799⟩,
  ⟨3887467,4146740⟩,
  ⟨3887405,4146681⟩,
  ⟨3887342,4146623⟩,
  ⟨3887279,4146564⟩,
  ⟨3887217,4146505⟩,
  ⟨3887154,4146446⟩,
  ⟨3887092,4146387⟩,
  ⟨3887029,4146328⟩,
  ⟨3886967,4146270⟩,
  ⟨3886904,4146211⟩,
  ⟨3886841,4146152⟩,
  ⟨3886779,4146093⟩,
  ⟨3886716,4146034⟩,
  ⟨3886654,4145976⟩,
  ⟨3886591,4145917⟩,
  ⟨3886529,4145858⟩,
  ⟨3886466,4145799⟩,
  ⟨3886404,4145741⟩,
  ⟨3886341,4145682⟩,
  ⟨3886279,4145623⟩,
  ⟨3886217,4145564⟩,
  ⟨3886154,4145506⟩,
  ⟨3886092,4145447⟩,
  ⟨3886029,4145388⟩
]

theorem screenB592400Block07776_07808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07776 screenB592400Boundary07808 screenB592400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7776 screenB592400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07808_07840 : List CellEndpoint := [
  ⟨3885967,4145330⟩,
  ⟨3885904,4145271⟩,
  ⟨3885842,4145212⟩,
  ⟨3885779,4145154⟩,
  ⟨3885717,4145095⟩,
  ⟨3885655,4145036⟩,
  ⟨3885592,4144978⟩,
  ⟨3885530,4144919⟩,
  ⟨3885468,4144860⟩,
  ⟨3885405,4144802⟩,
  ⟨3885343,4144743⟩,
  ⟨3885280,4144684⟩,
  ⟨3885218,4144626⟩,
  ⟨3885156,4144567⟩,
  ⟨3885093,4144509⟩,
  ⟨3885031,4144450⟩,
  ⟨3884969,4144391⟩,
  ⟨3884906,4144333⟩,
  ⟨3884844,4144274⟩,
  ⟨3884782,4144216⟩,
  ⟨3884720,4144157⟩,
  ⟨3884657,4144099⟩,
  ⟨3884595,4144040⟩,
  ⟨3884533,4143982⟩,
  ⟨3884470,4143923⟩,
  ⟨3884408,4143865⟩,
  ⟨3884346,4143806⟩,
  ⟨3884284,4143747⟩,
  ⟨3884221,4143689⟩,
  ⟨3884159,4143630⟩,
  ⟨3884097,4143572⟩,
  ⟨3884035,4143513⟩
]

theorem screenB592400Block07808_07840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07808 screenB592400Boundary07840 screenB592400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7808 screenB592400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07840_07872 : List CellEndpoint := [
  ⟨3883972,4143455⟩,
  ⟨3883910,4143397⟩,
  ⟨3883848,4143338⟩,
  ⟨3883786,4143280⟩,
  ⟨3883724,4143221⟩,
  ⟨3883661,4143163⟩,
  ⟨3883599,4143104⟩,
  ⟨3883537,4143046⟩,
  ⟨3883475,4142987⟩,
  ⟨3883413,4142929⟩,
  ⟨3883351,4142871⟩,
  ⟨3883288,4142812⟩,
  ⟨3883226,4142754⟩,
  ⟨3883164,4142695⟩,
  ⟨3883102,4142637⟩,
  ⟨3883040,4142579⟩,
  ⟨3882978,4142520⟩,
  ⟨3882916,4142462⟩,
  ⟨3882854,4142404⟩,
  ⟨3882792,4142345⟩,
  ⟨3882729,4142287⟩,
  ⟨3882667,4142228⟩,
  ⟨3882605,4142170⟩,
  ⟨3882543,4142112⟩,
  ⟨3882481,4142054⟩,
  ⟨3882419,4141995⟩,
  ⟨3882357,4141937⟩,
  ⟨3882295,4141879⟩,
  ⟨3882233,4141820⟩,
  ⟨3882171,4141762⟩,
  ⟨3882109,4141704⟩,
  ⟨3882047,4141645⟩
]

theorem screenB592400Block07840_07872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07840 screenB592400Boundary07872 screenB592400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7840 screenB592400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07872_07904 : List CellEndpoint := [
  ⟨3881985,4141587⟩,
  ⟨3881923,4141529⟩,
  ⟨3881861,4141471⟩,
  ⟨3881799,4141412⟩,
  ⟨3881737,4141354⟩,
  ⟨3881675,4141296⟩,
  ⟨3881613,4141238⟩,
  ⟨3881551,4141180⟩,
  ⟨3881489,4141121⟩,
  ⟨3881427,4141063⟩,
  ⟨3881365,4141005⟩,
  ⟨3881304,4140947⟩,
  ⟨3881242,4140889⟩,
  ⟨3881180,4140830⟩,
  ⟨3881118,4140772⟩,
  ⟨3881056,4140714⟩,
  ⟨3880994,4140656⟩,
  ⟨3880932,4140598⟩,
  ⟨3880870,4140540⟩,
  ⟨3880808,4140481⟩,
  ⟨3880747,4140423⟩,
  ⟨3880685,4140365⟩,
  ⟨3880623,4140307⟩,
  ⟨3880561,4140249⟩,
  ⟨3880499,4140191⟩,
  ⟨3880437,4140133⟩,
  ⟨3880376,4140075⟩,
  ⟨3880314,4140017⟩,
  ⟨3880252,4139958⟩,
  ⟨3880190,4139900⟩,
  ⟨3880128,4139842⟩,
  ⟨3880066,4139784⟩
]

theorem screenB592400Block07872_07904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07872 screenB592400Boundary07904 screenB592400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7872 screenB592400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07904_07936 : List CellEndpoint := [
  ⟨3880005,4139726⟩,
  ⟨3879943,4139668⟩,
  ⟨3879881,4139610⟩,
  ⟨3879819,4139552⟩,
  ⟨3879758,4139494⟩,
  ⟨3879696,4139436⟩,
  ⟨3879634,4139378⟩,
  ⟨3879572,4139320⟩,
  ⟨3879511,4139262⟩,
  ⟨3879449,4139204⟩,
  ⟨3879387,4139146⟩,
  ⟨3879326,4139088⟩,
  ⟨3879264,4139030⟩,
  ⟨3879202,4138972⟩,
  ⟨3879140,4138914⟩,
  ⟨3879079,4138856⟩,
  ⟨3879017,4138798⟩,
  ⟨3878955,4138740⟩,
  ⟨3878894,4138682⟩,
  ⟨3878832,4138624⟩,
  ⟨3878771,4138567⟩,
  ⟨3878709,4138509⟩,
  ⟨3878647,4138451⟩,
  ⟨3878586,4138393⟩,
  ⟨3878524,4138335⟩,
  ⟨3878462,4138277⟩,
  ⟨3878401,4138219⟩,
  ⟨3878339,4138161⟩,
  ⟨3878278,4138103⟩,
  ⟨3878216,4138046⟩,
  ⟨3878154,4137988⟩,
  ⟨3878093,4137930⟩
]

theorem screenB592400Block07904_07936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07904 screenB592400Boundary07936 screenB592400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7904 screenB592400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07936_07968 : List CellEndpoint := [
  ⟨3878031,4137872⟩,
  ⟨3877970,4137814⟩,
  ⟨3877908,4137756⟩,
  ⟨3877847,4137699⟩,
  ⟨3877785,4137641⟩,
  ⟨3877724,4137583⟩,
  ⟨3877662,4137525⟩,
  ⟨3877600,4137467⟩,
  ⟨3877539,4137410⟩,
  ⟨3877477,4137352⟩,
  ⟨3877416,4137294⟩,
  ⟨3877354,4137236⟩,
  ⟨3877293,4137178⟩,
  ⟨3877232,4137121⟩,
  ⟨3877170,4137063⟩,
  ⟨3877109,4137005⟩,
  ⟨3877047,4136947⟩,
  ⟨3876986,4136890⟩,
  ⟨3876924,4136832⟩,
  ⟨3876863,4136774⟩,
  ⟨3876801,4136717⟩,
  ⟨3876740,4136659⟩,
  ⟨3876678,4136601⟩,
  ⟨3876617,4136543⟩,
  ⟨3876556,4136486⟩,
  ⟨3876494,4136428⟩,
  ⟨3876433,4136370⟩,
  ⟨3876371,4136313⟩,
  ⟨3876310,4136255⟩,
  ⟨3876249,4136197⟩,
  ⟨3876187,4136140⟩,
  ⟨3876126,4136082⟩
]

theorem screenB592400Block07936_07968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07936 screenB592400Boundary07968 screenB592400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7936 screenB592400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07968_08000 : List CellEndpoint := [
  ⟨3876065,4136025⟩,
  ⟨3876003,4135967⟩,
  ⟨3875942,4135909⟩,
  ⟨3875881,4135852⟩,
  ⟨3875819,4135794⟩,
  ⟨3875758,4135736⟩,
  ⟨3875697,4135679⟩,
  ⟨3875635,4135621⟩,
  ⟨3875574,4135564⟩,
  ⟨3875513,4135506⟩,
  ⟨3875451,4135449⟩,
  ⟨3875390,4135391⟩,
  ⟨3875329,4135333⟩,
  ⟨3875268,4135276⟩,
  ⟨3875206,4135218⟩,
  ⟨3875145,4135161⟩,
  ⟨3875084,4135103⟩,
  ⟨3875023,4135046⟩,
  ⟨3874961,4134988⟩,
  ⟨3874900,4134931⟩,
  ⟨3874839,4134873⟩,
  ⟨3874778,4134816⟩,
  ⟨3874717,4134758⟩,
  ⟨3874655,4134701⟩,
  ⟨3874594,4134643⟩,
  ⟨3874533,4134586⟩,
  ⟨3874472,4134528⟩,
  ⟨3874411,4134471⟩,
  ⟨3874349,4134413⟩,
  ⟨3874288,4134356⟩,
  ⟨3874227,4134299⟩,
  ⟨3874166,4134241⟩
]

theorem screenB592400Block07968_08000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07968 screenB592400Boundary08000 screenB592400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7968 screenB592400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08000_08032 : List CellEndpoint := [
  ⟨3874105,4134184⟩,
  ⟨3874044,4134126⟩,
  ⟨3873983,4134069⟩,
  ⟨3873921,4134011⟩,
  ⟨3873860,4133954⟩,
  ⟨3873799,4133897⟩,
  ⟨3873738,4133839⟩,
  ⟨3873677,4133782⟩,
  ⟨3873616,4133725⟩,
  ⟨3873555,4133667⟩,
  ⟨3873494,4133610⟩,
  ⟨3873433,4133552⟩,
  ⟨3873372,4133495⟩,
  ⟨3873311,4133438⟩,
  ⟨3873250,4133380⟩,
  ⟨3873189,4133323⟩,
  ⟨3873127,4133266⟩,
  ⟨3873066,4133208⟩,
  ⟨3873005,4133151⟩,
  ⟨3872944,4133094⟩,
  ⟨3872883,4133037⟩,
  ⟨3872822,4132979⟩,
  ⟨3872761,4132922⟩,
  ⟨3872700,4132865⟩,
  ⟨3872639,4132807⟩,
  ⟨3872578,4132750⟩,
  ⟨3872517,4132693⟩,
  ⟨3872457,4132636⟩,
  ⟨3872396,4132578⟩,
  ⟨3872335,4132521⟩,
  ⟨3872274,4132464⟩,
  ⟨3872213,4132407⟩
]

theorem screenB592400Block08000_08032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08000 screenB592400Boundary08032 screenB592400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8000 screenB592400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08032_08064 : List CellEndpoint := [
  ⟨3872152,4132349⟩,
  ⟨3872091,4132292⟩,
  ⟨3872030,4132235⟩,
  ⟨3871969,4132178⟩,
  ⟨3871908,4132121⟩,
  ⟨3871847,4132063⟩,
  ⟨3871786,4132006⟩,
  ⟨3871725,4131949⟩,
  ⟨3871665,4131892⟩,
  ⟨3871604,4131835⟩,
  ⟨3871543,4131778⟩,
  ⟨3871482,4131720⟩,
  ⟨3871421,4131663⟩,
  ⟨3871360,4131606⟩,
  ⟨3871299,4131549⟩,
  ⟨3871239,4131492⟩,
  ⟨3871178,4131435⟩,
  ⟨3871117,4131378⟩,
  ⟨3871056,4131321⟩,
  ⟨3870995,4131264⟩,
  ⟨3870934,4131206⟩,
  ⟨3870874,4131149⟩,
  ⟨3870813,4131092⟩,
  ⟨3870752,4131035⟩,
  ⟨3870691,4130978⟩,
  ⟨3870631,4130921⟩,
  ⟨3870570,4130864⟩,
  ⟨3870509,4130807⟩,
  ⟨3870448,4130750⟩,
  ⟨3870388,4130693⟩,
  ⟨3870327,4130636⟩,
  ⟨3870266,4130579⟩
]

theorem screenB592400Block08032_08064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08032 screenB592400Boundary08064 screenB592400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8032 screenB592400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08064_08096 : List CellEndpoint := [
  ⟨3870205,4130522⟩,
  ⟨3870145,4130465⟩,
  ⟨3870084,4130408⟩,
  ⟨3870023,4130351⟩,
  ⟨3869962,4130294⟩,
  ⟨3869902,4130237⟩,
  ⟨3869841,4130180⟩,
  ⟨3869780,4130123⟩,
  ⟨3869720,4130066⟩,
  ⟨3869659,4130009⟩,
  ⟨3869598,4129952⟩,
  ⟨3869538,4129895⟩,
  ⟨3869477,4129838⟩,
  ⟨3869416,4129781⟩,
  ⟨3869356,4129724⟩,
  ⟨3869295,4129667⟩,
  ⟨3869235,4129610⟩,
  ⟨3869174,4129554⟩,
  ⟨3869113,4129497⟩,
  ⟨3869053,4129440⟩,
  ⟨3868992,4129383⟩,
  ⟨3868932,4129326⟩,
  ⟨3868871,4129269⟩,
  ⟨3868810,4129212⟩,
  ⟨3868750,4129155⟩,
  ⟨3868689,4129098⟩,
  ⟨3868629,4129042⟩,
  ⟨3868568,4128985⟩,
  ⟨3868508,4128928⟩,
  ⟨3868447,4128871⟩,
  ⟨3868387,4128814⟩,
  ⟨3868326,4128757⟩
]

theorem screenB592400Block08064_08096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08064 screenB592400Boundary08096 screenB592400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8064 screenB592400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08096_08128 : List CellEndpoint := [
  ⟨3868266,4128701⟩,
  ⟨3868205,4128644⟩,
  ⟨3868145,4128587⟩,
  ⟨3868084,4128530⟩,
  ⟨3868024,4128473⟩,
  ⟨3867963,4128417⟩,
  ⟨3867903,4128360⟩,
  ⟨3867842,4128303⟩,
  ⟨3867782,4128246⟩,
  ⟨3867721,4128190⟩,
  ⟨3867661,4128133⟩,
  ⟨3867600,4128076⟩,
  ⟨3867540,4128019⟩,
  ⟨3867479,4127963⟩,
  ⟨3867419,4127906⟩,
  ⟨3867359,4127849⟩,
  ⟨3867298,4127792⟩,
  ⟨3867238,4127736⟩,
  ⟨3867177,4127679⟩,
  ⟨3867117,4127622⟩,
  ⟨3867057,4127566⟩,
  ⟨3866996,4127509⟩,
  ⟨3866936,4127452⟩,
  ⟨3866875,4127396⟩,
  ⟨3866815,4127339⟩,
  ⟨3866755,4127282⟩,
  ⟨3866694,4127226⟩,
  ⟨3866634,4127169⟩,
  ⟨3866574,4127112⟩,
  ⟨3866513,4127056⟩,
  ⟨3866453,4126999⟩,
  ⟨3866393,4126943⟩
]

theorem screenB592400Block08096_08128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08096 screenB592400Boundary08128 screenB592400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8096 screenB592400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08128_08160 : List CellEndpoint := [
  ⟨3866332,4126886⟩,
  ⟨3866272,4126829⟩,
  ⟨3866212,4126773⟩,
  ⟨3866152,4126716⟩,
  ⟨3866091,4126660⟩,
  ⟨3866031,4126603⟩,
  ⟨3865971,4126546⟩,
  ⟨3865910,4126490⟩,
  ⟨3865850,4126433⟩,
  ⟨3865790,4126377⟩,
  ⟨3865730,4126320⟩,
  ⟨3865669,4126264⟩,
  ⟨3865609,4126207⟩,
  ⟨3865549,4126151⟩,
  ⟨3865489,4126094⟩,
  ⟨3865428,4126038⟩,
  ⟨3865368,4125981⟩,
  ⟨3865308,4125924⟩,
  ⟨3865248,4125868⟩,
  ⟨3865188,4125811⟩,
  ⟨3865128,4125755⟩,
  ⟨3865067,4125699⟩,
  ⟨3865007,4125642⟩,
  ⟨3864947,4125586⟩,
  ⟨3864887,4125529⟩,
  ⟨3864827,4125473⟩,
  ⟨3864767,4125416⟩,
  ⟨3864706,4125360⟩,
  ⟨3864646,4125303⟩,
  ⟨3864586,4125247⟩,
  ⟨3864526,4125190⟩,
  ⟨3864466,4125134⟩
]

theorem screenB592400Block08128_08160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08128 screenB592400Boundary08160 screenB592400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8128 screenB592400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows08160_08192 : List CellEndpoint := [
  ⟨3864406,4125078⟩,
  ⟨3864346,4125021⟩,
  ⟨3864286,4124965⟩,
  ⟨3864225,4124908⟩,
  ⟨3864165,4124852⟩,
  ⟨3864105,4124796⟩,
  ⟨3864045,4124739⟩,
  ⟨3863985,4124683⟩,
  ⟨3863925,4124627⟩,
  ⟨3863865,4124570⟩,
  ⟨3863805,4124514⟩,
  ⟨3863745,4124458⟩,
  ⟨3863685,4124401⟩,
  ⟨3863625,4124345⟩,
  ⟨3863565,4124289⟩,
  ⟨3863505,4124232⟩,
  ⟨3863445,4124176⟩,
  ⟨3863385,4124120⟩,
  ⟨3863325,4124063⟩,
  ⟨3863265,4124007⟩,
  ⟨3863205,4123951⟩,
  ⟨3863145,4123894⟩,
  ⟨3863085,4123838⟩,
  ⟨3863025,4123782⟩,
  ⟨3862965,4123726⟩,
  ⟨3862905,4123669⟩,
  ⟨3862845,4123613⟩,
  ⟨3862785,4123557⟩,
  ⟨3862725,4123501⟩,
  ⟨3862665,4123444⟩,
  ⟨3862605,4123388⟩,
  ⟨3862545,4123332⟩
]

theorem screenB592400Block08160_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08160 screenB592400Boundary08192 screenB592400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 8160 screenB592400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07168_07232 : List CellEndpoint := screenB592400Rows07168_07200++screenB592400Rows07200_07232
theorem screenB592400Block07168_07232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary07232 screenB592400Rows07168_07232 :=
  screenB592400Block07168_07200.append screenB592400Block07200_07232

def screenB592400Rows07232_07296 : List CellEndpoint := screenB592400Rows07232_07264++screenB592400Rows07264_07296
theorem screenB592400Block07232_07296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07232 screenB592400Boundary07296 screenB592400Rows07232_07296 :=
  screenB592400Block07232_07264.append screenB592400Block07264_07296

def screenB592400Rows07168_07296 : List CellEndpoint := screenB592400Rows07168_07232++screenB592400Rows07232_07296
theorem screenB592400Block07168_07296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary07296 screenB592400Rows07168_07296 :=
  screenB592400Block07168_07232.append screenB592400Block07232_07296

def screenB592400Rows07296_07360 : List CellEndpoint := screenB592400Rows07296_07328++screenB592400Rows07328_07360
theorem screenB592400Block07296_07360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07296 screenB592400Boundary07360 screenB592400Rows07296_07360 :=
  screenB592400Block07296_07328.append screenB592400Block07328_07360

def screenB592400Rows07360_07424 : List CellEndpoint := screenB592400Rows07360_07392++screenB592400Rows07392_07424
theorem screenB592400Block07360_07424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07360 screenB592400Boundary07424 screenB592400Rows07360_07424 :=
  screenB592400Block07360_07392.append screenB592400Block07392_07424

def screenB592400Rows07296_07424 : List CellEndpoint := screenB592400Rows07296_07360++screenB592400Rows07360_07424
theorem screenB592400Block07296_07424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07296 screenB592400Boundary07424 screenB592400Rows07296_07424 :=
  screenB592400Block07296_07360.append screenB592400Block07360_07424

def screenB592400Rows07168_07424 : List CellEndpoint := screenB592400Rows07168_07296++screenB592400Rows07296_07424
theorem screenB592400Block07168_07424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary07424 screenB592400Rows07168_07424 :=
  screenB592400Block07168_07296.append screenB592400Block07296_07424

def screenB592400Rows07424_07488 : List CellEndpoint := screenB592400Rows07424_07456++screenB592400Rows07456_07488
theorem screenB592400Block07424_07488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07424 screenB592400Boundary07488 screenB592400Rows07424_07488 :=
  screenB592400Block07424_07456.append screenB592400Block07456_07488

def screenB592400Rows07488_07552 : List CellEndpoint := screenB592400Rows07488_07520++screenB592400Rows07520_07552
theorem screenB592400Block07488_07552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07488 screenB592400Boundary07552 screenB592400Rows07488_07552 :=
  screenB592400Block07488_07520.append screenB592400Block07520_07552

def screenB592400Rows07424_07552 : List CellEndpoint := screenB592400Rows07424_07488++screenB592400Rows07488_07552
theorem screenB592400Block07424_07552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07424 screenB592400Boundary07552 screenB592400Rows07424_07552 :=
  screenB592400Block07424_07488.append screenB592400Block07488_07552

def screenB592400Rows07552_07616 : List CellEndpoint := screenB592400Rows07552_07584++screenB592400Rows07584_07616
theorem screenB592400Block07552_07616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07552 screenB592400Boundary07616 screenB592400Rows07552_07616 :=
  screenB592400Block07552_07584.append screenB592400Block07584_07616

def screenB592400Rows07616_07680 : List CellEndpoint := screenB592400Rows07616_07648++screenB592400Rows07648_07680
theorem screenB592400Block07616_07680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07616 screenB592400Boundary07680 screenB592400Rows07616_07680 :=
  screenB592400Block07616_07648.append screenB592400Block07648_07680

def screenB592400Rows07552_07680 : List CellEndpoint := screenB592400Rows07552_07616++screenB592400Rows07616_07680
theorem screenB592400Block07552_07680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07552 screenB592400Boundary07680 screenB592400Rows07552_07680 :=
  screenB592400Block07552_07616.append screenB592400Block07616_07680

def screenB592400Rows07424_07680 : List CellEndpoint := screenB592400Rows07424_07552++screenB592400Rows07552_07680
theorem screenB592400Block07424_07680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07424 screenB592400Boundary07680 screenB592400Rows07424_07680 :=
  screenB592400Block07424_07552.append screenB592400Block07552_07680

def screenB592400Rows07168_07680 : List CellEndpoint := screenB592400Rows07168_07424++screenB592400Rows07424_07680
theorem screenB592400Block07168_07680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary07680 screenB592400Rows07168_07680 :=
  screenB592400Block07168_07424.append screenB592400Block07424_07680

def screenB592400Rows07680_07744 : List CellEndpoint := screenB592400Rows07680_07712++screenB592400Rows07712_07744
theorem screenB592400Block07680_07744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07680 screenB592400Boundary07744 screenB592400Rows07680_07744 :=
  screenB592400Block07680_07712.append screenB592400Block07712_07744

def screenB592400Rows07744_07808 : List CellEndpoint := screenB592400Rows07744_07776++screenB592400Rows07776_07808
theorem screenB592400Block07744_07808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07744 screenB592400Boundary07808 screenB592400Rows07744_07808 :=
  screenB592400Block07744_07776.append screenB592400Block07776_07808

def screenB592400Rows07680_07808 : List CellEndpoint := screenB592400Rows07680_07744++screenB592400Rows07744_07808
theorem screenB592400Block07680_07808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07680 screenB592400Boundary07808 screenB592400Rows07680_07808 :=
  screenB592400Block07680_07744.append screenB592400Block07744_07808

def screenB592400Rows07808_07872 : List CellEndpoint := screenB592400Rows07808_07840++screenB592400Rows07840_07872
theorem screenB592400Block07808_07872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07808 screenB592400Boundary07872 screenB592400Rows07808_07872 :=
  screenB592400Block07808_07840.append screenB592400Block07840_07872

def screenB592400Rows07872_07936 : List CellEndpoint := screenB592400Rows07872_07904++screenB592400Rows07904_07936
theorem screenB592400Block07872_07936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07872 screenB592400Boundary07936 screenB592400Rows07872_07936 :=
  screenB592400Block07872_07904.append screenB592400Block07904_07936

def screenB592400Rows07808_07936 : List CellEndpoint := screenB592400Rows07808_07872++screenB592400Rows07872_07936
theorem screenB592400Block07808_07936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07808 screenB592400Boundary07936 screenB592400Rows07808_07936 :=
  screenB592400Block07808_07872.append screenB592400Block07872_07936

def screenB592400Rows07680_07936 : List CellEndpoint := screenB592400Rows07680_07808++screenB592400Rows07808_07936
theorem screenB592400Block07680_07936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07680 screenB592400Boundary07936 screenB592400Rows07680_07936 :=
  screenB592400Block07680_07808.append screenB592400Block07808_07936

def screenB592400Rows07936_08000 : List CellEndpoint := screenB592400Rows07936_07968++screenB592400Rows07968_08000
theorem screenB592400Block07936_08000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07936 screenB592400Boundary08000 screenB592400Rows07936_08000 :=
  screenB592400Block07936_07968.append screenB592400Block07968_08000

def screenB592400Rows08000_08064 : List CellEndpoint := screenB592400Rows08000_08032++screenB592400Rows08032_08064
theorem screenB592400Block08000_08064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08000 screenB592400Boundary08064 screenB592400Rows08000_08064 :=
  screenB592400Block08000_08032.append screenB592400Block08032_08064

def screenB592400Rows07936_08064 : List CellEndpoint := screenB592400Rows07936_08000++screenB592400Rows08000_08064
theorem screenB592400Block07936_08064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07936 screenB592400Boundary08064 screenB592400Rows07936_08064 :=
  screenB592400Block07936_08000.append screenB592400Block08000_08064

def screenB592400Rows08064_08128 : List CellEndpoint := screenB592400Rows08064_08096++screenB592400Rows08096_08128
theorem screenB592400Block08064_08128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08064 screenB592400Boundary08128 screenB592400Rows08064_08128 :=
  screenB592400Block08064_08096.append screenB592400Block08096_08128

def screenB592400Rows08128_08192 : List CellEndpoint := screenB592400Rows08128_08160++screenB592400Rows08160_08192
theorem screenB592400Block08128_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08128 screenB592400Boundary08192 screenB592400Rows08128_08192 :=
  screenB592400Block08128_08160.append screenB592400Block08160_08192

def screenB592400Rows08064_08192 : List CellEndpoint := screenB592400Rows08064_08128++screenB592400Rows08128_08192
theorem screenB592400Block08064_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08064 screenB592400Boundary08192 screenB592400Rows08064_08192 :=
  screenB592400Block08064_08128.append screenB592400Block08128_08192

def screenB592400Rows07936_08192 : List CellEndpoint := screenB592400Rows07936_08064++screenB592400Rows08064_08192
theorem screenB592400Block07936_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07936 screenB592400Boundary08192 screenB592400Rows07936_08192 :=
  screenB592400Block07936_08064.append screenB592400Block08064_08192

def screenB592400Rows07680_08192 : List CellEndpoint := screenB592400Rows07680_07936++screenB592400Rows07936_08192
theorem screenB592400Block07680_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07680 screenB592400Boundary08192 screenB592400Rows07680_08192 :=
  screenB592400Block07680_07936.append screenB592400Block07936_08192

def screenB592400Rows07168_08192 : List CellEndpoint := screenB592400Rows07168_07680++screenB592400Rows07680_08192
theorem screenB592400Block07168_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07168 screenB592400Boundary08192 screenB592400Rows07168_08192 :=
  screenB592400Block07168_07680.append screenB592400Block07680_08192

end V8.RealModel.ScreenGrid
