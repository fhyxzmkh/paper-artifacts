import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows04096_04128 : List CellEndpoint := [
  ⟨3937346,4193666⟩,
  ⟨3937229,4193555⟩,
  ⟨3937112,4193445⟩,
  ⟨3936995,4193334⟩,
  ⟨3936878,4193223⟩,
  ⟨3936761,4193113⟩,
  ⟨3936644,4193002⟩,
  ⟨3936527,4192892⟩,
  ⟨3936410,4192781⟩,
  ⟨3936293,4192671⟩,
  ⟨3936176,4192560⟩,
  ⟨3936059,4192450⟩,
  ⟨3935942,4192339⟩,
  ⟨3935825,4192229⟩,
  ⟨3935708,4192118⟩,
  ⟨3935591,4192008⟩,
  ⟨3935475,4191898⟩,
  ⟨3935358,4191787⟩,
  ⟨3935241,4191677⟩,
  ⟨3935124,4191567⟩,
  ⟨3935008,4191457⟩,
  ⟨3934891,4191346⟩,
  ⟨3934774,4191236⟩,
  ⟨3934658,4191126⟩,
  ⟨3934541,4191016⟩,
  ⟨3934425,4190906⟩,
  ⟨3934308,4190796⟩,
  ⟨3934192,4190686⟩,
  ⟨3934075,4190576⟩,
  ⟨3933959,4190466⟩,
  ⟨3933842,4190356⟩,
  ⟨3933726,4190246⟩
]

theorem screenA213700Block04096_04128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary04128 screenA213700Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4096 screenA213700Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04128_04160 : List CellEndpoint := [
  ⟨3933609,4190136⟩,
  ⟨3933493,4190026⟩,
  ⟨3933377,4189916⟩,
  ⟨3933260,4189806⟩,
  ⟨3933144,4189696⟩,
  ⟨3933028,4189586⟩,
  ⟨3932912,4189477⟩,
  ⟨3932795,4189367⟩,
  ⟨3932679,4189257⟩,
  ⟨3932563,4189147⟩,
  ⟨3932447,4189038⟩,
  ⟨3932331,4188928⟩,
  ⟨3932215,4188818⟩,
  ⟨3932099,4188709⟩,
  ⟨3931982,4188599⟩,
  ⟨3931866,4188489⟩,
  ⟨3931750,4188380⟩,
  ⟨3931635,4188270⟩,
  ⟨3931519,4188161⟩,
  ⟨3931403,4188051⟩,
  ⟨3931287,4187942⟩,
  ⟨3931171,4187832⟩,
  ⟨3931055,4187723⟩,
  ⟨3930939,4187614⟩,
  ⟨3930823,4187504⟩,
  ⟨3930708,4187395⟩,
  ⟨3930592,4187286⟩,
  ⟨3930476,4187176⟩,
  ⟨3930360,4187067⟩,
  ⟨3930245,4186958⟩,
  ⟨3930129,4186848⟩,
  ⟨3930014,4186739⟩
]

theorem screenA213700Block04128_04160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04128 screenA213700Boundary04160 screenA213700Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4128 screenA213700Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04160_04192 : List CellEndpoint := [
  ⟨3929898,4186630⟩,
  ⟨3929782,4186521⟩,
  ⟨3929667,4186412⟩,
  ⟨3929551,4186303⟩,
  ⟨3929436,4186194⟩,
  ⟨3929320,4186084⟩,
  ⟨3929205,4185975⟩,
  ⟨3929089,4185866⟩,
  ⟨3928974,4185757⟩,
  ⟨3928859,4185648⟩,
  ⟨3928743,4185540⟩,
  ⟨3928628,4185431⟩,
  ⟨3928513,4185322⟩,
  ⟨3928397,4185213⟩,
  ⟨3928282,4185104⟩,
  ⟨3928167,4184995⟩,
  ⟨3928052,4184886⟩,
  ⟨3927937,4184778⟩,
  ⟨3927821,4184669⟩,
  ⟨3927706,4184560⟩,
  ⟨3927591,4184451⟩,
  ⟨3927476,4184343⟩,
  ⟨3927361,4184234⟩,
  ⟨3927246,4184125⟩,
  ⟨3927131,4184017⟩,
  ⟨3927016,4183908⟩,
  ⟨3926901,4183800⟩,
  ⟨3926786,4183691⟩,
  ⟨3926671,4183583⟩,
  ⟨3926556,4183474⟩,
  ⟨3926442,4183366⟩,
  ⟨3926327,4183257⟩
]

theorem screenA213700Block04160_04192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04160 screenA213700Boundary04192 screenA213700Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4160 screenA213700Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04192_04224 : List CellEndpoint := [
  ⟨3926212,4183149⟩,
  ⟨3926097,4183040⟩,
  ⟨3925982,4182932⟩,
  ⟨3925868,4182823⟩,
  ⟨3925753,4182715⟩,
  ⟨3925638,4182607⟩,
  ⟨3925523,4182499⟩,
  ⟨3925409,4182390⟩,
  ⟨3925294,4182282⟩,
  ⟨3925180,4182174⟩,
  ⟨3925065,4182066⟩,
  ⟨3924951,4181957⟩,
  ⟨3924836,4181849⟩,
  ⟨3924722,4181741⟩,
  ⟨3924607,4181633⟩,
  ⟨3924493,4181525⟩,
  ⟨3924378,4181417⟩,
  ⟨3924264,4181309⟩,
  ⟨3924149,4181201⟩,
  ⟨3924035,4181093⟩,
  ⟨3923921,4180985⟩,
  ⟨3923806,4180877⟩,
  ⟨3923692,4180769⟩,
  ⟨3923578,4180661⟩,
  ⟨3923464,4180553⟩,
  ⟨3923349,4180445⟩,
  ⟨3923235,4180338⟩,
  ⟨3923121,4180230⟩,
  ⟨3923007,4180122⟩,
  ⟨3922893,4180014⟩,
  ⟨3922779,4179906⟩,
  ⟨3922665,4179799⟩
]

theorem screenA213700Block04192_04224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04192 screenA213700Boundary04224 screenA213700Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4192 screenA213700Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04224_04256 : List CellEndpoint := [
  ⟨3922551,4179691⟩,
  ⟨3922437,4179583⟩,
  ⟨3922323,4179476⟩,
  ⟨3922209,4179368⟩,
  ⟨3922095,4179261⟩,
  ⟨3921981,4179153⟩,
  ⟨3921867,4179045⟩,
  ⟨3921753,4178938⟩,
  ⟨3921639,4178830⟩,
  ⟨3921525,4178723⟩,
  ⟨3921412,4178615⟩,
  ⟨3921298,4178508⟩,
  ⟨3921184,4178401⟩,
  ⟨3921070,4178293⟩,
  ⟨3920957,4178186⟩,
  ⟨3920843,4178078⟩,
  ⟨3920729,4177971⟩,
  ⟨3920616,4177864⟩,
  ⟨3920502,4177757⟩,
  ⟨3920388,4177649⟩,
  ⟨3920275,4177542⟩,
  ⟨3920161,4177435⟩,
  ⟨3920048,4177328⟩,
  ⟨3919934,4177221⟩,
  ⟨3919821,4177113⟩,
  ⟨3919707,4177006⟩,
  ⟨3919594,4176899⟩,
  ⟨3919481,4176792⟩,
  ⟨3919367,4176685⟩,
  ⟨3919254,4176578⟩,
  ⟨3919141,4176471⟩,
  ⟨3919027,4176364⟩
]

theorem screenA213700Block04224_04256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04224 screenA213700Boundary04256 screenA213700Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4224 screenA213700Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04256_04288 : List CellEndpoint := [
  ⟨3918914,4176257⟩,
  ⟨3918801,4176150⟩,
  ⟨3918688,4176043⟩,
  ⟨3918574,4175936⟩,
  ⟨3918461,4175829⟩,
  ⟨3918348,4175723⟩,
  ⟨3918235,4175616⟩,
  ⟨3918122,4175509⟩,
  ⟨3918009,4175402⟩,
  ⟨3917896,4175295⟩,
  ⟨3917783,4175189⟩,
  ⟨3917670,4175082⟩,
  ⟨3917557,4174975⟩,
  ⟨3917444,4174869⟩,
  ⟨3917331,4174762⟩,
  ⟨3917218,4174655⟩,
  ⟨3917105,4174549⟩,
  ⟨3916992,4174442⟩,
  ⟨3916879,4174336⟩,
  ⟨3916766,4174229⟩,
  ⟨3916653,4174123⟩,
  ⟨3916541,4174016⟩,
  ⟨3916428,4173910⟩,
  ⟨3916315,4173803⟩,
  ⟨3916202,4173697⟩,
  ⟨3916090,4173590⟩,
  ⟨3915977,4173484⟩,
  ⟨3915864,4173378⟩,
  ⟨3915752,4173271⟩,
  ⟨3915639,4173165⟩,
  ⟨3915527,4173059⟩,
  ⟨3915414,4172952⟩
]

theorem screenA213700Block04256_04288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04256 screenA213700Boundary04288 screenA213700Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4256 screenA213700Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04288_04320 : List CellEndpoint := [
  ⟨3915302,4172846⟩,
  ⟨3915189,4172740⟩,
  ⟨3915077,4172634⟩,
  ⟨3914964,4172528⟩,
  ⟨3914852,4172421⟩,
  ⟨3914739,4172315⟩,
  ⟨3914627,4172209⟩,
  ⟨3914515,4172103⟩,
  ⟨3914402,4171997⟩,
  ⟨3914290,4171891⟩,
  ⟨3914178,4171785⟩,
  ⟨3914065,4171679⟩,
  ⟨3913953,4171573⟩,
  ⟨3913841,4171467⟩,
  ⟨3913729,4171361⟩,
  ⟨3913617,4171255⟩,
  ⟨3913504,4171149⟩,
  ⟨3913392,4171044⟩,
  ⟨3913280,4170938⟩,
  ⟨3913168,4170832⟩,
  ⟨3913056,4170726⟩,
  ⟨3912944,4170620⟩,
  ⟨3912832,4170515⟩,
  ⟨3912720,4170409⟩,
  ⟨3912608,4170303⟩,
  ⟨3912496,4170197⟩,
  ⟨3912384,4170092⟩,
  ⟨3912272,4169986⟩,
  ⟨3912160,4169881⟩,
  ⟨3912048,4169775⟩,
  ⟨3911937,4169669⟩,
  ⟨3911825,4169564⟩
]

theorem screenA213700Block04288_04320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04288 screenA213700Boundary04320 screenA213700Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4288 screenA213700Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04320_04352 : List CellEndpoint := [
  ⟨3911713,4169458⟩,
  ⟨3911601,4169353⟩,
  ⟨3911490,4169247⟩,
  ⟨3911378,4169142⟩,
  ⟨3911266,4169036⟩,
  ⟨3911154,4168931⟩,
  ⟨3911043,4168826⟩,
  ⟨3910931,4168720⟩,
  ⟨3910820,4168615⟩,
  ⟨3910708,4168509⟩,
  ⟨3910596,4168404⟩,
  ⟨3910485,4168299⟩,
  ⟨3910373,4168194⟩,
  ⟨3910262,4168088⟩,
  ⟨3910150,4167983⟩,
  ⟨3910039,4167878⟩,
  ⟨3909928,4167773⟩,
  ⟨3909816,4167668⟩,
  ⟨3909705,4167562⟩,
  ⟨3909593,4167457⟩,
  ⟨3909482,4167352⟩,
  ⟨3909371,4167247⟩,
  ⟨3909260,4167142⟩,
  ⟨3909148,4167037⟩,
  ⟨3909037,4166932⟩,
  ⟨3908926,4166827⟩,
  ⟨3908815,4166722⟩,
  ⟨3908704,4166617⟩,
  ⟨3908592,4166512⟩,
  ⟨3908481,4166407⟩,
  ⟨3908370,4166302⟩,
  ⟨3908259,4166198⟩
]

theorem screenA213700Block04320_04352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04320 screenA213700Boundary04352 screenA213700Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4320 screenA213700Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04352_04384 : List CellEndpoint := [
  ⟨3908148,4166093⟩,
  ⟨3908037,4165988⟩,
  ⟨3907926,4165883⟩,
  ⟨3907815,4165778⟩,
  ⟨3907704,4165674⟩,
  ⟨3907593,4165569⟩,
  ⟨3907482,4165464⟩,
  ⟨3907371,4165360⟩,
  ⟨3907260,4165255⟩,
  ⟨3907150,4165150⟩,
  ⟨3907039,4165046⟩,
  ⟨3906928,4164941⟩,
  ⟨3906817,4164836⟩,
  ⟨3906706,4164732⟩,
  ⟨3906596,4164627⟩,
  ⟨3906485,4164523⟩,
  ⟨3906374,4164418⟩,
  ⟨3906264,4164314⟩,
  ⟨3906153,4164209⟩,
  ⟨3906042,4164105⟩,
  ⟨3905932,4164001⟩,
  ⟨3905821,4163896⟩,
  ⟨3905711,4163792⟩,
  ⟨3905600,4163688⟩,
  ⟨3905489,4163583⟩,
  ⟨3905379,4163479⟩,
  ⟨3905269,4163375⟩,
  ⟨3905158,4163270⟩,
  ⟨3905048,4163166⟩,
  ⟨3904937,4163062⟩,
  ⟨3904827,4162958⟩,
  ⟨3904717,4162854⟩
]

theorem screenA213700Block04352_04384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04352 screenA213700Boundary04384 screenA213700Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4352 screenA213700Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04384_04416 : List CellEndpoint := [
  ⟨3904606,4162750⟩,
  ⟨3904496,4162645⟩,
  ⟨3904386,4162541⟩,
  ⟨3904275,4162437⟩,
  ⟨3904165,4162333⟩,
  ⟨3904055,4162229⟩,
  ⟨3903945,4162125⟩,
  ⟨3903834,4162021⟩,
  ⟨3903724,4161917⟩,
  ⟨3903614,4161813⟩,
  ⟨3903504,4161709⟩,
  ⟨3903394,4161605⟩,
  ⟨3903284,4161501⟩,
  ⟨3903174,4161398⟩,
  ⟨3903064,4161294⟩,
  ⟨3902954,4161190⟩,
  ⟨3902844,4161086⟩,
  ⟨3902734,4160982⟩,
  ⟨3902624,4160879⟩,
  ⟨3902514,4160775⟩,
  ⟨3902404,4160671⟩,
  ⟨3902294,4160567⟩,
  ⟨3902184,4160464⟩,
  ⟨3902075,4160360⟩,
  ⟨3901965,4160256⟩,
  ⟨3901855,4160153⟩,
  ⟨3901745,4160049⟩,
  ⟨3901636,4159946⟩,
  ⟨3901526,4159842⟩,
  ⟨3901416,4159739⟩,
  ⟨3901306,4159635⟩,
  ⟨3901197,4159532⟩
]

theorem screenA213700Block04384_04416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04384 screenA213700Boundary04416 screenA213700Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4384 screenA213700Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04416_04448 : List CellEndpoint := [
  ⟨3901087,4159428⟩,
  ⟨3900978,4159325⟩,
  ⟨3900868,4159221⟩,
  ⟨3900758,4159118⟩,
  ⟨3900649,4159015⟩,
  ⟨3900539,4158911⟩,
  ⟨3900430,4158808⟩,
  ⟨3900320,4158705⟩,
  ⟨3900211,4158601⟩,
  ⟨3900102,4158498⟩,
  ⟨3899992,4158395⟩,
  ⟨3899883,4158291⟩,
  ⟨3899773,4158188⟩,
  ⟨3899664,4158085⟩,
  ⟨3899555,4157982⟩,
  ⟨3899445,4157879⟩,
  ⟨3899336,4157776⟩,
  ⟨3899227,4157673⟩,
  ⟨3899118,4157569⟩,
  ⟨3899009,4157466⟩,
  ⟨3898899,4157363⟩,
  ⟨3898790,4157260⟩,
  ⟨3898681,4157157⟩,
  ⟨3898572,4157054⟩,
  ⟨3898463,4156951⟩,
  ⟨3898354,4156848⟩,
  ⟨3898245,4156746⟩,
  ⟨3898136,4156643⟩,
  ⟨3898027,4156540⟩,
  ⟨3897918,4156437⟩,
  ⟨3897809,4156334⟩,
  ⟨3897700,4156231⟩
]

theorem screenA213700Block04416_04448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04416 screenA213700Boundary04448 screenA213700Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4416 screenA213700Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04448_04480 : List CellEndpoint := [
  ⟨3897591,4156128⟩,
  ⟨3897482,4156026⟩,
  ⟨3897373,4155923⟩,
  ⟨3897264,4155820⟩,
  ⟨3897155,4155717⟩,
  ⟨3897046,4155615⟩,
  ⟨3896938,4155512⟩,
  ⟨3896829,4155409⟩,
  ⟨3896720,4155307⟩,
  ⟨3896611,4155204⟩,
  ⟨3896503,4155102⟩,
  ⟨3896394,4154999⟩,
  ⟨3896285,4154897⟩,
  ⟨3896177,4154794⟩,
  ⟨3896068,4154692⟩,
  ⟨3895960,4154589⟩,
  ⟨3895851,4154487⟩,
  ⟨3895742,4154384⟩,
  ⟨3895634,4154282⟩,
  ⟨3895525,4154179⟩,
  ⟨3895417,4154077⟩,
  ⟨3895308,4153975⟩,
  ⟨3895200,4153872⟩,
  ⟨3895091,4153770⟩,
  ⟨3894983,4153668⟩,
  ⟨3894875,4153565⟩,
  ⟨3894766,4153463⟩,
  ⟨3894658,4153361⟩,
  ⟨3894550,4153259⟩,
  ⟨3894441,4153156⟩,
  ⟨3894333,4153054⟩,
  ⟨3894225,4152952⟩
]

theorem screenA213700Block04448_04480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04448 screenA213700Boundary04480 screenA213700Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4448 screenA213700Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04480_04512 : List CellEndpoint := [
  ⟨3894117,4152850⟩,
  ⟨3894008,4152748⟩,
  ⟨3893900,4152646⟩,
  ⟨3893792,4152544⟩,
  ⟨3893684,4152442⟩,
  ⟨3893576,4152340⟩,
  ⟨3893468,4152238⟩,
  ⟨3893360,4152136⟩,
  ⟨3893251,4152034⟩,
  ⟨3893143,4151932⟩,
  ⟨3893035,4151830⟩,
  ⟨3892927,4151728⟩,
  ⟨3892819,4151626⟩,
  ⟨3892711,4151524⟩,
  ⟨3892604,4151422⟩,
  ⟨3892496,4151320⟩,
  ⟨3892388,4151219⟩,
  ⟨3892280,4151117⟩,
  ⟨3892172,4151015⟩,
  ⟨3892064,4150913⟩,
  ⟨3891956,4150812⟩,
  ⟨3891849,4150710⟩,
  ⟨3891741,4150608⟩,
  ⟨3891633,4150507⟩,
  ⟨3891525,4150405⟩,
  ⟨3891418,4150303⟩,
  ⟨3891310,4150202⟩,
  ⟨3891202,4150100⟩,
  ⟨3891095,4149999⟩,
  ⟨3890987,4149897⟩,
  ⟨3890879,4149796⟩,
  ⟨3890772,4149694⟩
]

theorem screenA213700Block04480_04512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04480 screenA213700Boundary04512 screenA213700Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4480 screenA213700Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04512_04544 : List CellEndpoint := [
  ⟨3890664,4149593⟩,
  ⟨3890557,4149491⟩,
  ⟨3890449,4149390⟩,
  ⟨3890342,4149288⟩,
  ⟨3890234,4149187⟩,
  ⟨3890127,4149085⟩,
  ⟨3890019,4148984⟩,
  ⟨3889912,4148883⟩,
  ⟨3889805,4148781⟩,
  ⟨3889697,4148680⟩,
  ⟨3889590,4148579⟩,
  ⟨3889483,4148478⟩,
  ⟨3889375,4148376⟩,
  ⟨3889268,4148275⟩,
  ⟨3889161,4148174⟩,
  ⟨3889054,4148073⟩,
  ⟨3888946,4147972⟩,
  ⟨3888839,4147870⟩,
  ⟨3888732,4147769⟩,
  ⟨3888625,4147668⟩,
  ⟨3888518,4147567⟩,
  ⟨3888411,4147466⟩,
  ⟨3888303,4147365⟩,
  ⟨3888196,4147264⟩,
  ⟨3888089,4147163⟩,
  ⟨3887982,4147062⟩,
  ⟨3887875,4146961⟩,
  ⟨3887768,4146860⟩,
  ⟨3887661,4146759⟩,
  ⟨3887554,4146658⟩,
  ⟨3887448,4146558⟩,
  ⟨3887341,4146457⟩
]

theorem screenA213700Block04512_04544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04512 screenA213700Boundary04544 screenA213700Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4512 screenA213700Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04544_04576 : List CellEndpoint := [
  ⟨3887234,4146356⟩,
  ⟨3887127,4146255⟩,
  ⟨3887020,4146154⟩,
  ⟨3886913,4146053⟩,
  ⟨3886806,4145953⟩,
  ⟨3886700,4145852⟩,
  ⟨3886593,4145751⟩,
  ⟨3886486,4145651⟩,
  ⟨3886379,4145550⟩,
  ⟨3886273,4145449⟩,
  ⟨3886166,4145349⟩,
  ⟨3886059,4145248⟩,
  ⟨3885953,4145147⟩,
  ⟨3885846,4145047⟩,
  ⟨3885740,4144946⟩,
  ⟨3885633,4144846⟩,
  ⟨3885526,4144745⟩,
  ⟨3885420,4144645⟩,
  ⟨3885313,4144544⟩,
  ⟨3885207,4144444⟩,
  ⟨3885100,4144343⟩,
  ⟨3884994,4144243⟩,
  ⟨3884888,4144142⟩,
  ⟨3884781,4144042⟩,
  ⟨3884675,4143942⟩,
  ⟨3884568,4143841⟩,
  ⟨3884462,4143741⟩,
  ⟨3884356,4143641⟩,
  ⟨3884249,4143540⟩,
  ⟨3884143,4143440⟩,
  ⟨3884037,4143340⟩,
  ⟨3883931,4143240⟩
]

theorem screenA213700Block04544_04576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04544 screenA213700Boundary04576 screenA213700Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4544 screenA213700Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04576_04608 : List CellEndpoint := [
  ⟨3883824,4143140⟩,
  ⟨3883718,4143039⟩,
  ⟨3883612,4142939⟩,
  ⟨3883506,4142839⟩,
  ⟨3883400,4142739⟩,
  ⟨3883294,4142639⟩,
  ⟨3883188,4142539⟩,
  ⟨3883082,4142439⟩,
  ⟨3882975,4142339⟩,
  ⟨3882869,4142239⟩,
  ⟨3882763,4142139⟩,
  ⟨3882657,4142039⟩,
  ⟨3882551,4141939⟩,
  ⟨3882445,4141839⟩,
  ⟨3882340,4141739⟩,
  ⟨3882234,4141639⟩,
  ⟨3882128,4141539⟩,
  ⟨3882022,4141439⟩,
  ⟨3881916,4141339⟩,
  ⟨3881810,4141239⟩,
  ⟨3881704,4141140⟩,
  ⟨3881599,4141040⟩,
  ⟨3881493,4140940⟩,
  ⟨3881387,4140840⟩,
  ⟨3881281,4140741⟩,
  ⟨3881176,4140641⟩,
  ⟨3881070,4140541⟩,
  ⟨3880964,4140441⟩,
  ⟨3880859,4140342⟩,
  ⟨3880753,4140242⟩,
  ⟨3880647,4140143⟩,
  ⟨3880542,4140043⟩
]

theorem screenA213700Block04576_04608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04576 screenA213700Boundary04608 screenA213700Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4576 screenA213700Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04096_04160 : List CellEndpoint := screenA213700Rows04096_04128++screenA213700Rows04128_04160
theorem screenA213700Block04096_04160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary04160 screenA213700Rows04096_04160 :=
  screenA213700Block04096_04128.append screenA213700Block04128_04160

def screenA213700Rows04160_04224 : List CellEndpoint := screenA213700Rows04160_04192++screenA213700Rows04192_04224
theorem screenA213700Block04160_04224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04160 screenA213700Boundary04224 screenA213700Rows04160_04224 :=
  screenA213700Block04160_04192.append screenA213700Block04192_04224

def screenA213700Rows04096_04224 : List CellEndpoint := screenA213700Rows04096_04160++screenA213700Rows04160_04224
theorem screenA213700Block04096_04224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary04224 screenA213700Rows04096_04224 :=
  screenA213700Block04096_04160.append screenA213700Block04160_04224

def screenA213700Rows04224_04288 : List CellEndpoint := screenA213700Rows04224_04256++screenA213700Rows04256_04288
theorem screenA213700Block04224_04288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04224 screenA213700Boundary04288 screenA213700Rows04224_04288 :=
  screenA213700Block04224_04256.append screenA213700Block04256_04288

def screenA213700Rows04288_04352 : List CellEndpoint := screenA213700Rows04288_04320++screenA213700Rows04320_04352
theorem screenA213700Block04288_04352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04288 screenA213700Boundary04352 screenA213700Rows04288_04352 :=
  screenA213700Block04288_04320.append screenA213700Block04320_04352

def screenA213700Rows04224_04352 : List CellEndpoint := screenA213700Rows04224_04288++screenA213700Rows04288_04352
theorem screenA213700Block04224_04352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04224 screenA213700Boundary04352 screenA213700Rows04224_04352 :=
  screenA213700Block04224_04288.append screenA213700Block04288_04352

def screenA213700Rows04096_04352 : List CellEndpoint := screenA213700Rows04096_04224++screenA213700Rows04224_04352
theorem screenA213700Block04096_04352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary04352 screenA213700Rows04096_04352 :=
  screenA213700Block04096_04224.append screenA213700Block04224_04352

def screenA213700Rows04352_04416 : List CellEndpoint := screenA213700Rows04352_04384++screenA213700Rows04384_04416
theorem screenA213700Block04352_04416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04352 screenA213700Boundary04416 screenA213700Rows04352_04416 :=
  screenA213700Block04352_04384.append screenA213700Block04384_04416

def screenA213700Rows04416_04480 : List CellEndpoint := screenA213700Rows04416_04448++screenA213700Rows04448_04480
theorem screenA213700Block04416_04480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04416 screenA213700Boundary04480 screenA213700Rows04416_04480 :=
  screenA213700Block04416_04448.append screenA213700Block04448_04480

def screenA213700Rows04352_04480 : List CellEndpoint := screenA213700Rows04352_04416++screenA213700Rows04416_04480
theorem screenA213700Block04352_04480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04352 screenA213700Boundary04480 screenA213700Rows04352_04480 :=
  screenA213700Block04352_04416.append screenA213700Block04416_04480

def screenA213700Rows04480_04544 : List CellEndpoint := screenA213700Rows04480_04512++screenA213700Rows04512_04544
theorem screenA213700Block04480_04544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04480 screenA213700Boundary04544 screenA213700Rows04480_04544 :=
  screenA213700Block04480_04512.append screenA213700Block04512_04544

def screenA213700Rows04544_04608 : List CellEndpoint := screenA213700Rows04544_04576++screenA213700Rows04576_04608
theorem screenA213700Block04544_04608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04544 screenA213700Boundary04608 screenA213700Rows04544_04608 :=
  screenA213700Block04544_04576.append screenA213700Block04576_04608

def screenA213700Rows04480_04608 : List CellEndpoint := screenA213700Rows04480_04544++screenA213700Rows04544_04608
theorem screenA213700Block04480_04608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04480 screenA213700Boundary04608 screenA213700Rows04480_04608 :=
  screenA213700Block04480_04544.append screenA213700Block04544_04608

def screenA213700Rows04352_04608 : List CellEndpoint := screenA213700Rows04352_04480++screenA213700Rows04480_04608
theorem screenA213700Block04352_04608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04352 screenA213700Boundary04608 screenA213700Rows04352_04608 :=
  screenA213700Block04352_04480.append screenA213700Block04480_04608

def screenA213700Rows04096_04608 : List CellEndpoint := screenA213700Rows04096_04352++screenA213700Rows04352_04608
theorem screenA213700Block04096_04608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary04608 screenA213700Rows04096_04608 :=
  screenA213700Block04096_04352.append screenA213700Block04352_04608

end V8.RealModel.ScreenGrid
