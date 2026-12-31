import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows04608_04640 : List CellEndpoint := [
  ⟨4031183,4282384⟩,
  ⟨4031081,4282287⟩,
  ⟨4030979,4282191⟩,
  ⟨4030877,4282094⟩,
  ⟨4030775,4281998⟩,
  ⟨4030673,4281901⟩,
  ⟨4030571,4281805⟩,
  ⟨4030469,4281708⟩,
  ⟨4030367,4281612⟩,
  ⟨4030265,4281515⟩,
  ⟨4030164,4281419⟩,
  ⟨4030062,4281323⟩,
  ⟨4029960,4281226⟩,
  ⟨4029858,4281130⟩,
  ⟨4029757,4281034⟩,
  ⟨4029655,4280937⟩,
  ⟨4029553,4280841⟩,
  ⟨4029452,4280745⟩,
  ⟨4029350,4280649⟩,
  ⟨4029248,4280553⟩,
  ⟨4029147,4280456⟩,
  ⟨4029045,4280360⟩,
  ⟨4028944,4280264⟩,
  ⟨4028842,4280168⟩,
  ⟨4028741,4280072⟩,
  ⟨4028639,4279976⟩,
  ⟨4028538,4279880⟩,
  ⟨4028436,4279784⟩,
  ⟨4028335,4279688⟩,
  ⟨4028233,4279592⟩,
  ⟨4028132,4279496⟩,
  ⟨4028030,4279400⟩
]

theorem screenA387000Block04608_04640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04608 screenA387000Boundary04640 screenA387000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4608 screenA387000Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04640_04672 : List CellEndpoint := [
  ⟨4027929,4279304⟩,
  ⟨4027828,4279208⟩,
  ⟨4027726,4279112⟩,
  ⟨4027625,4279016⟩,
  ⟨4027524,4278920⟩,
  ⟨4027423,4278824⟩,
  ⟨4027321,4278728⟩,
  ⟨4027220,4278633⟩,
  ⟨4027119,4278537⟩,
  ⟨4027018,4278441⟩,
  ⟨4026917,4278345⟩,
  ⟨4026815,4278249⟩,
  ⟨4026714,4278154⟩,
  ⟨4026613,4278058⟩,
  ⟨4026512,4277962⟩,
  ⟨4026411,4277867⟩,
  ⟨4026310,4277771⟩,
  ⟨4026209,4277675⟩,
  ⟨4026108,4277580⟩,
  ⟨4026007,4277484⟩,
  ⟨4025906,4277389⟩,
  ⟨4025805,4277293⟩,
  ⟨4025704,4277197⟩,
  ⟨4025603,4277102⟩,
  ⟨4025502,4277006⟩,
  ⟨4025401,4276911⟩,
  ⟨4025300,4276815⟩,
  ⟨4025200,4276720⟩,
  ⟨4025099,4276625⟩,
  ⟨4024998,4276529⟩,
  ⟨4024897,4276434⟩,
  ⟨4024796,4276338⟩
]

theorem screenA387000Block04640_04672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04640 screenA387000Boundary04672 screenA387000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4640 screenA387000Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04672_04704 : List CellEndpoint := [
  ⟨4024696,4276243⟩,
  ⟨4024595,4276148⟩,
  ⟨4024494,4276052⟩,
  ⟨4024394,4275957⟩,
  ⟨4024293,4275862⟩,
  ⟨4024192,4275767⟩,
  ⟨4024092,4275671⟩,
  ⟨4023991,4275576⟩,
  ⟨4023890,4275481⟩,
  ⟨4023790,4275386⟩,
  ⟨4023689,4275290⟩,
  ⟨4023589,4275195⟩,
  ⟨4023488,4275100⟩,
  ⟨4023388,4275005⟩,
  ⟨4023287,4274910⟩,
  ⟨4023187,4274815⟩,
  ⟨4023086,4274720⟩,
  ⟨4022986,4274625⟩,
  ⟨4022886,4274530⟩,
  ⟨4022785,4274435⟩,
  ⟨4022685,4274340⟩,
  ⟨4022584,4274245⟩,
  ⟨4022484,4274150⟩,
  ⟨4022384,4274055⟩,
  ⟨4022284,4273960⟩,
  ⟨4022183,4273865⟩,
  ⟨4022083,4273770⟩,
  ⟨4021983,4273675⟩,
  ⟨4021883,4273580⟩,
  ⟨4021782,4273486⟩,
  ⟨4021682,4273391⟩,
  ⟨4021582,4273296⟩
]

theorem screenA387000Block04672_04704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04672 screenA387000Boundary04704 screenA387000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4672 screenA387000Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04704_04736 : List CellEndpoint := [
  ⟨4021482,4273201⟩,
  ⟨4021382,4273107⟩,
  ⟨4021282,4273012⟩,
  ⟨4021182,4272917⟩,
  ⟨4021082,4272822⟩,
  ⟨4020982,4272728⟩,
  ⟨4020882,4272633⟩,
  ⟨4020782,4272538⟩,
  ⟨4020682,4272444⟩,
  ⟨4020582,4272349⟩,
  ⟨4020482,4272255⟩,
  ⟨4020382,4272160⟩,
  ⟨4020282,4272065⟩,
  ⟨4020182,4271971⟩,
  ⟨4020082,4271876⟩,
  ⟨4019982,4271782⟩,
  ⟨4019882,4271687⟩,
  ⟨4019783,4271593⟩,
  ⟨4019683,4271498⟩,
  ⟨4019583,4271404⟩,
  ⟨4019483,4271310⟩,
  ⟨4019383,4271215⟩,
  ⟨4019284,4271121⟩,
  ⟨4019184,4271027⟩,
  ⟨4019084,4270932⟩,
  ⟨4018985,4270838⟩,
  ⟨4018885,4270744⟩,
  ⟨4018785,4270649⟩,
  ⟨4018686,4270555⟩,
  ⟨4018586,4270461⟩,
  ⟨4018487,4270367⟩,
  ⟨4018387,4270272⟩
]

theorem screenA387000Block04704_04736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04704 screenA387000Boundary04736 screenA387000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4704 screenA387000Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04736_04768 : List CellEndpoint := [
  ⟨4018288,4270178⟩,
  ⟨4018188,4270084⟩,
  ⟨4018089,4269990⟩,
  ⟨4017989,4269896⟩,
  ⟨4017890,4269802⟩,
  ⟨4017790,4269707⟩,
  ⟨4017691,4269613⟩,
  ⟨4017591,4269519⟩,
  ⟨4017492,4269425⟩,
  ⟨4017393,4269331⟩,
  ⟨4017293,4269237⟩,
  ⟨4017194,4269143⟩,
  ⟨4017095,4269049⟩,
  ⟨4016995,4268955⟩,
  ⟨4016896,4268861⟩,
  ⟨4016797,4268767⟩,
  ⟨4016698,4268674⟩,
  ⟨4016598,4268580⟩,
  ⟨4016499,4268486⟩,
  ⟨4016400,4268392⟩,
  ⟨4016301,4268298⟩,
  ⟨4016202,4268204⟩,
  ⟨4016103,4268110⟩,
  ⟨4016004,4268017⟩,
  ⟨4015905,4267923⟩,
  ⟨4015805,4267829⟩,
  ⟨4015706,4267735⟩,
  ⟨4015607,4267642⟩,
  ⟨4015508,4267548⟩,
  ⟨4015409,4267454⟩,
  ⟨4015310,4267361⟩,
  ⟨4015211,4267267⟩
]

theorem screenA387000Block04736_04768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04736 screenA387000Boundary04768 screenA387000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4736 screenA387000Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04768_04800 : List CellEndpoint := [
  ⟨4015113,4267173⟩,
  ⟨4015014,4267080⟩,
  ⟨4014915,4266986⟩,
  ⟨4014816,4266893⟩,
  ⟨4014717,4266799⟩,
  ⟨4014618,4266706⟩,
  ⟨4014519,4266612⟩,
  ⟨4014421,4266519⟩,
  ⟨4014322,4266425⟩,
  ⟨4014223,4266332⟩,
  ⟨4014124,4266238⟩,
  ⟨4014026,4266145⟩,
  ⟨4013927,4266051⟩,
  ⟨4013828,4265958⟩,
  ⟨4013729,4265865⟩,
  ⟨4013631,4265771⟩,
  ⟨4013532,4265678⟩,
  ⟨4013434,4265585⟩,
  ⟨4013335,4265491⟩,
  ⟨4013236,4265398⟩,
  ⟨4013138,4265305⟩,
  ⟨4013039,4265212⟩,
  ⟨4012941,4265118⟩,
  ⟨4012842,4265025⟩,
  ⟨4012744,4264932⟩,
  ⟨4012645,4264839⟩,
  ⟨4012547,4264746⟩,
  ⟨4012448,4264652⟩,
  ⟨4012350,4264559⟩,
  ⟨4012252,4264466⟩,
  ⟨4012153,4264373⟩,
  ⟨4012055,4264280⟩
]

theorem screenA387000Block04768_04800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04768 screenA387000Boundary04800 screenA387000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4768 screenA387000Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04800_04832 : List CellEndpoint := [
  ⟨4011956,4264187⟩,
  ⟨4011858,4264094⟩,
  ⟨4011760,4264001⟩,
  ⟨4011662,4263908⟩,
  ⟨4011563,4263815⟩,
  ⟨4011465,4263722⟩,
  ⟨4011367,4263629⟩,
  ⟨4011269,4263536⟩,
  ⟨4011170,4263443⟩,
  ⟨4011072,4263350⟩,
  ⟨4010974,4263257⟩,
  ⟨4010876,4263165⟩,
  ⟨4010778,4263072⟩,
  ⟨4010680,4262979⟩,
  ⟨4010582,4262886⟩,
  ⟨4010483,4262793⟩,
  ⟨4010385,4262700⟩,
  ⟨4010287,4262608⟩,
  ⟨4010189,4262515⟩,
  ⟨4010091,4262422⟩,
  ⟨4009993,4262330⟩,
  ⟨4009895,4262237⟩,
  ⟨4009797,4262144⟩,
  ⟨4009700,4262052⟩,
  ⟨4009602,4261959⟩,
  ⟨4009504,4261866⟩,
  ⟨4009406,4261774⟩,
  ⟨4009308,4261681⟩,
  ⟨4009210,4261589⟩,
  ⟨4009112,4261496⟩,
  ⟨4009015,4261403⟩,
  ⟨4008917,4261311⟩
]

theorem screenA387000Block04800_04832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04800 screenA387000Boundary04832 screenA387000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4800 screenA387000Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04832_04864 : List CellEndpoint := [
  ⟨4008819,4261218⟩,
  ⟨4008721,4261126⟩,
  ⟨4008624,4261033⟩,
  ⟨4008526,4260941⟩,
  ⟨4008428,4260849⟩,
  ⟨4008330,4260756⟩,
  ⟨4008233,4260664⟩,
  ⟨4008135,4260571⟩,
  ⟨4008038,4260479⟩,
  ⟨4007940,4260387⟩,
  ⟨4007842,4260294⟩,
  ⟨4007745,4260202⟩,
  ⟨4007647,4260110⟩,
  ⟨4007550,4260018⟩,
  ⟨4007452,4259925⟩,
  ⟨4007355,4259833⟩,
  ⟨4007257,4259741⟩,
  ⟨4007160,4259649⟩,
  ⟨4007062,4259556⟩,
  ⟨4006965,4259464⟩,
  ⟨4006868,4259372⟩,
  ⟨4006770,4259280⟩,
  ⟨4006673,4259188⟩,
  ⟨4006575,4259096⟩,
  ⟨4006478,4259004⟩,
  ⟨4006381,4258912⟩,
  ⟨4006283,4258820⟩,
  ⟨4006186,4258728⟩,
  ⟨4006089,4258635⟩,
  ⟨4005992,4258543⟩,
  ⟨4005894,4258452⟩,
  ⟨4005797,4258360⟩
]

theorem screenA387000Block04832_04864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04832 screenA387000Boundary04864 screenA387000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4832 screenA387000Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04864_04896 : List CellEndpoint := [
  ⟨4005700,4258268⟩,
  ⟨4005603,4258176⟩,
  ⟨4005506,4258084⟩,
  ⟨4005409,4257992⟩,
  ⟨4005312,4257900⟩,
  ⟨4005214,4257808⟩,
  ⟨4005117,4257716⟩,
  ⟨4005020,4257624⟩,
  ⟨4004923,4257533⟩,
  ⟨4004826,4257441⟩,
  ⟨4004729,4257349⟩,
  ⟨4004632,4257257⟩,
  ⟨4004535,4257166⟩,
  ⟨4004438,4257074⟩,
  ⟨4004341,4256982⟩,
  ⟨4004244,4256890⟩,
  ⟨4004147,4256799⟩,
  ⟨4004051,4256707⟩,
  ⟨4003954,4256615⟩,
  ⟨4003857,4256524⟩,
  ⟨4003760,4256432⟩,
  ⟨4003663,4256341⟩,
  ⟨4003566,4256249⟩,
  ⟨4003470,4256158⟩,
  ⟨4003373,4256066⟩,
  ⟨4003276,4255974⟩,
  ⟨4003179,4255883⟩,
  ⟨4003083,4255791⟩,
  ⟨4002986,4255700⟩,
  ⟨4002889,4255609⟩,
  ⟨4002793,4255517⟩,
  ⟨4002696,4255426⟩
]

theorem screenA387000Block04864_04896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04864 screenA387000Boundary04896 screenA387000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4864 screenA387000Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04896_04928 : List CellEndpoint := [
  ⟨4002599,4255334⟩,
  ⟨4002503,4255243⟩,
  ⟨4002406,4255152⟩,
  ⟨4002310,4255060⟩,
  ⟨4002213,4254969⟩,
  ⟨4002117,4254878⟩,
  ⟨4002020,4254786⟩,
  ⟨4001924,4254695⟩,
  ⟨4001827,4254604⟩,
  ⟨4001731,4254512⟩,
  ⟨4001634,4254421⟩,
  ⟨4001538,4254330⟩,
  ⟨4001441,4254239⟩,
  ⟨4001345,4254148⟩,
  ⟨4001249,4254056⟩,
  ⟨4001152,4253965⟩,
  ⟨4001056,4253874⟩,
  ⟨4000960,4253783⟩,
  ⟨4000863,4253692⟩,
  ⟨4000767,4253601⟩,
  ⟨4000671,4253510⟩,
  ⟨4000574,4253419⟩,
  ⟨4000478,4253328⟩,
  ⟨4000382,4253237⟩,
  ⟨4000286,4253146⟩,
  ⟨4000190,4253055⟩,
  ⟨4000093,4252964⟩,
  ⟨3999997,4252873⟩,
  ⟨3999901,4252782⟩,
  ⟨3999805,4252691⟩,
  ⟨3999709,4252600⟩,
  ⟨3999613,4252509⟩
]

theorem screenA387000Block04896_04928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04896 screenA387000Boundary04928 screenA387000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4896 screenA387000Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04928_04960 : List CellEndpoint := [
  ⟨3999517,4252418⟩,
  ⟨3999421,4252327⟩,
  ⟨3999325,4252237⟩,
  ⟨3999229,4252146⟩,
  ⟨3999133,4252055⟩,
  ⟨3999037,4251964⟩,
  ⟨3998941,4251873⟩,
  ⟨3998845,4251783⟩,
  ⟨3998749,4251692⟩,
  ⟨3998653,4251601⟩,
  ⟨3998557,4251511⟩,
  ⟨3998461,4251420⟩,
  ⟨3998365,4251329⟩,
  ⟨3998270,4251239⟩,
  ⟨3998174,4251148⟩,
  ⟨3998078,4251057⟩,
  ⟨3997982,4250967⟩,
  ⟨3997886,4250876⟩,
  ⟨3997791,4250786⟩,
  ⟨3997695,4250695⟩,
  ⟨3997599,4250604⟩,
  ⟨3997503,4250514⟩,
  ⟨3997408,4250423⟩,
  ⟨3997312,4250333⟩,
  ⟨3997216,4250242⟩,
  ⟨3997121,4250152⟩,
  ⟨3997025,4250062⟩,
  ⟨3996930,4249971⟩,
  ⟨3996834,4249881⟩,
  ⟨3996738,4249790⟩,
  ⟨3996643,4249700⟩,
  ⟨3996547,4249610⟩
]

theorem screenA387000Block04928_04960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04928 screenA387000Boundary04960 screenA387000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4928 screenA387000Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04960_04992 : List CellEndpoint := [
  ⟨3996452,4249519⟩,
  ⟨3996356,4249429⟩,
  ⟨3996261,4249339⟩,
  ⟨3996165,4249248⟩,
  ⟨3996070,4249158⟩,
  ⟨3995975,4249068⟩,
  ⟨3995879,4248978⟩,
  ⟨3995784,4248887⟩,
  ⟨3995688,4248797⟩,
  ⟨3995593,4248707⟩,
  ⟨3995498,4248617⟩,
  ⟨3995402,4248527⟩,
  ⟨3995307,4248437⟩,
  ⟨3995212,4248346⟩,
  ⟨3995117,4248256⟩,
  ⟨3995021,4248166⟩,
  ⟨3994926,4248076⟩,
  ⟨3994831,4247986⟩,
  ⟨3994736,4247896⟩,
  ⟨3994640,4247806⟩,
  ⟨3994545,4247716⟩,
  ⟨3994450,4247626⟩,
  ⟨3994355,4247536⟩,
  ⟨3994260,4247446⟩,
  ⟨3994165,4247356⟩,
  ⟨3994070,4247266⟩,
  ⟨3993975,4247176⟩,
  ⟨3993880,4247086⟩,
  ⟨3993785,4246997⟩,
  ⟨3993690,4246907⟩,
  ⟨3993595,4246817⟩,
  ⟨3993500,4246727⟩
]

theorem screenA387000Block04960_04992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04960 screenA387000Boundary04992 screenA387000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4960 screenA387000Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04992_05024 : List CellEndpoint := [
  ⟨3993405,4246637⟩,
  ⟨3993310,4246547⟩,
  ⟨3993215,4246458⟩,
  ⟨3993120,4246368⟩,
  ⟨3993025,4246278⟩,
  ⟨3992930,4246188⟩,
  ⟨3992835,4246099⟩,
  ⟨3992740,4246009⟩,
  ⟨3992645,4245919⟩,
  ⟨3992551,4245830⟩,
  ⟨3992456,4245740⟩,
  ⟨3992361,4245650⟩,
  ⟨3992266,4245561⟩,
  ⟨3992172,4245471⟩,
  ⟨3992077,4245382⟩,
  ⟨3991982,4245292⟩,
  ⟨3991887,4245202⟩,
  ⟨3991793,4245113⟩,
  ⟨3991698,4245023⟩,
  ⟨3991603,4244934⟩,
  ⟨3991509,4244844⟩,
  ⟨3991414,4244755⟩,
  ⟨3991320,4244665⟩,
  ⟨3991225,4244576⟩,
  ⟨3991131,4244487⟩,
  ⟨3991036,4244397⟩,
  ⟨3990941,4244308⟩,
  ⟨3990847,4244218⟩,
  ⟨3990752,4244129⟩,
  ⟨3990658,4244040⟩,
  ⟨3990564,4243950⟩,
  ⟨3990469,4243861⟩
]

theorem screenA387000Block04992_05024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04992 screenA387000Boundary05024 screenA387000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4992 screenA387000Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05024_05056 : List CellEndpoint := [
  ⟨3990375,4243772⟩,
  ⟨3990280,4243682⟩,
  ⟨3990186,4243593⟩,
  ⟨3990091,4243504⟩,
  ⟨3989997,4243415⟩,
  ⟨3989903,4243325⟩,
  ⟨3989808,4243236⟩,
  ⟨3989714,4243147⟩,
  ⟨3989620,4243058⟩,
  ⟨3989526,4242969⟩,
  ⟨3989431,4242880⟩,
  ⟨3989337,4242791⟩,
  ⟨3989243,4242701⟩,
  ⟨3989149,4242612⟩,
  ⟨3989054,4242523⟩,
  ⟨3988960,4242434⟩,
  ⟨3988866,4242345⟩,
  ⟨3988772,4242256⟩,
  ⟨3988678,4242167⟩,
  ⟨3988584,4242078⟩,
  ⟨3988490,4241989⟩,
  ⟨3988396,4241900⟩,
  ⟨3988302,4241811⟩,
  ⟨3988207,4241722⟩,
  ⟨3988113,4241633⟩,
  ⟨3988019,4241545⟩,
  ⟨3987925,4241456⟩,
  ⟨3987831,4241367⟩,
  ⟨3987737,4241278⟩,
  ⟨3987644,4241189⟩,
  ⟨3987550,4241100⟩,
  ⟨3987456,4241012⟩
]

theorem screenA387000Block05024_05056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05024 screenA387000Boundary05056 screenA387000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5024 screenA387000Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05056_05088 : List CellEndpoint := [
  ⟨3987362,4240923⟩,
  ⟨3987268,4240834⟩,
  ⟨3987174,4240745⟩,
  ⟨3987080,4240656⟩,
  ⟨3986986,4240568⟩,
  ⟨3986893,4240479⟩,
  ⟨3986799,4240390⟩,
  ⟨3986705,4240302⟩,
  ⟨3986611,4240213⟩,
  ⟨3986518,4240124⟩,
  ⟨3986424,4240036⟩,
  ⟨3986330,4239947⟩,
  ⟨3986236,4239859⟩,
  ⟨3986143,4239770⟩,
  ⟨3986049,4239681⟩,
  ⟨3985955,4239593⟩,
  ⟨3985862,4239504⟩,
  ⟨3985768,4239416⟩,
  ⟨3985675,4239327⟩,
  ⟨3985581,4239239⟩,
  ⟨3985487,4239150⟩,
  ⟨3985394,4239062⟩,
  ⟨3985300,4238973⟩,
  ⟨3985207,4238885⟩,
  ⟨3985113,4238797⟩,
  ⟨3985020,4238708⟩,
  ⟨3984926,4238620⟩,
  ⟨3984833,4238532⟩,
  ⟨3984740,4238443⟩,
  ⟨3984646,4238355⟩,
  ⟨3984553,4238267⟩,
  ⟨3984459,4238178⟩
]

theorem screenA387000Block05056_05088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05056 screenA387000Boundary05088 screenA387000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5056 screenA387000Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05088_05120 : List CellEndpoint := [
  ⟨3984366,4238090⟩,
  ⟨3984273,4238002⟩,
  ⟨3984179,4237913⟩,
  ⟨3984086,4237825⟩,
  ⟨3983993,4237737⟩,
  ⟨3983899,4237649⟩,
  ⟨3983806,4237561⟩,
  ⟨3983713,4237472⟩,
  ⟨3983620,4237384⟩,
  ⟨3983526,4237296⟩,
  ⟨3983433,4237208⟩,
  ⟨3983340,4237120⟩,
  ⟨3983247,4237032⟩,
  ⟨3983154,4236944⟩,
  ⟨3983061,4236856⟩,
  ⟨3982967,4236768⟩,
  ⟨3982874,4236680⟩,
  ⟨3982781,4236592⟩,
  ⟨3982688,4236504⟩,
  ⟨3982595,4236416⟩,
  ⟨3982502,4236328⟩,
  ⟨3982409,4236240⟩,
  ⟨3982316,4236152⟩,
  ⟨3982223,4236064⟩,
  ⟨3982130,4235976⟩,
  ⟨3982037,4235888⟩,
  ⟨3981944,4235800⟩,
  ⟨3981851,4235712⟩,
  ⟨3981758,4235624⟩,
  ⟨3981665,4235537⟩,
  ⟨3981573,4235449⟩,
  ⟨3981480,4235361⟩
]

theorem screenA387000Block05088_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05088 screenA387000Boundary05120 screenA387000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5088 screenA387000Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04608_04672 : List CellEndpoint := screenA387000Rows04608_04640++screenA387000Rows04640_04672
theorem screenA387000Block04608_04672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04608 screenA387000Boundary04672 screenA387000Rows04608_04672 :=
  screenA387000Block04608_04640.append screenA387000Block04640_04672

def screenA387000Rows04672_04736 : List CellEndpoint := screenA387000Rows04672_04704++screenA387000Rows04704_04736
theorem screenA387000Block04672_04736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04672 screenA387000Boundary04736 screenA387000Rows04672_04736 :=
  screenA387000Block04672_04704.append screenA387000Block04704_04736

def screenA387000Rows04608_04736 : List CellEndpoint := screenA387000Rows04608_04672++screenA387000Rows04672_04736
theorem screenA387000Block04608_04736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04608 screenA387000Boundary04736 screenA387000Rows04608_04736 :=
  screenA387000Block04608_04672.append screenA387000Block04672_04736

def screenA387000Rows04736_04800 : List CellEndpoint := screenA387000Rows04736_04768++screenA387000Rows04768_04800
theorem screenA387000Block04736_04800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04736 screenA387000Boundary04800 screenA387000Rows04736_04800 :=
  screenA387000Block04736_04768.append screenA387000Block04768_04800

def screenA387000Rows04800_04864 : List CellEndpoint := screenA387000Rows04800_04832++screenA387000Rows04832_04864
theorem screenA387000Block04800_04864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04800 screenA387000Boundary04864 screenA387000Rows04800_04864 :=
  screenA387000Block04800_04832.append screenA387000Block04832_04864

def screenA387000Rows04736_04864 : List CellEndpoint := screenA387000Rows04736_04800++screenA387000Rows04800_04864
theorem screenA387000Block04736_04864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04736 screenA387000Boundary04864 screenA387000Rows04736_04864 :=
  screenA387000Block04736_04800.append screenA387000Block04800_04864

def screenA387000Rows04608_04864 : List CellEndpoint := screenA387000Rows04608_04736++screenA387000Rows04736_04864
theorem screenA387000Block04608_04864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04608 screenA387000Boundary04864 screenA387000Rows04608_04864 :=
  screenA387000Block04608_04736.append screenA387000Block04736_04864

def screenA387000Rows04864_04928 : List CellEndpoint := screenA387000Rows04864_04896++screenA387000Rows04896_04928
theorem screenA387000Block04864_04928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04864 screenA387000Boundary04928 screenA387000Rows04864_04928 :=
  screenA387000Block04864_04896.append screenA387000Block04896_04928

def screenA387000Rows04928_04992 : List CellEndpoint := screenA387000Rows04928_04960++screenA387000Rows04960_04992
theorem screenA387000Block04928_04992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04928 screenA387000Boundary04992 screenA387000Rows04928_04992 :=
  screenA387000Block04928_04960.append screenA387000Block04960_04992

def screenA387000Rows04864_04992 : List CellEndpoint := screenA387000Rows04864_04928++screenA387000Rows04928_04992
theorem screenA387000Block04864_04992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04864 screenA387000Boundary04992 screenA387000Rows04864_04992 :=
  screenA387000Block04864_04928.append screenA387000Block04928_04992

def screenA387000Rows04992_05056 : List CellEndpoint := screenA387000Rows04992_05024++screenA387000Rows05024_05056
theorem screenA387000Block04992_05056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04992 screenA387000Boundary05056 screenA387000Rows04992_05056 :=
  screenA387000Block04992_05024.append screenA387000Block05024_05056

def screenA387000Rows05056_05120 : List CellEndpoint := screenA387000Rows05056_05088++screenA387000Rows05088_05120
theorem screenA387000Block05056_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05056 screenA387000Boundary05120 screenA387000Rows05056_05120 :=
  screenA387000Block05056_05088.append screenA387000Block05088_05120

def screenA387000Rows04992_05120 : List CellEndpoint := screenA387000Rows04992_05056++screenA387000Rows05056_05120
theorem screenA387000Block04992_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04992 screenA387000Boundary05120 screenA387000Rows04992_05120 :=
  screenA387000Block04992_05056.append screenA387000Block05056_05120

def screenA387000Rows04864_05120 : List CellEndpoint := screenA387000Rows04864_04992++screenA387000Rows04992_05120
theorem screenA387000Block04864_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04864 screenA387000Boundary05120 screenA387000Rows04864_05120 :=
  screenA387000Block04864_04992.append screenA387000Block04992_05120

def screenA387000Rows04608_05120 : List CellEndpoint := screenA387000Rows04608_04864++screenA387000Rows04864_05120
theorem screenA387000Block04608_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04608 screenA387000Boundary05120 screenA387000Rows04608_05120 :=
  screenA387000Block04608_04864.append screenA387000Block04864_05120

end V8.RealModel.ScreenGrid
