import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows02048_02080 : List CellEndpoint := [
  ⟨4140236,4385848⟩,
  ⟨4140012,4385636⟩,
  ⟨4139789,4385424⟩,
  ⟨4139565,4385211⟩,
  ⟨4139341,4384999⟩,
  ⟨4139118,4384787⟩,
  ⟨4138895,4384575⟩,
  ⟨4138671,4384363⟩,
  ⟨4138448,4384151⟩,
  ⟨4138225,4383939⟩,
  ⟨4138002,4383728⟩,
  ⟨4137779,4383516⟩,
  ⟨4137556,4383305⟩,
  ⟨4137334,4383093⟩,
  ⟨4137111,4382882⟩,
  ⟨4136889,4382671⟩,
  ⟨4136666,4382460⟩,
  ⟨4136444,4382249⟩,
  ⟨4136222,4382038⟩,
  ⟨4136000,4381827⟩,
  ⟨4135778,4381616⟩,
  ⟨4135556,4381406⟩,
  ⟨4135334,4381195⟩,
  ⟨4135112,4380985⟩,
  ⟨4134891,4380774⟩,
  ⟨4134669,4380564⟩,
  ⟨4134448,4380354⟩,
  ⟨4134226,4380144⟩,
  ⟨4134005,4379934⟩,
  ⟨4133784,4379724⟩,
  ⟨4133563,4379514⟩,
  ⟨4133342,4379305⟩
]

theorem screenA130300Block02048_02080 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary02080 screenA130300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2048 screenA130300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02080_02112 : List CellEndpoint := [
  ⟨4133121,4379095⟩,
  ⟨4132900,4378885⟩,
  ⟨4132680,4378676⟩,
  ⟨4132459,4378467⟩,
  ⟨4132239,4378257⟩,
  ⟨4132018,4378048⟩,
  ⟨4131798,4377839⟩,
  ⟨4131578,4377630⟩,
  ⟨4131358,4377421⟩,
  ⟨4131138,4377213⟩,
  ⟨4130918,4377004⟩,
  ⟨4130698,4376795⟩,
  ⟨4130478,4376587⟩,
  ⟨4130259,4376378⟩,
  ⟨4130039,4376170⟩,
  ⟨4129820,4375962⟩,
  ⟨4129601,4375754⟩,
  ⟨4129381,4375545⟩,
  ⟨4129162,4375337⟩,
  ⟨4128943,4375130⟩,
  ⟨4128724,4374922⟩,
  ⟨4128505,4374714⟩,
  ⟨4128286,4374506⟩,
  ⟨4128068,4374299⟩,
  ⟨4127849,4374092⟩,
  ⟨4127631,4373884⟩,
  ⟨4127412,4373677⟩,
  ⟨4127194,4373470⟩,
  ⟨4126976,4373263⟩,
  ⟨4126758,4373056⟩,
  ⟨4126540,4372849⟩,
  ⟨4126322,4372642⟩
]

theorem screenA130300Block02080_02112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02080 screenA130300Boundary02112 screenA130300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2080 screenA130300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02112_02144 : List CellEndpoint := [
  ⟨4126104,4372435⟩,
  ⟨4125886,4372229⟩,
  ⟨4125669,4372022⟩,
  ⟨4125451,4371816⟩,
  ⟨4125233,4371609⟩,
  ⟨4125016,4371403⟩,
  ⟨4124799,4371197⟩,
  ⟨4124582,4370991⟩,
  ⟨4124365,4370785⟩,
  ⟨4124148,4370579⟩,
  ⟨4123931,4370373⟩,
  ⟨4123714,4370167⟩,
  ⟨4123497,4369961⟩,
  ⟨4123280,4369756⟩,
  ⟨4123064,4369550⟩,
  ⟨4122847,4369345⟩,
  ⟨4122631,4369140⟩,
  ⟨4122415,4368934⟩,
  ⟨4122199,4368729⟩,
  ⟨4121982,4368524⟩,
  ⟨4121766,4368319⟩,
  ⟨4121551,4368114⟩,
  ⟨4121335,4367910⟩,
  ⟨4121119,4367705⟩,
  ⟨4120903,4367500⟩,
  ⟨4120688,4367296⟩,
  ⟨4120472,4367091⟩,
  ⟨4120257,4366887⟩,
  ⟨4120042,4366683⟩,
  ⟨4119827,4366479⟩,
  ⟨4119611,4366274⟩,
  ⟨4119396,4366070⟩
]

theorem screenA130300Block02112_02144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02112 screenA130300Boundary02144 screenA130300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2112 screenA130300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02144_02176 : List CellEndpoint := [
  ⟨4119181,4365867⟩,
  ⟨4118967,4365663⟩,
  ⟨4118752,4365459⟩,
  ⟨4118537,4365255⟩,
  ⟨4118323,4365052⟩,
  ⟨4118108,4364848⟩,
  ⟨4117894,4364645⟩,
  ⟨4117680,4364442⟩,
  ⟨4117465,4364238⟩,
  ⟨4117251,4364035⟩,
  ⟨4117037,4363832⟩,
  ⟨4116823,4363629⟩,
  ⟨4116609,4363426⟩,
  ⟨4116396,4363223⟩,
  ⟨4116182,4363021⟩,
  ⟨4115969,4362818⟩,
  ⟨4115755,4362616⟩,
  ⟨4115542,4362413⟩,
  ⟨4115328,4362211⟩,
  ⟨4115115,4362008⟩,
  ⟨4114902,4361806⟩,
  ⟨4114689,4361604⟩,
  ⟨4114476,4361402⟩,
  ⟨4114263,4361200⟩,
  ⟨4114050,4360998⟩,
  ⟨4113838,4360796⟩,
  ⟨4113625,4360595⟩,
  ⟨4113413,4360393⟩,
  ⟨4113200,4360192⟩,
  ⟨4112988,4359990⟩,
  ⟨4112776,4359789⟩,
  ⟨4112563,4359588⟩
]

theorem screenA130300Block02144_02176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02144 screenA130300Boundary02176 screenA130300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2144 screenA130300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02176_02208 : List CellEndpoint := [
  ⟨4112351,4359386⟩,
  ⟨4112139,4359185⟩,
  ⟨4111927,4358984⟩,
  ⟨4111716,4358783⟩,
  ⟨4111504,4358582⟩,
  ⟨4111292,4358382⟩,
  ⟨4111081,4358181⟩,
  ⟨4110869,4357980⟩,
  ⟨4110658,4357780⟩,
  ⟨4110447,4357579⟩,
  ⟨4110235,4357379⟩,
  ⟨4110024,4357179⟩,
  ⟨4109813,4356979⟩,
  ⟨4109602,4356778⟩,
  ⟨4109391,4356578⟩,
  ⟨4109181,4356378⟩,
  ⟨4108970,4356179⟩,
  ⟨4108759,4355979⟩,
  ⟨4108549,4355779⟩,
  ⟨4108338,4355580⟩,
  ⟨4108128,4355380⟩,
  ⟨4107918,4355181⟩,
  ⟨4107708,4354981⟩,
  ⟨4107498,4354782⟩,
  ⟨4107288,4354583⟩,
  ⟨4107078,4354384⟩,
  ⟨4106868,4354185⟩,
  ⟨4106658,4353986⟩,
  ⟨4106448,4353787⟩,
  ⟨4106239,4353588⟩,
  ⟨4106029,4353389⟩,
  ⟨4105820,4353191⟩
]

theorem screenA130300Block02176_02208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02176 screenA130300Boundary02208 screenA130300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2176 screenA130300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02208_02240 : List CellEndpoint := [
  ⟨4105611,4352992⟩,
  ⟨4105401,4352794⟩,
  ⟨4105192,4352595⟩,
  ⟨4104983,4352397⟩,
  ⟨4104774,4352199⟩,
  ⟨4104565,4352001⟩,
  ⟨4104357,4351803⟩,
  ⟨4104148,4351605⟩,
  ⟨4103939,4351407⟩,
  ⟨4103731,4351209⟩,
  ⟨4103522,4351011⟩,
  ⟨4103314,4350813⟩,
  ⟨4103105,4350616⟩,
  ⟨4102897,4350418⟩,
  ⟨4102689,4350221⟩,
  ⟨4102481,4350024⟩,
  ⟨4102273,4349826⟩,
  ⟨4102065,4349629⟩,
  ⟨4101857,4349432⟩,
  ⟨4101650,4349235⟩,
  ⟨4101442,4349038⟩,
  ⟨4101235,4348841⟩,
  ⟨4101027,4348645⟩,
  ⟨4100820,4348448⟩,
  ⟨4100612,4348251⟩,
  ⟨4100405,4348055⟩,
  ⟨4100198,4347858⟩,
  ⟨4099991,4347662⟩,
  ⟨4099784,4347466⟩,
  ⟨4099577,4347270⟩,
  ⟨4099370,4347073⟩,
  ⟨4099164,4346877⟩
]

theorem screenA130300Block02208_02240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02208 screenA130300Boundary02240 screenA130300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2208 screenA130300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02240_02272 : List CellEndpoint := [
  ⟨4098957,4346681⟩,
  ⟨4098751,4346486⟩,
  ⟨4098544,4346290⟩,
  ⟨4098338,4346094⟩,
  ⟨4098131,4345898⟩,
  ⟨4097925,4345703⟩,
  ⟨4097719,4345507⟩,
  ⟨4097513,4345312⟩,
  ⟨4097307,4345117⟩,
  ⟨4097101,4344921⟩,
  ⟨4096895,4344726⟩,
  ⟨4096690,4344531⟩,
  ⟨4096484,4344336⟩,
  ⟨4096278,4344141⟩,
  ⟨4096073,4343946⟩,
  ⟨4095868,4343751⟩,
  ⟨4095662,4343557⟩,
  ⟨4095457,4343362⟩,
  ⟨4095252,4343168⟩,
  ⟨4095047,4342973⟩,
  ⟨4094842,4342779⟩,
  ⟨4094637,4342584⟩,
  ⟨4094432,4342390⟩,
  ⟨4094227,4342196⟩,
  ⟨4094023,4342002⟩,
  ⟨4093818,4341808⟩,
  ⟨4093614,4341614⟩,
  ⟨4093409,4341420⟩,
  ⟨4093205,4341226⟩,
  ⟨4093001,4341033⟩,
  ⟨4092796,4340839⟩,
  ⟨4092592,4340646⟩
]

theorem screenA130300Block02240_02272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02240 screenA130300Boundary02272 screenA130300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2240 screenA130300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02272_02304 : List CellEndpoint := [
  ⟨4092388,4340452⟩,
  ⟨4092184,4340259⟩,
  ⟨4091981,4340065⟩,
  ⟨4091777,4339872⟩,
  ⟨4091573,4339679⟩,
  ⟨4091369,4339486⟩,
  ⟨4091166,4339293⟩,
  ⟨4090962,4339100⟩,
  ⟨4090759,4338907⟩,
  ⟨4090556,4338714⟩,
  ⟨4090353,4338522⟩,
  ⟨4090149,4338329⟩,
  ⟨4089946,4338137⟩,
  ⟨4089743,4337944⟩,
  ⟨4089541,4337752⟩,
  ⟨4089338,4337559⟩,
  ⟨4089135,4337367⟩,
  ⟨4088932,4337175⟩,
  ⟨4088730,4336983⟩,
  ⟨4088527,4336791⟩,
  ⟨4088325,4336599⟩,
  ⟨4088123,4336407⟩,
  ⟨4087920,4336215⟩,
  ⟨4087718,4336024⟩,
  ⟨4087516,4335832⟩,
  ⟨4087314,4335641⟩,
  ⟨4087112,4335449⟩,
  ⟨4086910,4335258⟩,
  ⟨4086708,4335066⟩,
  ⟨4086507,4334875⟩,
  ⟨4086305,4334684⟩,
  ⟨4086103,4334493⟩
]

theorem screenA130300Block02272_02304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02272 screenA130300Boundary02304 screenA130300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2272 screenA130300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02304_02336 : List CellEndpoint := [
  ⟨4085902,4334302⟩,
  ⟨4085701,4334111⟩,
  ⟨4085499,4333920⟩,
  ⟨4085298,4333729⟩,
  ⟨4085097,4333539⟩,
  ⟨4084896,4333348⟩,
  ⟨4084695,4333157⟩,
  ⟨4084494,4332967⟩,
  ⟨4084293,4332776⟩,
  ⟨4084092,4332586⟩,
  ⟨4083892,4332396⟩,
  ⟨4083691,4332206⟩,
  ⟨4083490,4332015⟩,
  ⟨4083290,4331825⟩,
  ⟨4083090,4331635⟩,
  ⟨4082889,4331446⟩,
  ⟨4082689,4331256⟩,
  ⟨4082489,4331066⟩,
  ⟨4082289,4330876⟩,
  ⟨4082089,4330687⟩,
  ⟨4081889,4330497⟩,
  ⟨4081689,4330308⟩,
  ⟨4081489,4330118⟩,
  ⟨4081290,4329929⟩,
  ⟨4081090,4329740⟩,
  ⟨4080891,4329551⟩,
  ⟨4080691,4329362⟩,
  ⟨4080492,4329173⟩,
  ⟨4080292,4328984⟩,
  ⟨4080093,4328795⟩,
  ⟨4079894,4328606⟩,
  ⟨4079695,4328417⟩
]

theorem screenA130300Block02304_02336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02304 screenA130300Boundary02336 screenA130300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2304 screenA130300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02336_02368 : List CellEndpoint := [
  ⟨4079496,4328229⟩,
  ⟨4079297,4328040⟩,
  ⟨4079098,4327852⟩,
  ⟨4078899,4327663⟩,
  ⟨4078701,4327475⟩,
  ⟨4078502,4327287⟩,
  ⟨4078304,4327098⟩,
  ⟨4078105,4326910⟩,
  ⟨4077907,4326722⟩,
  ⟨4077708,4326534⟩,
  ⟨4077510,4326346⟩,
  ⟨4077312,4326158⟩,
  ⟨4077114,4325971⟩,
  ⟨4076916,4325783⟩,
  ⟨4076718,4325595⟩,
  ⟨4076520,4325408⟩,
  ⟨4076322,4325220⟩,
  ⟨4076125,4325033⟩,
  ⟨4075927,4324846⟩,
  ⟨4075730,4324658⟩,
  ⟨4075532,4324471⟩,
  ⟨4075335,4324284⟩,
  ⟨4075137,4324097⟩,
  ⟨4074940,4323910⟩,
  ⟨4074743,4323723⟩,
  ⟨4074546,4323536⟩,
  ⟨4074349,4323349⟩,
  ⟨4074152,4323163⟩,
  ⟨4073955,4322976⟩,
  ⟨4073758,4322790⟩,
  ⟨4073561,4322603⟩,
  ⟨4073365,4322417⟩
]

theorem screenA130300Block02336_02368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02336 screenA130300Boundary02368 screenA130300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2336 screenA130300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02368_02400 : List CellEndpoint := [
  ⟨4073168,4322230⟩,
  ⟨4072972,4322044⟩,
  ⟨4072775,4321858⟩,
  ⟨4072579,4321672⟩,
  ⟨4072383,4321486⟩,
  ⟨4072186,4321300⟩,
  ⟨4071990,4321114⟩,
  ⟨4071794,4320928⟩,
  ⟨4071598,4320742⟩,
  ⟨4071402,4320557⟩,
  ⟨4071206,4320371⟩,
  ⟨4071011,4320185⟩,
  ⟨4070815,4320000⟩,
  ⟨4070619,4319815⟩,
  ⟨4070424,4319629⟩,
  ⟨4070228,4319444⟩,
  ⟨4070033,4319259⟩,
  ⟨4069838,4319074⟩,
  ⟨4069642,4318889⟩,
  ⟨4069447,4318704⟩,
  ⟨4069252,4318519⟩,
  ⟨4069057,4318334⟩,
  ⟨4068862,4318149⟩,
  ⟨4068667,4317964⟩,
  ⟨4068472,4317780⟩,
  ⟨4068278,4317595⟩,
  ⟨4068083,4317411⟩,
  ⟨4067888,4317226⟩,
  ⟨4067694,4317042⟩,
  ⟨4067499,4316858⟩,
  ⟨4067305,4316673⟩,
  ⟨4067111,4316489⟩
]

theorem screenA130300Block02368_02400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02368 screenA130300Boundary02400 screenA130300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2368 screenA130300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02400_02432 : List CellEndpoint := [
  ⟨4066916,4316305⟩,
  ⟨4066722,4316121⟩,
  ⟨4066528,4315937⟩,
  ⟨4066334,4315753⟩,
  ⟨4066140,4315570⟩,
  ⟨4065946,4315386⟩,
  ⟨4065753,4315202⟩,
  ⟨4065559,4315019⟩,
  ⟨4065365,4314835⟩,
  ⟨4065172,4314652⟩,
  ⟨4064978,4314468⟩,
  ⟨4064785,4314285⟩,
  ⟨4064591,4314102⟩,
  ⟨4064398,4313919⟩,
  ⟨4064205,4313735⟩,
  ⟨4064012,4313552⟩,
  ⟨4063819,4313369⟩,
  ⟨4063626,4313187⟩,
  ⟨4063433,4313004⟩,
  ⟨4063240,4312821⟩,
  ⟨4063047,4312638⟩,
  ⟨4062854,4312456⟩,
  ⟨4062662,4312273⟩,
  ⟨4062469,4312091⟩,
  ⟨4062277,4311908⟩,
  ⟨4062084,4311726⟩,
  ⟨4061892,4311543⟩,
  ⟨4061699,4311361⟩,
  ⟨4061507,4311179⟩,
  ⟨4061315,4310997⟩,
  ⟨4061123,4310815⟩,
  ⟨4060931,4310633⟩
]

theorem screenA130300Block02400_02432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02400 screenA130300Boundary02432 screenA130300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2400 screenA130300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02432_02464 : List CellEndpoint := [
  ⟨4060739,4310451⟩,
  ⟨4060547,4310269⟩,
  ⟨4060355,4310088⟩,
  ⟨4060164,4309906⟩,
  ⟨4059972,4309724⟩,
  ⟨4059780,4309543⟩,
  ⟨4059589,4309361⟩,
  ⟨4059397,4309180⟩,
  ⟨4059206,4308999⟩,
  ⟨4059015,4308817⟩,
  ⟨4058823,4308636⟩,
  ⟨4058632,4308455⟩,
  ⟨4058441,4308274⟩,
  ⟨4058250,4308093⟩,
  ⟨4058059,4307912⟩,
  ⟨4057868,4307731⟩,
  ⟨4057678,4307550⟩,
  ⟨4057487,4307370⟩,
  ⟨4057296,4307189⟩,
  ⟨4057106,4307008⟩,
  ⟨4056915,4306828⟩,
  ⟨4056725,4306647⟩,
  ⟨4056534,4306467⟩,
  ⟨4056344,4306287⟩,
  ⟨4056154,4306106⟩,
  ⟨4055963,4305926⟩,
  ⟨4055773,4305746⟩,
  ⟨4055583,4305566⟩,
  ⟨4055393,4305386⟩,
  ⟨4055203,4305206⟩,
  ⟨4055013,4305026⟩,
  ⟨4054824,4304846⟩
]

theorem screenA130300Block02432_02464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02432 screenA130300Boundary02464 screenA130300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2432 screenA130300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02464_02496 : List CellEndpoint := [
  ⟨4054634,4304667⟩,
  ⟨4054444,4304487⟩,
  ⟨4054255,4304307⟩,
  ⟨4054065,4304128⟩,
  ⟨4053876,4303948⟩,
  ⟨4053686,4303769⟩,
  ⟨4053497,4303590⟩,
  ⟨4053308,4303410⟩,
  ⟨4053119,4303231⟩,
  ⟨4052930,4303052⟩,
  ⟨4052741,4302873⟩,
  ⟨4052552,4302694⟩,
  ⟨4052363,4302515⟩,
  ⟨4052174,4302336⟩,
  ⟨4051985,4302157⟩,
  ⟨4051797,4301978⟩,
  ⟨4051608,4301800⟩,
  ⟨4051419,4301621⟩,
  ⟨4051231,4301443⟩,
  ⟨4051043,4301264⟩,
  ⟨4050854,4301086⟩,
  ⟨4050666,4300907⟩,
  ⟨4050478,4300729⟩,
  ⟨4050290,4300551⟩,
  ⟨4050102,4300373⟩,
  ⟨4049914,4300195⟩,
  ⟨4049726,4300017⟩,
  ⟨4049538,4299839⟩,
  ⟨4049350,4299661⟩,
  ⟨4049162,4299483⟩,
  ⟨4048975,4299305⟩,
  ⟨4048787,4299127⟩
]

theorem screenA130300Block02464_02496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02464 screenA130300Boundary02496 screenA130300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2464 screenA130300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02496_02528 : List CellEndpoint := [
  ⟨4048599,4298950⟩,
  ⟨4048412,4298772⟩,
  ⟨4048225,4298595⟩,
  ⟨4048037,4298417⟩,
  ⟨4047850,4298240⟩,
  ⟨4047663,4298062⟩,
  ⟨4047476,4297885⟩,
  ⟨4047289,4297708⟩,
  ⟨4047102,4297531⟩,
  ⟨4046915,4297354⟩,
  ⟨4046728,4297177⟩,
  ⟨4046541,4297000⟩,
  ⟨4046354,4296823⟩,
  ⟨4046168,4296646⟩,
  ⟨4045981,4296469⟩,
  ⟨4045795,4296293⟩,
  ⟨4045608,4296116⟩,
  ⟨4045422,4295939⟩,
  ⟨4045235,4295763⟩,
  ⟨4045049,4295587⟩,
  ⟨4044863,4295410⟩,
  ⟨4044677,4295234⟩,
  ⟨4044491,4295058⟩,
  ⟨4044305,4294881⟩,
  ⟨4044119,4294705⟩,
  ⟨4043933,4294529⟩,
  ⟨4043747,4294353⟩,
  ⟨4043561,4294177⟩,
  ⟨4043376,4294002⟩,
  ⟨4043190,4293826⟩,
  ⟨4043005,4293650⟩,
  ⟨4042819,4293474⟩
]

theorem screenA130300Block02496_02528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02496 screenA130300Boundary02528 screenA130300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2496 screenA130300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02528_02560 : List CellEndpoint := [
  ⟨4042634,4293299⟩,
  ⟨4042448,4293123⟩,
  ⟨4042263,4292948⟩,
  ⟨4042078,4292772⟩,
  ⟨4041893,4292597⟩,
  ⟨4041708,4292422⟩,
  ⟨4041523,4292246⟩,
  ⟨4041338,4292071⟩,
  ⟨4041153,4291896⟩,
  ⟨4040968,4291721⟩,
  ⟨4040783,4291546⟩,
  ⟨4040599,4291371⟩,
  ⟨4040414,4291196⟩,
  ⟨4040230,4291022⟩,
  ⟨4040045,4290847⟩,
  ⟨4039861,4290672⟩,
  ⟨4039676,4290498⟩,
  ⟨4039492,4290323⟩,
  ⟨4039308,4290148⟩,
  ⟨4039124,4289974⟩,
  ⟨4038939,4289800⟩,
  ⟨4038755,4289625⟩,
  ⟨4038571,4289451⟩,
  ⟨4038388,4289277⟩,
  ⟨4038204,4289103⟩,
  ⟨4038020,4288929⟩,
  ⟨4037836,4288755⟩,
  ⟨4037653,4288581⟩,
  ⟨4037469,4288407⟩,
  ⟨4037286,4288233⟩,
  ⟨4037102,4288060⟩,
  ⟨4036919,4287886⟩
]

theorem screenA130300Block02528_02560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02528 screenA130300Boundary02560 screenA130300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 2528 screenA130300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows02048_02112 : List CellEndpoint := screenA130300Rows02048_02080++screenA130300Rows02080_02112
theorem screenA130300Block02048_02112 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary02112 screenA130300Rows02048_02112 :=
  screenA130300Block02048_02080.append screenA130300Block02080_02112

def screenA130300Rows02112_02176 : List CellEndpoint := screenA130300Rows02112_02144++screenA130300Rows02144_02176
theorem screenA130300Block02112_02176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02112 screenA130300Boundary02176 screenA130300Rows02112_02176 :=
  screenA130300Block02112_02144.append screenA130300Block02144_02176

def screenA130300Rows02048_02176 : List CellEndpoint := screenA130300Rows02048_02112++screenA130300Rows02112_02176
theorem screenA130300Block02048_02176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary02176 screenA130300Rows02048_02176 :=
  screenA130300Block02048_02112.append screenA130300Block02112_02176

def screenA130300Rows02176_02240 : List CellEndpoint := screenA130300Rows02176_02208++screenA130300Rows02208_02240
theorem screenA130300Block02176_02240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02176 screenA130300Boundary02240 screenA130300Rows02176_02240 :=
  screenA130300Block02176_02208.append screenA130300Block02208_02240

def screenA130300Rows02240_02304 : List CellEndpoint := screenA130300Rows02240_02272++screenA130300Rows02272_02304
theorem screenA130300Block02240_02304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02240 screenA130300Boundary02304 screenA130300Rows02240_02304 :=
  screenA130300Block02240_02272.append screenA130300Block02272_02304

def screenA130300Rows02176_02304 : List CellEndpoint := screenA130300Rows02176_02240++screenA130300Rows02240_02304
theorem screenA130300Block02176_02304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02176 screenA130300Boundary02304 screenA130300Rows02176_02304 :=
  screenA130300Block02176_02240.append screenA130300Block02240_02304

def screenA130300Rows02048_02304 : List CellEndpoint := screenA130300Rows02048_02176++screenA130300Rows02176_02304
theorem screenA130300Block02048_02304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary02304 screenA130300Rows02048_02304 :=
  screenA130300Block02048_02176.append screenA130300Block02176_02304

def screenA130300Rows02304_02368 : List CellEndpoint := screenA130300Rows02304_02336++screenA130300Rows02336_02368
theorem screenA130300Block02304_02368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02304 screenA130300Boundary02368 screenA130300Rows02304_02368 :=
  screenA130300Block02304_02336.append screenA130300Block02336_02368

def screenA130300Rows02368_02432 : List CellEndpoint := screenA130300Rows02368_02400++screenA130300Rows02400_02432
theorem screenA130300Block02368_02432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02368 screenA130300Boundary02432 screenA130300Rows02368_02432 :=
  screenA130300Block02368_02400.append screenA130300Block02400_02432

def screenA130300Rows02304_02432 : List CellEndpoint := screenA130300Rows02304_02368++screenA130300Rows02368_02432
theorem screenA130300Block02304_02432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02304 screenA130300Boundary02432 screenA130300Rows02304_02432 :=
  screenA130300Block02304_02368.append screenA130300Block02368_02432

def screenA130300Rows02432_02496 : List CellEndpoint := screenA130300Rows02432_02464++screenA130300Rows02464_02496
theorem screenA130300Block02432_02496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02432 screenA130300Boundary02496 screenA130300Rows02432_02496 :=
  screenA130300Block02432_02464.append screenA130300Block02464_02496

def screenA130300Rows02496_02560 : List CellEndpoint := screenA130300Rows02496_02528++screenA130300Rows02528_02560
theorem screenA130300Block02496_02560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02496 screenA130300Boundary02560 screenA130300Rows02496_02560 :=
  screenA130300Block02496_02528.append screenA130300Block02528_02560

def screenA130300Rows02432_02560 : List CellEndpoint := screenA130300Rows02432_02496++screenA130300Rows02496_02560
theorem screenA130300Block02432_02560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02432 screenA130300Boundary02560 screenA130300Rows02432_02560 :=
  screenA130300Block02432_02496.append screenA130300Block02496_02560

def screenA130300Rows02304_02560 : List CellEndpoint := screenA130300Rows02304_02432++screenA130300Rows02432_02560
theorem screenA130300Block02304_02560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02304 screenA130300Boundary02560 screenA130300Rows02304_02560 :=
  screenA130300Block02304_02432.append screenA130300Block02432_02560

def screenA130300Rows02048_02560 : List CellEndpoint := screenA130300Rows02048_02304++screenA130300Rows02304_02560
theorem screenA130300Block02048_02560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary02560 screenA130300Rows02048_02560 :=
  screenA130300Block02048_02304.append screenA130300Block02304_02560

end V8.RealModel.ScreenGrid
