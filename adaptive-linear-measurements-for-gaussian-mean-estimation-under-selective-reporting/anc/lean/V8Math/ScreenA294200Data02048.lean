import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows02048_02080 : List CellEndpoint := [
  ⟨4331897,4568052⟩,
  ⟨4331682,4567847⟩,
  ⟨4331467,4567643⟩,
  ⟨4331253,4567438⟩,
  ⟨4331038,4567234⟩,
  ⟨4330824,4567030⟩,
  ⟨4330609,4566825⟩,
  ⟨4330395,4566621⟩,
  ⟨4330181,4566417⟩,
  ⟨4329967,4566213⟩,
  ⟨4329753,4566009⟩,
  ⟨4329539,4565806⟩,
  ⟨4329325,4565602⟩,
  ⟨4329112,4565398⟩,
  ⟨4328898,4565195⟩,
  ⟨4328685,4564991⟩,
  ⟨4328471,4564788⟩,
  ⟨4328258,4564585⟩,
  ⟨4328045,4564382⟩,
  ⟨4327832,4564179⟩,
  ⟨4327619,4563976⟩,
  ⟨4327406,4563773⟩,
  ⟨4327193,4563570⟩,
  ⟨4326980,4563367⟩,
  ⟨4326767,4563165⟩,
  ⟨4326555,4562962⟩,
  ⟨4326342,4562760⟩,
  ⟨4326130,4562557⟩,
  ⟨4325918,4562355⟩,
  ⟨4325706,4562153⟩,
  ⟨4325493,4561951⟩,
  ⟨4325281,4561749⟩
]

theorem screenA294200Block02048_02080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary02080 screenA294200Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2048 screenA294200Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02080_02112 : List CellEndpoint := [
  ⟨4325070,4561547⟩,
  ⟨4324858,4561345⟩,
  ⟨4324646,4561143⟩,
  ⟨4324434,4560942⟩,
  ⟨4324223,4560740⟩,
  ⟨4324011,4560539⟩,
  ⟨4323800,4560337⟩,
  ⟨4323589,4560136⟩,
  ⟨4323378,4559935⟩,
  ⟨4323167,4559734⟩,
  ⟨4322956,4559533⟩,
  ⟨4322745,4559332⟩,
  ⟨4322534,4559131⟩,
  ⟨4322323,4558930⟩,
  ⟨4322113,4558730⟩,
  ⟨4321902,4558529⟩,
  ⟨4321692,4558328⟩,
  ⟨4321481,4558128⟩,
  ⟨4321271,4557928⟩,
  ⟨4321061,4557728⟩,
  ⟨4320851,4557527⟩,
  ⟨4320641,4557327⟩,
  ⟨4320431,4557127⟩,
  ⟨4320221,4556928⟩,
  ⟨4320011,4556728⟩,
  ⟨4319802,4556528⟩,
  ⟨4319592,4556328⟩,
  ⟨4319383,4556129⟩,
  ⟨4319173,4555929⟩,
  ⟨4318964,4555730⟩,
  ⟨4318755,4555531⟩,
  ⟨4318546,4555332⟩
]

theorem screenA294200Block02080_02112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02080 screenA294200Boundary02112 screenA294200Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2080 screenA294200Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02112_02144 : List CellEndpoint := [
  ⟨4318337,4555133⟩,
  ⟨4318128,4554934⟩,
  ⟨4317919,4554735⟩,
  ⟨4317710,4554536⟩,
  ⟨4317502,4554337⟩,
  ⟨4317293,4554138⟩,
  ⟨4317085,4553940⟩,
  ⟨4316876,4553741⟩,
  ⟨4316668,4553543⟩,
  ⟨4316460,4553345⟩,
  ⟨4316252,4553146⟩,
  ⟨4316044,4552948⟩,
  ⟨4315836,4552750⟩,
  ⟨4315628,4552552⟩,
  ⟨4315420,4552354⟩,
  ⟨4315213,4552156⟩,
  ⟨4315005,4551959⟩,
  ⟨4314798,4551761⟩,
  ⟨4314590,4551563⟩,
  ⟨4314383,4551366⟩,
  ⟨4314176,4551169⟩,
  ⟨4313969,4550971⟩,
  ⟨4313762,4550774⟩,
  ⟨4313555,4550577⟩,
  ⟨4313348,4550380⟩,
  ⟨4313141,4550183⟩,
  ⟨4312934,4549986⟩,
  ⟨4312728,4549789⟩,
  ⟨4312521,4549593⟩,
  ⟨4312315,4549396⟩,
  ⟨4312108,4549199⟩,
  ⟨4311902,4549003⟩
]

theorem screenA294200Block02112_02144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02112 screenA294200Boundary02144 screenA294200Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2112 screenA294200Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02144_02176 : List CellEndpoint := [
  ⟨4311696,4548807⟩,
  ⟨4311490,4548610⟩,
  ⟨4311284,4548414⟩,
  ⟨4311078,4548218⟩,
  ⟨4310872,4548022⟩,
  ⟨4310666,4547826⟩,
  ⟨4310461,4547630⟩,
  ⟨4310255,4547434⟩,
  ⟨4310050,4547238⟩,
  ⟨4309844,4547043⟩,
  ⟨4309639,4546847⟩,
  ⟨4309434,4546652⟩,
  ⟨4309229,4546456⟩,
  ⟨4309024,4546261⟩,
  ⟨4308819,4546066⟩,
  ⟨4308614,4545871⟩,
  ⟨4308409,4545676⟩,
  ⟨4308204,4545481⟩,
  ⟨4308000,4545286⟩,
  ⟨4307795,4545091⟩,
  ⟨4307591,4544896⟩,
  ⟨4307387,4544702⟩,
  ⟨4307182,4544507⟩,
  ⟨4306978,4544313⟩,
  ⟨4306774,4544118⟩,
  ⟨4306570,4543924⟩,
  ⟨4306366,4543730⟩,
  ⟨4306162,4543536⟩,
  ⟨4305959,4543342⟩,
  ⟨4305755,4543148⟩,
  ⟨4305551,4542954⟩,
  ⟨4305348,4542760⟩
]

theorem screenA294200Block02144_02176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02144 screenA294200Boundary02176 screenA294200Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2144 screenA294200Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02176_02208 : List CellEndpoint := [
  ⟨4305144,4542566⟩,
  ⟨4304941,4542373⟩,
  ⟨4304738,4542179⟩,
  ⟨4304535,4541986⟩,
  ⟨4304332,4541792⟩,
  ⟨4304129,4541599⟩,
  ⟨4303926,4541406⟩,
  ⟨4303723,4541212⟩,
  ⟨4303520,4541019⟩,
  ⟨4303317,4540826⟩,
  ⟨4303115,4540633⟩,
  ⟨4302912,4540441⟩,
  ⟨4302710,4540248⟩,
  ⟨4302508,4540055⟩,
  ⟨4302305,4539863⟩,
  ⟨4302103,4539670⟩,
  ⟨4301901,4539478⟩,
  ⟨4301699,4539285⟩,
  ⟨4301497,4539093⟩,
  ⟨4301295,4538901⟩,
  ⟨4301094,4538709⟩,
  ⟨4300892,4538517⟩,
  ⟨4300690,4538325⟩,
  ⟨4300489,4538133⟩,
  ⟨4300288,4537941⟩,
  ⟨4300086,4537749⟩,
  ⟨4299885,4537558⟩,
  ⟨4299684,4537366⟩,
  ⟨4299483,4537175⟩,
  ⟨4299282,4536983⟩,
  ⟨4299081,4536792⟩,
  ⟨4298880,4536601⟩
]

theorem screenA294200Block02176_02208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02176 screenA294200Boundary02208 screenA294200Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2176 screenA294200Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02208_02240 : List CellEndpoint := [
  ⟨4298679,4536409⟩,
  ⟨4298479,4536218⟩,
  ⟨4298278,4536027⟩,
  ⟨4298078,4535836⟩,
  ⟨4297877,4535646⟩,
  ⟨4297677,4535455⟩,
  ⟨4297477,4535264⟩,
  ⟨4297276,4535073⟩,
  ⟨4297076,4534883⟩,
  ⟨4296876,4534692⟩,
  ⟨4296676,4534502⟩,
  ⟨4296477,4534312⟩,
  ⟨4296277,4534122⟩,
  ⟨4296077,4533931⟩,
  ⟨4295878,4533741⟩,
  ⟨4295678,4533551⟩,
  ⟨4295479,4533362⟩,
  ⟨4295279,4533172⟩,
  ⟨4295080,4532982⟩,
  ⟨4294881,4532792⟩,
  ⟨4294682,4532603⟩,
  ⟨4294483,4532413⟩,
  ⟨4294284,4532224⟩,
  ⟨4294085,4532034⟩,
  ⟨4293886,4531845⟩,
  ⟨4293687,4531656⟩,
  ⟨4293489,4531467⟩,
  ⟨4293290,4531278⟩,
  ⟨4293092,4531089⟩,
  ⟨4292893,4530900⟩,
  ⟨4292695,4530711⟩,
  ⟨4292497,4530522⟩
]

theorem screenA294200Block02208_02240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02208 screenA294200Boundary02240 screenA294200Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2208 screenA294200Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02240_02272 : List CellEndpoint := [
  ⟨4292299,4530334⟩,
  ⟨4292101,4530145⟩,
  ⟨4291903,4529956⟩,
  ⟨4291705,4529768⟩,
  ⟨4291507,4529580⟩,
  ⟨4291309,4529391⟩,
  ⟨4291111,4529203⟩,
  ⟨4290914,4529015⟩,
  ⟨4290716,4528827⟩,
  ⟨4290519,4528639⟩,
  ⟨4290322,4528451⟩,
  ⟨4290124,4528263⟩,
  ⟨4289927,4528076⟩,
  ⟨4289730,4527888⟩,
  ⟨4289533,4527700⟩,
  ⟨4289336,4527513⟩,
  ⟨4289139,4527325⟩,
  ⟨4288942,4527138⟩,
  ⟨4288746,4526951⟩,
  ⟨4288549,4526764⟩,
  ⟨4288352,4526576⟩,
  ⟨4288156,4526389⟩,
  ⟨4287960,4526202⟩,
  ⟨4287763,4526015⟩,
  ⟨4287567,4525829⟩,
  ⟨4287371,4525642⟩,
  ⟨4287175,4525455⟩,
  ⟨4286979,4525269⟩,
  ⟨4286783,4525082⟩,
  ⟨4286587,4524896⟩,
  ⟨4286391,4524709⟩,
  ⟨4286196,4524523⟩
]

theorem screenA294200Block02240_02272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02240 screenA294200Boundary02272 screenA294200Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2240 screenA294200Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02272_02304 : List CellEndpoint := [
  ⟨4286000,4524337⟩,
  ⟨4285804,4524150⟩,
  ⟨4285609,4523964⟩,
  ⟨4285414,4523778⟩,
  ⟨4285218,4523592⟩,
  ⟨4285023,4523407⟩,
  ⟨4284828,4523221⟩,
  ⟨4284633,4523035⟩,
  ⟨4284438,4522849⟩,
  ⟨4284243,4522664⟩,
  ⟨4284048,4522478⟩,
  ⟨4283853,4522293⟩,
  ⟨4283659,4522108⟩,
  ⟨4283464,4521922⟩,
  ⟨4283269,4521737⟩,
  ⟨4283075,4521552⟩,
  ⟨4282881,4521367⟩,
  ⟨4282686,4521182⟩,
  ⟨4282492,4520997⟩,
  ⟨4282298,4520812⟩,
  ⟨4282104,4520628⟩,
  ⟨4281910,4520443⟩,
  ⟨4281716,4520258⟩,
  ⟨4281522,4520074⟩,
  ⟨4281328,4519889⟩,
  ⟨4281135,4519705⟩,
  ⟨4280941,4519521⟩,
  ⟨4280747,4519336⟩,
  ⟨4280554,4519152⟩,
  ⟨4280361,4518968⟩,
  ⟨4280167,4518784⟩,
  ⟨4279974,4518600⟩
]

theorem screenA294200Block02272_02304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02272 screenA294200Boundary02304 screenA294200Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2272 screenA294200Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02304_02336 : List CellEndpoint := [
  ⟨4279781,4518416⟩,
  ⟨4279588,4518233⟩,
  ⟨4279395,4518049⟩,
  ⟨4279202,4517865⟩,
  ⟨4279009,4517682⟩,
  ⟨4278816,4517498⟩,
  ⟨4278624,4517315⟩,
  ⟨4278431,4517131⟩,
  ⟨4278238,4516948⟩,
  ⟨4278046,4516765⟩,
  ⟨4277854,4516582⟩,
  ⟨4277661,4516399⟩,
  ⟨4277469,4516216⟩,
  ⟨4277277,4516033⟩,
  ⟨4277085,4515850⟩,
  ⟨4276893,4515667⟩,
  ⟨4276701,4515484⟩,
  ⟨4276509,4515302⟩,
  ⟨4276317,4515119⟩,
  ⟨4276125,4514937⟩,
  ⟨4275934,4514754⟩,
  ⟨4275742,4514572⟩,
  ⟨4275551,4514390⟩,
  ⟨4275359,4514207⟩,
  ⟨4275168,4514025⟩,
  ⟨4274977,4513843⟩,
  ⟨4274785,4513661⟩,
  ⟨4274594,4513479⟩,
  ⟨4274403,4513297⟩,
  ⟨4274212,4513116⟩,
  ⟨4274021,4512934⟩,
  ⟨4273830,4512752⟩
]

theorem screenA294200Block02304_02336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02304 screenA294200Boundary02336 screenA294200Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2304 screenA294200Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02336_02368 : List CellEndpoint := [
  ⟨4273640,4512571⟩,
  ⟨4273449,4512389⟩,
  ⟨4273258,4512208⟩,
  ⟨4273068,4512026⟩,
  ⟨4272877,4511845⟩,
  ⟨4272687,4511664⟩,
  ⟨4272497,4511483⟩,
  ⟨4272306,4511302⟩,
  ⟨4272116,4511121⟩,
  ⟨4271926,4510940⟩,
  ⟨4271736,4510759⟩,
  ⟨4271546,4510578⟩,
  ⟨4271356,4510397⟩,
  ⟨4271166,4510217⟩,
  ⟨4270977,4510036⟩,
  ⟨4270787,4509856⟩,
  ⟨4270597,4509675⟩,
  ⟨4270408,4509495⟩,
  ⟨4270219,4509315⟩,
  ⟨4270029,4509134⟩,
  ⟨4269840,4508954⟩,
  ⟨4269651,4508774⟩,
  ⟨4269462,4508594⟩,
  ⟨4269272,4508414⟩,
  ⟨4269083,4508234⟩,
  ⟨4268894,4508055⟩,
  ⟨4268706,4507875⟩,
  ⟨4268517,4507695⟩,
  ⟨4268328,4507516⟩,
  ⟨4268139,4507336⟩,
  ⟨4267951,4507157⟩,
  ⟨4267762,4506977⟩
]

theorem screenA294200Block02336_02368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02336 screenA294200Boundary02368 screenA294200Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2336 screenA294200Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02368_02400 : List CellEndpoint := [
  ⟨4267574,4506798⟩,
  ⟨4267386,4506619⟩,
  ⟨4267197,4506439⟩,
  ⟨4267009,4506260⟩,
  ⟨4266821,4506081⟩,
  ⟨4266633,4505902⟩,
  ⟨4266445,4505723⟩,
  ⟨4266257,4505545⟩,
  ⟨4266069,4505366⟩,
  ⟨4265881,4505187⟩,
  ⟨4265694,4505008⟩,
  ⟨4265506,4504830⟩,
  ⟨4265318,4504651⟩,
  ⟨4265131,4504473⟩,
  ⟨4264944,4504295⟩,
  ⟨4264756,4504116⟩,
  ⟨4264569,4503938⟩,
  ⟨4264382,4503760⟩,
  ⟨4264195,4503582⟩,
  ⟨4264007,4503404⟩,
  ⟨4263820,4503226⟩,
  ⟨4263634,4503048⟩,
  ⟨4263447,4502870⟩,
  ⟨4263260,4502692⟩,
  ⟨4263073,4502515⟩,
  ⟨4262887,4502337⟩,
  ⟨4262700,4502160⟩,
  ⟨4262513,4501982⟩,
  ⟨4262327,4501805⟩,
  ⟨4262141,4501627⟩,
  ⟨4261954,4501450⟩,
  ⟨4261768,4501273⟩
]

theorem screenA294200Block02368_02400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02368 screenA294200Boundary02400 screenA294200Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2368 screenA294200Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02400_02432 : List CellEndpoint := [
  ⟨4261582,4501096⟩,
  ⟨4261396,4500919⟩,
  ⟨4261210,4500742⟩,
  ⟨4261024,4500565⟩,
  ⟨4260838,4500388⟩,
  ⟨4260652,4500211⟩,
  ⟨4260467,4500034⟩,
  ⟨4260281,4499858⟩,
  ⟨4260095,4499681⟩,
  ⟨4259910,4499505⟩,
  ⟨4259724,4499328⟩,
  ⟨4259539,4499152⟩,
  ⟨4259354,4498975⟩,
  ⟨4259168,4498799⟩,
  ⟨4258983,4498623⟩,
  ⟨4258798,4498447⟩,
  ⟨4258613,4498271⟩,
  ⟨4258428,4498095⟩,
  ⟨4258243,4497919⟩,
  ⟨4258058,4497743⟩,
  ⟨4257874,4497567⟩,
  ⟨4257689,4497391⟩,
  ⟨4257504,4497216⟩,
  ⟨4257320,4497040⟩,
  ⟨4257135,4496865⟩,
  ⟨4256951,4496689⟩,
  ⟨4256766,4496514⟩,
  ⟨4256582,4496338⟩,
  ⟨4256398,4496163⟩,
  ⟨4256214,4495988⟩,
  ⟨4256030,4495813⟩,
  ⟨4255846,4495638⟩
]

theorem screenA294200Block02400_02432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02400 screenA294200Boundary02432 screenA294200Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2400 screenA294200Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02432_02464 : List CellEndpoint := [
  ⟨4255662,4495463⟩,
  ⟨4255478,4495288⟩,
  ⟨4255294,4495113⟩,
  ⟨4255110,4494938⟩,
  ⟨4254927,4494763⟩,
  ⟨4254743,4494589⟩,
  ⟨4254560,4494414⟩,
  ⟨4254376,4494239⟩,
  ⟨4254193,4494065⟩,
  ⟨4254009,4493891⟩,
  ⟨4253826,4493716⟩,
  ⟨4253643,4493542⟩,
  ⟨4253460,4493368⟩,
  ⟨4253277,4493194⟩,
  ⟨4253094,4493019⟩,
  ⟨4252911,4492845⟩,
  ⟨4252728,4492671⟩,
  ⟨4252545,4492498⟩,
  ⟨4252363,4492324⟩,
  ⟨4252180,4492150⟩,
  ⟨4251997,4491976⟩,
  ⟨4251815,4491803⟩,
  ⟨4251632,4491629⟩,
  ⟨4251450,4491456⟩,
  ⟨4251268,4491282⟩,
  ⟨4251085,4491109⟩,
  ⟨4250903,4490935⟩,
  ⟨4250721,4490762⟩,
  ⟨4250539,4490589⟩,
  ⟨4250357,4490416⟩,
  ⟨4250175,4490243⟩,
  ⟨4249993,4490070⟩
]

theorem screenA294200Block02432_02464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02432 screenA294200Boundary02464 screenA294200Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2432 screenA294200Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02464_02496 : List CellEndpoint := [
  ⟨4249812,4489897⟩,
  ⟨4249630,4489724⟩,
  ⟨4249448,4489551⟩,
  ⟨4249267,4489378⟩,
  ⟨4249085,4489206⟩,
  ⟨4248904,4489033⟩,
  ⟨4248722,4488861⟩,
  ⟨4248541,4488688⟩,
  ⟨4248360,4488516⟩,
  ⟨4248179,4488343⟩,
  ⟨4247997,4488171⟩,
  ⟨4247816,4487999⟩,
  ⟨4247635,4487827⟩,
  ⟨4247455,4487655⟩,
  ⟨4247274,4487483⟩,
  ⟨4247093,4487311⟩,
  ⟨4246912,4487139⟩,
  ⟨4246732,4486967⟩,
  ⟨4246551,4486795⟩,
  ⟨4246370,4486623⟩,
  ⟨4246190,4486452⟩,
  ⟨4246010,4486280⟩,
  ⟨4245829,4486109⟩,
  ⟨4245649,4485937⟩,
  ⟨4245469,4485766⟩,
  ⟨4245289,4485594⟩,
  ⟨4245109,4485423⟩,
  ⟨4244929,4485252⟩,
  ⟨4244749,4485081⟩,
  ⟨4244569,4484910⟩,
  ⟨4244389,4484739⟩,
  ⟨4244209,4484568⟩
]

theorem screenA294200Block02464_02496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02464 screenA294200Boundary02496 screenA294200Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2464 screenA294200Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02496_02528 : List CellEndpoint := [
  ⟨4244030,4484397⟩,
  ⟨4243850,4484226⟩,
  ⟨4243670,4484055⟩,
  ⟨4243491,4483884⟩,
  ⟨4243312,4483714⟩,
  ⟨4243132,4483543⟩,
  ⟨4242953,4483373⟩,
  ⟨4242774,4483202⟩,
  ⟨4242595,4483032⟩,
  ⟨4242415,4482861⟩,
  ⟨4242236,4482691⟩,
  ⟨4242058,4482521⟩,
  ⟨4241879,4482351⟩,
  ⟨4241700,4482181⟩,
  ⟨4241521,4482011⟩,
  ⟨4241342,4481841⟩,
  ⟨4241164,4481671⟩,
  ⟨4240985,4481501⟩,
  ⟨4240807,4481331⟩,
  ⟨4240628,4481161⟩,
  ⟨4240450,4480992⟩,
  ⟨4240271,4480822⟩,
  ⟨4240093,4480652⟩,
  ⟨4239915,4480483⟩,
  ⟨4239737,4480314⟩,
  ⟨4239559,4480144⟩,
  ⟨4239381,4479975⟩,
  ⟨4239203,4479806⟩,
  ⟨4239025,4479637⟩,
  ⟨4238847,4479467⟩,
  ⟨4238669,4479298⟩,
  ⟨4238492,4479129⟩
]

theorem screenA294200Block02496_02528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02496 screenA294200Boundary02528 screenA294200Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2496 screenA294200Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02528_02560 : List CellEndpoint := [
  ⟨4238314,4478960⟩,
  ⟨4238137,4478792⟩,
  ⟨4237959,4478623⟩,
  ⟨4237782,4478454⟩,
  ⟨4237604,4478285⟩,
  ⟨4237427,4478117⟩,
  ⟨4237250,4477948⟩,
  ⟨4237073,4477780⟩,
  ⟨4236896,4477611⟩,
  ⟨4236719,4477443⟩,
  ⟨4236542,4477274⟩,
  ⟨4236365,4477106⟩,
  ⟨4236188,4476938⟩,
  ⟨4236011,4476770⟩,
  ⟨4235834,4476602⟩,
  ⟨4235658,4476434⟩,
  ⟨4235481,4476266⟩,
  ⟨4235304,4476098⟩,
  ⟨4235128,4475930⟩,
  ⟨4234952,4475762⟩,
  ⟨4234775,4475595⟩,
  ⟨4234599,4475427⟩,
  ⟨4234423,4475259⟩,
  ⟨4234246,4475092⟩,
  ⟨4234070,4474924⟩,
  ⟨4233894,4474757⟩,
  ⟨4233718,4474590⟩,
  ⟨4233542,4474422⟩,
  ⟨4233367,4474255⟩,
  ⟨4233191,4474088⟩,
  ⟨4233015,4473921⟩,
  ⟨4232839,4473754⟩
]

theorem screenA294200Block02528_02560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02528 screenA294200Boundary02560 screenA294200Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2528 screenA294200Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02048_02112 : List CellEndpoint := screenA294200Rows02048_02080++screenA294200Rows02080_02112
theorem screenA294200Block02048_02112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary02112 screenA294200Rows02048_02112 :=
  screenA294200Block02048_02080.append screenA294200Block02080_02112

def screenA294200Rows02112_02176 : List CellEndpoint := screenA294200Rows02112_02144++screenA294200Rows02144_02176
theorem screenA294200Block02112_02176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02112 screenA294200Boundary02176 screenA294200Rows02112_02176 :=
  screenA294200Block02112_02144.append screenA294200Block02144_02176

def screenA294200Rows02048_02176 : List CellEndpoint := screenA294200Rows02048_02112++screenA294200Rows02112_02176
theorem screenA294200Block02048_02176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary02176 screenA294200Rows02048_02176 :=
  screenA294200Block02048_02112.append screenA294200Block02112_02176

def screenA294200Rows02176_02240 : List CellEndpoint := screenA294200Rows02176_02208++screenA294200Rows02208_02240
theorem screenA294200Block02176_02240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02176 screenA294200Boundary02240 screenA294200Rows02176_02240 :=
  screenA294200Block02176_02208.append screenA294200Block02208_02240

def screenA294200Rows02240_02304 : List CellEndpoint := screenA294200Rows02240_02272++screenA294200Rows02272_02304
theorem screenA294200Block02240_02304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02240 screenA294200Boundary02304 screenA294200Rows02240_02304 :=
  screenA294200Block02240_02272.append screenA294200Block02272_02304

def screenA294200Rows02176_02304 : List CellEndpoint := screenA294200Rows02176_02240++screenA294200Rows02240_02304
theorem screenA294200Block02176_02304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02176 screenA294200Boundary02304 screenA294200Rows02176_02304 :=
  screenA294200Block02176_02240.append screenA294200Block02240_02304

def screenA294200Rows02048_02304 : List CellEndpoint := screenA294200Rows02048_02176++screenA294200Rows02176_02304
theorem screenA294200Block02048_02304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary02304 screenA294200Rows02048_02304 :=
  screenA294200Block02048_02176.append screenA294200Block02176_02304

def screenA294200Rows02304_02368 : List CellEndpoint := screenA294200Rows02304_02336++screenA294200Rows02336_02368
theorem screenA294200Block02304_02368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02304 screenA294200Boundary02368 screenA294200Rows02304_02368 :=
  screenA294200Block02304_02336.append screenA294200Block02336_02368

def screenA294200Rows02368_02432 : List CellEndpoint := screenA294200Rows02368_02400++screenA294200Rows02400_02432
theorem screenA294200Block02368_02432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02368 screenA294200Boundary02432 screenA294200Rows02368_02432 :=
  screenA294200Block02368_02400.append screenA294200Block02400_02432

def screenA294200Rows02304_02432 : List CellEndpoint := screenA294200Rows02304_02368++screenA294200Rows02368_02432
theorem screenA294200Block02304_02432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02304 screenA294200Boundary02432 screenA294200Rows02304_02432 :=
  screenA294200Block02304_02368.append screenA294200Block02368_02432

def screenA294200Rows02432_02496 : List CellEndpoint := screenA294200Rows02432_02464++screenA294200Rows02464_02496
theorem screenA294200Block02432_02496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02432 screenA294200Boundary02496 screenA294200Rows02432_02496 :=
  screenA294200Block02432_02464.append screenA294200Block02464_02496

def screenA294200Rows02496_02560 : List CellEndpoint := screenA294200Rows02496_02528++screenA294200Rows02528_02560
theorem screenA294200Block02496_02560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02496 screenA294200Boundary02560 screenA294200Rows02496_02560 :=
  screenA294200Block02496_02528.append screenA294200Block02528_02560

def screenA294200Rows02432_02560 : List CellEndpoint := screenA294200Rows02432_02496++screenA294200Rows02496_02560
theorem screenA294200Block02432_02560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02432 screenA294200Boundary02560 screenA294200Rows02432_02560 :=
  screenA294200Block02432_02496.append screenA294200Block02496_02560

def screenA294200Rows02304_02560 : List CellEndpoint := screenA294200Rows02304_02432++screenA294200Rows02432_02560
theorem screenA294200Block02304_02560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02304 screenA294200Boundary02560 screenA294200Rows02304_02560 :=
  screenA294200Block02304_02432.append screenA294200Block02432_02560

def screenA294200Rows02048_02560 : List CellEndpoint := screenA294200Rows02048_02304++screenA294200Rows02304_02560
theorem screenA294200Block02048_02560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary02560 screenA294200Rows02048_02560 :=
  screenA294200Block02048_02304.append screenA294200Block02304_02560

end V8.RealModel.ScreenGrid
