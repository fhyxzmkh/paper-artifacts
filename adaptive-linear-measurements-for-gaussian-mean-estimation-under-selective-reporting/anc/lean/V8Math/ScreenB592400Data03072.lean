import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows03072_03104 : List CellEndpoint := [
  ⟨4317670,4554435⟩,
  ⟨4317526,4554298⟩,
  ⟨4317383,4554162⟩,
  ⟨4317239,4554025⟩,
  ⟨4317095,4553888⟩,
  ⟨4316952,4553751⟩,
  ⟨4316808,4553615⟩,
  ⟨4316665,4553478⟩,
  ⟨4316522,4553342⟩,
  ⟨4316378,4553205⟩,
  ⟨4316235,4553069⟩,
  ⟨4316092,4552932⟩,
  ⟨4315949,4552796⟩,
  ⟨4315805,4552659⟩,
  ⟨4315662,4552523⟩,
  ⟨4315519,4552387⟩,
  ⟨4315376,4552250⟩,
  ⟨4315233,4552114⟩,
  ⟨4315090,4551978⟩,
  ⟨4314947,4551842⟩,
  ⟨4314804,4551706⟩,
  ⟨4314662,4551570⟩,
  ⟨4314519,4551434⟩,
  ⟨4314376,4551298⟩,
  ⟨4314233,4551162⟩,
  ⟨4314091,4551026⟩,
  ⟨4313948,4550890⟩,
  ⟨4313805,4550754⟩,
  ⟨4313663,4550619⟩,
  ⟨4313520,4550483⟩,
  ⟨4313378,4550347⟩,
  ⟨4313236,4550212⟩
]

theorem screenB592400Block03072_03104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary03104 screenB592400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3072 screenB592400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03104_03136 : List CellEndpoint := [
  ⟨4313093,4550076⟩,
  ⟨4312951,4549941⟩,
  ⟨4312809,4549805⟩,
  ⟨4312666,4549670⟩,
  ⟨4312524,4549534⟩,
  ⟨4312382,4549399⟩,
  ⟨4312240,4549263⟩,
  ⟨4312098,4549128⟩,
  ⟨4311956,4548993⟩,
  ⟨4311814,4548857⟩,
  ⟨4311672,4548722⟩,
  ⟨4311530,4548587⟩,
  ⟨4311388,4548452⟩,
  ⟨4311246,4548317⟩,
  ⟨4311104,4548182⟩,
  ⟨4310963,4548047⟩,
  ⟨4310821,4547912⟩,
  ⟨4310679,4547777⟩,
  ⟨4310538,4547642⟩,
  ⟨4310396,4547507⟩,
  ⟨4310254,4547372⟩,
  ⟨4310113,4547238⟩,
  ⟨4309972,4547103⟩,
  ⟨4309830,4546968⟩,
  ⟨4309689,4546834⟩,
  ⟨4309547,4546699⟩,
  ⟨4309406,4546564⟩,
  ⟨4309265,4546430⟩,
  ⟨4309124,4546295⟩,
  ⟨4308982,4546161⟩,
  ⟨4308841,4546027⟩,
  ⟨4308700,4545892⟩
]

theorem screenB592400Block03104_03136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03104 screenB592400Boundary03136 screenB592400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3104 screenB592400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03136_03168 : List CellEndpoint := [
  ⟨4308559,4545758⟩,
  ⟨4308418,4545624⟩,
  ⟨4308277,4545489⟩,
  ⟨4308136,4545355⟩,
  ⟨4307995,4545221⟩,
  ⟨4307854,4545087⟩,
  ⟨4307714,4544953⟩,
  ⟨4307573,4544819⟩,
  ⟨4307432,4544685⟩,
  ⟨4307291,4544551⟩,
  ⟨4307151,4544417⟩,
  ⟨4307010,4544283⟩,
  ⟨4306870,4544149⟩,
  ⟨4306729,4544015⟩,
  ⟨4306589,4543881⟩,
  ⟨4306448,4543748⟩,
  ⟨4306308,4543614⟩,
  ⟨4306167,4543480⟩,
  ⟨4306027,4543347⟩,
  ⟨4305887,4543213⟩,
  ⟨4305747,4543079⟩,
  ⟨4305606,4542946⟩,
  ⟨4305466,4542812⟩,
  ⟨4305326,4542679⟩,
  ⟨4305186,4542546⟩,
  ⟨4305046,4542412⟩,
  ⟨4304906,4542279⟩,
  ⟨4304766,4542146⟩,
  ⟨4304626,4542012⟩,
  ⟨4304486,4541879⟩,
  ⟨4304346,4541746⟩,
  ⟨4304207,4541613⟩
]

theorem screenB592400Block03136_03168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03136 screenB592400Boundary03168 screenB592400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3136 screenB592400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03168_03200 : List CellEndpoint := [
  ⟨4304067,4541480⟩,
  ⟨4303927,4541347⟩,
  ⟨4303787,4541214⟩,
  ⟨4303648,4541081⟩,
  ⟨4303508,4540948⟩,
  ⟨4303369,4540815⟩,
  ⟨4303229,4540682⟩,
  ⟨4303090,4540549⟩,
  ⟨4302950,4540417⟩,
  ⟨4302811,4540284⟩,
  ⟨4302671,4540151⟩,
  ⟨4302532,4540018⟩,
  ⟨4302393,4539886⟩,
  ⟨4302254,4539753⟩,
  ⟨4302114,4539621⟩,
  ⟨4301975,4539488⟩,
  ⟨4301836,4539356⟩,
  ⟨4301697,4539223⟩,
  ⟨4301558,4539091⟩,
  ⟨4301419,4538958⟩,
  ⟨4301280,4538826⟩,
  ⟨4301141,4538694⟩,
  ⟨4301002,4538562⟩,
  ⟨4300863,4538429⟩,
  ⟨4300724,4538297⟩,
  ⟨4300586,4538165⟩,
  ⟨4300447,4538033⟩,
  ⟨4300308,4537901⟩,
  ⟨4300170,4537769⟩,
  ⟨4300031,4537637⟩,
  ⟨4299892,4537505⟩,
  ⟨4299754,4537373⟩
]

theorem screenB592400Block03168_03200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03168 screenB592400Boundary03200 screenB592400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3168 screenB592400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03200_03232 : List CellEndpoint := [
  ⟨4299615,4537241⟩,
  ⟨4299477,4537109⟩,
  ⟨4299338,4536978⟩,
  ⟨4299200,4536846⟩,
  ⟨4299062,4536714⟩,
  ⟨4298923,4536582⟩,
  ⟨4298785,4536451⟩,
  ⟨4298647,4536319⟩,
  ⟨4298509,4536188⟩,
  ⟨4298371,4536056⟩,
  ⟨4298233,4535924⟩,
  ⟨4298094,4535793⟩,
  ⟨4297956,4535662⟩,
  ⟨4297818,4535530⟩,
  ⟨4297681,4535399⟩,
  ⟨4297543,4535268⟩,
  ⟨4297405,4535136⟩,
  ⟨4297267,4535005⟩,
  ⟨4297129,4534874⟩,
  ⟨4296991,4534743⟩,
  ⟨4296854,4534612⟩,
  ⟨4296716,4534481⟩,
  ⟨4296578,4534349⟩,
  ⟨4296441,4534218⟩,
  ⟨4296303,4534087⟩,
  ⟨4296166,4533957⟩,
  ⟨4296028,4533826⟩,
  ⟨4295891,4533695⟩,
  ⟨4295753,4533564⟩,
  ⟨4295616,4533433⟩,
  ⟨4295479,4533302⟩,
  ⟨4295341,4533172⟩
]

theorem screenB592400Block03200_03232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03200 screenB592400Boundary03232 screenB592400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3200 screenB592400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03232_03264 : List CellEndpoint := [
  ⟨4295204,4533041⟩,
  ⟨4295067,4532910⟩,
  ⟨4294930,4532780⟩,
  ⟨4294793,4532649⟩,
  ⟨4294655,4532519⟩,
  ⟨4294518,4532388⟩,
  ⟨4294381,4532258⟩,
  ⟨4294244,4532127⟩,
  ⟨4294107,4531997⟩,
  ⟨4293970,4531867⟩,
  ⟨4293834,4531736⟩,
  ⟨4293697,4531606⟩,
  ⟨4293560,4531476⟩,
  ⟨4293423,4531346⟩,
  ⟨4293287,4531215⟩,
  ⟨4293150,4531085⟩,
  ⟨4293013,4530955⟩,
  ⟨4292877,4530825⟩,
  ⟨4292740,4530695⟩,
  ⟨4292604,4530565⟩,
  ⟨4292467,4530435⟩,
  ⟨4292331,4530305⟩,
  ⟨4292194,4530175⟩,
  ⟨4292058,4530046⟩,
  ⟨4291921,4529916⟩,
  ⟨4291785,4529786⟩,
  ⟨4291649,4529656⟩,
  ⟨4291513,4529527⟩,
  ⟨4291376,4529397⟩,
  ⟨4291240,4529267⟩,
  ⟨4291104,4529138⟩,
  ⟨4290968,4529008⟩
]

theorem screenB592400Block03232_03264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03232 screenB592400Boundary03264 screenB592400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3232 screenB592400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03264_03296 : List CellEndpoint := [
  ⟨4290832,4528879⟩,
  ⟨4290696,4528749⟩,
  ⟨4290560,4528620⟩,
  ⟨4290424,4528490⟩,
  ⟨4290288,4528361⟩,
  ⟨4290153,4528232⟩,
  ⟨4290017,4528102⟩,
  ⟨4289881,4527973⟩,
  ⟨4289745,4527844⟩,
  ⟨4289609,4527715⟩,
  ⟨4289474,4527586⟩,
  ⟨4289338,4527457⟩,
  ⟨4289203,4527327⟩,
  ⟨4289067,4527198⟩,
  ⟨4288932,4527069⟩,
  ⟨4288796,4526940⟩,
  ⟨4288661,4526812⟩,
  ⟨4288525,4526683⟩,
  ⟨4288390,4526554⟩,
  ⟨4288255,4526425⟩,
  ⟨4288119,4526296⟩,
  ⟨4287984,4526167⟩,
  ⟨4287849,4526039⟩,
  ⟨4287714,4525910⟩,
  ⟨4287579,4525781⟩,
  ⟨4287443,4525653⟩,
  ⟨4287308,4525524⟩,
  ⟨4287173,4525396⟩,
  ⟨4287038,4525267⟩,
  ⟨4286903,4525139⟩,
  ⟨4286769,4525010⟩,
  ⟨4286634,4524882⟩
]

theorem screenB592400Block03264_03296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03264 screenB592400Boundary03296 screenB592400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3264 screenB592400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03296_03328 : List CellEndpoint := [
  ⟨4286499,4524754⟩,
  ⟨4286364,4524625⟩,
  ⟨4286229,4524497⟩,
  ⟨4286095,4524369⟩,
  ⟨4285960,4524241⟩,
  ⟨4285825,4524112⟩,
  ⟨4285691,4523984⟩,
  ⟨4285556,4523856⟩,
  ⟨4285421,4523728⟩,
  ⟨4285287,4523600⟩,
  ⟨4285152,4523472⟩,
  ⟨4285018,4523344⟩,
  ⟨4284884,4523216⟩,
  ⟨4284749,4523088⟩,
  ⟨4284615,4522960⟩,
  ⟨4284481,4522833⟩,
  ⟨4284346,4522705⟩,
  ⟨4284212,4522577⟩,
  ⟨4284078,4522449⟩,
  ⟨4283944,4522322⟩,
  ⟨4283810,4522194⟩,
  ⟨4283676,4522066⟩,
  ⟨4283542,4521939⟩,
  ⟨4283408,4521811⟩,
  ⟨4283274,4521684⟩,
  ⟨4283140,4521556⟩,
  ⟨4283006,4521429⟩,
  ⟨4282872,4521301⟩,
  ⟨4282738,4521174⟩,
  ⟨4282605,4521047⟩,
  ⟨4282471,4520919⟩,
  ⟨4282337,4520792⟩
]

theorem screenB592400Block03296_03328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03296 screenB592400Boundary03328 screenB592400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3296 screenB592400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03328_03360 : List CellEndpoint := [
  ⟨4282203,4520665⟩,
  ⟨4282070,4520538⟩,
  ⟨4281936,4520411⟩,
  ⟨4281803,4520283⟩,
  ⟨4281669,4520156⟩,
  ⟨4281536,4520029⟩,
  ⟨4281402,4519902⟩,
  ⟨4281269,4519775⟩,
  ⟨4281135,4519648⟩,
  ⟨4281002,4519521⟩,
  ⟨4280869,4519395⟩,
  ⟨4280736,4519268⟩,
  ⟨4280602,4519141⟩,
  ⟨4280469,4519014⟩,
  ⟨4280336,4518887⟩,
  ⟨4280203,4518761⟩,
  ⟨4280070,4518634⟩,
  ⟨4279937,4518507⟩,
  ⟨4279804,4518381⟩,
  ⟨4279671,4518254⟩,
  ⟨4279538,4518128⟩,
  ⟨4279405,4518001⟩,
  ⟨4279272,4517875⟩,
  ⟨4279139,4517748⟩,
  ⟨4279006,4517622⟩,
  ⟨4278874,4517496⟩,
  ⟨4278741,4517369⟩,
  ⟨4278608,4517243⟩,
  ⟨4278475,4517117⟩,
  ⟨4278343,4516990⟩,
  ⟨4278210,4516864⟩,
  ⟨4278078,4516738⟩
]

theorem screenB592400Block03328_03360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03328 screenB592400Boundary03360 screenB592400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3328 screenB592400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03360_03392 : List CellEndpoint := [
  ⟨4277945,4516612⟩,
  ⟨4277813,4516486⟩,
  ⟨4277680,4516360⟩,
  ⟨4277548,4516234⟩,
  ⟨4277416,4516108⟩,
  ⟨4277283,4515982⟩,
  ⟨4277151,4515856⟩,
  ⟨4277019,4515730⟩,
  ⟨4276886,4515604⟩,
  ⟨4276754,4515478⟩,
  ⟨4276622,4515353⟩,
  ⟨4276490,4515227⟩,
  ⟨4276358,4515101⟩,
  ⟨4276226,4514976⟩,
  ⟨4276094,4514850⟩,
  ⟨4275962,4514724⟩,
  ⟨4275830,4514599⟩,
  ⟨4275698,4514473⟩,
  ⟨4275566,4514348⟩,
  ⟨4275434,4514222⟩,
  ⟨4275302,4514097⟩,
  ⟨4275171,4513971⟩,
  ⟨4275039,4513846⟩,
  ⟨4274907,4513721⟩,
  ⟨4274776,4513595⟩,
  ⟨4274644,4513470⟩,
  ⟨4274512,4513345⟩,
  ⟨4274381,4513220⟩,
  ⟨4274249,4513094⟩,
  ⟨4274118,4512969⟩,
  ⟨4273986,4512844⟩,
  ⟨4273855,4512719⟩
]

theorem screenB592400Block03360_03392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03360 screenB592400Boundary03392 screenB592400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3360 screenB592400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03392_03424 : List CellEndpoint := [
  ⟨4273724,4512594⟩,
  ⟨4273592,4512469⟩,
  ⟨4273461,4512344⟩,
  ⟨4273330,4512219⟩,
  ⟨4273198,4512094⟩,
  ⟨4273067,4511969⟩,
  ⟨4272936,4511845⟩,
  ⟨4272805,4511720⟩,
  ⟨4272674,4511595⟩,
  ⟨4272543,4511470⟩,
  ⟨4272412,4511346⟩,
  ⟨4272281,4511221⟩,
  ⟨4272150,4511096⟩,
  ⟨4272019,4510972⟩,
  ⟨4271888,4510847⟩,
  ⟨4271757,4510723⟩,
  ⟨4271626,4510598⟩,
  ⟨4271495,4510474⟩,
  ⟨4271365,4510349⟩,
  ⟨4271234,4510225⟩,
  ⟨4271103,4510101⟩,
  ⟨4270973,4509976⟩,
  ⟨4270842,4509852⟩,
  ⟨4270711,4509728⟩,
  ⟨4270581,4509603⟩,
  ⟨4270450,4509479⟩,
  ⟨4270320,4509355⟩,
  ⟨4270190,4509231⟩,
  ⟨4270059,4509107⟩,
  ⟨4269929,4508983⟩,
  ⟨4269798,4508859⟩,
  ⟨4269668,4508735⟩
]

theorem screenB592400Block03392_03424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03392 screenB592400Boundary03424 screenB592400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3392 screenB592400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03424_03456 : List CellEndpoint := [
  ⟨4269538,4508611⟩,
  ⟨4269408,4508487⟩,
  ⟨4269277,4508363⟩,
  ⟨4269147,4508239⟩,
  ⟨4269017,4508115⟩,
  ⟨4268887,4507991⟩,
  ⟨4268757,4507868⟩,
  ⟨4268627,4507744⟩,
  ⟨4268497,4507620⟩,
  ⟨4268367,4507497⟩,
  ⟨4268237,4507373⟩,
  ⟨4268107,4507249⟩,
  ⟨4267977,4507126⟩,
  ⟨4267847,4507002⟩,
  ⟨4267718,4506879⟩,
  ⟨4267588,4506755⟩,
  ⟨4267458,4506632⟩,
  ⟨4267328,4506508⟩,
  ⟨4267199,4506385⟩,
  ⟨4267069,4506262⟩,
  ⟨4266940,4506138⟩,
  ⟨4266810,4506015⟩,
  ⟨4266681,4505892⟩,
  ⟨4266551,4505769⟩,
  ⟨4266422,4505646⟩,
  ⟨4266292,4505522⟩,
  ⟨4266163,4505399⟩,
  ⟨4266034,4505276⟩,
  ⟨4265904,4505153⟩,
  ⟨4265775,4505030⟩,
  ⟨4265646,4504907⟩,
  ⟨4265516,4504784⟩
]

theorem screenB592400Block03424_03456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03424 screenB592400Boundary03456 screenB592400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3424 screenB592400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03456_03488 : List CellEndpoint := [
  ⟨4265387,4504661⟩,
  ⟨4265258,4504538⟩,
  ⟨4265129,4504416⟩,
  ⟨4265000,4504293⟩,
  ⟨4264871,4504170⟩,
  ⟨4264742,4504047⟩,
  ⟨4264613,4503925⟩,
  ⟨4264484,4503802⟩,
  ⟨4264355,4503679⟩,
  ⟨4264226,4503557⟩,
  ⟨4264097,4503434⟩,
  ⟨4263969,4503311⟩,
  ⟨4263840,4503189⟩,
  ⟨4263711,4503066⟩,
  ⟨4263582,4502944⟩,
  ⟨4263454,4502821⟩,
  ⟨4263325,4502699⟩,
  ⟨4263196,4502577⟩,
  ⟨4263068,4502454⟩,
  ⟨4262939,4502332⟩,
  ⟨4262811,4502210⟩,
  ⟨4262682,4502088⟩,
  ⟨4262554,4501965⟩,
  ⟨4262425,4501843⟩,
  ⟨4262297,4501721⟩,
  ⟨4262169,4501599⟩,
  ⟨4262040,4501477⟩,
  ⟨4261912,4501355⟩,
  ⟨4261784,4501233⟩,
  ⟨4261656,4501111⟩,
  ⟨4261528,4500989⟩,
  ⟨4261399,4500867⟩
]

theorem screenB592400Block03456_03488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03456 screenB592400Boundary03488 screenB592400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3456 screenB592400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03488_03520 : List CellEndpoint := [
  ⟨4261271,4500745⟩,
  ⟨4261143,4500623⟩,
  ⟨4261015,4500501⟩,
  ⟨4260887,4500380⟩,
  ⟨4260759,4500258⟩,
  ⟨4260631,4500136⟩,
  ⟨4260503,4500014⟩,
  ⟨4260376,4499893⟩,
  ⟨4260248,4499771⟩,
  ⟨4260120,4499650⟩,
  ⟨4259992,4499528⟩,
  ⟨4259864,4499406⟩,
  ⟨4259737,4499285⟩,
  ⟨4259609,4499164⟩,
  ⟨4259481,4499042⟩,
  ⟨4259354,4498921⟩,
  ⟨4259226,4498799⟩,
  ⟨4259099,4498678⟩,
  ⟨4258971,4498557⟩,
  ⟨4258844,4498435⟩,
  ⟨4258716,4498314⟩,
  ⟨4258589,4498193⟩,
  ⟨4258461,4498072⟩,
  ⟨4258334,4497951⟩,
  ⟨4258207,4497829⟩,
  ⟨4258079,4497708⟩,
  ⟨4257952,4497587⟩,
  ⟨4257825,4497466⟩,
  ⟨4257698,4497345⟩,
  ⟨4257571,4497224⟩,
  ⟨4257444,4497103⟩,
  ⟨4257316,4496982⟩
]

theorem screenB592400Block03488_03520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03488 screenB592400Boundary03520 screenB592400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3488 screenB592400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03520_03552 : List CellEndpoint := [
  ⟨4257189,4496862⟩,
  ⟨4257062,4496741⟩,
  ⟨4256935,4496620⟩,
  ⟨4256808,4496499⟩,
  ⟨4256682,4496378⟩,
  ⟨4256555,4496258⟩,
  ⟨4256428,4496137⟩,
  ⟨4256301,4496016⟩,
  ⟨4256174,4495896⟩,
  ⟨4256047,4495775⟩,
  ⟨4255921,4495655⟩,
  ⟨4255794,4495534⟩,
  ⟨4255667,4495414⟩,
  ⟨4255541,4495293⟩,
  ⟨4255414,4495173⟩,
  ⟨4255288,4495052⟩,
  ⟨4255161,4494932⟩,
  ⟨4255035,4494812⟩,
  ⟨4254908,4494691⟩,
  ⟨4254782,4494571⟩,
  ⟨4254655,4494451⟩,
  ⟨4254529,4494330⟩,
  ⟨4254402,4494210⟩,
  ⟨4254276,4494090⟩,
  ⟨4254150,4493970⟩,
  ⟨4254024,4493850⟩,
  ⟨4253897,4493730⟩,
  ⟨4253771,4493610⟩,
  ⟨4253645,4493490⟩,
  ⟨4253519,4493370⟩,
  ⟨4253393,4493250⟩,
  ⟨4253267,4493130⟩
]

theorem screenB592400Block03520_03552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03520 screenB592400Boundary03552 screenB592400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3520 screenB592400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03552_03584 : List CellEndpoint := [
  ⟨4253141,4493010⟩,
  ⟨4253015,4492890⟩,
  ⟨4252889,4492770⟩,
  ⟨4252763,4492651⟩,
  ⟨4252637,4492531⟩,
  ⟨4252511,4492411⟩,
  ⟨4252385,4492291⟩,
  ⟨4252260,4492172⟩,
  ⟨4252134,4492052⟩,
  ⟨4252008,4491933⟩,
  ⟨4251882,4491813⟩,
  ⟨4251757,4491693⟩,
  ⟨4251631,4491574⟩,
  ⟨4251506,4491455⟩,
  ⟨4251380,4491335⟩,
  ⟨4251254,4491216⟩,
  ⟨4251129,4491096⟩,
  ⟨4251003,4490977⟩,
  ⟨4250878,4490858⟩,
  ⟨4250753,4490738⟩,
  ⟨4250627,4490619⟩,
  ⟨4250502,4490500⟩,
  ⟨4250377,4490381⟩,
  ⟨4250251,4490261⟩,
  ⟨4250126,4490142⟩,
  ⟨4250001,4490023⟩,
  ⟨4249876,4489904⟩,
  ⟨4249750,4489785⟩,
  ⟨4249625,4489666⟩,
  ⟨4249500,4489547⟩,
  ⟨4249375,4489428⟩,
  ⟨4249250,4489309⟩
]

theorem screenB592400Block03552_03584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03552 screenB592400Boundary03584 screenB592400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3552 screenB592400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03584_03616 : List CellEndpoint := [
  ⟨4249125,4489190⟩,
  ⟨4249000,4489071⟩,
  ⟨4248875,4488953⟩,
  ⟨4248750,4488834⟩,
  ⟨4248625,4488715⟩,
  ⟨4248501,4488596⟩,
  ⟨4248376,4488477⟩,
  ⟨4248251,4488359⟩,
  ⟨4248126,4488240⟩,
  ⟨4248002,4488121⟩,
  ⟨4247877,4488003⟩,
  ⟨4247752,4487884⟩,
  ⟨4247628,4487766⟩,
  ⟨4247503,4487647⟩,
  ⟨4247378,4487529⟩,
  ⟨4247254,4487410⟩,
  ⟨4247129,4487292⟩,
  ⟨4247005,4487174⟩,
  ⟨4246881,4487055⟩,
  ⟨4246756,4486937⟩,
  ⟨4246632,4486819⟩,
  ⟨4246507,4486700⟩,
  ⟨4246383,4486582⟩,
  ⟨4246259,4486464⟩,
  ⟨4246135,4486346⟩,
  ⟨4246010,4486228⟩,
  ⟨4245886,4486109⟩,
  ⟨4245762,4485991⟩,
  ⟨4245638,4485873⟩,
  ⟨4245514,4485755⟩,
  ⟨4245390,4485637⟩,
  ⟨4245266,4485519⟩
]

theorem screenB592400Block03584_03616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03584 screenB592400Boundary03616 screenB592400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3584 screenB592400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03616_03648 : List CellEndpoint := [
  ⟨4245142,4485401⟩,
  ⟨4245018,4485283⟩,
  ⟨4244894,4485166⟩,
  ⟨4244770,4485048⟩,
  ⟨4244646,4484930⟩,
  ⟨4244522,4484812⟩,
  ⟨4244398,4484694⟩,
  ⟨4244275,4484577⟩,
  ⟨4244151,4484459⟩,
  ⟨4244027,4484341⟩,
  ⟨4243903,4484224⟩,
  ⟨4243780,4484106⟩,
  ⟨4243656,4483988⟩,
  ⟨4243533,4483871⟩,
  ⟨4243409,4483753⟩,
  ⟨4243285,4483636⟩,
  ⟨4243162,4483518⟩,
  ⟨4243038,4483401⟩,
  ⟨4242915,4483283⟩,
  ⟨4242792,4483166⟩,
  ⟨4242668,4483049⟩,
  ⟨4242545,4482931⟩,
  ⟨4242422,4482814⟩,
  ⟨4242298,4482697⟩,
  ⟨4242175,4482580⟩,
  ⟨4242052,4482462⟩,
  ⟨4241929,4482345⟩,
  ⟨4241805,4482228⟩,
  ⟨4241682,4482111⟩,
  ⟨4241559,4481994⟩,
  ⟨4241436,4481877⟩,
  ⟨4241313,4481760⟩
]

theorem screenB592400Block03616_03648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03616 screenB592400Boundary03648 screenB592400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3616 screenB592400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03648_03680 : List CellEndpoint := [
  ⟨4241190,4481643⟩,
  ⟨4241067,4481526⟩,
  ⟨4240944,4481409⟩,
  ⟨4240821,4481292⟩,
  ⟨4240698,4481175⟩,
  ⟨4240575,4481058⟩,
  ⟨4240453,4480942⟩,
  ⟨4240330,4480825⟩,
  ⟨4240207,4480708⟩,
  ⟨4240084,4480591⟩,
  ⟨4239962,4480475⟩,
  ⟨4239839,4480358⟩,
  ⟨4239716,4480241⟩,
  ⟨4239594,4480125⟩,
  ⟨4239471,4480008⟩,
  ⟨4239348,4479891⟩,
  ⟨4239226,4479775⟩,
  ⟨4239103,4479658⟩,
  ⟨4238981,4479542⟩,
  ⟨4238859,4479426⟩,
  ⟨4238736,4479309⟩,
  ⟨4238614,4479193⟩,
  ⟨4238491,4479076⟩,
  ⟨4238369,4478960⟩,
  ⟨4238247,4478844⟩,
  ⟨4238124,4478728⟩,
  ⟨4238002,4478611⟩,
  ⟨4237880,4478495⟩,
  ⟨4237758,4478379⟩,
  ⟨4237636,4478263⟩,
  ⟨4237514,4478147⟩,
  ⟨4237392,4478031⟩
]

theorem screenB592400Block03648_03680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03648 screenB592400Boundary03680 screenB592400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3648 screenB592400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03680_03712 : List CellEndpoint := [
  ⟨4237270,4477914⟩,
  ⟨4237148,4477798⟩,
  ⟨4237026,4477682⟩,
  ⟨4236904,4477566⟩,
  ⟨4236782,4477450⟩,
  ⟨4236660,4477335⟩,
  ⟨4236538,4477219⟩,
  ⟨4236416,4477103⟩,
  ⟨4236294,4476987⟩,
  ⟨4236172,4476871⟩,
  ⟨4236051,4476755⟩,
  ⟨4235929,4476640⟩,
  ⟨4235807,4476524⟩,
  ⟨4235686,4476408⟩,
  ⟨4235564,4476293⟩,
  ⟨4235442,4476177⟩,
  ⟨4235321,4476061⟩,
  ⟨4235199,4475946⟩,
  ⟨4235078,4475830⟩,
  ⟨4234956,4475715⟩,
  ⟨4234835,4475599⟩,
  ⟨4234713,4475484⟩,
  ⟨4234592,4475368⟩,
  ⟨4234471,4475253⟩,
  ⟨4234349,4475137⟩,
  ⟨4234228,4475022⟩,
  ⟨4234107,4474907⟩,
  ⟨4233985,4474792⟩,
  ⟨4233864,4474676⟩,
  ⟨4233743,4474561⟩,
  ⟨4233622,4474446⟩,
  ⟨4233501,4474331⟩
]

theorem screenB592400Block03680_03712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03680 screenB592400Boundary03712 screenB592400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3680 screenB592400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03712_03744 : List CellEndpoint := [
  ⟨4233380,4474215⟩,
  ⟨4233259,4474100⟩,
  ⟨4233138,4473985⟩,
  ⟨4233017,4473870⟩,
  ⟨4232896,4473755⟩,
  ⟨4232775,4473640⟩,
  ⟨4232654,4473525⟩,
  ⟨4232533,4473410⟩,
  ⟨4232412,4473295⟩,
  ⟨4232291,4473180⟩,
  ⟨4232170,4473066⟩,
  ⟨4232050,4472951⟩,
  ⟨4231929,4472836⟩,
  ⟨4231808,4472721⟩,
  ⟨4231687,4472606⟩,
  ⟨4231567,4472492⟩,
  ⟨4231446,4472377⟩,
  ⟨4231325,4472262⟩,
  ⟨4231205,4472148⟩,
  ⟨4231084,4472033⟩,
  ⟨4230964,4471918⟩,
  ⟨4230843,4471804⟩,
  ⟨4230723,4471689⟩,
  ⟨4230603,4471575⟩,
  ⟨4230482,4471460⟩,
  ⟨4230362,4471346⟩,
  ⟨4230241,4471231⟩,
  ⟨4230121,4471117⟩,
  ⟨4230001,4471003⟩,
  ⟨4229881,4470888⟩,
  ⟨4229760,4470774⟩,
  ⟨4229640,4470660⟩
]

theorem screenB592400Block03712_03744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03712 screenB592400Boundary03744 screenB592400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3712 screenB592400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03744_03776 : List CellEndpoint := [
  ⟨4229520,4470545⟩,
  ⟨4229400,4470431⟩,
  ⟨4229280,4470317⟩,
  ⟨4229160,4470203⟩,
  ⟨4229040,4470089⟩,
  ⟨4228920,4469975⟩,
  ⟨4228800,4469861⟩,
  ⟨4228680,4469746⟩,
  ⟨4228560,4469632⟩,
  ⟨4228440,4469518⟩,
  ⟨4228320,4469404⟩,
  ⟨4228200,4469291⟩,
  ⟨4228080,4469177⟩,
  ⟨4227960,4469063⟩,
  ⟨4227841,4468949⟩,
  ⟨4227721,4468835⟩,
  ⟨4227601,4468721⟩,
  ⟨4227482,4468607⟩,
  ⟨4227362,4468494⟩,
  ⟨4227242,4468380⟩,
  ⟨4227123,4468266⟩,
  ⟨4227003,4468153⟩,
  ⟨4226884,4468039⟩,
  ⟨4226764,4467925⟩,
  ⟨4226645,4467812⟩,
  ⟨4226525,4467698⟩,
  ⟨4226406,4467585⟩,
  ⟨4226286,4467471⟩,
  ⟨4226167,4467358⟩,
  ⟨4226048,4467244⟩,
  ⟨4225928,4467131⟩,
  ⟨4225809,4467017⟩
]

theorem screenB592400Block03744_03776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03744 screenB592400Boundary03776 screenB592400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3744 screenB592400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03776_03808 : List CellEndpoint := [
  ⟨4225690,4466904⟩,
  ⟨4225571,4466791⟩,
  ⟨4225452,4466677⟩,
  ⟨4225332,4466564⟩,
  ⟨4225213,4466451⟩,
  ⟨4225094,4466338⟩,
  ⟨4224975,4466224⟩,
  ⟨4224856,4466111⟩,
  ⟨4224737,4465998⟩,
  ⟨4224618,4465885⟩,
  ⟨4224499,4465772⟩,
  ⟨4224380,4465659⟩,
  ⟨4224261,4465546⟩,
  ⟨4224142,4465433⟩,
  ⟨4224024,4465320⟩,
  ⟨4223905,4465207⟩,
  ⟨4223786,4465094⟩,
  ⟨4223667,4464981⟩,
  ⟨4223548,4464868⟩,
  ⟨4223430,4464755⟩,
  ⟨4223311,4464642⟩,
  ⟨4223192,4464529⟩,
  ⟨4223074,4464417⟩,
  ⟨4222955,4464304⟩,
  ⟨4222837,4464191⟩,
  ⟨4222718,4464079⟩,
  ⟨4222600,4463966⟩,
  ⟨4222481,4463853⟩,
  ⟨4222363,4463741⟩,
  ⟨4222244,4463628⟩,
  ⟨4222126,4463516⟩,
  ⟨4222007,4463403⟩
]

theorem screenB592400Block03776_03808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03776 screenB592400Boundary03808 screenB592400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3776 screenB592400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03808_03840 : List CellEndpoint := [
  ⟨4221889,4463290⟩,
  ⟨4221771,4463178⟩,
  ⟨4221653,4463066⟩,
  ⟨4221534,4462953⟩,
  ⟨4221416,4462841⟩,
  ⟨4221298,4462728⟩,
  ⟨4221180,4462616⟩,
  ⟨4221062,4462504⟩,
  ⟨4220943,4462391⟩,
  ⟨4220825,4462279⟩,
  ⟨4220707,4462167⟩,
  ⟨4220589,4462055⟩,
  ⟨4220471,4461943⟩,
  ⟨4220353,4461830⟩,
  ⟨4220235,4461718⟩,
  ⟨4220117,4461606⟩,
  ⟨4220000,4461494⟩,
  ⟨4219882,4461382⟩,
  ⟨4219764,4461270⟩,
  ⟨4219646,4461158⟩,
  ⟨4219528,4461046⟩,
  ⟨4219410,4460934⟩,
  ⟨4219293,4460822⟩,
  ⟨4219175,4460710⟩,
  ⟨4219057,4460598⟩,
  ⟨4218940,4460487⟩,
  ⟨4218822,4460375⟩,
  ⟨4218705,4460263⟩,
  ⟨4218587,4460151⟩,
  ⟨4218469,4460040⟩,
  ⟨4218352,4459928⟩,
  ⟨4218234,4459816⟩
]

theorem screenB592400Block03808_03840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03808 screenB592400Boundary03840 screenB592400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3808 screenB592400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03840_03872 : List CellEndpoint := [
  ⟨4218117,4459705⟩,
  ⟨4218000,4459593⟩,
  ⟨4217882,4459481⟩,
  ⟨4217765,4459370⟩,
  ⟨4217648,4459258⟩,
  ⟨4217530,4459147⟩,
  ⟨4217413,4459035⟩,
  ⟨4217296,4458924⟩,
  ⟨4217178,4458812⟩,
  ⟨4217061,4458701⟩,
  ⟨4216944,4458590⟩,
  ⟨4216827,4458478⟩,
  ⟨4216710,4458367⟩,
  ⟨4216593,4458256⟩,
  ⟨4216476,4458144⟩,
  ⟨4216359,4458033⟩,
  ⟨4216242,4457922⟩,
  ⟨4216125,4457811⟩,
  ⟨4216008,4457699⟩,
  ⟨4215891,4457588⟩,
  ⟨4215774,4457477⟩,
  ⟨4215657,4457366⟩,
  ⟨4215540,4457255⟩,
  ⟨4215423,4457144⟩,
  ⟨4215307,4457033⟩,
  ⟨4215190,4456922⟩,
  ⟨4215073,4456811⟩,
  ⟨4214956,4456700⟩,
  ⟨4214840,4456589⟩,
  ⟨4214723,4456478⟩,
  ⟨4214606,4456367⟩,
  ⟨4214490,4456257⟩
]

theorem screenB592400Block03840_03872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03840 screenB592400Boundary03872 screenB592400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3840 screenB592400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03872_03904 : List CellEndpoint := [
  ⟨4214373,4456146⟩,
  ⟨4214257,4456035⟩,
  ⟨4214140,4455924⟩,
  ⟨4214024,4455814⟩,
  ⟨4213907,4455703⟩,
  ⟨4213791,4455592⟩,
  ⟨4213674,4455482⟩,
  ⟨4213558,4455371⟩,
  ⟨4213442,4455260⟩,
  ⟨4213325,4455150⟩,
  ⟨4213209,4455039⟩,
  ⟨4213093,4454929⟩,
  ⟨4212976,4454818⟩,
  ⟨4212860,4454708⟩,
  ⟨4212744,4454597⟩,
  ⟨4212628,4454487⟩,
  ⟨4212512,4454377⟩,
  ⟨4212396,4454266⟩,
  ⟨4212280,4454156⟩,
  ⟨4212163,4454045⟩,
  ⟨4212047,4453935⟩,
  ⟨4211931,4453825⟩,
  ⟨4211815,4453715⟩,
  ⟨4211699,4453605⟩,
  ⟨4211584,4453494⟩,
  ⟨4211468,4453384⟩,
  ⟨4211352,4453274⟩,
  ⟨4211236,4453164⟩,
  ⟨4211120,4453054⟩,
  ⟨4211004,4452944⟩,
  ⟨4210889,4452834⟩,
  ⟨4210773,4452724⟩
]

theorem screenB592400Block03872_03904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03872 screenB592400Boundary03904 screenB592400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3872 screenB592400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03904_03936 : List CellEndpoint := [
  ⟨4210657,4452614⟩,
  ⟨4210541,4452504⟩,
  ⟨4210426,4452394⟩,
  ⟨4210310,4452284⟩,
  ⟨4210195,4452174⟩,
  ⟨4210079,4452064⟩,
  ⟨4209963,4451954⟩,
  ⟨4209848,4451845⟩,
  ⟨4209732,4451735⟩,
  ⟨4209617,4451625⟩,
  ⟨4209501,4451515⟩,
  ⟨4209386,4451406⟩,
  ⟨4209271,4451296⟩,
  ⟨4209155,4451186⟩,
  ⟨4209040,4451077⟩,
  ⟨4208925,4450967⟩,
  ⟨4208809,4450858⟩,
  ⟨4208694,4450748⟩,
  ⟨4208579,4450639⟩,
  ⟨4208464,4450529⟩,
  ⟨4208349,4450420⟩,
  ⟨4208233,4450310⟩,
  ⟨4208118,4450201⟩,
  ⟨4208003,4450091⟩,
  ⟨4207888,4449982⟩,
  ⟨4207773,4449873⟩,
  ⟨4207658,4449763⟩,
  ⟨4207543,4449654⟩,
  ⟨4207428,4449545⟩,
  ⟨4207313,4449436⟩,
  ⟨4207198,4449326⟩,
  ⟨4207083,4449217⟩
]

theorem screenB592400Block03904_03936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03904 screenB592400Boundary03936 screenB592400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3904 screenB592400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03936_03968 : List CellEndpoint := [
  ⟨4206968,4449108⟩,
  ⟨4206854,4448999⟩,
  ⟨4206739,4448890⟩,
  ⟨4206624,4448781⟩,
  ⟨4206509,4448672⟩,
  ⟨4206395,4448563⟩,
  ⟨4206280,4448454⟩,
  ⟨4206165,4448345⟩,
  ⟨4206051,4448236⟩,
  ⟨4205936,4448127⟩,
  ⟨4205821,4448018⟩,
  ⟨4205707,4447909⟩,
  ⟨4205592,4447800⟩,
  ⟨4205478,4447691⟩,
  ⟨4205363,4447582⟩,
  ⟨4205249,4447474⟩,
  ⟨4205134,4447365⟩,
  ⟨4205020,4447256⟩,
  ⟨4204905,4447147⟩,
  ⟨4204791,4447039⟩,
  ⟨4204677,4446930⟩,
  ⟨4204562,4446822⟩,
  ⟨4204448,4446713⟩,
  ⟨4204334,4446604⟩,
  ⟨4204220,4446496⟩,
  ⟨4204105,4446387⟩,
  ⟨4203991,4446279⟩,
  ⟨4203877,4446170⟩,
  ⟨4203763,4446062⟩,
  ⟨4203649,4445953⟩,
  ⟨4203535,4445845⟩,
  ⟨4203421,4445737⟩
]

theorem screenB592400Block03936_03968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03936 screenB592400Boundary03968 screenB592400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3936 screenB592400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03968_04000 : List CellEndpoint := [
  ⟨4203307,4445628⟩,
  ⟨4203193,4445520⟩,
  ⟨4203079,4445412⟩,
  ⟨4202965,4445303⟩,
  ⟨4202851,4445195⟩,
  ⟨4202737,4445087⟩,
  ⟨4202623,4444979⟩,
  ⟨4202509,4444870⟩,
  ⟨4202395,4444762⟩,
  ⟨4202282,4444654⟩,
  ⟨4202168,4444546⟩,
  ⟨4202054,4444438⟩,
  ⟨4201940,4444330⟩,
  ⟨4201827,4444222⟩,
  ⟨4201713,4444114⟩,
  ⟨4201599,4444006⟩,
  ⟨4201486,4443898⟩,
  ⟨4201372,4443790⟩,
  ⟨4201259,4443682⟩,
  ⟨4201145,4443574⟩,
  ⟨4201032,4443466⟩,
  ⟨4200918,4443358⟩,
  ⟨4200805,4443251⟩,
  ⟨4200691,4443143⟩,
  ⟨4200578,4443035⟩,
  ⟨4200465,4442927⟩,
  ⟨4200351,4442820⟩,
  ⟨4200238,4442712⟩,
  ⟨4200125,4442604⟩,
  ⟨4200011,4442497⟩,
  ⟨4199898,4442389⟩,
  ⟨4199785,4442281⟩
]

theorem screenB592400Block03968_04000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03968 screenB592400Boundary04000 screenB592400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 3968 screenB592400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04000_04032 : List CellEndpoint := [
  ⟨4199672,4442174⟩,
  ⟨4199558,4442066⟩,
  ⟨4199445,4441959⟩,
  ⟨4199332,4441851⟩,
  ⟨4199219,4441744⟩,
  ⟨4199106,4441636⟩,
  ⟨4198993,4441529⟩,
  ⟨4198880,4441422⟩,
  ⟨4198767,4441314⟩,
  ⟨4198654,4441207⟩,
  ⟨4198541,4441099⟩,
  ⟨4198428,4440992⟩,
  ⟨4198315,4440885⟩,
  ⟨4198202,4440778⟩,
  ⟨4198089,4440670⟩,
  ⟨4197977,4440563⟩,
  ⟨4197864,4440456⟩,
  ⟨4197751,4440349⟩,
  ⟨4197638,4440242⟩,
  ⟨4197526,4440135⟩,
  ⟨4197413,4440028⟩,
  ⟨4197300,4439921⟩,
  ⟨4197188,4439813⟩,
  ⟨4197075,4439706⟩,
  ⟨4196962,4439600⟩,
  ⟨4196850,4439493⟩,
  ⟨4196737,4439386⟩,
  ⟨4196625,4439279⟩,
  ⟨4196512,4439172⟩,
  ⟨4196400,4439065⟩,
  ⟨4196287,4438958⟩,
  ⟨4196175,4438851⟩
]

theorem screenB592400Block04000_04032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04000 screenB592400Boundary04032 screenB592400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4000 screenB592400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04032_04064 : List CellEndpoint := [
  ⟨4196062,4438745⟩,
  ⟨4195950,4438638⟩,
  ⟨4195838,4438531⟩,
  ⟨4195725,4438424⟩,
  ⟨4195613,4438318⟩,
  ⟨4195501,4438211⟩,
  ⟨4195389,4438104⟩,
  ⟨4195276,4437998⟩,
  ⟨4195164,4437891⟩,
  ⟨4195052,4437784⟩,
  ⟨4194940,4437678⟩,
  ⟨4194828,4437571⟩,
  ⟨4194716,4437465⟩,
  ⟨4194604,4437358⟩,
  ⟨4194492,4437252⟩,
  ⟨4194380,4437146⟩,
  ⟨4194268,4437039⟩,
  ⟨4194156,4436933⟩,
  ⟨4194044,4436826⟩,
  ⟨4193932,4436720⟩,
  ⟨4193820,4436614⟩,
  ⟨4193708,4436507⟩,
  ⟨4193596,4436401⟩,
  ⟨4193484,4436295⟩,
  ⟨4193373,4436189⟩,
  ⟨4193261,4436083⟩,
  ⟨4193149,4435976⟩,
  ⟨4193037,4435870⟩,
  ⟨4192926,4435764⟩,
  ⟨4192814,4435658⟩,
  ⟨4192702,4435552⟩,
  ⟨4192591,4435446⟩
]

theorem screenB592400Block04032_04064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04032 screenB592400Boundary04064 screenB592400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4032 screenB592400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04064_04096 : List CellEndpoint := [
  ⟨4192479,4435340⟩,
  ⟨4192368,4435234⟩,
  ⟨4192256,4435128⟩,
  ⟨4192145,4435022⟩,
  ⟨4192033,4434916⟩,
  ⟨4191922,4434810⟩,
  ⟨4191810,4434704⟩,
  ⟨4191699,4434598⟩,
  ⟨4191587,4434493⟩,
  ⟨4191476,4434387⟩,
  ⟨4191365,4434281⟩,
  ⟨4191253,4434175⟩,
  ⟨4191142,4434069⟩,
  ⟨4191031,4433964⟩,
  ⟨4190919,4433858⟩,
  ⟨4190808,4433752⟩,
  ⟨4190697,4433647⟩,
  ⟨4190586,4433541⟩,
  ⟨4190475,4433436⟩,
  ⟨4190364,4433330⟩,
  ⟨4190252,4433224⟩,
  ⟨4190141,4433119⟩,
  ⟨4190030,4433013⟩,
  ⟨4189919,4432908⟩,
  ⟨4189808,4432802⟩,
  ⟨4189697,4432697⟩,
  ⟨4189586,4432592⟩,
  ⟨4189475,4432486⟩,
  ⟨4189365,4432381⟩,
  ⟨4189254,4432276⟩,
  ⟨4189143,4432170⟩,
  ⟨4189032,4432065⟩
]

theorem screenB592400Block04064_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04064 screenB592400Boundary04096 screenB592400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4064 screenB592400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows03072_03136 : List CellEndpoint := screenB592400Rows03072_03104++screenB592400Rows03104_03136
theorem screenB592400Block03072_03136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary03136 screenB592400Rows03072_03136 :=
  screenB592400Block03072_03104.append screenB592400Block03104_03136

def screenB592400Rows03136_03200 : List CellEndpoint := screenB592400Rows03136_03168++screenB592400Rows03168_03200
theorem screenB592400Block03136_03200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03136 screenB592400Boundary03200 screenB592400Rows03136_03200 :=
  screenB592400Block03136_03168.append screenB592400Block03168_03200

def screenB592400Rows03072_03200 : List CellEndpoint := screenB592400Rows03072_03136++screenB592400Rows03136_03200
theorem screenB592400Block03072_03200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary03200 screenB592400Rows03072_03200 :=
  screenB592400Block03072_03136.append screenB592400Block03136_03200

def screenB592400Rows03200_03264 : List CellEndpoint := screenB592400Rows03200_03232++screenB592400Rows03232_03264
theorem screenB592400Block03200_03264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03200 screenB592400Boundary03264 screenB592400Rows03200_03264 :=
  screenB592400Block03200_03232.append screenB592400Block03232_03264

def screenB592400Rows03264_03328 : List CellEndpoint := screenB592400Rows03264_03296++screenB592400Rows03296_03328
theorem screenB592400Block03264_03328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03264 screenB592400Boundary03328 screenB592400Rows03264_03328 :=
  screenB592400Block03264_03296.append screenB592400Block03296_03328

def screenB592400Rows03200_03328 : List CellEndpoint := screenB592400Rows03200_03264++screenB592400Rows03264_03328
theorem screenB592400Block03200_03328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03200 screenB592400Boundary03328 screenB592400Rows03200_03328 :=
  screenB592400Block03200_03264.append screenB592400Block03264_03328

def screenB592400Rows03072_03328 : List CellEndpoint := screenB592400Rows03072_03200++screenB592400Rows03200_03328
theorem screenB592400Block03072_03328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary03328 screenB592400Rows03072_03328 :=
  screenB592400Block03072_03200.append screenB592400Block03200_03328

def screenB592400Rows03328_03392 : List CellEndpoint := screenB592400Rows03328_03360++screenB592400Rows03360_03392
theorem screenB592400Block03328_03392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03328 screenB592400Boundary03392 screenB592400Rows03328_03392 :=
  screenB592400Block03328_03360.append screenB592400Block03360_03392

def screenB592400Rows03392_03456 : List CellEndpoint := screenB592400Rows03392_03424++screenB592400Rows03424_03456
theorem screenB592400Block03392_03456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03392 screenB592400Boundary03456 screenB592400Rows03392_03456 :=
  screenB592400Block03392_03424.append screenB592400Block03424_03456

def screenB592400Rows03328_03456 : List CellEndpoint := screenB592400Rows03328_03392++screenB592400Rows03392_03456
theorem screenB592400Block03328_03456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03328 screenB592400Boundary03456 screenB592400Rows03328_03456 :=
  screenB592400Block03328_03392.append screenB592400Block03392_03456

def screenB592400Rows03456_03520 : List CellEndpoint := screenB592400Rows03456_03488++screenB592400Rows03488_03520
theorem screenB592400Block03456_03520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03456 screenB592400Boundary03520 screenB592400Rows03456_03520 :=
  screenB592400Block03456_03488.append screenB592400Block03488_03520

def screenB592400Rows03520_03584 : List CellEndpoint := screenB592400Rows03520_03552++screenB592400Rows03552_03584
theorem screenB592400Block03520_03584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03520 screenB592400Boundary03584 screenB592400Rows03520_03584 :=
  screenB592400Block03520_03552.append screenB592400Block03552_03584

def screenB592400Rows03456_03584 : List CellEndpoint := screenB592400Rows03456_03520++screenB592400Rows03520_03584
theorem screenB592400Block03456_03584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03456 screenB592400Boundary03584 screenB592400Rows03456_03584 :=
  screenB592400Block03456_03520.append screenB592400Block03520_03584

def screenB592400Rows03328_03584 : List CellEndpoint := screenB592400Rows03328_03456++screenB592400Rows03456_03584
theorem screenB592400Block03328_03584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03328 screenB592400Boundary03584 screenB592400Rows03328_03584 :=
  screenB592400Block03328_03456.append screenB592400Block03456_03584

def screenB592400Rows03072_03584 : List CellEndpoint := screenB592400Rows03072_03328++screenB592400Rows03328_03584
theorem screenB592400Block03072_03584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary03584 screenB592400Rows03072_03584 :=
  screenB592400Block03072_03328.append screenB592400Block03328_03584

def screenB592400Rows03584_03648 : List CellEndpoint := screenB592400Rows03584_03616++screenB592400Rows03616_03648
theorem screenB592400Block03584_03648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03584 screenB592400Boundary03648 screenB592400Rows03584_03648 :=
  screenB592400Block03584_03616.append screenB592400Block03616_03648

def screenB592400Rows03648_03712 : List CellEndpoint := screenB592400Rows03648_03680++screenB592400Rows03680_03712
theorem screenB592400Block03648_03712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03648 screenB592400Boundary03712 screenB592400Rows03648_03712 :=
  screenB592400Block03648_03680.append screenB592400Block03680_03712

def screenB592400Rows03584_03712 : List CellEndpoint := screenB592400Rows03584_03648++screenB592400Rows03648_03712
theorem screenB592400Block03584_03712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03584 screenB592400Boundary03712 screenB592400Rows03584_03712 :=
  screenB592400Block03584_03648.append screenB592400Block03648_03712

def screenB592400Rows03712_03776 : List CellEndpoint := screenB592400Rows03712_03744++screenB592400Rows03744_03776
theorem screenB592400Block03712_03776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03712 screenB592400Boundary03776 screenB592400Rows03712_03776 :=
  screenB592400Block03712_03744.append screenB592400Block03744_03776

def screenB592400Rows03776_03840 : List CellEndpoint := screenB592400Rows03776_03808++screenB592400Rows03808_03840
theorem screenB592400Block03776_03840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03776 screenB592400Boundary03840 screenB592400Rows03776_03840 :=
  screenB592400Block03776_03808.append screenB592400Block03808_03840

def screenB592400Rows03712_03840 : List CellEndpoint := screenB592400Rows03712_03776++screenB592400Rows03776_03840
theorem screenB592400Block03712_03840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03712 screenB592400Boundary03840 screenB592400Rows03712_03840 :=
  screenB592400Block03712_03776.append screenB592400Block03776_03840

def screenB592400Rows03584_03840 : List CellEndpoint := screenB592400Rows03584_03712++screenB592400Rows03712_03840
theorem screenB592400Block03584_03840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03584 screenB592400Boundary03840 screenB592400Rows03584_03840 :=
  screenB592400Block03584_03712.append screenB592400Block03712_03840

def screenB592400Rows03840_03904 : List CellEndpoint := screenB592400Rows03840_03872++screenB592400Rows03872_03904
theorem screenB592400Block03840_03904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03840 screenB592400Boundary03904 screenB592400Rows03840_03904 :=
  screenB592400Block03840_03872.append screenB592400Block03872_03904

def screenB592400Rows03904_03968 : List CellEndpoint := screenB592400Rows03904_03936++screenB592400Rows03936_03968
theorem screenB592400Block03904_03968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03904 screenB592400Boundary03968 screenB592400Rows03904_03968 :=
  screenB592400Block03904_03936.append screenB592400Block03936_03968

def screenB592400Rows03840_03968 : List CellEndpoint := screenB592400Rows03840_03904++screenB592400Rows03904_03968
theorem screenB592400Block03840_03968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03840 screenB592400Boundary03968 screenB592400Rows03840_03968 :=
  screenB592400Block03840_03904.append screenB592400Block03904_03968

def screenB592400Rows03968_04032 : List CellEndpoint := screenB592400Rows03968_04000++screenB592400Rows04000_04032
theorem screenB592400Block03968_04032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03968 screenB592400Boundary04032 screenB592400Rows03968_04032 :=
  screenB592400Block03968_04000.append screenB592400Block04000_04032

def screenB592400Rows04032_04096 : List CellEndpoint := screenB592400Rows04032_04064++screenB592400Rows04064_04096
theorem screenB592400Block04032_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04032 screenB592400Boundary04096 screenB592400Rows04032_04096 :=
  screenB592400Block04032_04064.append screenB592400Block04064_04096

def screenB592400Rows03968_04096 : List CellEndpoint := screenB592400Rows03968_04032++screenB592400Rows04032_04096
theorem screenB592400Block03968_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03968 screenB592400Boundary04096 screenB592400Rows03968_04096 :=
  screenB592400Block03968_04032.append screenB592400Block04032_04096

def screenB592400Rows03840_04096 : List CellEndpoint := screenB592400Rows03840_03968++screenB592400Rows03968_04096
theorem screenB592400Block03840_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03840 screenB592400Boundary04096 screenB592400Rows03840_04096 :=
  screenB592400Block03840_03968.append screenB592400Block03968_04096

def screenB592400Rows03584_04096 : List CellEndpoint := screenB592400Rows03584_03840++screenB592400Rows03840_04096
theorem screenB592400Block03584_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03584 screenB592400Boundary04096 screenB592400Rows03584_04096 :=
  screenB592400Block03584_03840.append screenB592400Block03840_04096

def screenB592400Rows03072_04096 : List CellEndpoint := screenB592400Rows03072_03584++screenB592400Rows03584_04096
theorem screenB592400Block03072_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary03072 screenB592400Boundary04096 screenB592400Rows03072_04096 :=
  screenB592400Block03072_03584.append screenB592400Block03584_04096

end V8.RealModel.ScreenGrid
