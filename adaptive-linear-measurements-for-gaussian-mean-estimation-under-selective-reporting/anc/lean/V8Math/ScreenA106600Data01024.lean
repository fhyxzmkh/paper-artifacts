import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows01024_01056 : List CellEndpoint := [
  ⟨4401101,4634210⟩,
  ⟨4400678,4633806⟩,
  ⟨4400255,4633403⟩,
  ⟨4399833,4632999⟩,
  ⟨4399411,4632596⟩,
  ⟨4398989,4632194⟩,
  ⟨4398568,4631792⟩,
  ⟨4398147,4631390⟩,
  ⟨4397726,4630989⟩,
  ⟨4397306,4630588⟩,
  ⟨4396886,4630187⟩,
  ⟨4396467,4629787⟩,
  ⟨4396048,4629387⟩,
  ⟨4395629,4628987⟩,
  ⟨4395211,4628588⟩,
  ⟨4394793,4628189⟩,
  ⟨4394375,4627790⟩,
  ⟨4393958,4627392⟩,
  ⟨4393541,4626994⟩,
  ⟨4393125,4626597⟩,
  ⟨4392709,4626200⟩,
  ⟨4392293,4625803⟩,
  ⟨4391878,4625406⟩,
  ⟨4391462,4625010⟩,
  ⟨4391048,4624615⟩,
  ⟨4390633,4624219⟩,
  ⟨4390220,4623824⟩,
  ⟨4389806,4623429⟩,
  ⟨4389393,4623035⟩,
  ⟨4388980,4622641⟩,
  ⟨4388567,4622247⟩,
  ⟨4388155,4621854⟩
]

theorem screenA106600Block01024_01056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary01056 screenA106600Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1024 screenA106600Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01056_01088 : List CellEndpoint := [
  ⟨4387743,4621461⟩,
  ⟨4387332,4621068⟩,
  ⟨4386921,4620676⟩,
  ⟨4386510,4620284⟩,
  ⟨4386099,4619892⟩,
  ⟨4385689,4619501⟩,
  ⟨4385280,4619110⟩,
  ⟨4384870,4618719⟩,
  ⟨4384461,4618329⟩,
  ⟨4384053,4617939⟩,
  ⟨4383644,4617550⟩,
  ⟨4383236,4617160⟩,
  ⟨4382829,4616771⟩,
  ⟨4382421,4616383⟩,
  ⟨4382015,4615994⟩,
  ⟨4381608,4615606⟩,
  ⟨4381202,4615219⟩,
  ⟨4380796,4614831⟩,
  ⟨4380390,4614445⟩,
  ⟨4379985,4614058⟩,
  ⟨4379580,4613672⟩,
  ⟨4379176,4613286⟩,
  ⟨4378772,4612900⟩,
  ⟨4378368,4612515⟩,
  ⟨4377964,4612130⟩,
  ⟨4377561,4611745⟩,
  ⟨4377158,4611361⟩,
  ⟨4376756,4610977⟩,
  ⟨4376354,4610593⟩,
  ⟨4375952,4610210⟩,
  ⟨4375550,4609827⟩,
  ⟨4375149,4609444⟩
]

theorem screenA106600Block01056_01088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01056 screenA106600Boundary01088 screenA106600Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1056 screenA106600Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01088_01120 : List CellEndpoint := [
  ⟨4374748,4609061⟩,
  ⟨4374348,4608679⟩,
  ⟨4373948,4608298⟩,
  ⟨4373548,4607916⟩,
  ⟨4373148,4607535⟩,
  ⟨4372749,4607154⟩,
  ⟨4372350,4606774⟩,
  ⟨4371952,4606394⟩,
  ⟨4371554,4606014⟩,
  ⟨4371156,4605634⟩,
  ⟨4370759,4605255⟩,
  ⟨4370361,4604876⟩,
  ⟨4369965,4604498⟩,
  ⟨4369568,4604119⟩,
  ⟨4369172,4603742⟩,
  ⟨4368776,4603364⟩,
  ⟨4368380,4602987⟩,
  ⟨4367985,4602610⟩,
  ⟨4367590,4602233⟩,
  ⟨4367196,4601857⟩,
  ⟨4366802,4601481⟩,
  ⟨4366408,4601105⟩,
  ⟨4366014,4600729⟩,
  ⟨4365621,4600354⟩,
  ⟨4365228,4599979⟩,
  ⟨4364835,4599605⟩,
  ⟨4364443,4599231⟩,
  ⟨4364051,4598857⟩,
  ⟨4363659,4598483⟩,
  ⟨4363268,4598110⟩,
  ⟨4362877,4597737⟩,
  ⟨4362486,4597364⟩
]

theorem screenA106600Block01088_01120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01088 screenA106600Boundary01120 screenA106600Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1088 screenA106600Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01120_01152 : List CellEndpoint := [
  ⟨4362096,4596992⟩,
  ⟨4361706,4596620⟩,
  ⟨4361316,4596248⟩,
  ⟨4360927,4595877⟩,
  ⟨4360537,4595506⟩,
  ⟨4360149,4595135⟩,
  ⟨4359760,4594764⟩,
  ⟨4359372,4594394⟩,
  ⟨4358984,4594024⟩,
  ⟨4358596,4593654⟩,
  ⟨4358209,4593285⟩,
  ⟨4357822,4592916⟩,
  ⟨4357436,4592547⟩,
  ⟨4357049,4592179⟩,
  ⟨4356663,4591811⟩,
  ⟨4356278,4591443⟩,
  ⟨4355892,4591075⟩,
  ⟨4355507,4590708⟩,
  ⟨4355122,4590341⟩,
  ⟨4354738,4589974⟩,
  ⟨4354354,4589608⟩,
  ⟨4353970,4589242⟩,
  ⟨4353586,4588876⟩,
  ⟨4353203,4588511⟩,
  ⟨4352820,4588145⟩,
  ⟨4352437,4587781⟩,
  ⟨4352055,4587416⟩,
  ⟨4351673,4587052⟩,
  ⟨4351291,4586688⟩,
  ⟨4350910,4586324⟩,
  ⟨4350529,4585960⟩,
  ⟨4350148,4585597⟩
]

theorem screenA106600Block01120_01152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01120 screenA106600Boundary01152 screenA106600Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1120 screenA106600Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01152_01184 : List CellEndpoint := [
  ⟨4349767,4585234⟩,
  ⟨4349387,4584872⟩,
  ⟨4349007,4584509⟩,
  ⟨4348627,4584147⟩,
  ⟨4348248,4583786⟩,
  ⟨4347869,4583424⟩,
  ⟨4347490,4583063⟩,
  ⟨4347112,4582702⟩,
  ⟨4346734,4582342⟩,
  ⟨4346356,4581981⟩,
  ⟨4345978,4581621⟩,
  ⟨4345601,4581262⟩,
  ⟨4345224,4580902⟩,
  ⟨4344847,4580543⟩,
  ⟨4344471,4580184⟩,
  ⟨4344095,4579826⟩,
  ⟨4343719,4579467⟩,
  ⟨4343344,4579109⟩,
  ⟨4342968,4578752⟩,
  ⟨4342593,4578394⟩,
  ⟨4342219,4578037⟩,
  ⟨4341844,4577680⟩,
  ⟨4341470,4577323⟩,
  ⟨4341097,4576967⟩,
  ⟨4340723,4576611⟩,
  ⟨4340350,4576255⟩,
  ⟨4339977,4575900⟩,
  ⟨4339604,4575544⟩,
  ⟨4339232,4575189⟩,
  ⟨4338860,4574835⟩,
  ⟨4338488,4574480⟩,
  ⟨4338117,4574126⟩
]

theorem screenA106600Block01152_01184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01152 screenA106600Boundary01184 screenA106600Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1152 screenA106600Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01184_01216 : List CellEndpoint := [
  ⟨4337745,4573772⟩,
  ⟨4337375,4573419⟩,
  ⟨4337004,4573065⟩,
  ⟨4336634,4572712⟩,
  ⟨4336264,4572359⟩,
  ⟨4335894,4572007⟩,
  ⟨4335524,4571655⟩,
  ⟨4335155,4571303⟩,
  ⟨4334786,4570951⟩,
  ⟨4334417,4570600⟩,
  ⟨4334049,4570248⟩,
  ⟨4333681,4569898⟩,
  ⟨4333313,4569547⟩,
  ⟨4332946,4569197⟩,
  ⟨4332578,4568846⟩,
  ⟨4332211,4568497⟩,
  ⟨4331845,4568147⟩,
  ⟨4331478,4567798⟩,
  ⟨4331112,4567449⟩,
  ⟨4330746,4567100⟩,
  ⟨4330381,4566752⟩,
  ⟨4330015,4566403⟩,
  ⟨4329650,4566055⟩,
  ⟨4329285,4565708⟩,
  ⟨4328921,4565360⟩,
  ⟨4328557,4565013⟩,
  ⟨4328193,4564666⟩,
  ⟨4327829,4564320⟩,
  ⟨4327466,4563973⟩,
  ⟨4327103,4563627⟩,
  ⟨4326740,4563281⟩,
  ⟨4326377,4562936⟩
]

theorem screenA106600Block01184_01216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01184 screenA106600Boundary01216 screenA106600Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1184 screenA106600Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01216_01248 : List CellEndpoint := [
  ⟨4326015,4562590⟩,
  ⟨4325653,4562245⟩,
  ⟨4325291,4561900⟩,
  ⟨4324929,4561556⟩,
  ⟨4324568,4561212⟩,
  ⟨4324207,4560867⟩,
  ⟨4323846,4560524⟩,
  ⟨4323486,4560180⟩,
  ⟨4323126,4559837⟩,
  ⟨4322766,4559494⟩,
  ⟨4322406,4559151⟩,
  ⟨4322047,4558809⟩,
  ⟨4321688,4558466⟩,
  ⟨4321329,4558124⟩,
  ⟨4320970,4557783⟩,
  ⟨4320612,4557441⟩,
  ⟨4320254,4557100⟩,
  ⟨4319896,4556759⟩,
  ⟨4319539,4556418⟩,
  ⟨4319181,4556078⟩,
  ⟨4318824,4555738⟩,
  ⟨4318467,4555398⟩,
  ⟨4318111,4555058⟩,
  ⟨4317755,4554718⟩,
  ⟨4317399,4554379⟩,
  ⟨4317043,4554040⟩,
  ⟨4316688,4553702⟩,
  ⟨4316332,4553363⟩,
  ⟨4315978,4553025⟩,
  ⟨4315623,4552687⟩,
  ⟨4315268,4552349⟩,
  ⟨4314914,4552012⟩
]

theorem screenA106600Block01216_01248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01216 screenA106600Boundary01248 screenA106600Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1216 screenA106600Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01248_01280 : List CellEndpoint := [
  ⟨4314560,4551674⟩,
  ⟨4314207,4551338⟩,
  ⟨4313853,4551001⟩,
  ⟨4313500,4550664⟩,
  ⟨4313147,4550328⟩,
  ⟨4312795,4549992⟩,
  ⟨4312442,4549656⟩,
  ⟨4312090,4549321⟩,
  ⟨4311738,4548986⟩,
  ⟨4311387,4548651⟩,
  ⟨4311035,4548316⟩,
  ⟨4310684,4547981⟩,
  ⟨4310334,4547647⟩,
  ⟨4309983,4547313⟩,
  ⟨4309633,4546979⟩,
  ⟨4309282,4546646⟩,
  ⟨4308933,4546312⟩,
  ⟨4308583,4545979⟩,
  ⟨4308234,4545646⟩,
  ⟨4307885,4545314⟩,
  ⟨4307536,4544981⟩,
  ⟨4307187,4544649⟩,
  ⟨4306839,4544317⟩,
  ⟨4306491,4543986⟩,
  ⟨4306143,4543654⟩,
  ⟨4305795,4543323⟩,
  ⟨4305448,4542992⟩,
  ⟨4305101,4542662⟩,
  ⟨4304754,4542331⟩,
  ⟨4304407,4542001⟩,
  ⟨4304061,4541671⟩,
  ⟨4303715,4541341⟩
]

theorem screenA106600Block01248_01280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01248 screenA106600Boundary01280 screenA106600Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1248 screenA106600Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01280_01312 : List CellEndpoint := [
  ⟨4303369,4541012⟩,
  ⟨4303023,4540683⟩,
  ⟨4302678,4540354⟩,
  ⟨4302333,4540025⟩,
  ⟨4301988,4539696⟩,
  ⟨4301643,4539368⟩,
  ⟨4301299,4539040⟩,
  ⟨4300955,4538712⟩,
  ⟨4300611,4538384⟩,
  ⟨4300267,4538057⟩,
  ⟨4299924,4537730⟩,
  ⟨4299580,4537403⟩,
  ⟨4299238,4537076⟩,
  ⟨4298895,4536750⟩,
  ⟨4298552,4536423⟩,
  ⟨4298210,4536097⟩,
  ⟨4297868,4535772⟩,
  ⟨4297526,4535446⟩,
  ⟨4297185,4535121⟩,
  ⟨4296843,4534796⟩,
  ⟨4296502,4534471⟩,
  ⟨4296162,4534146⟩,
  ⟨4295821,4533822⟩,
  ⟨4295481,4533498⟩,
  ⟨4295141,4533174⟩,
  ⟨4294801,4532850⟩,
  ⟨4294461,4532526⟩,
  ⟨4294122,4532203⟩,
  ⟨4293783,4531880⟩,
  ⟨4293444,4531557⟩,
  ⟨4293105,4531235⟩,
  ⟨4292766,4530912⟩
]

theorem screenA106600Block01280_01312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01280 screenA106600Boundary01312 screenA106600Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1280 screenA106600Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01312_01344 : List CellEndpoint := [
  ⟨4292428,4530590⟩,
  ⟨4292090,4530268⟩,
  ⟨4291752,4529947⟩,
  ⟨4291415,4529625⟩,
  ⟨4291078,4529304⟩,
  ⟨4290741,4528983⟩,
  ⟨4290404,4528662⟩,
  ⟨4290067,4528342⟩,
  ⟨4289731,4528021⟩,
  ⟨4289395,4527701⟩,
  ⟨4289059,4527381⟩,
  ⟨4288723,4527061⟩,
  ⟨4288388,4526742⟩,
  ⟨4288052,4526423⟩,
  ⟨4287717,4526104⟩,
  ⟨4287383,4525785⟩,
  ⟨4287048,4525466⟩,
  ⟨4286714,4525148⟩,
  ⟨4286380,4524830⟩,
  ⟨4286046,4524512⟩,
  ⟨4285712,4524194⟩,
  ⟨4285379,4523877⟩,
  ⟨4285046,4523559⟩,
  ⟨4284713,4523242⟩,
  ⟨4284380,4522925⟩,
  ⟨4284047,4522609⟩,
  ⟨4283715,4522292⟩,
  ⟨4283383,4521976⟩,
  ⟨4283051,4521660⟩,
  ⟨4282720,4521344⟩,
  ⟨4282388,4521029⟩,
  ⟨4282057,4520714⟩
]

theorem screenA106600Block01312_01344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01312 screenA106600Boundary01344 screenA106600Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1312 screenA106600Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01344_01376 : List CellEndpoint := [
  ⟨4281726,4520398⟩,
  ⟨4281396,4520084⟩,
  ⟨4281065,4519769⟩,
  ⟨4280735,4519454⟩,
  ⟨4280405,4519140⟩,
  ⟨4280075,4518826⟩,
  ⟨4279745,4518512⟩,
  ⟨4279416,4518199⟩,
  ⟨4279087,4517885⟩,
  ⟨4278758,4517572⟩,
  ⟨4278429,4517259⟩,
  ⟨4278101,4516946⟩,
  ⟨4277772,4516634⟩,
  ⟨4277444,4516321⟩,
  ⟨4277116,4516009⟩,
  ⟨4276789,4515697⟩,
  ⟨4276461,4515385⟩,
  ⟨4276134,4515074⟩,
  ⟨4275807,4514763⟩,
  ⟨4275480,4514452⟩,
  ⟨4275154,4514141⟩,
  ⟨4274828,4513830⟩,
  ⟨4274502,4513520⟩,
  ⟨4274176,4513209⟩,
  ⟨4273850,4512899⟩,
  ⟨4273524,4512589⟩,
  ⟨4273199,4512280⟩,
  ⟨4272874,4511970⟩,
  ⟨4272549,4511661⟩,
  ⟨4272225,4511352⟩,
  ⟨4271900,4511043⟩,
  ⟨4271576,4510735⟩
]

theorem screenA106600Block01344_01376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01344 screenA106600Boundary01376 screenA106600Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1344 screenA106600Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01376_01408 : List CellEndpoint := [
  ⟨4271252,4510426⟩,
  ⟨4270929,4510118⟩,
  ⟨4270605,4509810⟩,
  ⟨4270282,4509502⟩,
  ⟨4269959,4509194⟩,
  ⟨4269636,4508887⟩,
  ⟨4269313,4508580⟩,
  ⟨4268990,4508273⟩,
  ⟨4268668,4507966⟩,
  ⟨4268346,4507660⟩,
  ⟨4268024,4507353⟩,
  ⟨4267703,4507047⟩,
  ⟨4267381,4506741⟩,
  ⟨4267060,4506435⟩,
  ⟨4266739,4506130⟩,
  ⟨4266418,4505824⟩,
  ⟨4266098,4505519⟩,
  ⟨4265777,4505214⟩,
  ⟨4265457,4504909⟩,
  ⟨4265137,4504605⟩,
  ⟨4264817,4504300⟩,
  ⟨4264498,4503996⟩,
  ⟨4264178,4503692⟩,
  ⟨4263859,4503388⟩,
  ⟨4263540,4503085⟩,
  ⟨4263222,4502782⟩,
  ⟨4262903,4502478⟩,
  ⟨4262585,4502175⟩,
  ⟨4262267,4501873⟩,
  ⟨4261949,4501570⟩,
  ⟨4261631,4501268⟩,
  ⟨4261314,4500965⟩
]

theorem screenA106600Block01376_01408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01376 screenA106600Boundary01408 screenA106600Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1376 screenA106600Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01408_01440 : List CellEndpoint := [
  ⟨4260996,4500663⟩,
  ⟨4260679,4500362⟩,
  ⟨4260362,4500060⟩,
  ⟨4260046,4499759⟩,
  ⟨4259729,4499457⟩,
  ⟨4259413,4499156⟩,
  ⟨4259097,4498855⟩,
  ⟨4258781,4498555⟩,
  ⟨4258465,4498254⟩,
  ⟨4258150,4497954⟩,
  ⟨4257834,4497654⟩,
  ⟨4257519,4497354⟩,
  ⟨4257205,4497055⟩,
  ⟨4256890,4496755⟩,
  ⟨4256575,4496456⟩,
  ⟨4256261,4496157⟩,
  ⟨4255947,4495858⟩,
  ⟨4255633,4495559⟩,
  ⟨4255319,4495261⟩,
  ⟨4255006,4494962⟩,
  ⟨4254693,4494664⟩,
  ⟨4254380,4494366⟩,
  ⟨4254067,4494068⟩,
  ⟨4253754,4493771⟩,
  ⟨4253442,4493473⟩,
  ⟨4253129,4493176⟩,
  ⟨4252817,4492879⟩,
  ⟨4252505,4492582⟩,
  ⟨4252194,4492286⟩,
  ⟨4251882,4491989⟩,
  ⟨4251571,4491693⟩,
  ⟨4251260,4491397⟩
]

theorem screenA106600Block01408_01440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01408 screenA106600Boundary01440 screenA106600Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1408 screenA106600Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01440_01472 : List CellEndpoint := [
  ⟨4250949,4491101⟩,
  ⟨4250638,4490806⟩,
  ⟨4250328,4490510⟩,
  ⟨4250017,4490215⟩,
  ⟨4249707,4489920⟩,
  ⟨4249397,4489625⟩,
  ⟨4249087,4489330⟩,
  ⟨4248778,4489035⟩,
  ⟨4248468,4488741⟩,
  ⟨4248159,4488447⟩,
  ⟨4247850,4488153⟩,
  ⟨4247542,4487859⟩,
  ⟨4247233,4487565⟩,
  ⟨4246925,4487272⟩,
  ⟨4246616,4486979⟩,
  ⟨4246308,4486686⟩,
  ⟨4246000,4486393⟩,
  ⟨4245693,4486100⟩,
  ⟨4245385,4485807⟩,
  ⟨4245078,4485515⟩,
  ⟨4244771,4485223⟩,
  ⟨4244464,4484931⟩,
  ⟨4244158,4484639⟩,
  ⟨4243851,4484347⟩,
  ⟨4243545,4484056⟩,
  ⟨4243239,4483765⟩,
  ⟨4242933,4483474⟩,
  ⟨4242627,4483183⟩,
  ⟨4242321,4482892⟩,
  ⟨4242016,4482602⟩,
  ⟨4241711,4482311⟩,
  ⟨4241406,4482021⟩
]

theorem screenA106600Block01440_01472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01440 screenA106600Boundary01472 screenA106600Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1440 screenA106600Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01472_01504 : List CellEndpoint := [
  ⟨4241101,4481731⟩,
  ⟨4240796,4481441⟩,
  ⟨4240492,4481152⟩,
  ⟨4240188,4480862⟩,
  ⟨4239884,4480573⟩,
  ⟨4239580,4480284⟩,
  ⟨4239276,4479995⟩,
  ⟨4238973,4479706⟩,
  ⟨4238669,4479418⟩,
  ⟨4238366,4479129⟩,
  ⟨4238063,4478841⟩,
  ⟨4237760,4478553⟩,
  ⟨4237458,4478265⟩,
  ⟨4237156,4477977⟩,
  ⟨4236853,4477690⟩,
  ⟨4236551,4477403⟩,
  ⟨4236249,4477115⟩,
  ⟨4235948,4476829⟩,
  ⟨4235646,4476542⟩,
  ⟨4235345,4476255⟩,
  ⟨4235044,4475969⟩,
  ⟨4234743,4475682⟩,
  ⟨4234442,4475396⟩,
  ⟨4234142,4475110⟩,
  ⟨4233841,4474825⟩,
  ⟨4233541,4474539⟩,
  ⟨4233241,4474254⟩,
  ⟨4232941,4473968⟩,
  ⟨4232642,4473683⟩,
  ⟨4232342,4473399⟩,
  ⟨4232043,4473114⟩,
  ⟨4231744,4472829⟩
]

theorem screenA106600Block01472_01504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01472 screenA106600Boundary01504 screenA106600Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1472 screenA106600Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01504_01536 : List CellEndpoint := [
  ⟨4231445,4472545⟩,
  ⟨4231146,4472261⟩,
  ⟨4230847,4471977⟩,
  ⟨4230549,4471693⟩,
  ⟨4230251,4471409⟩,
  ⟨4229953,4471126⟩,
  ⟨4229655,4470842⟩,
  ⟨4229357,4470559⟩,
  ⟨4229060,4470276⟩,
  ⟨4228762,4469994⟩,
  ⟨4228465,4469711⟩,
  ⟨4228168,4469428⟩,
  ⟨4227871,4469146⟩,
  ⟨4227575,4468864⟩,
  ⟨4227278,4468582⟩,
  ⟨4226982,4468300⟩,
  ⟨4226686,4468019⟩,
  ⟨4226390,4467737⟩,
  ⟨4226094,4467456⟩,
  ⟨4225799,4467175⟩,
  ⟨4225503,4466894⟩,
  ⟨4225208,4466613⟩,
  ⟨4224913,4466332⟩,
  ⟨4224618,4466052⟩,
  ⟨4224323,4465772⟩,
  ⟨4224029,4465492⟩,
  ⟨4223735,4465212⟩,
  ⟨4223440,4464932⟩,
  ⟨4223146,4464652⟩,
  ⟨4222853,4464373⟩,
  ⟨4222559,4464094⟩,
  ⟨4222265,4463814⟩
]

theorem screenA106600Block01504_01536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01504 screenA106600Boundary01536 screenA106600Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 1504 screenA106600Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows01024_01088 : List CellEndpoint := screenA106600Rows01024_01056++screenA106600Rows01056_01088
theorem screenA106600Block01024_01088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary01088 screenA106600Rows01024_01088 :=
  screenA106600Block01024_01056.append screenA106600Block01056_01088

def screenA106600Rows01088_01152 : List CellEndpoint := screenA106600Rows01088_01120++screenA106600Rows01120_01152
theorem screenA106600Block01088_01152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01088 screenA106600Boundary01152 screenA106600Rows01088_01152 :=
  screenA106600Block01088_01120.append screenA106600Block01120_01152

def screenA106600Rows01024_01152 : List CellEndpoint := screenA106600Rows01024_01088++screenA106600Rows01088_01152
theorem screenA106600Block01024_01152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary01152 screenA106600Rows01024_01152 :=
  screenA106600Block01024_01088.append screenA106600Block01088_01152

def screenA106600Rows01152_01216 : List CellEndpoint := screenA106600Rows01152_01184++screenA106600Rows01184_01216
theorem screenA106600Block01152_01216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01152 screenA106600Boundary01216 screenA106600Rows01152_01216 :=
  screenA106600Block01152_01184.append screenA106600Block01184_01216

def screenA106600Rows01216_01280 : List CellEndpoint := screenA106600Rows01216_01248++screenA106600Rows01248_01280
theorem screenA106600Block01216_01280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01216 screenA106600Boundary01280 screenA106600Rows01216_01280 :=
  screenA106600Block01216_01248.append screenA106600Block01248_01280

def screenA106600Rows01152_01280 : List CellEndpoint := screenA106600Rows01152_01216++screenA106600Rows01216_01280
theorem screenA106600Block01152_01280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01152 screenA106600Boundary01280 screenA106600Rows01152_01280 :=
  screenA106600Block01152_01216.append screenA106600Block01216_01280

def screenA106600Rows01024_01280 : List CellEndpoint := screenA106600Rows01024_01152++screenA106600Rows01152_01280
theorem screenA106600Block01024_01280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary01280 screenA106600Rows01024_01280 :=
  screenA106600Block01024_01152.append screenA106600Block01152_01280

def screenA106600Rows01280_01344 : List CellEndpoint := screenA106600Rows01280_01312++screenA106600Rows01312_01344
theorem screenA106600Block01280_01344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01280 screenA106600Boundary01344 screenA106600Rows01280_01344 :=
  screenA106600Block01280_01312.append screenA106600Block01312_01344

def screenA106600Rows01344_01408 : List CellEndpoint := screenA106600Rows01344_01376++screenA106600Rows01376_01408
theorem screenA106600Block01344_01408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01344 screenA106600Boundary01408 screenA106600Rows01344_01408 :=
  screenA106600Block01344_01376.append screenA106600Block01376_01408

def screenA106600Rows01280_01408 : List CellEndpoint := screenA106600Rows01280_01344++screenA106600Rows01344_01408
theorem screenA106600Block01280_01408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01280 screenA106600Boundary01408 screenA106600Rows01280_01408 :=
  screenA106600Block01280_01344.append screenA106600Block01344_01408

def screenA106600Rows01408_01472 : List CellEndpoint := screenA106600Rows01408_01440++screenA106600Rows01440_01472
theorem screenA106600Block01408_01472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01408 screenA106600Boundary01472 screenA106600Rows01408_01472 :=
  screenA106600Block01408_01440.append screenA106600Block01440_01472

def screenA106600Rows01472_01536 : List CellEndpoint := screenA106600Rows01472_01504++screenA106600Rows01504_01536
theorem screenA106600Block01472_01536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01472 screenA106600Boundary01536 screenA106600Rows01472_01536 :=
  screenA106600Block01472_01504.append screenA106600Block01504_01536

def screenA106600Rows01408_01536 : List CellEndpoint := screenA106600Rows01408_01472++screenA106600Rows01472_01536
theorem screenA106600Block01408_01536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01408 screenA106600Boundary01536 screenA106600Rows01408_01536 :=
  screenA106600Block01408_01472.append screenA106600Block01472_01536

def screenA106600Rows01280_01536 : List CellEndpoint := screenA106600Rows01280_01408++screenA106600Rows01408_01536
theorem screenA106600Block01280_01536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01280 screenA106600Boundary01536 screenA106600Rows01280_01536 :=
  screenA106600Block01280_01408.append screenA106600Block01408_01536

def screenA106600Rows01024_01536 : List CellEndpoint := screenA106600Rows01024_01280++screenA106600Rows01280_01536
theorem screenA106600Block01024_01536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary01536 screenA106600Rows01024_01536 :=
  screenA106600Block01024_01280.append screenA106600Block01280_01536

end V8.RealModel.ScreenGrid
