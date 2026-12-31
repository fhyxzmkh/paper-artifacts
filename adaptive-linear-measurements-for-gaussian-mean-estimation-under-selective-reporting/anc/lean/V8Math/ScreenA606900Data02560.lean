import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows02560_02592 : List CellEndpoint := [
  ⟨4402778,4635567⟩,
  ⟨4402609,4635406⟩,
  ⟨4402439,4635244⟩,
  ⟨4402270,4635083⟩,
  ⟨4402101,4634921⟩,
  ⟨4401932,4634760⟩,
  ⟨4401763,4634599⟩,
  ⟨4401594,4634437⟩,
  ⟨4401425,4634276⟩,
  ⟨4401256,4634115⟩,
  ⟨4401087,4633954⟩,
  ⟨4400919,4633793⟩,
  ⟨4400750,4633632⟩,
  ⟨4400581,4633471⟩,
  ⟨4400413,4633311⟩,
  ⟨4400244,4633150⟩,
  ⟨4400076,4632989⟩,
  ⟨4399907,4632828⟩,
  ⟨4399739,4632668⟩,
  ⟨4399571,4632507⟩,
  ⟨4399403,4632347⟩,
  ⟨4399234,4632186⟩,
  ⟨4399066,4632026⟩,
  ⟨4398898,4631866⟩,
  ⟨4398730,4631706⟩,
  ⟨4398562,4631545⟩,
  ⟨4398395,4631385⟩,
  ⟨4398227,4631225⟩,
  ⟨4398059,4631065⟩,
  ⟨4397891,4630905⟩,
  ⟨4397724,4630745⟩,
  ⟨4397556,4630585⟩
]

theorem screenA606900Block02560_02592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02560 screenA606900Boundary02592 screenA606900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2560 screenA606900Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02592_02624 : List CellEndpoint := [
  ⟨4397389,4630426⟩,
  ⟨4397221,4630266⟩,
  ⟨4397054,4630106⟩,
  ⟨4396887,4629947⟩,
  ⟨4396719,4629787⟩,
  ⟨4396552,4629628⟩,
  ⟨4396385,4629468⟩,
  ⟨4396218,4629309⟩,
  ⟨4396051,4629149⟩,
  ⟨4395884,4628990⟩,
  ⟨4395717,4628831⟩,
  ⟨4395550,4628672⟩,
  ⟨4395383,4628513⟩,
  ⟨4395217,4628354⟩,
  ⟨4395050,4628195⟩,
  ⟨4394883,4628036⟩,
  ⟨4394717,4627877⟩,
  ⟨4394550,4627718⟩,
  ⟨4394384,4627559⟩,
  ⟨4394218,4627400⟩,
  ⟨4394051,4627242⟩,
  ⟨4393885,4627083⟩,
  ⟨4393719,4626925⟩,
  ⟨4393553,4626766⟩,
  ⟨4393386,4626608⟩,
  ⟨4393220,4626449⟩,
  ⟨4393054,4626291⟩,
  ⟨4392888,4626133⟩,
  ⟨4392723,4625974⟩,
  ⟨4392557,4625816⟩,
  ⟨4392391,4625658⟩,
  ⟨4392225,4625500⟩
]

theorem screenA606900Block02592_02624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02592 screenA606900Boundary02624 screenA606900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2592 screenA606900Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02624_02656 : List CellEndpoint := [
  ⟨4392060,4625342⟩,
  ⟨4391894,4625184⟩,
  ⟨4391729,4625026⟩,
  ⟨4391563,4624868⟩,
  ⟨4391398,4624711⟩,
  ⟨4391232,4624553⟩,
  ⟨4391067,4624395⟩,
  ⟨4390902,4624238⟩,
  ⟨4390737,4624080⟩,
  ⟨4390572,4623923⟩,
  ⟨4390407,4623765⟩,
  ⟨4390242,4623608⟩,
  ⟨4390077,4623450⟩,
  ⟨4389912,4623293⟩,
  ⟨4389747,4623136⟩,
  ⟨4389582,4622979⟩,
  ⟨4389417,4622822⟩,
  ⟨4389253,4622665⟩,
  ⟨4389088,4622507⟩,
  ⟨4388923,4622351⟩,
  ⟨4388759,4622194⟩,
  ⟨4388595,4622037⟩,
  ⟨4388430,4621880⟩,
  ⟨4388266,4621723⟩,
  ⟨4388102,4621567⟩,
  ⟨4387937,4621410⟩,
  ⟨4387773,4621253⟩,
  ⟨4387609,4621097⟩,
  ⟨4387445,4620940⟩,
  ⟨4387281,4620784⟩,
  ⟨4387117,4620628⟩,
  ⟨4386953,4620471⟩
]

theorem screenA606900Block02624_02656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02624 screenA606900Boundary02656 screenA606900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2624 screenA606900Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02656_02688 : List CellEndpoint := [
  ⟨4386789,4620315⟩,
  ⟨4386626,4620159⟩,
  ⟨4386462,4620003⟩,
  ⟨4386298,4619847⟩,
  ⟨4386135,4619691⟩,
  ⟨4385971,4619535⟩,
  ⟨4385808,4619379⟩,
  ⟨4385644,4619223⟩,
  ⟨4385481,4619067⟩,
  ⟨4385318,4618911⟩,
  ⟨4385154,4618755⟩,
  ⟨4384991,4618600⟩,
  ⟨4384828,4618444⟩,
  ⟨4384665,4618289⟩,
  ⟨4384502,4618133⟩,
  ⟨4384339,4617978⟩,
  ⟨4384176,4617822⟩,
  ⟨4384013,4617667⟩,
  ⟨4383850,4617512⟩,
  ⟨4383687,4617356⟩,
  ⟨4383525,4617201⟩,
  ⟨4383362,4617046⟩,
  ⟨4383199,4616891⟩,
  ⟨4383037,4616736⟩,
  ⟨4382874,4616581⟩,
  ⟨4382712,4616426⟩,
  ⟨4382550,4616271⟩,
  ⟨4382387,4616117⟩,
  ⟨4382225,4615962⟩,
  ⟨4382063,4615807⟩,
  ⟨4381901,4615652⟩,
  ⟨4381739,4615498⟩
]

theorem screenA606900Block02656_02688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02656 screenA606900Boundary02688 screenA606900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2656 screenA606900Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02688_02720 : List CellEndpoint := [
  ⟨4381577,4615343⟩,
  ⟨4381415,4615189⟩,
  ⟨4381253,4615034⟩,
  ⟨4381091,4614880⟩,
  ⟨4380929,4614726⟩,
  ⟨4380767,4614571⟩,
  ⟨4380605,4614417⟩,
  ⟨4380444,4614263⟩,
  ⟨4380282,4614109⟩,
  ⟨4380121,4613955⟩,
  ⟨4379959,4613801⟩,
  ⟨4379798,4613647⟩,
  ⟨4379636,4613493⟩,
  ⟨4379475,4613339⟩,
  ⟨4379314,4613185⟩,
  ⟨4379152,4613031⟩,
  ⟨4378991,4612878⟩,
  ⟨4378830,4612724⟩,
  ⟨4378669,4612570⟩,
  ⟨4378508,4612417⟩,
  ⟨4378347,4612263⟩,
  ⟨4378186,4612110⟩,
  ⟨4378025,4611957⟩,
  ⟨4377864,4611803⟩,
  ⟨4377704,4611650⟩,
  ⟨4377543,4611497⟩,
  ⟨4377382,4611343⟩,
  ⟨4377222,4611190⟩,
  ⟨4377061,4611037⟩,
  ⟨4376901,4610884⟩,
  ⟨4376740,4610731⟩,
  ⟨4376580,4610578⟩
]

theorem screenA606900Block02688_02720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02688 screenA606900Boundary02720 screenA606900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2688 screenA606900Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02720_02752 : List CellEndpoint := [
  ⟨4376420,4610425⟩,
  ⟨4376259,4610273⟩,
  ⟨4376099,4610120⟩,
  ⟨4375939,4609967⟩,
  ⟨4375779,4609814⟩,
  ⟨4375619,4609662⟩,
  ⟨4375459,4609509⟩,
  ⟨4375299,4609357⟩,
  ⟨4375139,4609204⟩,
  ⟨4374979,4609052⟩,
  ⟨4374819,4608900⟩,
  ⟨4374660,4608747⟩,
  ⟨4374500,4608595⟩,
  ⟨4374340,4608443⟩,
  ⟨4374181,4608291⟩,
  ⟨4374021,4608138⟩,
  ⟨4373862,4607986⟩,
  ⟨4373702,4607834⟩,
  ⟨4373543,4607682⟩,
  ⟨4373384,4607531⟩,
  ⟨4373225,4607379⟩,
  ⟨4373065,4607227⟩,
  ⟨4372906,4607075⟩,
  ⟨4372747,4606923⟩,
  ⟨4372588,4606772⟩,
  ⟨4372429,4606620⟩,
  ⟨4372270,4606469⟩,
  ⟨4372111,4606317⟩,
  ⟨4371952,4606166⟩,
  ⟨4371794,4606014⟩,
  ⟨4371635,4605863⟩,
  ⟨4371476,4605712⟩
]

theorem screenA606900Block02720_02752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02720 screenA606900Boundary02752 screenA606900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2720 screenA606900Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02752_02784 : List CellEndpoint := [
  ⟨4371318,4605560⟩,
  ⟨4371159,4605409⟩,
  ⟨4371001,4605258⟩,
  ⟨4370842,4605107⟩,
  ⟨4370684,4604956⟩,
  ⟨4370525,4604805⟩,
  ⟨4370367,4604654⟩,
  ⟨4370209,4604503⟩,
  ⟨4370051,4604352⟩,
  ⟨4369892,4604201⟩,
  ⟨4369734,4604051⟩,
  ⟨4369576,4603900⟩,
  ⟨4369418,4603749⟩,
  ⟨4369260,4603599⟩,
  ⟨4369102,4603448⟩,
  ⟨4368945,4603298⟩,
  ⟨4368787,4603147⟩,
  ⟨4368629,4602997⟩,
  ⟨4368471,4602847⟩,
  ⟨4368314,4602696⟩,
  ⟨4368156,4602546⟩,
  ⟨4367999,4602396⟩,
  ⟨4367841,4602246⟩,
  ⟨4367684,4602096⟩,
  ⟨4367526,4601946⟩,
  ⟨4367369,4601796⟩,
  ⟨4367212,4601646⟩,
  ⟨4367055,4601496⟩,
  ⟨4366897,4601346⟩,
  ⟨4366740,4601196⟩,
  ⟨4366583,4601046⟩,
  ⟨4366426,4600897⟩
]

theorem screenA606900Block02752_02784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02752 screenA606900Boundary02784 screenA606900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2752 screenA606900Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02784_02816 : List CellEndpoint := [
  ⟨4366269,4600747⟩,
  ⟨4366112,4600597⟩,
  ⟨4365955,4600448⟩,
  ⟨4365799,4600298⟩,
  ⟨4365642,4600149⟩,
  ⟨4365485,4599999⟩,
  ⟨4365329,4599850⟩,
  ⟨4365172,4599701⟩,
  ⟨4365015,4599552⟩,
  ⟨4364859,4599402⟩,
  ⟨4364702,4599253⟩,
  ⟨4364546,4599104⟩,
  ⟨4364390,4598955⟩,
  ⟨4364233,4598806⟩,
  ⟨4364077,4598657⟩,
  ⟨4363921,4598508⟩,
  ⟨4363765,4598359⟩,
  ⟨4363609,4598210⟩,
  ⟨4363453,4598062⟩,
  ⟨4363297,4597913⟩,
  ⟨4363141,4597764⟩,
  ⟨4362985,4597616⟩,
  ⟨4362829,4597467⟩,
  ⟨4362673,4597319⟩,
  ⟨4362517,4597170⟩,
  ⟨4362362,4597022⟩,
  ⟨4362206,4596873⟩,
  ⟨4362050,4596725⟩,
  ⟨4361895,4596577⟩,
  ⟨4361739,4596428⟩,
  ⟨4361584,4596280⟩,
  ⟨4361429,4596132⟩
]

theorem screenA606900Block02784_02816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02784 screenA606900Boundary02816 screenA606900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2784 screenA606900Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02816_02848 : List CellEndpoint := [
  ⟨4361273,4595984⟩,
  ⟨4361118,4595836⟩,
  ⟨4360963,4595688⟩,
  ⟨4360808,4595540⟩,
  ⟨4360652,4595392⟩,
  ⟨4360497,4595244⟩,
  ⟨4360342,4595096⟩,
  ⟨4360187,4594949⟩,
  ⟨4360032,4594801⟩,
  ⟨4359877,4594653⟩,
  ⟨4359723,4594506⟩,
  ⟨4359568,4594358⟩,
  ⟨4359413,4594211⟩,
  ⟨4359258,4594063⟩,
  ⟨4359104,4593916⟩,
  ⟨4358949,4593768⟩,
  ⟨4358795,4593621⟩,
  ⟨4358640,4593474⟩,
  ⟨4358486,4593327⟩,
  ⟨4358331,4593179⟩,
  ⟨4358177,4593032⟩,
  ⟨4358023,4592885⟩,
  ⟨4357868,4592738⟩,
  ⟨4357714,4592591⟩,
  ⟨4357560,4592444⟩,
  ⟨4357406,4592297⟩,
  ⟨4357252,4592150⟩,
  ⟨4357098,4592004⟩,
  ⟨4356944,4591857⟩,
  ⟨4356790,4591710⟩,
  ⟨4356636,4591563⟩,
  ⟨4356482,4591417⟩
]

theorem screenA606900Block02816_02848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02816 screenA606900Boundary02848 screenA606900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2816 screenA606900Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02848_02880 : List CellEndpoint := [
  ⟨4356329,4591270⟩,
  ⟨4356175,4591124⟩,
  ⟨4356021,4590977⟩,
  ⟨4355868,4590831⟩,
  ⟨4355714,4590684⟩,
  ⟨4355560,4590538⟩,
  ⟨4355407,4590392⟩,
  ⟨4355254,4590246⟩,
  ⟨4355100,4590099⟩,
  ⟨4354947,4589953⟩,
  ⟨4354794,4589807⟩,
  ⟨4354640,4589661⟩,
  ⟨4354487,4589515⟩,
  ⟨4354334,4589369⟩,
  ⟨4354181,4589223⟩,
  ⟨4354028,4589077⟩,
  ⟨4353875,4588932⟩,
  ⟨4353722,4588786⟩,
  ⟨4353569,4588640⟩,
  ⟨4353416,4588494⟩,
  ⟨4353264,4588349⟩,
  ⟨4353111,4588203⟩,
  ⟨4352958,4588058⟩,
  ⟨4352806,4587912⟩,
  ⟨4352653,4587767⟩,
  ⟨4352500,4587621⟩,
  ⟨4352348,4587476⟩,
  ⟨4352196,4587331⟩,
  ⟨4352043,4587185⟩,
  ⟨4351891,4587040⟩,
  ⟨4351738,4586895⟩,
  ⟨4351586,4586750⟩
]

theorem screenA606900Block02848_02880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02848 screenA606900Boundary02880 screenA606900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2848 screenA606900Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02880_02912 : List CellEndpoint := [
  ⟨4351434,4586605⟩,
  ⟨4351282,4586460⟩,
  ⟨4351130,4586315⟩,
  ⟨4350978,4586170⟩,
  ⟨4350826,4586025⟩,
  ⟨4350674,4585880⟩,
  ⟨4350522,4585735⟩,
  ⟨4350370,4585591⟩,
  ⟨4350218,4585446⟩,
  ⟨4350066,4585301⟩,
  ⟨4349915,4585157⟩,
  ⟨4349763,4585012⟩,
  ⟨4349611,4584868⟩,
  ⟨4349460,4584723⟩,
  ⟨4349308,4584579⟩,
  ⟨4349157,4584434⟩,
  ⟨4349005,4584290⟩,
  ⟨4348854,4584146⟩,
  ⟨4348702,4584001⟩,
  ⟨4348551,4583857⟩,
  ⟨4348400,4583713⟩,
  ⟨4348249,4583569⟩,
  ⟨4348098,4583425⟩,
  ⟨4347946,4583281⟩,
  ⟨4347795,4583137⟩,
  ⟨4347644,4582993⟩,
  ⟨4347493,4582849⟩,
  ⟨4347342,4582705⟩,
  ⟨4347192,4582561⟩,
  ⟨4347041,4582418⟩,
  ⟨4346890,4582274⟩,
  ⟨4346739,4582130⟩
]

theorem screenA606900Block02880_02912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02880 screenA606900Boundary02912 screenA606900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2880 screenA606900Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02912_02944 : List CellEndpoint := [
  ⟨4346589,4581987⟩,
  ⟨4346438,4581843⟩,
  ⟨4346287,4581700⟩,
  ⟨4346137,4581556⟩,
  ⟨4345986,4581413⟩,
  ⟨4345836,4581269⟩,
  ⟨4345685,4581126⟩,
  ⟨4345535,4580983⟩,
  ⟨4345385,4580839⟩,
  ⟨4345235,4580696⟩,
  ⟨4345084,4580553⟩,
  ⟨4344934,4580410⟩,
  ⟨4344784,4580267⟩,
  ⟨4344634,4580124⟩,
  ⟨4344484,4579981⟩,
  ⟨4344334,4579838⟩,
  ⟨4344184,4579695⟩,
  ⟨4344034,4579552⟩,
  ⟨4343884,4579409⟩,
  ⟨4343734,4579267⟩,
  ⟨4343585,4579124⟩,
  ⟨4343435,4578981⟩,
  ⟨4343285,4578839⟩,
  ⟨4343136,4578696⟩,
  ⟨4342986,4578554⟩,
  ⟨4342837,4578411⟩,
  ⟨4342687,4578269⟩,
  ⟨4342538,4578126⟩,
  ⟨4342388,4577984⟩,
  ⟨4342239,4577841⟩,
  ⟨4342090,4577699⟩,
  ⟨4341940,4577557⟩
]

theorem screenA606900Block02912_02944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02912 screenA606900Boundary02944 screenA606900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2912 screenA606900Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02944_02976 : List CellEndpoint := [
  ⟨4341791,4577415⟩,
  ⟨4341642,4577273⟩,
  ⟨4341493,4577131⟩,
  ⟨4341344,4576989⟩,
  ⟨4341195,4576847⟩,
  ⟨4341046,4576705⟩,
  ⟨4340897,4576563⟩,
  ⟨4340748,4576421⟩,
  ⟨4340599,4576279⟩,
  ⟨4340450,4576137⟩,
  ⟨4340302,4575995⟩,
  ⟨4340153,4575854⟩,
  ⟨4340004,4575712⟩,
  ⟨4339856,4575570⟩,
  ⟨4339707,4575429⟩,
  ⟨4339559,4575287⟩,
  ⟨4339410,4575146⟩,
  ⟨4339262,4575004⟩,
  ⟨4339113,4574863⟩,
  ⟨4338965,4574722⟩,
  ⟨4338817,4574580⟩,
  ⟨4338669,4574439⟩,
  ⟨4338520,4574298⟩,
  ⟨4338372,4574157⟩,
  ⟨4338224,4574016⟩,
  ⟨4338076,4573875⟩,
  ⟨4337928,4573734⟩,
  ⟨4337780,4573593⟩,
  ⟨4337632,4573452⟩,
  ⟨4337484,4573311⟩,
  ⟨4337336,4573170⟩,
  ⟨4337189,4573029⟩
]

theorem screenA606900Block02944_02976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02944 screenA606900Boundary02976 screenA606900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2944 screenA606900Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02976_03008 : List CellEndpoint := [
  ⟨4337041,4572888⟩,
  ⟨4336893,4572747⟩,
  ⟨4336746,4572607⟩,
  ⟨4336598,4572466⟩,
  ⟨4336450,4572326⟩,
  ⟨4336303,4572185⟩,
  ⟨4336155,4572044⟩,
  ⟨4336008,4571904⟩,
  ⟨4335861,4571764⟩,
  ⟨4335713,4571623⟩,
  ⟨4335566,4571483⟩,
  ⟨4335419,4571342⟩,
  ⟨4335272,4571202⟩,
  ⟨4335124,4571062⟩,
  ⟨4334977,4570922⟩,
  ⟨4334830,4570782⟩,
  ⟨4334683,4570642⟩,
  ⟨4334536,4570502⟩,
  ⟨4334389,4570362⟩,
  ⟨4334242,4570222⟩,
  ⟨4334095,4570082⟩,
  ⟨4333949,4569942⟩,
  ⟨4333802,4569802⟩,
  ⟨4333655,4569662⟩,
  ⟨4333509,4569522⟩,
  ⟨4333362,4569383⟩,
  ⟨4333215,4569243⟩,
  ⟨4333069,4569103⟩,
  ⟨4332922,4568964⟩,
  ⟨4332776,4568824⟩,
  ⟨4332629,4568685⟩,
  ⟨4332483,4568545⟩
]

theorem screenA606900Block02976_03008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02976 screenA606900Boundary03008 screenA606900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2976 screenA606900Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03008_03040 : List CellEndpoint := [
  ⟨4332337,4568406⟩,
  ⟨4332190,4568267⟩,
  ⟨4332044,4568127⟩,
  ⟨4331898,4567988⟩,
  ⟨4331752,4567849⟩,
  ⟨4331606,4567710⟩,
  ⟨4331460,4567570⟩,
  ⟨4331314,4567431⟩,
  ⟨4331168,4567292⟩,
  ⟨4331022,4567153⟩,
  ⟨4330876,4567014⟩,
  ⟨4330730,4566875⟩,
  ⟨4330584,4566736⟩,
  ⟨4330439,4566597⟩,
  ⟨4330293,4566459⟩,
  ⟨4330147,4566320⟩,
  ⟨4330002,4566181⟩,
  ⟨4329856,4566042⟩,
  ⟨4329711,4565904⟩,
  ⟨4329565,4565765⟩,
  ⟨4329420,4565627⟩,
  ⟨4329274,4565488⟩,
  ⟨4329129,4565350⟩,
  ⟨4328984,4565211⟩,
  ⟨4328838,4565073⟩,
  ⟨4328693,4564934⟩,
  ⟨4328548,4564796⟩,
  ⟨4328403,4564658⟩,
  ⟨4328258,4564520⟩,
  ⟨4328113,4564381⟩,
  ⟨4327968,4564243⟩,
  ⟨4327823,4564105⟩
]

theorem screenA606900Block03008_03040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03008 screenA606900Boundary03040 screenA606900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3008 screenA606900Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03040_03072 : List CellEndpoint := [
  ⟨4327678,4563967⟩,
  ⟨4327533,4563829⟩,
  ⟨4327388,4563691⟩,
  ⟨4327243,4563553⟩,
  ⟨4327098,4563415⟩,
  ⟨4326954,4563277⟩,
  ⟨4326809,4563140⟩,
  ⟨4326664,4563002⟩,
  ⟨4326520,4562864⟩,
  ⟨4326375,4562726⟩,
  ⟨4326231,4562589⟩,
  ⟨4326086,4562451⟩,
  ⟨4325942,4562314⟩,
  ⟨4325798,4562176⟩,
  ⟨4325653,4562039⟩,
  ⟨4325509,4561901⟩,
  ⟨4325365,4561764⟩,
  ⟨4325221,4561626⟩,
  ⟨4325077,4561489⟩,
  ⟨4324932,4561352⟩,
  ⟨4324788,4561214⟩,
  ⟨4324644,4561077⟩,
  ⟨4324500,4560940⟩,
  ⟨4324356,4560803⟩,
  ⟨4324213,4560666⟩,
  ⟨4324069,4560529⟩,
  ⟨4323925,4560392⟩,
  ⟨4323781,4560255⟩,
  ⟨4323637,4560118⟩,
  ⟨4323494,4559981⟩,
  ⟨4323350,4559844⟩,
  ⟨4323207,4559708⟩
]

theorem screenA606900Block03040_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03040 screenA606900Boundary03072 screenA606900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3040 screenA606900Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02560_02624 : List CellEndpoint := screenA606900Rows02560_02592++screenA606900Rows02592_02624
theorem screenA606900Block02560_02624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02560 screenA606900Boundary02624 screenA606900Rows02560_02624 :=
  screenA606900Block02560_02592.append screenA606900Block02592_02624

def screenA606900Rows02624_02688 : List CellEndpoint := screenA606900Rows02624_02656++screenA606900Rows02656_02688
theorem screenA606900Block02624_02688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02624 screenA606900Boundary02688 screenA606900Rows02624_02688 :=
  screenA606900Block02624_02656.append screenA606900Block02656_02688

def screenA606900Rows02560_02688 : List CellEndpoint := screenA606900Rows02560_02624++screenA606900Rows02624_02688
theorem screenA606900Block02560_02688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02560 screenA606900Boundary02688 screenA606900Rows02560_02688 :=
  screenA606900Block02560_02624.append screenA606900Block02624_02688

def screenA606900Rows02688_02752 : List CellEndpoint := screenA606900Rows02688_02720++screenA606900Rows02720_02752
theorem screenA606900Block02688_02752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02688 screenA606900Boundary02752 screenA606900Rows02688_02752 :=
  screenA606900Block02688_02720.append screenA606900Block02720_02752

def screenA606900Rows02752_02816 : List CellEndpoint := screenA606900Rows02752_02784++screenA606900Rows02784_02816
theorem screenA606900Block02752_02816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02752 screenA606900Boundary02816 screenA606900Rows02752_02816 :=
  screenA606900Block02752_02784.append screenA606900Block02784_02816

def screenA606900Rows02688_02816 : List CellEndpoint := screenA606900Rows02688_02752++screenA606900Rows02752_02816
theorem screenA606900Block02688_02816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02688 screenA606900Boundary02816 screenA606900Rows02688_02816 :=
  screenA606900Block02688_02752.append screenA606900Block02752_02816

def screenA606900Rows02560_02816 : List CellEndpoint := screenA606900Rows02560_02688++screenA606900Rows02688_02816
theorem screenA606900Block02560_02816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02560 screenA606900Boundary02816 screenA606900Rows02560_02816 :=
  screenA606900Block02560_02688.append screenA606900Block02688_02816

def screenA606900Rows02816_02880 : List CellEndpoint := screenA606900Rows02816_02848++screenA606900Rows02848_02880
theorem screenA606900Block02816_02880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02816 screenA606900Boundary02880 screenA606900Rows02816_02880 :=
  screenA606900Block02816_02848.append screenA606900Block02848_02880

def screenA606900Rows02880_02944 : List CellEndpoint := screenA606900Rows02880_02912++screenA606900Rows02912_02944
theorem screenA606900Block02880_02944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02880 screenA606900Boundary02944 screenA606900Rows02880_02944 :=
  screenA606900Block02880_02912.append screenA606900Block02912_02944

def screenA606900Rows02816_02944 : List CellEndpoint := screenA606900Rows02816_02880++screenA606900Rows02880_02944
theorem screenA606900Block02816_02944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02816 screenA606900Boundary02944 screenA606900Rows02816_02944 :=
  screenA606900Block02816_02880.append screenA606900Block02880_02944

def screenA606900Rows02944_03008 : List CellEndpoint := screenA606900Rows02944_02976++screenA606900Rows02976_03008
theorem screenA606900Block02944_03008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02944 screenA606900Boundary03008 screenA606900Rows02944_03008 :=
  screenA606900Block02944_02976.append screenA606900Block02976_03008

def screenA606900Rows03008_03072 : List CellEndpoint := screenA606900Rows03008_03040++screenA606900Rows03040_03072
theorem screenA606900Block03008_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03008 screenA606900Boundary03072 screenA606900Rows03008_03072 :=
  screenA606900Block03008_03040.append screenA606900Block03040_03072

def screenA606900Rows02944_03072 : List CellEndpoint := screenA606900Rows02944_03008++screenA606900Rows03008_03072
theorem screenA606900Block02944_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02944 screenA606900Boundary03072 screenA606900Rows02944_03072 :=
  screenA606900Block02944_03008.append screenA606900Block03008_03072

def screenA606900Rows02816_03072 : List CellEndpoint := screenA606900Rows02816_02944++screenA606900Rows02944_03072
theorem screenA606900Block02816_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02816 screenA606900Boundary03072 screenA606900Rows02816_03072 :=
  screenA606900Block02816_02944.append screenA606900Block02944_03072

def screenA606900Rows02560_03072 : List CellEndpoint := screenA606900Rows02560_02816++screenA606900Rows02816_03072
theorem screenA606900Block02560_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02560 screenA606900Boundary03072 screenA606900Rows02560_03072 :=
  screenA606900Block02560_02816.append screenA606900Block02816_03072

end V8.RealModel.ScreenGrid
