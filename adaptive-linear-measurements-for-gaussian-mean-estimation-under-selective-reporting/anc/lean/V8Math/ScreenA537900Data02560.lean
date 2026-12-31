import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows02560_02592 : List CellEndpoint := [
  ⟨4376286,4610308⟩,
  ⟨4376116,4610145⟩,
  ⟨4375946,4609983⟩,
  ⟨4375776,4609821⟩,
  ⟨4375605,4609659⟩,
  ⟨4375435,4609496⟩,
  ⟨4375265,4609334⟩,
  ⟨4375096,4609172⟩,
  ⟨4374926,4609010⟩,
  ⟨4374756,4608848⟩,
  ⟨4374586,4608687⟩,
  ⟨4374416,4608525⟩,
  ⟨4374247,4608363⟩,
  ⟨4374077,4608201⟩,
  ⟨4373908,4608040⟩,
  ⟨4373738,4607878⟩,
  ⟨4373569,4607717⟩,
  ⟨4373400,4607555⟩,
  ⟨4373230,4607394⟩,
  ⟨4373061,4607232⟩,
  ⟨4372892,4607071⟩,
  ⟨4372723,4606910⟩,
  ⟨4372554,4606749⟩,
  ⟨4372385,4606588⟩,
  ⟨4372216,4606427⟩,
  ⟨4372047,4606266⟩,
  ⟨4371879,4606105⟩,
  ⟨4371710,4605944⟩,
  ⟨4371541,4605783⟩,
  ⟨4371373,4605622⟩,
  ⟨4371204,4605462⟩,
  ⟨4371036,4605301⟩
]

theorem screenA537900Block02560_02592 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02560 screenA537900Boundary02592 screenA537900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2560 screenA537900Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02592_02624 : List CellEndpoint := [
  ⟨4370867,4605140⟩,
  ⟨4370699,4604980⟩,
  ⟨4370530,4604819⟩,
  ⟨4370362,4604659⟩,
  ⟨4370194,4604498⟩,
  ⟨4370026,4604338⟩,
  ⟨4369858,4604178⟩,
  ⟨4369690,4604018⟩,
  ⟨4369522,4603858⟩,
  ⟨4369354,4603697⟩,
  ⟨4369186,4603537⟩,
  ⟨4369018,4603377⟩,
  ⟨4368851,4603218⟩,
  ⟨4368683,4603058⟩,
  ⟨4368515,4602898⟩,
  ⟨4368348,4602738⟩,
  ⟨4368180,4602578⟩,
  ⟨4368013,4602419⟩,
  ⟨4367845,4602259⟩,
  ⟨4367678,4602100⟩,
  ⟨4367511,4601940⟩,
  ⟨4367344,4601781⟩,
  ⟨4367177,4601621⟩,
  ⟨4367010,4601462⟩,
  ⟨4366842,4601303⟩,
  ⟨4366676,4601144⟩,
  ⟨4366509,4600985⟩,
  ⟨4366342,4600826⟩,
  ⟨4366175,4600666⟩,
  ⟨4366008,4600508⟩,
  ⟨4365842,4600349⟩,
  ⟨4365675,4600190⟩
]

theorem screenA537900Block02592_02624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02592 screenA537900Boundary02624 screenA537900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2592 screenA537900Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02624_02656 : List CellEndpoint := [
  ⟨4365508,4600031⟩,
  ⟨4365342,4599872⟩,
  ⟨4365175,4599714⟩,
  ⟨4365009,4599555⟩,
  ⟨4364843,4599396⟩,
  ⟨4364676,4599238⟩,
  ⟨4364510,4599079⟩,
  ⟨4364344,4598921⟩,
  ⟨4364178,4598763⟩,
  ⟨4364012,4598604⟩,
  ⟨4363846,4598446⟩,
  ⟨4363680,4598288⟩,
  ⟨4363514,4598130⟩,
  ⟨4363348,4597972⟩,
  ⟨4363183,4597814⟩,
  ⟨4363017,4597656⟩,
  ⟨4362851,4597498⟩,
  ⟨4362686,4597340⟩,
  ⟨4362520,4597182⟩,
  ⟨4362355,4597024⟩,
  ⟨4362189,4596867⟩,
  ⟨4362024,4596709⟩,
  ⟨4361859,4596551⟩,
  ⟨4361693,4596394⟩,
  ⟨4361528,4596236⟩,
  ⟨4361363,4596079⟩,
  ⟨4361198,4595921⟩,
  ⟨4361033,4595764⟩,
  ⟨4360868,4595607⟩,
  ⟨4360703,4595450⟩,
  ⟨4360538,4595293⟩,
  ⟨4360373,4595135⟩
]

theorem screenA537900Block02624_02656 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02624 screenA537900Boundary02656 screenA537900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2624 screenA537900Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02656_02688 : List CellEndpoint := [
  ⟨4360209,4594978⟩,
  ⟨4360044,4594821⟩,
  ⟨4359879,4594664⟩,
  ⟨4359715,4594508⟩,
  ⟨4359550,4594351⟩,
  ⟨4359386,4594194⟩,
  ⟨4359221,4594037⟩,
  ⟨4359057,4593881⟩,
  ⟨4358893,4593724⟩,
  ⟨4358729,4593567⟩,
  ⟨4358564,4593411⟩,
  ⟨4358400,4593254⟩,
  ⟨4358236,4593098⟩,
  ⟨4358072,4592942⟩,
  ⟨4357908,4592785⟩,
  ⟨4357744,4592629⟩,
  ⟨4357581,4592473⟩,
  ⟨4357417,4592317⟩,
  ⟨4357253,4592161⟩,
  ⟨4357089,4592005⟩,
  ⟨4356926,4591849⟩,
  ⟨4356762,4591693⟩,
  ⟨4356599,4591537⟩,
  ⟨4356435,4591381⟩,
  ⟨4356272,4591225⟩,
  ⟨4356109,4591070⟩,
  ⟨4355945,4590914⟩,
  ⟨4355782,4590758⟩,
  ⟨4355619,4590603⟩,
  ⟨4355456,4590447⟩,
  ⟨4355293,4590292⟩,
  ⟨4355130,4590137⟩
]

theorem screenA537900Block02656_02688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02656 screenA537900Boundary02688 screenA537900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2656 screenA537900Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02688_02720 : List CellEndpoint := [
  ⟨4354967,4589981⟩,
  ⟨4354804,4589826⟩,
  ⟨4354641,4589671⟩,
  ⟨4354478,4589516⟩,
  ⟨4354315,4589360⟩,
  ⟨4354153,4589205⟩,
  ⟨4353990,4589050⟩,
  ⟨4353828,4588895⟩,
  ⟨4353665,4588741⟩,
  ⟨4353503,4588586⟩,
  ⟨4353340,4588431⟩,
  ⟨4353178,4588276⟩,
  ⟨4353016,4588121⟩,
  ⟨4352853,4587967⟩,
  ⟨4352691,4587812⟩,
  ⟨4352529,4587658⟩,
  ⟨4352367,4587503⟩,
  ⟨4352205,4587349⟩,
  ⟨4352043,4587194⟩,
  ⟨4351881,4587040⟩,
  ⟨4351719,4586886⟩,
  ⟨4351557,4586731⟩,
  ⟨4351396,4586577⟩,
  ⟨4351234,4586423⟩,
  ⟨4351072,4586269⟩,
  ⟨4350911,4586115⟩,
  ⟨4350749,4585961⟩,
  ⟨4350588,4585807⟩,
  ⟨4350426,4585653⟩,
  ⟨4350265,4585500⟩,
  ⟨4350103,4585346⟩,
  ⟨4349942,4585192⟩
]

theorem screenA537900Block02688_02720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02688 screenA537900Boundary02720 screenA537900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2688 screenA537900Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02720_02752 : List CellEndpoint := [
  ⟨4349781,4585038⟩,
  ⟨4349620,4584885⟩,
  ⟨4349459,4584731⟩,
  ⟨4349298,4584578⟩,
  ⟨4349137,4584424⟩,
  ⟨4348976,4584271⟩,
  ⟨4348815,4584118⟩,
  ⟨4348654,4583964⟩,
  ⟨4348493,4583811⟩,
  ⟨4348332,4583658⟩,
  ⟨4348172,4583505⟩,
  ⟨4348011,4583352⟩,
  ⟨4347851,4583199⟩,
  ⟨4347690,4583046⟩,
  ⟨4347530,4582893⟩,
  ⟨4347369,4582740⟩,
  ⟨4347209,4582587⟩,
  ⟨4347049,4582434⟩,
  ⟨4346888,4582281⟩,
  ⟨4346728,4582129⟩,
  ⟨4346568,4581976⟩,
  ⟨4346408,4581824⟩,
  ⟨4346248,4581671⟩,
  ⟨4346088,4581519⟩,
  ⟨4345928,4581366⟩,
  ⟨4345768,4581214⟩,
  ⟨4345608,4581061⟩,
  ⟨4345448,4580909⟩,
  ⟨4345289,4580757⟩,
  ⟨4345129,4580605⟩,
  ⟨4344969,4580453⟩,
  ⟨4344810,4580301⟩
]

theorem screenA537900Block02720_02752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02720 screenA537900Boundary02752 screenA537900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2720 screenA537900Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02752_02784 : List CellEndpoint := [
  ⟨4344650,4580149⟩,
  ⟨4344491,4579997⟩,
  ⟨4344331,4579845⟩,
  ⟨4344172,4579693⟩,
  ⟨4344013,4579541⟩,
  ⟨4343854,4579389⟩,
  ⟨4343694,4579237⟩,
  ⟨4343535,4579086⟩,
  ⟨4343376,4578934⟩,
  ⟨4343217,4578783⟩,
  ⟨4343058,4578631⟩,
  ⟨4342899,4578480⟩,
  ⟨4342740,4578328⟩,
  ⟨4342581,4578177⟩,
  ⟨4342423,4578026⟩,
  ⟨4342264,4577874⟩,
  ⟨4342105,4577723⟩,
  ⟨4341947,4577572⟩,
  ⟨4341788,4577421⟩,
  ⟨4341630,4577270⟩,
  ⟨4341471,4577119⟩,
  ⟨4341313,4576968⟩,
  ⟨4341154,4576817⟩,
  ⟨4340996,4576666⟩,
  ⟨4340838,4576515⟩,
  ⟨4340680,4576364⟩,
  ⟨4340521,4576214⟩,
  ⟨4340363,4576063⟩,
  ⟨4340205,4575912⟩,
  ⟨4340047,4575762⟩,
  ⟨4339889,4575611⟩,
  ⟨4339731,4575461⟩
]

theorem screenA537900Block02752_02784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02752 screenA537900Boundary02784 screenA537900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2752 screenA537900Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02784_02816 : List CellEndpoint := [
  ⟨4339574,4575310⟩,
  ⟨4339416,4575160⟩,
  ⟨4339258,4575010⟩,
  ⟨4339100,4574859⟩,
  ⟨4338943,4574709⟩,
  ⟨4338785,4574559⟩,
  ⟨4338628,4574409⟩,
  ⟨4338470,4574259⟩,
  ⟨4338313,4574109⟩,
  ⟨4338155,4573959⟩,
  ⟨4337998,4573809⟩,
  ⟨4337841,4573659⟩,
  ⟨4337683,4573509⟩,
  ⟨4337526,4573359⟩,
  ⟨4337369,4573210⟩,
  ⟨4337212,4573060⟩,
  ⟨4337055,4572910⟩,
  ⟨4336898,4572761⟩,
  ⟨4336741,4572611⟩,
  ⟨4336584,4572462⟩,
  ⟨4336427,4572312⟩,
  ⟨4336271,4572163⟩,
  ⟨4336114,4572014⟩,
  ⟨4335957,4571864⟩,
  ⟨4335801,4571715⟩,
  ⟨4335644,4571566⟩,
  ⟨4335487,4571417⟩,
  ⟨4335331,4571268⟩,
  ⟨4335175,4571119⟩,
  ⟨4335018,4570970⟩,
  ⟨4334862,4570821⟩,
  ⟨4334706,4570672⟩
]

theorem screenA537900Block02784_02816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02784 screenA537900Boundary02816 screenA537900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2784 screenA537900Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02816_02848 : List CellEndpoint := [
  ⟨4334549,4570523⟩,
  ⟨4334393,4570374⟩,
  ⟨4334237,4570225⟩,
  ⟨4334081,4570077⟩,
  ⟨4333925,4569928⟩,
  ⟨4333769,4569779⟩,
  ⟨4333613,4569631⟩,
  ⟨4333457,4569482⟩,
  ⟨4333301,4569334⟩,
  ⟨4333146,4569185⟩,
  ⟨4332990,4569037⟩,
  ⟨4332834,4568889⟩,
  ⟨4332679,4568740⟩,
  ⟨4332523,4568592⟩,
  ⟨4332368,4568444⟩,
  ⟨4332212,4568296⟩,
  ⟨4332057,4568148⟩,
  ⟨4331901,4568000⟩,
  ⟨4331746,4567852⟩,
  ⟨4331591,4567704⟩,
  ⟨4331436,4567556⟩,
  ⟨4331280,4567408⟩,
  ⟨4331125,4567260⟩,
  ⟨4330970,4567113⟩,
  ⟨4330815,4566965⟩,
  ⟨4330660,4566817⟩,
  ⟨4330505,4566670⟩,
  ⟨4330350,4566522⟩,
  ⟨4330196,4566375⟩,
  ⟨4330041,4566227⟩,
  ⟨4329886,4566080⟩,
  ⟨4329731,4565932⟩
]

theorem screenA537900Block02816_02848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02816 screenA537900Boundary02848 screenA537900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2816 screenA537900Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02848_02880 : List CellEndpoint := [
  ⟨4329577,4565785⟩,
  ⟨4329422,4565638⟩,
  ⟨4329268,4565491⟩,
  ⟨4329113,4565343⟩,
  ⟨4328959,4565196⟩,
  ⟨4328804,4565049⟩,
  ⟨4328650,4564902⟩,
  ⟨4328496,4564755⟩,
  ⟨4328342,4564608⟩,
  ⟨4328187,4564461⟩,
  ⟨4328033,4564314⟩,
  ⟨4327879,4564168⟩,
  ⟨4327725,4564021⟩,
  ⟨4327571,4563874⟩,
  ⟨4327417,4563728⟩,
  ⟨4327263,4563581⟩,
  ⟨4327109,4563434⟩,
  ⟨4326956,4563288⟩,
  ⟨4326802,4563141⟩,
  ⟨4326648,4562995⟩,
  ⟨4326495,4562849⟩,
  ⟨4326341,4562702⟩,
  ⟨4326187,4562556⟩,
  ⟨4326034,4562410⟩,
  ⟨4325880,4562264⟩,
  ⟨4325727,4562117⟩,
  ⟨4325574,4561971⟩,
  ⟨4325420,4561825⟩,
  ⟨4325267,4561679⟩,
  ⟨4325114,4561533⟩,
  ⟨4324961,4561387⟩,
  ⟨4324808,4561241⟩
]

theorem screenA537900Block02848_02880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02848 screenA537900Boundary02880 screenA537900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2848 screenA537900Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02880_02912 : List CellEndpoint := [
  ⟨4324655,4561096⟩,
  ⟨4324502,4560950⟩,
  ⟨4324349,4560804⟩,
  ⟨4324196,4560658⟩,
  ⟨4324043,4560513⟩,
  ⟨4323890,4560367⟩,
  ⟨4323737,4560222⟩,
  ⟨4323584,4560076⟩,
  ⟨4323432,4559931⟩,
  ⟨4323279,4559785⟩,
  ⟨4323127,4559640⟩,
  ⟨4322974,4559495⟩,
  ⟨4322822,4559349⟩,
  ⟨4322669,4559204⟩,
  ⟨4322517,4559059⟩,
  ⟨4322364,4558914⟩,
  ⟨4322212,4558769⟩,
  ⟨4322060,4558624⟩,
  ⟨4321908,4558479⟩,
  ⟨4321755,4558334⟩,
  ⟨4321603,4558189⟩,
  ⟨4321451,4558044⟩,
  ⟨4321299,4557899⟩,
  ⟨4321147,4557754⟩,
  ⟨4320995,4557610⟩,
  ⟨4320843,4557465⟩,
  ⟨4320692,4557320⟩,
  ⟨4320540,4557176⟩,
  ⟨4320388,4557031⟩,
  ⟨4320236,4556887⟩,
  ⟨4320085,4556742⟩,
  ⟨4319933,4556598⟩
]

theorem screenA537900Block02880_02912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02880 screenA537900Boundary02912 screenA537900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2880 screenA537900Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02912_02944 : List CellEndpoint := [
  ⟨4319782,4556454⟩,
  ⟨4319630,4556309⟩,
  ⟨4319479,4556165⟩,
  ⟨4319327,4556021⟩,
  ⟨4319176,4555877⟩,
  ⟨4319025,4555733⟩,
  ⟨4318873,4555588⟩,
  ⟨4318722,4555444⟩,
  ⟨4318571,4555300⟩,
  ⟨4318420,4555157⟩,
  ⟨4318269,4555013⟩,
  ⟨4318118,4554869⟩,
  ⟨4317967,4554725⟩,
  ⟨4317816,4554581⟩,
  ⟨4317665,4554437⟩,
  ⟨4317514,4554294⟩,
  ⟨4317363,4554150⟩,
  ⟨4317213,4554007⟩,
  ⟨4317062,4553863⟩,
  ⟨4316911,4553720⟩,
  ⟨4316761,4553576⟩,
  ⟨4316610,4553433⟩,
  ⟨4316460,4553289⟩,
  ⟨4316309,4553146⟩,
  ⟨4316159,4553003⟩,
  ⟨4316008,4552859⟩,
  ⟨4315858,4552716⟩,
  ⟨4315708,4552573⟩,
  ⟨4315558,4552430⟩,
  ⟨4315407,4552287⟩,
  ⟨4315257,4552144⟩,
  ⟨4315107,4552001⟩
]

theorem screenA537900Block02912_02944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02912 screenA537900Boundary02944 screenA537900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2912 screenA537900Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02944_02976 : List CellEndpoint := [
  ⟨4314957,4551858⟩,
  ⟨4314807,4551715⟩,
  ⟨4314657,4551572⟩,
  ⟨4314507,4551430⟩,
  ⟨4314357,4551287⟩,
  ⟨4314208,4551144⟩,
  ⟨4314058,4551002⟩,
  ⟨4313908,4550859⟩,
  ⟨4313758,4550716⟩,
  ⟨4313609,4550574⟩,
  ⟨4313459,4550431⟩,
  ⟨4313310,4550289⟩,
  ⟨4313160,4550147⟩,
  ⟨4313011,4550004⟩,
  ⟨4312861,4549862⟩,
  ⟨4312712,4549720⟩,
  ⟨4312563,4549577⟩,
  ⟨4312413,4549435⟩,
  ⟨4312264,4549293⟩,
  ⟨4312115,4549151⟩,
  ⟨4311966,4549009⟩,
  ⟨4311817,4548867⟩,
  ⟨4311668,4548725⟩,
  ⟨4311519,4548583⟩,
  ⟨4311370,4548441⟩,
  ⟨4311221,4548300⟩,
  ⟨4311072,4548158⟩,
  ⟨4310923,4548016⟩,
  ⟨4310774,4547874⟩,
  ⟨4310626,4547733⟩,
  ⟨4310477,4547591⟩,
  ⟨4310328,4547450⟩
]

theorem screenA537900Block02944_02976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02944 screenA537900Boundary02976 screenA537900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2944 screenA537900Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02976_03008 : List CellEndpoint := [
  ⟨4310180,4547308⟩,
  ⟨4310031,4547167⟩,
  ⟨4309883,4547025⟩,
  ⟨4309734,4546884⟩,
  ⟨4309586,4546742⟩,
  ⟨4309438,4546601⟩,
  ⟨4309289,4546460⟩,
  ⟨4309141,4546319⟩,
  ⟨4308993,4546178⟩,
  ⟨4308845,4546036⟩,
  ⟨4308696,4545895⟩,
  ⟨4308548,4545754⟩,
  ⟨4308400,4545613⟩,
  ⟨4308252,4545472⟩,
  ⟨4308104,4545331⟩,
  ⟨4307956,4545191⟩,
  ⟨4307809,4545050⟩,
  ⟨4307661,4544909⟩,
  ⟨4307513,4544768⟩,
  ⟨4307365,4544628⟩,
  ⟨4307218,4544487⟩,
  ⟨4307070,4544346⟩,
  ⟨4306922,4544206⟩,
  ⟨4306775,4544065⟩,
  ⟨4306627,4543925⟩,
  ⟨4306480,4543784⟩,
  ⟨4306332,4543644⟩,
  ⟨4306185,4543504⟩,
  ⟨4306038,4543363⟩,
  ⟨4305890,4543223⟩,
  ⟨4305743,4543083⟩,
  ⟨4305596,4542943⟩
]

theorem screenA537900Block02976_03008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02976 screenA537900Boundary03008 screenA537900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2976 screenA537900Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03008_03040 : List CellEndpoint := [
  ⟨4305449,4542803⟩,
  ⟨4305302,4542662⟩,
  ⟨4305155,4542522⟩,
  ⟨4305008,4542382⟩,
  ⟨4304861,4542242⟩,
  ⟨4304714,4542103⟩,
  ⟨4304567,4541963⟩,
  ⟨4304420,4541823⟩,
  ⟨4304273,4541683⟩,
  ⟨4304126,4541543⟩,
  ⟨4303980,4541404⟩,
  ⟨4303833,4541264⟩,
  ⟨4303686,4541124⟩,
  ⟨4303540,4540985⟩,
  ⟨4303393,4540845⟩,
  ⟨4303247,4540706⟩,
  ⟨4303100,4540566⟩,
  ⟨4302954,4540427⟩,
  ⟨4302808,4540287⟩,
  ⟨4302661,4540148⟩,
  ⟨4302515,4540009⟩,
  ⟨4302369,4539870⟩,
  ⟨4302223,4539730⟩,
  ⟨4302076,4539591⟩,
  ⟨4301930,4539452⟩,
  ⟨4301784,4539313⟩,
  ⟨4301638,4539174⟩,
  ⟨4301492,4539035⟩,
  ⟨4301346,4538896⟩,
  ⟨4301201,4538757⟩,
  ⟨4301055,4538618⟩,
  ⟨4300909,4538479⟩
]

theorem screenA537900Block03008_03040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03008 screenA537900Boundary03040 screenA537900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3008 screenA537900Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows03040_03072 : List CellEndpoint := [
  ⟨4300763,4538341⟩,
  ⟨4300617,4538202⟩,
  ⟨4300472,4538063⟩,
  ⟨4300326,4537925⟩,
  ⟨4300181,4537786⟩,
  ⟨4300035,4537647⟩,
  ⟨4299890,4537509⟩,
  ⟨4299744,4537370⟩,
  ⟨4299599,4537232⟩,
  ⟨4299453,4537093⟩,
  ⟨4299308,4536955⟩,
  ⟨4299163,4536817⟩,
  ⟨4299018,4536679⟩,
  ⟨4298872,4536540⟩,
  ⟨4298727,4536402⟩,
  ⟨4298582,4536264⟩,
  ⟨4298437,4536126⟩,
  ⟨4298292,4535988⟩,
  ⟨4298147,4535850⟩,
  ⟨4298002,4535712⟩,
  ⟨4297857,4535574⟩,
  ⟨4297712,4535436⟩,
  ⟨4297568,4535298⟩,
  ⟨4297423,4535160⟩,
  ⟨4297278,4535022⟩,
  ⟨4297133,4534885⟩,
  ⟨4296989,4534747⟩,
  ⟨4296844,4534609⟩,
  ⟨4296700,4534472⟩,
  ⟨4296555,4534334⟩,
  ⟨4296411,4534196⟩,
  ⟨4296266,4534059⟩
]

theorem screenA537900Block03040_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03040 screenA537900Boundary03072 screenA537900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 3040 screenA537900Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02560_02624 : List CellEndpoint := screenA537900Rows02560_02592++screenA537900Rows02592_02624
theorem screenA537900Block02560_02624 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02560 screenA537900Boundary02624 screenA537900Rows02560_02624 :=
  screenA537900Block02560_02592.append screenA537900Block02592_02624

def screenA537900Rows02624_02688 : List CellEndpoint := screenA537900Rows02624_02656++screenA537900Rows02656_02688
theorem screenA537900Block02624_02688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02624 screenA537900Boundary02688 screenA537900Rows02624_02688 :=
  screenA537900Block02624_02656.append screenA537900Block02656_02688

def screenA537900Rows02560_02688 : List CellEndpoint := screenA537900Rows02560_02624++screenA537900Rows02624_02688
theorem screenA537900Block02560_02688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02560 screenA537900Boundary02688 screenA537900Rows02560_02688 :=
  screenA537900Block02560_02624.append screenA537900Block02624_02688

def screenA537900Rows02688_02752 : List CellEndpoint := screenA537900Rows02688_02720++screenA537900Rows02720_02752
theorem screenA537900Block02688_02752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02688 screenA537900Boundary02752 screenA537900Rows02688_02752 :=
  screenA537900Block02688_02720.append screenA537900Block02720_02752

def screenA537900Rows02752_02816 : List CellEndpoint := screenA537900Rows02752_02784++screenA537900Rows02784_02816
theorem screenA537900Block02752_02816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02752 screenA537900Boundary02816 screenA537900Rows02752_02816 :=
  screenA537900Block02752_02784.append screenA537900Block02784_02816

def screenA537900Rows02688_02816 : List CellEndpoint := screenA537900Rows02688_02752++screenA537900Rows02752_02816
theorem screenA537900Block02688_02816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02688 screenA537900Boundary02816 screenA537900Rows02688_02816 :=
  screenA537900Block02688_02752.append screenA537900Block02752_02816

def screenA537900Rows02560_02816 : List CellEndpoint := screenA537900Rows02560_02688++screenA537900Rows02688_02816
theorem screenA537900Block02560_02816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02560 screenA537900Boundary02816 screenA537900Rows02560_02816 :=
  screenA537900Block02560_02688.append screenA537900Block02688_02816

def screenA537900Rows02816_02880 : List CellEndpoint := screenA537900Rows02816_02848++screenA537900Rows02848_02880
theorem screenA537900Block02816_02880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02816 screenA537900Boundary02880 screenA537900Rows02816_02880 :=
  screenA537900Block02816_02848.append screenA537900Block02848_02880

def screenA537900Rows02880_02944 : List CellEndpoint := screenA537900Rows02880_02912++screenA537900Rows02912_02944
theorem screenA537900Block02880_02944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02880 screenA537900Boundary02944 screenA537900Rows02880_02944 :=
  screenA537900Block02880_02912.append screenA537900Block02912_02944

def screenA537900Rows02816_02944 : List CellEndpoint := screenA537900Rows02816_02880++screenA537900Rows02880_02944
theorem screenA537900Block02816_02944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02816 screenA537900Boundary02944 screenA537900Rows02816_02944 :=
  screenA537900Block02816_02880.append screenA537900Block02880_02944

def screenA537900Rows02944_03008 : List CellEndpoint := screenA537900Rows02944_02976++screenA537900Rows02976_03008
theorem screenA537900Block02944_03008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02944 screenA537900Boundary03008 screenA537900Rows02944_03008 :=
  screenA537900Block02944_02976.append screenA537900Block02976_03008

def screenA537900Rows03008_03072 : List CellEndpoint := screenA537900Rows03008_03040++screenA537900Rows03040_03072
theorem screenA537900Block03008_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03008 screenA537900Boundary03072 screenA537900Rows03008_03072 :=
  screenA537900Block03008_03040.append screenA537900Block03040_03072

def screenA537900Rows02944_03072 : List CellEndpoint := screenA537900Rows02944_03008++screenA537900Rows03008_03072
theorem screenA537900Block02944_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02944 screenA537900Boundary03072 screenA537900Rows02944_03072 :=
  screenA537900Block02944_03008.append screenA537900Block03008_03072

def screenA537900Rows02816_03072 : List CellEndpoint := screenA537900Rows02816_02944++screenA537900Rows02944_03072
theorem screenA537900Block02816_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02816 screenA537900Boundary03072 screenA537900Rows02816_03072 :=
  screenA537900Block02816_02944.append screenA537900Block02944_03072

def screenA537900Rows02560_03072 : List CellEndpoint := screenA537900Rows02560_02816++screenA537900Rows02816_03072
theorem screenA537900Block02560_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02560 screenA537900Boundary03072 screenA537900Rows02560_03072 :=
  screenA537900Block02560_02816.append screenA537900Block02816_03072

end V8.RealModel.ScreenGrid
