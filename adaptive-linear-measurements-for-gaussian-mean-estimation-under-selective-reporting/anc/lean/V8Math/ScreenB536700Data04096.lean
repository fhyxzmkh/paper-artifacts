import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows04096_04128 : List CellEndpoint := [
  ⟨4166248,4410431⟩,
  ⟨4166137,4410325⟩,
  ⟨4166026,4410219⟩,
  ⟨4165915,4410114⟩,
  ⟨4165803,4410008⟩,
  ⟨4165692,4409902⟩,
  ⟨4165581,4409797⟩,
  ⟨4165470,4409691⟩,
  ⟨4165358,4409586⟩,
  ⟨4165247,4409480⟩,
  ⟨4165136,4409375⟩,
  ⟨4165025,4409269⟩,
  ⟨4164914,4409164⟩,
  ⟨4164803,4409058⟩,
  ⟨4164692,4408953⟩,
  ⟨4164581,4408847⟩,
  ⟨4164470,4408742⟩,
  ⟨4164359,4408637⟩,
  ⟨4164248,4408531⟩,
  ⟨4164137,4408426⟩,
  ⟨4164026,4408321⟩,
  ⟨4163916,4408216⟩,
  ⟨4163805,4408110⟩,
  ⟨4163694,4408005⟩,
  ⟨4163583,4407900⟩,
  ⟨4163472,4407795⟩,
  ⟨4163362,4407690⟩,
  ⟨4163251,4407585⟩,
  ⟨4163140,4407479⟩,
  ⟨4163030,4407374⟩,
  ⟨4162919,4407269⟩,
  ⟨4162808,4407164⟩
]

theorem screenB536700Block04096_04128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary04128 screenB536700Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4096 screenB536700Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04128_04160 : List CellEndpoint := [
  ⟨4162698,4407059⟩,
  ⟨4162587,4406954⟩,
  ⟨4162477,4406849⟩,
  ⟨4162366,4406744⟩,
  ⟨4162256,4406640⟩,
  ⟨4162145,4406535⟩,
  ⟨4162035,4406430⟩,
  ⟨4161925,4406325⟩,
  ⟨4161814,4406220⟩,
  ⟨4161704,4406115⟩,
  ⟨4161593,4406011⟩,
  ⟨4161483,4405906⟩,
  ⟨4161373,4405801⟩,
  ⟨4161263,4405697⟩,
  ⟨4161152,4405592⟩,
  ⟨4161042,4405487⟩,
  ⟨4160932,4405383⟩,
  ⟨4160822,4405278⟩,
  ⟨4160712,4405173⟩,
  ⟨4160601,4405069⟩,
  ⟨4160491,4404964⟩,
  ⟨4160381,4404860⟩,
  ⟨4160271,4404755⟩,
  ⟨4160161,4404651⟩,
  ⟨4160051,4404546⟩,
  ⟨4159941,4404442⟩,
  ⟨4159831,4404338⟩,
  ⟨4159721,4404233⟩,
  ⟨4159611,4404129⟩,
  ⟨4159502,4404025⟩,
  ⟨4159392,4403920⟩,
  ⟨4159282,4403816⟩
]

theorem screenB536700Block04128_04160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04128 screenB536700Boundary04160 screenB536700Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4128 screenB536700Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04160_04192 : List CellEndpoint := [
  ⟨4159172,4403712⟩,
  ⟨4159062,4403607⟩,
  ⟨4158952,4403503⟩,
  ⟨4158843,4403399⟩,
  ⟨4158733,4403295⟩,
  ⟨4158623,4403191⟩,
  ⟨4158514,4403087⟩,
  ⟨4158404,4402983⟩,
  ⟨4158294,4402878⟩,
  ⟨4158185,4402774⟩,
  ⟨4158075,4402670⟩,
  ⟨4157966,4402566⟩,
  ⟨4157856,4402462⟩,
  ⟨4157747,4402358⟩,
  ⟨4157637,4402254⟩,
  ⟨4157528,4402151⟩,
  ⟨4157418,4402047⟩,
  ⟨4157309,4401943⟩,
  ⟨4157199,4401839⟩,
  ⟨4157090,4401735⟩,
  ⟨4156981,4401631⟩,
  ⟨4156871,4401528⟩,
  ⟨4156762,4401424⟩,
  ⟨4156653,4401320⟩,
  ⟨4156544,4401216⟩,
  ⟨4156434,4401113⟩,
  ⟨4156325,4401009⟩,
  ⟨4156216,4400905⟩,
  ⟨4156107,4400802⟩,
  ⟨4155998,4400698⟩,
  ⟨4155889,4400594⟩,
  ⟨4155780,4400491⟩
]

theorem screenB536700Block04160_04192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04160 screenB536700Boundary04192 screenB536700Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4160 screenB536700Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04192_04224 : List CellEndpoint := [
  ⟨4155670,4400387⟩,
  ⟨4155561,4400284⟩,
  ⟨4155452,4400180⟩,
  ⟨4155343,4400077⟩,
  ⟨4155234,4399973⟩,
  ⟨4155126,4399870⟩,
  ⟨4155017,4399767⟩,
  ⟨4154908,4399663⟩,
  ⟨4154799,4399560⟩,
  ⟨4154690,4399457⟩,
  ⟨4154581,4399353⟩,
  ⟨4154472,4399250⟩,
  ⟨4154364,4399147⟩,
  ⟨4154255,4399044⟩,
  ⟨4154146,4398940⟩,
  ⟨4154037,4398837⟩,
  ⟨4153929,4398734⟩,
  ⟨4153820,4398631⟩,
  ⟨4153711,4398528⟩,
  ⟨4153603,4398425⟩,
  ⟨4153494,4398321⟩,
  ⟨4153386,4398218⟩,
  ⟨4153277,4398115⟩,
  ⟨4153169,4398012⟩,
  ⟨4153060,4397909⟩,
  ⟨4152952,4397806⟩,
  ⟨4152843,4397703⟩,
  ⟨4152735,4397600⟩,
  ⟨4152626,4397498⟩,
  ⟨4152518,4397395⟩,
  ⟨4152410,4397292⟩,
  ⟨4152301,4397189⟩
]

theorem screenB536700Block04192_04224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04192 screenB536700Boundary04224 screenB536700Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4192 screenB536700Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04224_04256 : List CellEndpoint := [
  ⟨4152193,4397086⟩,
  ⟨4152085,4396983⟩,
  ⟨4151976,4396881⟩,
  ⟨4151868,4396778⟩,
  ⟨4151760,4396675⟩,
  ⟨4151652,4396572⟩,
  ⟨4151544,4396470⟩,
  ⟨4151435,4396367⟩,
  ⟨4151327,4396264⟩,
  ⟨4151219,4396162⟩,
  ⟨4151111,4396059⟩,
  ⟨4151003,4395957⟩,
  ⟨4150895,4395854⟩,
  ⟨4150787,4395751⟩,
  ⟨4150679,4395649⟩,
  ⟨4150571,4395546⟩,
  ⟨4150463,4395444⟩,
  ⟨4150355,4395342⟩,
  ⟨4150247,4395239⟩,
  ⟨4150139,4395137⟩,
  ⟨4150031,4395034⟩,
  ⟨4149924,4394932⟩,
  ⟨4149816,4394830⟩,
  ⟨4149708,4394727⟩,
  ⟨4149600,4394625⟩,
  ⟨4149493,4394523⟩,
  ⟨4149385,4394421⟩,
  ⟨4149277,4394318⟩,
  ⟨4149169,4394216⟩,
  ⟨4149062,4394114⟩,
  ⟨4148954,4394012⟩,
  ⟨4148847,4393910⟩
]

theorem screenB536700Block04224_04256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04224 screenB536700Boundary04256 screenB536700Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4224 screenB536700Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04256_04288 : List CellEndpoint := [
  ⟨4148739,4393808⟩,
  ⟨4148631,4393705⟩,
  ⟨4148524,4393603⟩,
  ⟨4148416,4393501⟩,
  ⟨4148309,4393399⟩,
  ⟨4148201,4393297⟩,
  ⟨4148094,4393195⟩,
  ⟨4147987,4393093⟩,
  ⟨4147879,4392991⟩,
  ⟨4147772,4392889⟩,
  ⟨4147664,4392788⟩,
  ⟨4147557,4392686⟩,
  ⟨4147450,4392584⟩,
  ⟨4147342,4392482⟩,
  ⟨4147235,4392380⟩,
  ⟨4147128,4392278⟩,
  ⟨4147021,4392177⟩,
  ⟨4146914,4392075⟩,
  ⟨4146806,4391973⟩,
  ⟨4146699,4391871⟩,
  ⟨4146592,4391770⟩,
  ⟨4146485,4391668⟩,
  ⟨4146378,4391566⟩,
  ⟨4146271,4391465⟩,
  ⟨4146164,4391363⟩,
  ⟨4146057,4391262⟩,
  ⟨4145950,4391160⟩,
  ⟨4145843,4391059⟩,
  ⟨4145736,4390957⟩,
  ⟨4145629,4390856⟩,
  ⟨4145522,4390754⟩,
  ⟨4145415,4390653⟩
]

theorem screenB536700Block04256_04288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04256 screenB536700Boundary04288 screenB536700Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4256 screenB536700Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04288_04320 : List CellEndpoint := [
  ⟨4145308,4390551⟩,
  ⟨4145201,4390450⟩,
  ⟨4145095,4390348⟩,
  ⟨4144988,4390247⟩,
  ⟨4144881,4390146⟩,
  ⟨4144774,4390044⟩,
  ⟨4144668,4389943⟩,
  ⟨4144561,4389842⟩,
  ⟨4144454,4389741⟩,
  ⟨4144348,4389639⟩,
  ⟨4144241,4389538⟩,
  ⟨4144134,4389437⟩,
  ⟨4144028,4389336⟩,
  ⟨4143921,4389235⟩,
  ⟨4143815,4389134⟩,
  ⟨4143708,4389032⟩,
  ⟨4143602,4388931⟩,
  ⟨4143495,4388830⟩,
  ⟨4143389,4388729⟩,
  ⟨4143282,4388628⟩,
  ⟨4143176,4388527⟩,
  ⟨4143069,4388426⟩,
  ⟨4142963,4388325⟩,
  ⟨4142857,4388224⟩,
  ⟨4142750,4388124⟩,
  ⟨4142644,4388023⟩,
  ⟨4142538,4387922⟩,
  ⟨4142431,4387821⟩,
  ⟨4142325,4387720⟩,
  ⟨4142219,4387619⟩,
  ⟨4142113,4387518⟩,
  ⟨4142007,4387418⟩
]

theorem screenB536700Block04288_04320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04288 screenB536700Boundary04320 screenB536700Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4288 screenB536700Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04320_04352 : List CellEndpoint := [
  ⟨4141901,4387317⟩,
  ⟨4141794,4387216⟩,
  ⟨4141688,4387116⟩,
  ⟨4141582,4387015⟩,
  ⟨4141476,4386914⟩,
  ⟨4141370,4386814⟩,
  ⟨4141264,4386713⟩,
  ⟨4141158,4386612⟩,
  ⟨4141052,4386512⟩,
  ⟨4140946,4386411⟩,
  ⟨4140840,4386311⟩,
  ⟨4140734,4386210⟩,
  ⟨4140628,4386110⟩,
  ⟨4140523,4386009⟩,
  ⟨4140417,4385909⟩,
  ⟨4140311,4385808⟩,
  ⟨4140205,4385708⟩,
  ⟨4140099,4385608⟩,
  ⟨4139994,4385507⟩,
  ⟨4139888,4385407⟩,
  ⟨4139782,4385307⟩,
  ⟨4139676,4385206⟩,
  ⟨4139571,4385106⟩,
  ⟨4139465,4385006⟩,
  ⟨4139360,4384906⟩,
  ⟨4139254,4384805⟩,
  ⟨4139148,4384705⟩,
  ⟨4139043,4384605⟩,
  ⟨4138937,4384505⟩,
  ⟨4138832,4384405⟩,
  ⟨4138726,4384305⟩,
  ⟨4138621,4384205⟩
]

theorem screenB536700Block04320_04352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04320 screenB536700Boundary04352 screenB536700Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4320 screenB536700Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04352_04384 : List CellEndpoint := [
  ⟨4138515,4384104⟩,
  ⟨4138410,4384004⟩,
  ⟨4138305,4383904⟩,
  ⟨4138199,4383804⟩,
  ⟨4138094,4383704⟩,
  ⟨4137988,4383604⟩,
  ⟨4137883,4383504⟩,
  ⟨4137778,4383405⟩,
  ⟨4137673,4383305⟩,
  ⟨4137567,4383205⟩,
  ⟨4137462,4383105⟩,
  ⟨4137357,4383005⟩,
  ⟨4137252,4382905⟩,
  ⟨4137147,4382805⟩,
  ⟨4137041,4382706⟩,
  ⟨4136936,4382606⟩,
  ⟨4136831,4382506⟩,
  ⟨4136726,4382407⟩,
  ⟨4136621,4382307⟩,
  ⟨4136516,4382207⟩,
  ⟨4136411,4382107⟩,
  ⟨4136306,4382008⟩,
  ⟨4136201,4381908⟩,
  ⟨4136096,4381809⟩,
  ⟨4135991,4381709⟩,
  ⟨4135886,4381610⟩,
  ⟨4135781,4381510⟩,
  ⟨4135677,4381411⟩,
  ⟨4135572,4381311⟩,
  ⟨4135467,4381212⟩,
  ⟨4135362,4381112⟩,
  ⟨4135257,4381013⟩
]

theorem screenB536700Block04352_04384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04352 screenB536700Boundary04384 screenB536700Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4352 screenB536700Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04384_04416 : List CellEndpoint := [
  ⟨4135153,4380913⟩,
  ⟨4135048,4380814⟩,
  ⟨4134943,4380715⟩,
  ⟨4134838,4380615⟩,
  ⟨4134734,4380516⟩,
  ⟨4134629,4380417⟩,
  ⟨4134524,4380317⟩,
  ⟨4134420,4380218⟩,
  ⟨4134315,4380119⟩,
  ⟨4134211,4380020⟩,
  ⟨4134106,4379920⟩,
  ⟨4134002,4379821⟩,
  ⟨4133897,4379722⟩,
  ⟨4133793,4379623⟩,
  ⟨4133688,4379524⟩,
  ⟨4133584,4379425⟩,
  ⟨4133479,4379326⟩,
  ⟨4133375,4379227⟩,
  ⟨4133271,4379128⟩,
  ⟨4133166,4379029⟩,
  ⟨4133062,4378930⟩,
  ⟨4132958,4378831⟩,
  ⟨4132853,4378732⟩,
  ⟨4132749,4378633⟩,
  ⟨4132645,4378534⟩,
  ⟨4132541,4378435⟩,
  ⟨4132436,4378336⟩,
  ⟨4132332,4378237⟩,
  ⟨4132228,4378138⟩,
  ⟨4132124,4378040⟩,
  ⟨4132020,4377941⟩,
  ⟨4131916,4377842⟩
]

theorem screenB536700Block04384_04416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04384 screenB536700Boundary04416 screenB536700Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4384 screenB536700Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04416_04448 : List CellEndpoint := [
  ⟨4131812,4377743⟩,
  ⟨4131708,4377645⟩,
  ⟨4131604,4377546⟩,
  ⟨4131500,4377447⟩,
  ⟨4131396,4377348⟩,
  ⟨4131292,4377250⟩,
  ⟨4131188,4377151⟩,
  ⟨4131084,4377053⟩,
  ⟨4130980,4376954⟩,
  ⟨4130876,4376855⟩,
  ⟨4130772,4376757⟩,
  ⟨4130668,4376658⟩,
  ⟨4130565,4376560⟩,
  ⟨4130461,4376461⟩,
  ⟨4130357,4376363⟩,
  ⟨4130253,4376264⟩,
  ⟨4130149,4376166⟩,
  ⟨4130046,4376068⟩,
  ⟨4129942,4375969⟩,
  ⟨4129838,4375871⟩,
  ⟨4129735,4375773⟩,
  ⟨4129631,4375674⟩,
  ⟨4129527,4375576⟩,
  ⟨4129424,4375478⟩,
  ⟨4129320,4375379⟩,
  ⟨4129217,4375281⟩,
  ⟨4129113,4375183⟩,
  ⟨4129010,4375085⟩,
  ⟨4128906,4374987⟩,
  ⟨4128803,4374888⟩,
  ⟨4128699,4374790⟩,
  ⟨4128596,4374692⟩
]

theorem screenB536700Block04416_04448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04416 screenB536700Boundary04448 screenB536700Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4416 screenB536700Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04448_04480 : List CellEndpoint := [
  ⟨4128493,4374594⟩,
  ⟨4128389,4374496⟩,
  ⟨4128286,4374398⟩,
  ⟨4128182,4374300⟩,
  ⟨4128079,4374202⟩,
  ⟨4127976,4374104⟩,
  ⟨4127873,4374006⟩,
  ⟨4127769,4373908⟩,
  ⟨4127666,4373810⟩,
  ⟨4127563,4373712⟩,
  ⟨4127460,4373614⟩,
  ⟨4127357,4373516⟩,
  ⟨4127253,4373418⟩,
  ⟨4127150,4373321⟩,
  ⟨4127047,4373223⟩,
  ⟨4126944,4373125⟩,
  ⟨4126841,4373027⟩,
  ⟨4126738,4372929⟩,
  ⟨4126635,4372832⟩,
  ⟨4126532,4372734⟩,
  ⟨4126429,4372636⟩,
  ⟨4126326,4372539⟩,
  ⟨4126223,4372441⟩,
  ⟨4126120,4372343⟩,
  ⟨4126017,4372246⟩,
  ⟨4125914,4372148⟩,
  ⟨4125811,4372050⟩,
  ⟨4125709,4371953⟩,
  ⟨4125606,4371855⟩,
  ⟨4125503,4371758⟩,
  ⟨4125400,4371660⟩,
  ⟨4125298,4371563⟩
]

theorem screenB536700Block04448_04480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04448 screenB536700Boundary04480 screenB536700Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4448 screenB536700Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04480_04512 : List CellEndpoint := [
  ⟨4125195,4371465⟩,
  ⟨4125092,4371368⟩,
  ⟨4124989,4371270⟩,
  ⟨4124887,4371173⟩,
  ⟨4124784,4371076⟩,
  ⟨4124681,4370978⟩,
  ⟨4124579,4370881⟩,
  ⟨4124476,4370784⟩,
  ⟨4124374,4370686⟩,
  ⟨4124271,4370589⟩,
  ⟨4124169,4370492⟩,
  ⟨4124066,4370395⟩,
  ⟨4123964,4370297⟩,
  ⟨4123861,4370200⟩,
  ⟨4123759,4370103⟩,
  ⟨4123656,4370006⟩,
  ⟨4123554,4369909⟩,
  ⟨4123451,4369811⟩,
  ⟨4123349,4369714⟩,
  ⟨4123247,4369617⟩,
  ⟨4123144,4369520⟩,
  ⟨4123042,4369423⟩,
  ⟨4122940,4369326⟩,
  ⟨4122838,4369229⟩,
  ⟨4122735,4369132⟩,
  ⟨4122633,4369035⟩,
  ⟨4122531,4368938⟩,
  ⟨4122429,4368841⟩,
  ⟨4122327,4368744⟩,
  ⟨4122224,4368647⟩,
  ⟨4122122,4368551⟩,
  ⟨4122020,4368454⟩
]

theorem screenB536700Block04480_04512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04480 screenB536700Boundary04512 screenB536700Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4480 screenB536700Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04512_04544 : List CellEndpoint := [
  ⟨4121918,4368357⟩,
  ⟨4121816,4368260⟩,
  ⟨4121714,4368163⟩,
  ⟨4121612,4368066⟩,
  ⟨4121510,4367970⟩,
  ⟨4121408,4367873⟩,
  ⟨4121306,4367776⟩,
  ⟨4121204,4367680⟩,
  ⟨4121102,4367583⟩,
  ⟨4121000,4367486⟩,
  ⟨4120898,4367390⟩,
  ⟨4120797,4367293⟩,
  ⟨4120695,4367196⟩,
  ⟨4120593,4367100⟩,
  ⟨4120491,4367003⟩,
  ⟨4120389,4366907⟩,
  ⟨4120288,4366810⟩,
  ⟨4120186,4366714⟩,
  ⟨4120084,4366617⟩,
  ⟨4119982,4366521⟩,
  ⟨4119881,4366424⟩,
  ⟨4119779,4366328⟩,
  ⟨4119677,4366231⟩,
  ⟨4119576,4366135⟩,
  ⟨4119474,4366039⟩,
  ⟨4119373,4365942⟩,
  ⟨4119271,4365846⟩,
  ⟨4119170,4365750⟩,
  ⟨4119068,4365653⟩,
  ⟨4118967,4365557⟩,
  ⟨4118865,4365461⟩,
  ⟨4118764,4365365⟩
]

theorem screenB536700Block04512_04544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04512 screenB536700Boundary04544 screenB536700Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4512 screenB536700Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04544_04576 : List CellEndpoint := [
  ⟨4118662,4365268⟩,
  ⟨4118561,4365172⟩,
  ⟨4118459,4365076⟩,
  ⟨4118358,4364980⟩,
  ⟨4118257,4364884⟩,
  ⟨4118155,4364788⟩,
  ⟨4118054,4364691⟩,
  ⟨4117953,4364595⟩,
  ⟨4117851,4364499⟩,
  ⟨4117750,4364403⟩,
  ⟨4117649,4364307⟩,
  ⟨4117548,4364211⟩,
  ⟨4117447,4364115⟩,
  ⟨4117345,4364019⟩,
  ⟨4117244,4363923⟩,
  ⟨4117143,4363827⟩,
  ⟨4117042,4363731⟩,
  ⟨4116941,4363636⟩,
  ⟨4116840,4363540⟩,
  ⟨4116739,4363444⟩,
  ⟨4116638,4363348⟩,
  ⟨4116537,4363252⟩,
  ⟨4116436,4363156⟩,
  ⟨4116335,4363061⟩,
  ⟨4116234,4362965⟩,
  ⟨4116133,4362869⟩,
  ⟨4116032,4362773⟩,
  ⟨4115931,4362678⟩,
  ⟨4115830,4362582⟩,
  ⟨4115729,4362486⟩,
  ⟨4115628,4362391⟩,
  ⟨4115528,4362295⟩
]

theorem screenB536700Block04544_04576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04544 screenB536700Boundary04576 screenB536700Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4544 screenB536700Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04576_04608 : List CellEndpoint := [
  ⟨4115427,4362200⟩,
  ⟨4115326,4362104⟩,
  ⟨4115225,4362008⟩,
  ⟨4115125,4361913⟩,
  ⟨4115024,4361817⟩,
  ⟨4114923,4361722⟩,
  ⟨4114822,4361626⟩,
  ⟨4114722,4361531⟩,
  ⟨4114621,4361435⟩,
  ⟨4114521,4361340⟩,
  ⟨4114420,4361245⟩,
  ⟨4114319,4361149⟩,
  ⟨4114219,4361054⟩,
  ⟨4114118,4360958⟩,
  ⟨4114018,4360863⟩,
  ⟨4113917,4360768⟩,
  ⟨4113817,4360672⟩,
  ⟨4113716,4360577⟩,
  ⟨4113616,4360482⟩,
  ⟨4113515,4360387⟩,
  ⟨4113415,4360291⟩,
  ⟨4113315,4360196⟩,
  ⟨4113214,4360101⟩,
  ⟨4113114,4360006⟩,
  ⟨4113014,4359911⟩,
  ⟨4112913,4359816⟩,
  ⟨4112813,4359720⟩,
  ⟨4112713,4359625⟩,
  ⟨4112612,4359530⟩,
  ⟨4112512,4359435⟩,
  ⟨4112412,4359340⟩,
  ⟨4112312,4359245⟩
]

theorem screenB536700Block04576_04608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04576 screenB536700Boundary04608 screenB536700Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4576 screenB536700Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04608_04640 : List CellEndpoint := [
  ⟨4112212,4359150⟩,
  ⟨4112112,4359055⟩,
  ⟨4112011,4358960⟩,
  ⟨4111911,4358865⟩,
  ⟨4111811,4358770⟩,
  ⟨4111711,4358675⟩,
  ⟨4111611,4358581⟩,
  ⟨4111511,4358486⟩,
  ⟨4111411,4358391⟩,
  ⟨4111311,4358296⟩,
  ⟨4111211,4358201⟩,
  ⟨4111111,4358106⟩,
  ⟨4111011,4358012⟩,
  ⟨4110911,4357917⟩,
  ⟨4110811,4357822⟩,
  ⟨4110711,4357727⟩,
  ⟨4110612,4357633⟩,
  ⟨4110512,4357538⟩,
  ⟨4110412,4357443⟩,
  ⟨4110312,4357349⟩,
  ⟨4110212,4357254⟩,
  ⟨4110113,4357159⟩,
  ⟨4110013,4357065⟩,
  ⟨4109913,4356970⟩,
  ⟨4109813,4356876⟩,
  ⟨4109714,4356781⟩,
  ⟨4109614,4356687⟩,
  ⟨4109514,4356592⟩,
  ⟨4109415,4356498⟩,
  ⟨4109315,4356403⟩,
  ⟨4109216,4356309⟩,
  ⟨4109116,4356214⟩
]

theorem screenB536700Block04608_04640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04608 screenB536700Boundary04640 screenB536700Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4608 screenB536700Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04640_04672 : List CellEndpoint := [
  ⟨4109017,4356120⟩,
  ⟨4108917,4356026⟩,
  ⟨4108817,4355931⟩,
  ⟨4108718,4355837⟩,
  ⟨4108619,4355742⟩,
  ⟨4108519,4355648⟩,
  ⟨4108420,4355554⟩,
  ⟨4108320,4355460⟩,
  ⟨4108221,4355365⟩,
  ⟨4108121,4355271⟩,
  ⟨4108022,4355177⟩,
  ⟨4107923,4355083⟩,
  ⟨4107823,4354988⟩,
  ⟨4107724,4354894⟩,
  ⟨4107625,4354800⟩,
  ⟨4107526,4354706⟩,
  ⟨4107426,4354612⟩,
  ⟨4107327,4354518⟩,
  ⟨4107228,4354424⟩,
  ⟨4107129,4354330⟩,
  ⟨4107030,4354236⟩,
  ⟨4106930,4354142⟩,
  ⟨4106831,4354048⟩,
  ⟨4106732,4353954⟩,
  ⟨4106633,4353860⟩,
  ⟨4106534,4353766⟩,
  ⟨4106435,4353672⟩,
  ⟨4106336,4353578⟩,
  ⟨4106237,4353484⟩,
  ⟨4106138,4353390⟩,
  ⟨4106039,4353296⟩,
  ⟨4105940,4353202⟩
]

theorem screenB536700Block04640_04672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04640 screenB536700Boundary04672 screenB536700Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4640 screenB536700Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04672_04704 : List CellEndpoint := [
  ⟨4105841,4353109⟩,
  ⟨4105742,4353015⟩,
  ⟨4105643,4352921⟩,
  ⟨4105544,4352827⟩,
  ⟨4105446,4352734⟩,
  ⟨4105347,4352640⟩,
  ⟨4105248,4352546⟩,
  ⟨4105149,4352452⟩,
  ⟨4105050,4352359⟩,
  ⟨4104951,4352265⟩,
  ⟨4104853,4352171⟩,
  ⟨4104754,4352078⟩,
  ⟨4104655,4351984⟩,
  ⟨4104557,4351891⟩,
  ⟨4104458,4351797⟩,
  ⟨4104359,4351704⟩,
  ⟨4104261,4351610⟩,
  ⟨4104162,4351516⟩,
  ⟨4104063,4351423⟩,
  ⟨4103965,4351330⟩,
  ⟨4103866,4351236⟩,
  ⟨4103768,4351143⟩,
  ⟨4103669,4351049⟩,
  ⟨4103571,4350956⟩,
  ⟨4103472,4350862⟩,
  ⟨4103374,4350769⟩,
  ⟨4103275,4350676⟩,
  ⟨4103177,4350582⟩,
  ⟨4103079,4350489⟩,
  ⟨4102980,4350396⟩,
  ⟨4102882,4350302⟩,
  ⟨4102783,4350209⟩
]

theorem screenB536700Block04672_04704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04672 screenB536700Boundary04704 screenB536700Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4672 screenB536700Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04704_04736 : List CellEndpoint := [
  ⟨4102685,4350116⟩,
  ⟨4102587,4350023⟩,
  ⟨4102488,4349930⟩,
  ⟨4102390,4349836⟩,
  ⟨4102292,4349743⟩,
  ⟨4102194,4349650⟩,
  ⟨4102095,4349557⟩,
  ⟨4101997,4349464⟩,
  ⟨4101899,4349371⟩,
  ⟨4101801,4349278⟩,
  ⟨4101703,4349185⟩,
  ⟨4101605,4349092⟩,
  ⟨4101507,4348999⟩,
  ⟨4101408,4348905⟩,
  ⟨4101310,4348813⟩,
  ⟨4101212,4348720⟩,
  ⟨4101114,4348627⟩,
  ⟨4101016,4348534⟩,
  ⟨4100918,4348441⟩,
  ⟨4100820,4348348⟩,
  ⟨4100722,4348255⟩,
  ⟨4100624,4348162⟩,
  ⟨4100526,4348069⟩,
  ⟨4100429,4347976⟩,
  ⟨4100331,4347884⟩,
  ⟨4100233,4347791⟩,
  ⟨4100135,4347698⟩,
  ⟨4100037,4347605⟩,
  ⟨4099939,4347513⟩,
  ⟨4099842,4347420⟩,
  ⟨4099744,4347327⟩,
  ⟨4099646,4347234⟩
]

theorem screenB536700Block04704_04736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04704 screenB536700Boundary04736 screenB536700Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4704 screenB536700Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04736_04768 : List CellEndpoint := [
  ⟨4099548,4347142⟩,
  ⟨4099451,4347049⟩,
  ⟨4099353,4346956⟩,
  ⟨4099255,4346864⟩,
  ⟨4099158,4346771⟩,
  ⟨4099060,4346679⟩,
  ⟨4098962,4346586⟩,
  ⟨4098865,4346494⟩,
  ⟨4098767,4346401⟩,
  ⟨4098669,4346309⟩,
  ⟨4098572,4346216⟩,
  ⟨4098474,4346124⟩,
  ⟨4098377,4346031⟩,
  ⟨4098279,4345939⟩,
  ⟨4098182,4345846⟩,
  ⟨4098084,4345754⟩,
  ⟨4097987,4345662⟩,
  ⟨4097890,4345569⟩,
  ⟨4097792,4345477⟩,
  ⟨4097695,4345384⟩,
  ⟨4097597,4345292⟩,
  ⟨4097500,4345200⟩,
  ⟨4097403,4345108⟩,
  ⟨4097305,4345015⟩,
  ⟨4097208,4344923⟩,
  ⟨4097111,4344831⟩,
  ⟨4097014,4344739⟩,
  ⟨4096916,4344646⟩,
  ⟨4096819,4344554⟩,
  ⟨4096722,4344462⟩,
  ⟨4096625,4344370⟩,
  ⟨4096528,4344278⟩
]

theorem screenB536700Block04736_04768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04736 screenB536700Boundary04768 screenB536700Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4736 screenB536700Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04768_04800 : List CellEndpoint := [
  ⟨4096430,4344186⟩,
  ⟨4096333,4344094⟩,
  ⟨4096236,4344002⟩,
  ⟨4096139,4343910⟩,
  ⟨4096042,4343818⟩,
  ⟨4095945,4343725⟩,
  ⟨4095848,4343633⟩,
  ⟨4095751,4343542⟩,
  ⟨4095654,4343450⟩,
  ⟨4095557,4343358⟩,
  ⟨4095460,4343266⟩,
  ⟨4095363,4343174⟩,
  ⟨4095266,4343082⟩,
  ⟨4095169,4342990⟩,
  ⟨4095072,4342898⟩,
  ⟨4094975,4342806⟩,
  ⟨4094879,4342714⟩,
  ⟨4094782,4342623⟩,
  ⟨4094685,4342531⟩,
  ⟨4094588,4342439⟩,
  ⟨4094491,4342347⟩,
  ⟨4094395,4342256⟩,
  ⟨4094298,4342164⟩,
  ⟨4094201,4342072⟩,
  ⟨4094104,4341981⟩,
  ⟨4094008,4341889⟩,
  ⟨4093911,4341797⟩,
  ⟨4093814,4341706⟩,
  ⟨4093718,4341614⟩,
  ⟨4093621,4341522⟩,
  ⟨4093524,4341431⟩,
  ⟨4093428,4341339⟩
]

theorem screenB536700Block04768_04800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04768 screenB536700Boundary04800 screenB536700Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4768 screenB536700Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04800_04832 : List CellEndpoint := [
  ⟨4093331,4341248⟩,
  ⟨4093235,4341156⟩,
  ⟨4093138,4341065⟩,
  ⟨4093042,4340973⟩,
  ⟨4092945,4340882⟩,
  ⟨4092849,4340790⟩,
  ⟨4092752,4340699⟩,
  ⟨4092656,4340607⟩,
  ⟨4092559,4340516⟩,
  ⟨4092463,4340425⟩,
  ⟨4092367,4340333⟩,
  ⟨4092270,4340242⟩,
  ⟨4092174,4340150⟩,
  ⟨4092078,4340059⟩,
  ⟨4091981,4339968⟩,
  ⟨4091885,4339877⟩,
  ⟨4091789,4339785⟩,
  ⟨4091692,4339694⟩,
  ⟨4091596,4339603⟩,
  ⟨4091500,4339512⟩,
  ⟨4091404,4339420⟩,
  ⟨4091308,4339329⟩,
  ⟨4091211,4339238⟩,
  ⟨4091115,4339147⟩,
  ⟨4091019,4339056⟩,
  ⟨4090923,4338965⟩,
  ⟨4090827,4338874⟩,
  ⟨4090731,4338782⟩,
  ⟨4090635,4338691⟩,
  ⟨4090539,4338600⟩,
  ⟨4090443,4338509⟩,
  ⟨4090347,4338418⟩
]

theorem screenB536700Block04800_04832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04800 screenB536700Boundary04832 screenB536700Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4800 screenB536700Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04832_04864 : List CellEndpoint := [
  ⟨4090251,4338327⟩,
  ⟨4090155,4338236⟩,
  ⟨4090059,4338145⟩,
  ⟨4089963,4338054⟩,
  ⟨4089867,4337964⟩,
  ⟨4089771,4337873⟩,
  ⟨4089675,4337782⟩,
  ⟨4089579,4337691⟩,
  ⟨4089483,4337600⟩,
  ⟨4089387,4337509⟩,
  ⟨4089292,4337418⟩,
  ⟨4089196,4337328⟩,
  ⟨4089100,4337237⟩,
  ⟨4089004,4337146⟩,
  ⟨4088909,4337055⟩,
  ⟨4088813,4336964⟩,
  ⟨4088717,4336874⟩,
  ⟨4088621,4336783⟩,
  ⟨4088526,4336692⟩,
  ⟨4088430,4336602⟩,
  ⟨4088334,4336511⟩,
  ⟨4088239,4336420⟩,
  ⟨4088143,4336330⟩,
  ⟨4088048,4336239⟩,
  ⟨4087952,4336149⟩,
  ⟨4087856,4336058⟩,
  ⟨4087761,4335967⟩,
  ⟨4087665,4335877⟩,
  ⟨4087570,4335786⟩,
  ⟨4087474,4335696⟩,
  ⟨4087379,4335605⟩,
  ⟨4087284,4335515⟩
]

theorem screenB536700Block04832_04864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04832 screenB536700Boundary04864 screenB536700Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4832 screenB536700Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04864_04896 : List CellEndpoint := [
  ⟨4087188,4335424⟩,
  ⟨4087093,4335334⟩,
  ⟨4086997,4335244⟩,
  ⟨4086902,4335153⟩,
  ⟨4086807,4335063⟩,
  ⟨4086711,4334972⟩,
  ⟨4086616,4334882⟩,
  ⟨4086521,4334792⟩,
  ⟨4086425,4334701⟩,
  ⟨4086330,4334611⟩,
  ⟨4086235,4334521⟩,
  ⟨4086140,4334431⟩,
  ⟨4086044,4334340⟩,
  ⟨4085949,4334250⟩,
  ⟨4085854,4334160⟩,
  ⟨4085759,4334070⟩,
  ⟨4085664,4333980⟩,
  ⟨4085569,4333889⟩,
  ⟨4085473,4333799⟩,
  ⟨4085378,4333709⟩,
  ⟨4085283,4333619⟩,
  ⟨4085188,4333529⟩,
  ⟨4085093,4333439⟩,
  ⟨4084998,4333349⟩,
  ⟨4084903,4333259⟩,
  ⟨4084808,4333169⟩,
  ⟨4084713,4333079⟩,
  ⟨4084618,4332989⟩,
  ⟨4084523,4332899⟩,
  ⟨4084428,4332809⟩,
  ⟨4084333,4332719⟩,
  ⟨4084239,4332629⟩
]

theorem screenB536700Block04864_04896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04864 screenB536700Boundary04896 screenB536700Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4864 screenB536700Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04896_04928 : List CellEndpoint := [
  ⟨4084144,4332539⟩,
  ⟨4084049,4332449⟩,
  ⟨4083954,4332359⟩,
  ⟨4083859,4332269⟩,
  ⟨4083764,4332179⟩,
  ⟨4083670,4332090⟩,
  ⟨4083575,4332000⟩,
  ⟨4083480,4331910⟩,
  ⟨4083385,4331820⟩,
  ⟨4083291,4331730⟩,
  ⟨4083196,4331641⟩,
  ⟨4083101,4331551⟩,
  ⟨4083007,4331461⟩,
  ⟨4082912,4331371⟩,
  ⟨4082817,4331282⟩,
  ⟨4082723,4331192⟩,
  ⟨4082628,4331102⟩,
  ⟨4082534,4331013⟩,
  ⟨4082439,4330923⟩,
  ⟨4082344,4330834⟩,
  ⟨4082250,4330744⟩,
  ⟨4082155,4330654⟩,
  ⟨4082061,4330565⟩,
  ⟨4081966,4330475⟩,
  ⟨4081872,4330386⟩,
  ⟨4081778,4330296⟩,
  ⟨4081683,4330207⟩,
  ⟨4081589,4330117⟩,
  ⟨4081494,4330028⟩,
  ⟨4081400,4329939⟩,
  ⟨4081306,4329849⟩,
  ⟨4081211,4329760⟩
]

theorem screenB536700Block04896_04928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04896 screenB536700Boundary04928 screenB536700Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4896 screenB536700Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04928_04960 : List CellEndpoint := [
  ⟨4081117,4329670⟩,
  ⟨4081023,4329581⟩,
  ⟨4080928,4329492⟩,
  ⟨4080834,4329402⟩,
  ⟨4080740,4329313⟩,
  ⟨4080646,4329224⟩,
  ⟨4080551,4329134⟩,
  ⟨4080457,4329045⟩,
  ⟨4080363,4328956⟩,
  ⟨4080269,4328867⟩,
  ⟨4080175,4328777⟩,
  ⟨4080081,4328688⟩,
  ⟨4079986,4328599⟩,
  ⟨4079892,4328510⟩,
  ⟨4079798,4328421⟩,
  ⟨4079704,4328332⟩,
  ⟨4079610,4328242⟩,
  ⟨4079516,4328153⟩,
  ⟨4079422,4328064⟩,
  ⟨4079328,4327975⟩,
  ⟨4079234,4327886⟩,
  ⟨4079140,4327797⟩,
  ⟨4079046,4327708⟩,
  ⟨4078952,4327619⟩,
  ⟨4078858,4327530⟩,
  ⟨4078765,4327441⟩,
  ⟨4078671,4327352⟩,
  ⟨4078577,4327263⟩,
  ⟨4078483,4327174⟩,
  ⟨4078389,4327085⟩,
  ⟨4078295,4326996⟩,
  ⟨4078202,4326908⟩
]

theorem screenB536700Block04928_04960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04928 screenB536700Boundary04960 screenB536700Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4928 screenB536700Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04960_04992 : List CellEndpoint := [
  ⟨4078108,4326819⟩,
  ⟨4078014,4326730⟩,
  ⟨4077920,4326641⟩,
  ⟨4077827,4326552⟩,
  ⟨4077733,4326463⟩,
  ⟨4077639,4326375⟩,
  ⟨4077546,4326286⟩,
  ⟨4077452,4326197⟩,
  ⟨4077358,4326108⟩,
  ⟨4077265,4326020⟩,
  ⟨4077171,4325931⟩,
  ⟨4077077,4325842⟩,
  ⟨4076984,4325754⟩,
  ⟨4076890,4325665⟩,
  ⟨4076797,4325576⟩,
  ⟨4076703,4325488⟩,
  ⟨4076610,4325399⟩,
  ⟨4076516,4325310⟩,
  ⟨4076423,4325222⟩,
  ⟨4076329,4325133⟩,
  ⟨4076236,4325045⟩,
  ⟨4076142,4324956⟩,
  ⟨4076049,4324868⟩,
  ⟨4075956,4324779⟩,
  ⟨4075862,4324691⟩,
  ⟨4075769,4324602⟩,
  ⟨4075676,4324514⟩,
  ⟨4075582,4324426⟩,
  ⟨4075489,4324337⟩,
  ⟨4075396,4324249⟩,
  ⟨4075302,4324160⟩,
  ⟨4075209,4324072⟩
]

theorem screenB536700Block04960_04992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04960 screenB536700Boundary04992 screenB536700Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4960 screenB536700Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04992_05024 : List CellEndpoint := [
  ⟨4075116,4323984⟩,
  ⟨4075023,4323895⟩,
  ⟨4074930,4323807⟩,
  ⟨4074836,4323719⟩,
  ⟨4074743,4323630⟩,
  ⟨4074650,4323542⟩,
  ⟨4074557,4323454⟩,
  ⟨4074464,4323366⟩,
  ⟨4074371,4323277⟩,
  ⟨4074278,4323189⟩,
  ⟨4074185,4323101⟩,
  ⟨4074092,4323013⟩,
  ⟨4073998,4322925⟩,
  ⟨4073905,4322837⟩,
  ⟨4073812,4322748⟩,
  ⟨4073719,4322660⟩,
  ⟨4073627,4322572⟩,
  ⟨4073534,4322484⟩,
  ⟨4073441,4322396⟩,
  ⟨4073348,4322308⟩,
  ⟨4073255,4322220⟩,
  ⟨4073162,4322132⟩,
  ⟨4073069,4322044⟩,
  ⟨4072976,4321956⟩,
  ⟨4072883,4321868⟩,
  ⟨4072791,4321780⟩,
  ⟨4072698,4321692⟩,
  ⟨4072605,4321604⟩,
  ⟨4072512,4321516⟩,
  ⟨4072419,4321429⟩,
  ⟨4072327,4321341⟩,
  ⟨4072234,4321253⟩
]

theorem screenB536700Block04992_05024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04992 screenB536700Boundary05024 screenB536700Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 4992 screenB536700Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05024_05056 : List CellEndpoint := [
  ⟨4072141,4321165⟩,
  ⟨4072049,4321077⟩,
  ⟨4071956,4320989⟩,
  ⟨4071863,4320902⟩,
  ⟨4071771,4320814⟩,
  ⟨4071678,4320726⟩,
  ⟨4071585,4320638⟩,
  ⟨4071493,4320551⟩,
  ⟨4071400,4320463⟩,
  ⟨4071308,4320375⟩,
  ⟨4071215,4320288⟩,
  ⟨4071123,4320200⟩,
  ⟨4071030,4320112⟩,
  ⟨4070938,4320025⟩,
  ⟨4070845,4319937⟩,
  ⟨4070753,4319849⟩,
  ⟨4070660,4319762⟩,
  ⟨4070568,4319674⟩,
  ⟨4070475,4319587⟩,
  ⟨4070383,4319499⟩,
  ⟨4070291,4319412⟩,
  ⟨4070198,4319324⟩,
  ⟨4070106,4319237⟩,
  ⟨4070014,4319149⟩,
  ⟨4069921,4319062⟩,
  ⟨4069829,4318974⟩,
  ⟨4069737,4318887⟩,
  ⟨4069645,4318799⟩,
  ⟨4069552,4318712⟩,
  ⟨4069460,4318625⟩,
  ⟨4069368,4318537⟩,
  ⟨4069276,4318450⟩
]

theorem screenB536700Block05024_05056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05024 screenB536700Boundary05056 screenB536700Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5024 screenB536700Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05056_05088 : List CellEndpoint := [
  ⟨4069183,4318363⟩,
  ⟨4069091,4318275⟩,
  ⟨4068999,4318188⟩,
  ⟨4068907,4318101⟩,
  ⟨4068815,4318013⟩,
  ⟨4068723,4317926⟩,
  ⟨4068631,4317839⟩,
  ⟨4068539,4317752⟩,
  ⟨4068447,4317665⟩,
  ⟨4068355,4317577⟩,
  ⟨4068263,4317490⟩,
  ⟨4068171,4317403⟩,
  ⟨4068079,4317316⟩,
  ⟨4067987,4317229⟩,
  ⟨4067895,4317142⟩,
  ⟨4067803,4317055⟩,
  ⟨4067711,4316967⟩,
  ⟨4067619,4316880⟩,
  ⟨4067527,4316793⟩,
  ⟨4067435,4316706⟩,
  ⟨4067343,4316619⟩,
  ⟨4067252,4316532⟩,
  ⟨4067160,4316445⟩,
  ⟨4067068,4316358⟩,
  ⟨4066976,4316271⟩,
  ⟨4066884,4316184⟩,
  ⟨4066793,4316098⟩,
  ⟨4066701,4316011⟩,
  ⟨4066609,4315924⟩,
  ⟨4066517,4315837⟩,
  ⟨4066426,4315750⟩,
  ⟨4066334,4315663⟩
]

theorem screenB536700Block05056_05088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05056 screenB536700Boundary05088 screenB536700Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5056 screenB536700Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows05088_05120 : List CellEndpoint := [
  ⟨4066242,4315576⟩,
  ⟨4066151,4315489⟩,
  ⟨4066059,4315403⟩,
  ⟨4065968,4315316⟩,
  ⟨4065876,4315229⟩,
  ⟨4065784,4315142⟩,
  ⟨4065693,4315056⟩,
  ⟨4065601,4314969⟩,
  ⟨4065510,4314882⟩,
  ⟨4065418,4314795⟩,
  ⟨4065327,4314709⟩,
  ⟨4065235,4314622⟩,
  ⟨4065144,4314536⟩,
  ⟨4065052,4314449⟩,
  ⟨4064961,4314362⟩,
  ⟨4064869,4314276⟩,
  ⟨4064778,4314189⟩,
  ⟨4064687,4314102⟩,
  ⟨4064595,4314016⟩,
  ⟨4064504,4313929⟩,
  ⟨4064413,4313843⟩,
  ⟨4064321,4313756⟩,
  ⟨4064230,4313670⟩,
  ⟨4064139,4313583⟩,
  ⟨4064047,4313497⟩,
  ⟨4063956,4313410⟩,
  ⟨4063865,4313324⟩,
  ⟨4063774,4313238⟩,
  ⟨4063682,4313151⟩,
  ⟨4063591,4313065⟩,
  ⟨4063500,4312978⟩,
  ⟨4063409,4312892⟩
]

theorem screenB536700Block05088_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05088 screenB536700Boundary05120 screenB536700Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 5088 screenB536700Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows04096_04160 : List CellEndpoint := screenB536700Rows04096_04128++screenB536700Rows04128_04160
theorem screenB536700Block04096_04160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary04160 screenB536700Rows04096_04160 :=
  screenB536700Block04096_04128.append screenB536700Block04128_04160

def screenB536700Rows04160_04224 : List CellEndpoint := screenB536700Rows04160_04192++screenB536700Rows04192_04224
theorem screenB536700Block04160_04224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04160 screenB536700Boundary04224 screenB536700Rows04160_04224 :=
  screenB536700Block04160_04192.append screenB536700Block04192_04224

def screenB536700Rows04096_04224 : List CellEndpoint := screenB536700Rows04096_04160++screenB536700Rows04160_04224
theorem screenB536700Block04096_04224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary04224 screenB536700Rows04096_04224 :=
  screenB536700Block04096_04160.append screenB536700Block04160_04224

def screenB536700Rows04224_04288 : List CellEndpoint := screenB536700Rows04224_04256++screenB536700Rows04256_04288
theorem screenB536700Block04224_04288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04224 screenB536700Boundary04288 screenB536700Rows04224_04288 :=
  screenB536700Block04224_04256.append screenB536700Block04256_04288

def screenB536700Rows04288_04352 : List CellEndpoint := screenB536700Rows04288_04320++screenB536700Rows04320_04352
theorem screenB536700Block04288_04352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04288 screenB536700Boundary04352 screenB536700Rows04288_04352 :=
  screenB536700Block04288_04320.append screenB536700Block04320_04352

def screenB536700Rows04224_04352 : List CellEndpoint := screenB536700Rows04224_04288++screenB536700Rows04288_04352
theorem screenB536700Block04224_04352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04224 screenB536700Boundary04352 screenB536700Rows04224_04352 :=
  screenB536700Block04224_04288.append screenB536700Block04288_04352

def screenB536700Rows04096_04352 : List CellEndpoint := screenB536700Rows04096_04224++screenB536700Rows04224_04352
theorem screenB536700Block04096_04352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary04352 screenB536700Rows04096_04352 :=
  screenB536700Block04096_04224.append screenB536700Block04224_04352

def screenB536700Rows04352_04416 : List CellEndpoint := screenB536700Rows04352_04384++screenB536700Rows04384_04416
theorem screenB536700Block04352_04416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04352 screenB536700Boundary04416 screenB536700Rows04352_04416 :=
  screenB536700Block04352_04384.append screenB536700Block04384_04416

def screenB536700Rows04416_04480 : List CellEndpoint := screenB536700Rows04416_04448++screenB536700Rows04448_04480
theorem screenB536700Block04416_04480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04416 screenB536700Boundary04480 screenB536700Rows04416_04480 :=
  screenB536700Block04416_04448.append screenB536700Block04448_04480

def screenB536700Rows04352_04480 : List CellEndpoint := screenB536700Rows04352_04416++screenB536700Rows04416_04480
theorem screenB536700Block04352_04480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04352 screenB536700Boundary04480 screenB536700Rows04352_04480 :=
  screenB536700Block04352_04416.append screenB536700Block04416_04480

def screenB536700Rows04480_04544 : List CellEndpoint := screenB536700Rows04480_04512++screenB536700Rows04512_04544
theorem screenB536700Block04480_04544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04480 screenB536700Boundary04544 screenB536700Rows04480_04544 :=
  screenB536700Block04480_04512.append screenB536700Block04512_04544

def screenB536700Rows04544_04608 : List CellEndpoint := screenB536700Rows04544_04576++screenB536700Rows04576_04608
theorem screenB536700Block04544_04608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04544 screenB536700Boundary04608 screenB536700Rows04544_04608 :=
  screenB536700Block04544_04576.append screenB536700Block04576_04608

def screenB536700Rows04480_04608 : List CellEndpoint := screenB536700Rows04480_04544++screenB536700Rows04544_04608
theorem screenB536700Block04480_04608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04480 screenB536700Boundary04608 screenB536700Rows04480_04608 :=
  screenB536700Block04480_04544.append screenB536700Block04544_04608

def screenB536700Rows04352_04608 : List CellEndpoint := screenB536700Rows04352_04480++screenB536700Rows04480_04608
theorem screenB536700Block04352_04608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04352 screenB536700Boundary04608 screenB536700Rows04352_04608 :=
  screenB536700Block04352_04480.append screenB536700Block04480_04608

def screenB536700Rows04096_04608 : List CellEndpoint := screenB536700Rows04096_04352++screenB536700Rows04352_04608
theorem screenB536700Block04096_04608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary04608 screenB536700Rows04096_04608 :=
  screenB536700Block04096_04352.append screenB536700Block04352_04608

def screenB536700Rows04608_04672 : List CellEndpoint := screenB536700Rows04608_04640++screenB536700Rows04640_04672
theorem screenB536700Block04608_04672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04608 screenB536700Boundary04672 screenB536700Rows04608_04672 :=
  screenB536700Block04608_04640.append screenB536700Block04640_04672

def screenB536700Rows04672_04736 : List CellEndpoint := screenB536700Rows04672_04704++screenB536700Rows04704_04736
theorem screenB536700Block04672_04736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04672 screenB536700Boundary04736 screenB536700Rows04672_04736 :=
  screenB536700Block04672_04704.append screenB536700Block04704_04736

def screenB536700Rows04608_04736 : List CellEndpoint := screenB536700Rows04608_04672++screenB536700Rows04672_04736
theorem screenB536700Block04608_04736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04608 screenB536700Boundary04736 screenB536700Rows04608_04736 :=
  screenB536700Block04608_04672.append screenB536700Block04672_04736

def screenB536700Rows04736_04800 : List CellEndpoint := screenB536700Rows04736_04768++screenB536700Rows04768_04800
theorem screenB536700Block04736_04800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04736 screenB536700Boundary04800 screenB536700Rows04736_04800 :=
  screenB536700Block04736_04768.append screenB536700Block04768_04800

def screenB536700Rows04800_04864 : List CellEndpoint := screenB536700Rows04800_04832++screenB536700Rows04832_04864
theorem screenB536700Block04800_04864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04800 screenB536700Boundary04864 screenB536700Rows04800_04864 :=
  screenB536700Block04800_04832.append screenB536700Block04832_04864

def screenB536700Rows04736_04864 : List CellEndpoint := screenB536700Rows04736_04800++screenB536700Rows04800_04864
theorem screenB536700Block04736_04864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04736 screenB536700Boundary04864 screenB536700Rows04736_04864 :=
  screenB536700Block04736_04800.append screenB536700Block04800_04864

def screenB536700Rows04608_04864 : List CellEndpoint := screenB536700Rows04608_04736++screenB536700Rows04736_04864
theorem screenB536700Block04608_04864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04608 screenB536700Boundary04864 screenB536700Rows04608_04864 :=
  screenB536700Block04608_04736.append screenB536700Block04736_04864

def screenB536700Rows04864_04928 : List CellEndpoint := screenB536700Rows04864_04896++screenB536700Rows04896_04928
theorem screenB536700Block04864_04928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04864 screenB536700Boundary04928 screenB536700Rows04864_04928 :=
  screenB536700Block04864_04896.append screenB536700Block04896_04928

def screenB536700Rows04928_04992 : List CellEndpoint := screenB536700Rows04928_04960++screenB536700Rows04960_04992
theorem screenB536700Block04928_04992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04928 screenB536700Boundary04992 screenB536700Rows04928_04992 :=
  screenB536700Block04928_04960.append screenB536700Block04960_04992

def screenB536700Rows04864_04992 : List CellEndpoint := screenB536700Rows04864_04928++screenB536700Rows04928_04992
theorem screenB536700Block04864_04992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04864 screenB536700Boundary04992 screenB536700Rows04864_04992 :=
  screenB536700Block04864_04928.append screenB536700Block04928_04992

def screenB536700Rows04992_05056 : List CellEndpoint := screenB536700Rows04992_05024++screenB536700Rows05024_05056
theorem screenB536700Block04992_05056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04992 screenB536700Boundary05056 screenB536700Rows04992_05056 :=
  screenB536700Block04992_05024.append screenB536700Block05024_05056

def screenB536700Rows05056_05120 : List CellEndpoint := screenB536700Rows05056_05088++screenB536700Rows05088_05120
theorem screenB536700Block05056_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary05056 screenB536700Boundary05120 screenB536700Rows05056_05120 :=
  screenB536700Block05056_05088.append screenB536700Block05088_05120

def screenB536700Rows04992_05120 : List CellEndpoint := screenB536700Rows04992_05056++screenB536700Rows05056_05120
theorem screenB536700Block04992_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04992 screenB536700Boundary05120 screenB536700Rows04992_05120 :=
  screenB536700Block04992_05056.append screenB536700Block05056_05120

def screenB536700Rows04864_05120 : List CellEndpoint := screenB536700Rows04864_04992++screenB536700Rows04992_05120
theorem screenB536700Block04864_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04864 screenB536700Boundary05120 screenB536700Rows04864_05120 :=
  screenB536700Block04864_04992.append screenB536700Block04992_05120

def screenB536700Rows04608_05120 : List CellEndpoint := screenB536700Rows04608_04864++screenB536700Rows04864_05120
theorem screenB536700Block04608_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04608 screenB536700Boundary05120 screenB536700Rows04608_05120 :=
  screenB536700Block04608_04864.append screenB536700Block04864_05120

def screenB536700Rows04096_05120 : List CellEndpoint := screenB536700Rows04096_04608++screenB536700Rows04608_05120
theorem screenB536700Block04096_05120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary05120 screenB536700Rows04096_05120 :=
  screenB536700Block04096_04608.append screenB536700Block04608_05120

end V8.RealModel.ScreenGrid
