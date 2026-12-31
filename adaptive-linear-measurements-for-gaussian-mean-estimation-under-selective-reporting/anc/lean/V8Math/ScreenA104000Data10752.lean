import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows10752_10784 : List CellEndpoint := [
  ⟨3230123,3536615⟩,
  ⟨3230068,3536566⟩,
  ⟨3230013,3536516⟩,
  ⟨3229958,3536467⟩,
  ⟨3229903,3536418⟩,
  ⟨3229849,3536369⟩,
  ⟨3229794,3536320⟩,
  ⟨3229739,3536271⟩,
  ⟨3229684,3536222⟩,
  ⟨3229629,3536173⟩,
  ⟨3229574,3536124⟩,
  ⟨3229519,3536075⟩,
  ⟨3229465,3536025⟩,
  ⟨3229410,3535976⟩,
  ⟨3229355,3535927⟩,
  ⟨3229300,3535878⟩,
  ⟨3229245,3535829⟩,
  ⟨3229190,3535780⟩,
  ⟨3229136,3535731⟩,
  ⟨3229081,3535682⟩,
  ⟨3229026,3535633⟩,
  ⟨3228971,3535584⟩,
  ⟨3228916,3535535⟩,
  ⟨3228861,3535486⟩,
  ⟨3228807,3535437⟩,
  ⟨3228752,3535388⟩,
  ⟨3228697,3535339⟩,
  ⟨3228642,3535290⟩,
  ⟨3228587,3535241⟩,
  ⟨3228533,3535192⟩,
  ⟨3228478,3535143⟩,
  ⟨3228423,3535094⟩
]

theorem screenA104000Block10752_10784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10752 screenA104000Boundary10784 screenA104000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10752 screenA104000Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10784_10816 : List CellEndpoint := [
  ⟨3228368,3535045⟩,
  ⟨3228314,3534996⟩,
  ⟨3228259,3534947⟩,
  ⟨3228204,3534898⟩,
  ⟨3228149,3534849⟩,
  ⟨3228094,3534800⟩,
  ⟨3228040,3534751⟩,
  ⟨3227985,3534702⟩,
  ⟨3227930,3534653⟩,
  ⟨3227876,3534604⟩,
  ⟨3227821,3534555⟩,
  ⟨3227766,3534506⟩,
  ⟨3227711,3534457⟩,
  ⟨3227657,3534408⟩,
  ⟨3227602,3534359⟩,
  ⟨3227547,3534310⟩,
  ⟨3227492,3534261⟩,
  ⟨3227438,3534212⟩,
  ⟨3227383,3534163⟩,
  ⟨3227328,3534114⟩,
  ⟨3227274,3534065⟩,
  ⟨3227219,3534016⟩,
  ⟨3227164,3533967⟩,
  ⟨3227110,3533918⟩,
  ⟨3227055,3533870⟩,
  ⟨3227000,3533821⟩,
  ⟨3226946,3533772⟩,
  ⟨3226891,3533723⟩,
  ⟨3226836,3533674⟩,
  ⟨3226782,3533625⟩,
  ⟨3226727,3533576⟩,
  ⟨3226672,3533527⟩
]

theorem screenA104000Block10784_10816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10784 screenA104000Boundary10816 screenA104000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10784 screenA104000Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10816_10848 : List CellEndpoint := [
  ⟨3226618,3533478⟩,
  ⟨3226563,3533429⟩,
  ⟨3226508,3533381⟩,
  ⟨3226454,3533332⟩,
  ⟨3226399,3533283⟩,
  ⟨3226344,3533234⟩,
  ⟨3226290,3533185⟩,
  ⟨3226235,3533136⟩,
  ⟨3226180,3533087⟩,
  ⟨3226126,3533039⟩,
  ⟨3226071,3532990⟩,
  ⟨3226017,3532941⟩,
  ⟨3225962,3532892⟩,
  ⟨3225907,3532843⟩,
  ⟨3225853,3532794⟩,
  ⟨3225798,3532746⟩,
  ⟨3225744,3532697⟩,
  ⟨3225689,3532648⟩,
  ⟨3225634,3532599⟩,
  ⟨3225580,3532550⟩,
  ⟨3225525,3532502⟩,
  ⟨3225471,3532453⟩,
  ⟨3225416,3532404⟩,
  ⟨3225362,3532355⟩,
  ⟨3225307,3532306⟩,
  ⟨3225253,3532258⟩,
  ⟨3225198,3532209⟩,
  ⟨3225143,3532160⟩,
  ⟨3225089,3532111⟩,
  ⟨3225034,3532062⟩,
  ⟨3224980,3532014⟩,
  ⟨3224925,3531965⟩
]

theorem screenA104000Block10816_10848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10816 screenA104000Boundary10848 screenA104000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10816 screenA104000Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10848_10880 : List CellEndpoint := [
  ⟨3224871,3531916⟩,
  ⟨3224816,3531867⟩,
  ⟨3224762,3531819⟩,
  ⟨3224707,3531770⟩,
  ⟨3224653,3531721⟩,
  ⟨3224598,3531672⟩,
  ⟨3224544,3531624⟩,
  ⟨3224489,3531575⟩,
  ⟨3224435,3531526⟩,
  ⟨3224380,3531478⟩,
  ⟨3224326,3531429⟩,
  ⟨3224271,3531380⟩,
  ⟨3224217,3531331⟩,
  ⟨3224162,3531283⟩,
  ⟨3224108,3531234⟩,
  ⟨3224053,3531185⟩,
  ⟨3223999,3531137⟩,
  ⟨3223944,3531088⟩,
  ⟨3223890,3531039⟩,
  ⟨3223835,3530991⟩,
  ⟨3223781,3530942⟩,
  ⟨3223726,3530893⟩,
  ⟨3223672,3530845⟩,
  ⟨3223618,3530796⟩,
  ⟨3223563,3530747⟩,
  ⟨3223509,3530699⟩,
  ⟨3223454,3530650⟩,
  ⟨3223400,3530601⟩,
  ⟨3223345,3530553⟩,
  ⟨3223291,3530504⟩,
  ⟨3223237,3530455⟩,
  ⟨3223182,3530407⟩
]

theorem screenA104000Block10848_10880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10848 screenA104000Boundary10880 screenA104000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10848 screenA104000Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10880_10912 : List CellEndpoint := [
  ⟨3223128,3530358⟩,
  ⟨3223073,3530309⟩,
  ⟨3223019,3530261⟩,
  ⟨3222965,3530212⟩,
  ⟨3222910,3530164⟩,
  ⟨3222856,3530115⟩,
  ⟨3222801,3530066⟩,
  ⟨3222747,3530018⟩,
  ⟨3222693,3529969⟩,
  ⟨3222638,3529921⟩,
  ⟨3222584,3529872⟩,
  ⟨3222529,3529823⟩,
  ⟨3222475,3529775⟩,
  ⟨3222421,3529726⟩,
  ⟨3222366,3529678⟩,
  ⟨3222312,3529629⟩,
  ⟨3222258,3529580⟩,
  ⟨3222203,3529532⟩,
  ⟨3222149,3529483⟩,
  ⟨3222095,3529435⟩,
  ⟨3222040,3529386⟩,
  ⟨3221986,3529338⟩,
  ⟨3221932,3529289⟩,
  ⟨3221877,3529241⟩,
  ⟨3221823,3529192⟩,
  ⟨3221769,3529143⟩,
  ⟨3221714,3529095⟩,
  ⟨3221660,3529046⟩,
  ⟨3221606,3528998⟩,
  ⟨3221551,3528949⟩,
  ⟨3221497,3528901⟩,
  ⟨3221443,3528852⟩
]

theorem screenA104000Block10880_10912 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10880 screenA104000Boundary10912 screenA104000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10880 screenA104000Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10912_10944 : List CellEndpoint := [
  ⟨3221389,3528804⟩,
  ⟨3221334,3528755⟩,
  ⟨3221280,3528707⟩,
  ⟨3221226,3528658⟩,
  ⟨3221171,3528610⟩,
  ⟨3221117,3528561⟩,
  ⟨3221063,3528513⟩,
  ⟨3221009,3528464⟩,
  ⟨3220954,3528416⟩,
  ⟨3220900,3528367⟩,
  ⟨3220846,3528319⟩,
  ⟨3220792,3528271⟩,
  ⟨3220737,3528222⟩,
  ⟨3220683,3528174⟩,
  ⟨3220629,3528125⟩,
  ⟨3220575,3528077⟩,
  ⟨3220520,3528028⟩,
  ⟨3220466,3527980⟩,
  ⟨3220412,3527931⟩,
  ⟨3220358,3527883⟩,
  ⟨3220304,3527835⟩,
  ⟨3220249,3527786⟩,
  ⟨3220195,3527738⟩,
  ⟨3220141,3527689⟩,
  ⟨3220087,3527641⟩,
  ⟨3220033,3527592⟩,
  ⟨3219978,3527544⟩,
  ⟨3219924,3527496⟩,
  ⟨3219870,3527447⟩,
  ⟨3219816,3527399⟩,
  ⟨3219762,3527350⟩,
  ⟨3219707,3527302⟩
]

theorem screenA104000Block10912_10944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10912 screenA104000Boundary10944 screenA104000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10912 screenA104000Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10944_10976 : List CellEndpoint := [
  ⟨3219653,3527254⟩,
  ⟨3219599,3527205⟩,
  ⟨3219545,3527157⟩,
  ⟨3219491,3527108⟩,
  ⟨3219437,3527060⟩,
  ⟨3219382,3527012⟩,
  ⟨3219328,3526963⟩,
  ⟨3219274,3526915⟩,
  ⟨3219220,3526867⟩,
  ⟨3219166,3526818⟩,
  ⟨3219112,3526770⟩,
  ⟨3219058,3526722⟩,
  ⟨3219004,3526673⟩,
  ⟨3218949,3526625⟩,
  ⟨3218895,3526577⟩,
  ⟨3218841,3526528⟩,
  ⟨3218787,3526480⟩,
  ⟨3218733,3526432⟩,
  ⟨3218679,3526383⟩,
  ⟨3218625,3526335⟩,
  ⟨3218571,3526287⟩,
  ⟨3218517,3526238⟩,
  ⟨3218463,3526190⟩,
  ⟨3218408,3526142⟩,
  ⟨3218354,3526094⟩,
  ⟨3218300,3526045⟩,
  ⟨3218246,3525997⟩,
  ⟨3218192,3525949⟩,
  ⟨3218138,3525900⟩,
  ⟨3218084,3525852⟩,
  ⟨3218030,3525804⟩,
  ⟨3217976,3525756⟩
]

theorem screenA104000Block10944_10976 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10944 screenA104000Boundary10976 screenA104000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10944 screenA104000Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10976_11008 : List CellEndpoint := [
  ⟨3217922,3525707⟩,
  ⟨3217868,3525659⟩,
  ⟨3217814,3525611⟩,
  ⟨3217760,3525563⟩,
  ⟨3217706,3525514⟩,
  ⟨3217652,3525466⟩,
  ⟨3217598,3525418⟩,
  ⟨3217544,3525370⟩,
  ⟨3217490,3525321⟩,
  ⟨3217436,3525273⟩,
  ⟨3217382,3525225⟩,
  ⟨3217328,3525177⟩,
  ⟨3217274,3525128⟩,
  ⟨3217220,3525080⟩,
  ⟨3217166,3525032⟩,
  ⟨3217112,3524984⟩,
  ⟨3217058,3524936⟩,
  ⟨3217004,3524887⟩,
  ⟨3216950,3524839⟩,
  ⟨3216896,3524791⟩,
  ⟨3216842,3524743⟩,
  ⟨3216788,3524695⟩,
  ⟨3216734,3524647⟩,
  ⟨3216680,3524598⟩,
  ⟨3216626,3524550⟩,
  ⟨3216572,3524502⟩,
  ⟨3216518,3524454⟩,
  ⟨3216464,3524406⟩,
  ⟨3216410,3524358⟩,
  ⟨3216356,3524309⟩,
  ⟨3216302,3524261⟩,
  ⟨3216248,3524213⟩
]

theorem screenA104000Block10976_11008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10976 screenA104000Boundary11008 screenA104000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10976 screenA104000Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11008_11040 : List CellEndpoint := [
  ⟨3216194,3524165⟩,
  ⟨3216140,3524117⟩,
  ⟨3216086,3524069⟩,
  ⟨3216032,3524021⟩,
  ⟨3215978,3523972⟩,
  ⟨3215924,3523924⟩,
  ⟨3215871,3523876⟩,
  ⟨3215817,3523828⟩,
  ⟨3215763,3523780⟩,
  ⟨3215709,3523732⟩,
  ⟨3215655,3523684⟩,
  ⟨3215601,3523636⟩,
  ⟨3215547,3523588⟩,
  ⟨3215493,3523539⟩,
  ⟨3215439,3523491⟩,
  ⟨3215385,3523443⟩,
  ⟨3215332,3523395⟩,
  ⟨3215278,3523347⟩,
  ⟨3215224,3523299⟩,
  ⟨3215170,3523251⟩,
  ⟨3215116,3523203⟩,
  ⟨3215062,3523155⟩,
  ⟨3215008,3523107⟩,
  ⟨3214955,3523059⟩,
  ⟨3214901,3523011⟩,
  ⟨3214847,3522963⟩,
  ⟨3214793,3522915⟩,
  ⟨3214739,3522867⟩,
  ⟨3214685,3522819⟩,
  ⟨3214632,3522770⟩,
  ⟨3214578,3522722⟩,
  ⟨3214524,3522674⟩
]

theorem screenA104000Block11008_11040 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11008 screenA104000Boundary11040 screenA104000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11008 screenA104000Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11040_11072 : List CellEndpoint := [
  ⟨3214470,3522626⟩,
  ⟨3214416,3522578⟩,
  ⟨3214362,3522530⟩,
  ⟨3214309,3522482⟩,
  ⟨3214255,3522434⟩,
  ⟨3214201,3522386⟩,
  ⟨3214147,3522338⟩,
  ⟨3214093,3522290⟩,
  ⟨3214040,3522242⟩,
  ⟨3213986,3522194⟩,
  ⟨3213932,3522146⟩,
  ⟨3213878,3522098⟩,
  ⟨3213825,3522050⟩,
  ⟨3213771,3522002⟩,
  ⟨3213717,3521955⟩,
  ⟨3213663,3521907⟩,
  ⟨3213610,3521859⟩,
  ⟨3213556,3521811⟩,
  ⟨3213502,3521763⟩,
  ⟨3213448,3521715⟩,
  ⟨3213395,3521667⟩,
  ⟨3213341,3521619⟩,
  ⟨3213287,3521571⟩,
  ⟨3213233,3521523⟩,
  ⟨3213180,3521475⟩,
  ⟨3213126,3521427⟩,
  ⟨3213072,3521379⟩,
  ⟨3213019,3521331⟩,
  ⟨3212965,3521283⟩,
  ⟨3212911,3521235⟩,
  ⟨3212857,3521188⟩,
  ⟨3212804,3521140⟩
]

theorem screenA104000Block11040_11072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11040 screenA104000Boundary11072 screenA104000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11040 screenA104000Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11072_11104 : List CellEndpoint := [
  ⟨3212750,3521092⟩,
  ⟨3212696,3521044⟩,
  ⟨3212643,3520996⟩,
  ⟨3212589,3520948⟩,
  ⟨3212535,3520900⟩,
  ⟨3212482,3520852⟩,
  ⟨3212428,3520804⟩,
  ⟨3212374,3520757⟩,
  ⟨3212321,3520709⟩,
  ⟨3212267,3520661⟩,
  ⟨3212213,3520613⟩,
  ⟨3212160,3520565⟩,
  ⟨3212106,3520517⟩,
  ⟨3212052,3520469⟩,
  ⟨3211999,3520422⟩,
  ⟨3211945,3520374⟩,
  ⟨3211891,3520326⟩,
  ⟨3211838,3520278⟩,
  ⟨3211784,3520230⟩,
  ⟨3211731,3520182⟩,
  ⟨3211677,3520135⟩,
  ⟨3211623,3520087⟩,
  ⟨3211570,3520039⟩,
  ⟨3211516,3519991⟩,
  ⟨3211462,3519943⟩,
  ⟨3211409,3519895⟩,
  ⟨3211355,3519848⟩,
  ⟨3211302,3519800⟩,
  ⟨3211248,3519752⟩,
  ⟨3211194,3519704⟩,
  ⟨3211141,3519657⟩,
  ⟨3211087,3519609⟩
]

theorem screenA104000Block11072_11104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11072 screenA104000Boundary11104 screenA104000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11072 screenA104000Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11104_11136 : List CellEndpoint := [
  ⟨3211034,3519561⟩,
  ⟨3210980,3519513⟩,
  ⟨3210927,3519465⟩,
  ⟨3210873,3519418⟩,
  ⟨3210819,3519370⟩,
  ⟨3210766,3519322⟩,
  ⟨3210712,3519274⟩,
  ⟨3210659,3519227⟩,
  ⟨3210605,3519179⟩,
  ⟨3210552,3519131⟩,
  ⟨3210498,3519083⟩,
  ⟨3210444,3519036⟩,
  ⟨3210391,3518988⟩,
  ⟨3210337,3518940⟩,
  ⟨3210284,3518892⟩,
  ⟨3210230,3518845⟩,
  ⟨3210177,3518797⟩,
  ⟨3210123,3518749⟩,
  ⟨3210070,3518702⟩,
  ⟨3210016,3518654⟩,
  ⟨3209963,3518606⟩,
  ⟨3209909,3518558⟩,
  ⟨3209856,3518511⟩,
  ⟨3209802,3518463⟩,
  ⟨3209749,3518415⟩,
  ⟨3209695,3518368⟩,
  ⟨3209642,3518320⟩,
  ⟨3209588,3518272⟩,
  ⟨3209535,3518225⟩,
  ⟨3209481,3518177⟩,
  ⟨3209428,3518129⟩,
  ⟨3209374,3518082⟩
]

theorem screenA104000Block11104_11136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11104 screenA104000Boundary11136 screenA104000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11104 screenA104000Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11136_11168 : List CellEndpoint := [
  ⟨3209321,3518034⟩,
  ⟨3209267,3517986⟩,
  ⟨3209214,3517939⟩,
  ⟨3209160,3517891⟩,
  ⟨3209107,3517843⟩,
  ⟨3209053,3517796⟩,
  ⟨3209000,3517748⟩,
  ⟨3208947,3517700⟩,
  ⟨3208893,3517653⟩,
  ⟨3208840,3517605⟩,
  ⟨3208786,3517558⟩,
  ⟨3208733,3517510⟩,
  ⟨3208679,3517462⟩,
  ⟨3208626,3517415⟩,
  ⟨3208573,3517367⟩,
  ⟨3208519,3517319⟩,
  ⟨3208466,3517272⟩,
  ⟨3208412,3517224⟩,
  ⟨3208359,3517177⟩,
  ⟨3208305,3517129⟩,
  ⟨3208252,3517082⟩,
  ⟨3208199,3517034⟩,
  ⟨3208145,3516986⟩,
  ⟨3208092,3516939⟩,
  ⟨3208039,3516891⟩,
  ⟨3207985,3516844⟩,
  ⟨3207932,3516796⟩,
  ⟨3207878,3516749⟩,
  ⟨3207825,3516701⟩,
  ⟨3207772,3516653⟩,
  ⟨3207718,3516606⟩,
  ⟨3207665,3516558⟩
]

theorem screenA104000Block11136_11168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11136 screenA104000Boundary11168 screenA104000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11136 screenA104000Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11168_11200 : List CellEndpoint := [
  ⟨3207612,3516511⟩,
  ⟨3207558,3516463⟩,
  ⟨3207505,3516416⟩,
  ⟨3207452,3516368⟩,
  ⟨3207398,3516321⟩,
  ⟨3207345,3516273⟩,
  ⟨3207292,3516226⟩,
  ⟨3207238,3516178⟩,
  ⟨3207185,3516131⟩,
  ⟨3207132,3516083⟩,
  ⟨3207078,3516036⟩,
  ⟨3207025,3515988⟩,
  ⟨3206972,3515941⟩,
  ⟨3206918,3515893⟩,
  ⟨3206865,3515846⟩,
  ⟨3206812,3515798⟩,
  ⟨3206759,3515751⟩,
  ⟨3206705,3515703⟩,
  ⟨3206652,3515656⟩,
  ⟨3206599,3515608⟩,
  ⟨3206545,3515561⟩,
  ⟨3206492,3515513⟩,
  ⟨3206439,3515466⟩,
  ⟨3206386,3515418⟩,
  ⟨3206332,3515371⟩,
  ⟨3206279,3515323⟩,
  ⟨3206226,3515276⟩,
  ⟨3206173,3515229⟩,
  ⟨3206119,3515181⟩,
  ⟨3206066,3515134⟩,
  ⟨3206013,3515086⟩,
  ⟨3205960,3515039⟩
]

theorem screenA104000Block11168_11200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11168 screenA104000Boundary11200 screenA104000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11168 screenA104000Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11200_11232 : List CellEndpoint := [
  ⟨3205906,3514991⟩,
  ⟨3205853,3514944⟩,
  ⟨3205800,3514897⟩,
  ⟨3205747,3514849⟩,
  ⟨3205693,3514802⟩,
  ⟨3205640,3514754⟩,
  ⟨3205587,3514707⟩,
  ⟨3205534,3514660⟩,
  ⟨3205481,3514612⟩,
  ⟨3205427,3514565⟩,
  ⟨3205374,3514517⟩,
  ⟨3205321,3514470⟩,
  ⟨3205268,3514423⟩,
  ⟨3205215,3514375⟩,
  ⟨3205161,3514328⟩,
  ⟨3205108,3514280⟩,
  ⟨3205055,3514233⟩,
  ⟨3205002,3514186⟩,
  ⟨3204949,3514138⟩,
  ⟨3204896,3514091⟩,
  ⟨3204842,3514044⟩,
  ⟨3204789,3513996⟩,
  ⟨3204736,3513949⟩,
  ⟨3204683,3513902⟩,
  ⟨3204630,3513854⟩,
  ⟨3204577,3513807⟩,
  ⟨3204523,3513760⟩,
  ⟨3204470,3513712⟩,
  ⟨3204417,3513665⟩,
  ⟨3204364,3513618⟩,
  ⟨3204311,3513570⟩,
  ⟨3204258,3513523⟩
]

theorem screenA104000Block11200_11232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11200 screenA104000Boundary11232 screenA104000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11200 screenA104000Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows11232_11264 : List CellEndpoint := [
  ⟨3204205,3513476⟩,
  ⟨3204151,3513428⟩,
  ⟨3204098,3513381⟩,
  ⟨3204045,3513334⟩,
  ⟨3203992,3513287⟩,
  ⟨3203939,3513239⟩,
  ⟨3203886,3513192⟩,
  ⟨3203833,3513145⟩,
  ⟨3203780,3513097⟩,
  ⟨3203727,3513050⟩,
  ⟨3203674,3513003⟩,
  ⟨3203620,3512956⟩,
  ⟨3203567,3512908⟩,
  ⟨3203514,3512861⟩,
  ⟨3203461,3512814⟩,
  ⟨3203408,3512767⟩,
  ⟨3203355,3512719⟩,
  ⟨3203302,3512672⟩,
  ⟨3203249,3512625⟩,
  ⟨3203196,3512578⟩,
  ⟨3203143,3512530⟩,
  ⟨3203090,3512483⟩,
  ⟨3203037,3512436⟩,
  ⟨3202984,3512389⟩,
  ⟨3202931,3512341⟩,
  ⟨3202878,3512294⟩,
  ⟨3202825,3512247⟩,
  ⟨3202772,3512200⟩,
  ⟨3202718,3512153⟩,
  ⟨3202665,3512105⟩,
  ⟨3202612,3512058⟩,
  ⟨3202559,3512011⟩
]

theorem screenA104000Block11232_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11232 screenA104000Boundary11264 screenA104000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 11232 screenA104000Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10752_10816 : List CellEndpoint := screenA104000Rows10752_10784++screenA104000Rows10784_10816
theorem screenA104000Block10752_10816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10752 screenA104000Boundary10816 screenA104000Rows10752_10816 :=
  screenA104000Block10752_10784.append screenA104000Block10784_10816

def screenA104000Rows10816_10880 : List CellEndpoint := screenA104000Rows10816_10848++screenA104000Rows10848_10880
theorem screenA104000Block10816_10880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10816 screenA104000Boundary10880 screenA104000Rows10816_10880 :=
  screenA104000Block10816_10848.append screenA104000Block10848_10880

def screenA104000Rows10752_10880 : List CellEndpoint := screenA104000Rows10752_10816++screenA104000Rows10816_10880
theorem screenA104000Block10752_10880 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10752 screenA104000Boundary10880 screenA104000Rows10752_10880 :=
  screenA104000Block10752_10816.append screenA104000Block10816_10880

def screenA104000Rows10880_10944 : List CellEndpoint := screenA104000Rows10880_10912++screenA104000Rows10912_10944
theorem screenA104000Block10880_10944 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10880 screenA104000Boundary10944 screenA104000Rows10880_10944 :=
  screenA104000Block10880_10912.append screenA104000Block10912_10944

def screenA104000Rows10944_11008 : List CellEndpoint := screenA104000Rows10944_10976++screenA104000Rows10976_11008
theorem screenA104000Block10944_11008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10944 screenA104000Boundary11008 screenA104000Rows10944_11008 :=
  screenA104000Block10944_10976.append screenA104000Block10976_11008

def screenA104000Rows10880_11008 : List CellEndpoint := screenA104000Rows10880_10944++screenA104000Rows10944_11008
theorem screenA104000Block10880_11008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10880 screenA104000Boundary11008 screenA104000Rows10880_11008 :=
  screenA104000Block10880_10944.append screenA104000Block10944_11008

def screenA104000Rows10752_11008 : List CellEndpoint := screenA104000Rows10752_10880++screenA104000Rows10880_11008
theorem screenA104000Block10752_11008 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10752 screenA104000Boundary11008 screenA104000Rows10752_11008 :=
  screenA104000Block10752_10880.append screenA104000Block10880_11008

def screenA104000Rows11008_11072 : List CellEndpoint := screenA104000Rows11008_11040++screenA104000Rows11040_11072
theorem screenA104000Block11008_11072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11008 screenA104000Boundary11072 screenA104000Rows11008_11072 :=
  screenA104000Block11008_11040.append screenA104000Block11040_11072

def screenA104000Rows11072_11136 : List CellEndpoint := screenA104000Rows11072_11104++screenA104000Rows11104_11136
theorem screenA104000Block11072_11136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11072 screenA104000Boundary11136 screenA104000Rows11072_11136 :=
  screenA104000Block11072_11104.append screenA104000Block11104_11136

def screenA104000Rows11008_11136 : List CellEndpoint := screenA104000Rows11008_11072++screenA104000Rows11072_11136
theorem screenA104000Block11008_11136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11008 screenA104000Boundary11136 screenA104000Rows11008_11136 :=
  screenA104000Block11008_11072.append screenA104000Block11072_11136

def screenA104000Rows11136_11200 : List CellEndpoint := screenA104000Rows11136_11168++screenA104000Rows11168_11200
theorem screenA104000Block11136_11200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11136 screenA104000Boundary11200 screenA104000Rows11136_11200 :=
  screenA104000Block11136_11168.append screenA104000Block11168_11200

def screenA104000Rows11200_11264 : List CellEndpoint := screenA104000Rows11200_11232++screenA104000Rows11232_11264
theorem screenA104000Block11200_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11200 screenA104000Boundary11264 screenA104000Rows11200_11264 :=
  screenA104000Block11200_11232.append screenA104000Block11232_11264

def screenA104000Rows11136_11264 : List CellEndpoint := screenA104000Rows11136_11200++screenA104000Rows11200_11264
theorem screenA104000Block11136_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11136 screenA104000Boundary11264 screenA104000Rows11136_11264 :=
  screenA104000Block11136_11200.append screenA104000Block11200_11264

def screenA104000Rows11008_11264 : List CellEndpoint := screenA104000Rows11008_11136++screenA104000Rows11136_11264
theorem screenA104000Block11008_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11008 screenA104000Boundary11264 screenA104000Rows11008_11264 :=
  screenA104000Block11008_11136.append screenA104000Block11136_11264

def screenA104000Rows10752_11264 : List CellEndpoint := screenA104000Rows10752_11008++screenA104000Rows11008_11264
theorem screenA104000Block10752_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10752 screenA104000Boundary11264 screenA104000Rows10752_11264 :=
  screenA104000Block10752_11008.append screenA104000Block11008_11264

end V8.RealModel.ScreenGrid
