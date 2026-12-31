import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows04096_04128 : List CellEndpoint := [
  ⟨3756824,4023545⟩,
  ⟨3756702,4023430⟩,
  ⟨3756579,4023315⟩,
  ⟨3756457,4023201⟩,
  ⟨3756335,4023086⟩,
  ⟨3756213,4022971⟩,
  ⟨3756091,4022856⟩,
  ⟨3755969,4022741⟩,
  ⟨3755847,4022627⟩,
  ⟨3755725,4022512⟩,
  ⟨3755603,4022397⟩,
  ⟨3755481,4022282⟩,
  ⟨3755359,4022168⟩,
  ⟨3755237,4022053⟩,
  ⟨3755115,4021939⟩,
  ⟨3754993,4021824⟩,
  ⟨3754871,4021709⟩,
  ⟨3754750,4021595⟩,
  ⟨3754628,4021480⟩,
  ⟨3754506,4021366⟩,
  ⟨3754384,4021251⟩,
  ⟨3754263,4021137⟩,
  ⟨3754141,4021023⟩,
  ⟨3754019,4020908⟩,
  ⟨3753898,4020794⟩,
  ⟨3753776,4020679⟩,
  ⟨3753654,4020565⟩,
  ⟨3753533,4020451⟩,
  ⟨3753411,4020337⟩,
  ⟨3753290,4020222⟩,
  ⟨3753168,4020108⟩,
  ⟨3753047,4019994⟩
]

theorem screenA106600Block04096_04128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary04128 screenA106600Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4096 screenA106600Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04128_04160 : List CellEndpoint := [
  ⟨3752925,4019880⟩,
  ⟨3752804,4019766⟩,
  ⟨3752683,4019652⟩,
  ⟨3752561,4019538⟩,
  ⟨3752440,4019423⟩,
  ⟨3752319,4019309⟩,
  ⟨3752197,4019195⟩,
  ⟨3752076,4019081⟩,
  ⟨3751955,4018968⟩,
  ⟨3751834,4018854⟩,
  ⟨3751713,4018740⟩,
  ⟨3751592,4018626⟩,
  ⟨3751470,4018512⟩,
  ⟨3751349,4018398⟩,
  ⟨3751228,4018284⟩,
  ⟨3751107,4018170⟩,
  ⟨3750986,4018057⟩,
  ⟨3750865,4017943⟩,
  ⟨3750744,4017829⟩,
  ⟨3750623,4017716⟩,
  ⟨3750502,4017602⟩,
  ⟨3750382,4017488⟩,
  ⟨3750261,4017375⟩,
  ⟨3750140,4017261⟩,
  ⟨3750019,4017147⟩,
  ⟨3749898,4017034⟩,
  ⟨3749778,4016920⟩,
  ⟨3749657,4016807⟩,
  ⟨3749536,4016693⟩,
  ⟨3749415,4016580⟩,
  ⟨3749295,4016467⟩,
  ⟨3749174,4016353⟩
]

theorem screenA106600Block04128_04160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04128 screenA106600Boundary04160 screenA106600Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4128 screenA106600Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04160_04192 : List CellEndpoint := [
  ⟨3749054,4016240⟩,
  ⟨3748933,4016126⟩,
  ⟨3748812,4016013⟩,
  ⟨3748692,4015900⟩,
  ⟨3748571,4015787⟩,
  ⟨3748451,4015673⟩,
  ⟨3748330,4015560⟩,
  ⟨3748210,4015447⟩,
  ⟨3748090,4015334⟩,
  ⟨3747969,4015221⟩,
  ⟨3747849,4015107⟩,
  ⟨3747729,4014994⟩,
  ⟨3747608,4014881⟩,
  ⟨3747488,4014768⟩,
  ⟨3747368,4014655⟩,
  ⟨3747248,4014542⟩,
  ⟨3747127,4014429⟩,
  ⟨3747007,4014316⟩,
  ⟨3746887,4014203⟩,
  ⟨3746767,4014090⟩,
  ⟨3746647,4013977⟩,
  ⟨3746527,4013865⟩,
  ⟨3746407,4013752⟩,
  ⟨3746287,4013639⟩,
  ⟨3746167,4013526⟩,
  ⟨3746047,4013413⟩,
  ⟨3745927,4013301⟩,
  ⟨3745807,4013188⟩,
  ⟨3745687,4013075⟩,
  ⟨3745567,4012963⟩,
  ⟨3745447,4012850⟩,
  ⟨3745327,4012737⟩
]

theorem screenA106600Block04160_04192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04160 screenA106600Boundary04192 screenA106600Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4160 screenA106600Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04192_04224 : List CellEndpoint := [
  ⟨3745208,4012625⟩,
  ⟨3745088,4012512⟩,
  ⟨3744968,4012400⟩,
  ⟨3744848,4012287⟩,
  ⟨3744729,4012175⟩,
  ⟨3744609,4012062⟩,
  ⟨3744489,4011950⟩,
  ⟨3744370,4011837⟩,
  ⟨3744250,4011725⟩,
  ⟨3744131,4011612⟩,
  ⟨3744011,4011500⟩,
  ⟨3743892,4011388⟩,
  ⟨3743772,4011275⟩,
  ⟨3743653,4011163⟩,
  ⟨3743533,4011051⟩,
  ⟨3743414,4010939⟩,
  ⟨3743294,4010826⟩,
  ⟨3743175,4010714⟩,
  ⟨3743056,4010602⟩,
  ⟨3742936,4010490⟩,
  ⟨3742817,4010378⟩,
  ⟨3742698,4010266⟩,
  ⟨3742578,4010154⟩,
  ⟨3742459,4010042⟩,
  ⟨3742340,4009930⟩,
  ⟨3742221,4009818⟩,
  ⟨3742102,4009706⟩,
  ⟨3741983,4009594⟩,
  ⟨3741864,4009482⟩,
  ⟨3741744,4009370⟩,
  ⟨3741625,4009258⟩,
  ⟨3741506,4009146⟩
]

theorem screenA106600Block04192_04224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04192 screenA106600Boundary04224 screenA106600Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4192 screenA106600Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04224_04256 : List CellEndpoint := [
  ⟨3741387,4009034⟩,
  ⟨3741268,4008922⟩,
  ⟨3741150,4008811⟩,
  ⟨3741031,4008699⟩,
  ⟨3740912,4008587⟩,
  ⟨3740793,4008475⟩,
  ⟨3740674,4008364⟩,
  ⟨3740555,4008252⟩,
  ⟨3740436,4008140⟩,
  ⟨3740318,4008029⟩,
  ⟨3740199,4007917⟩,
  ⟨3740080,4007806⟩,
  ⟨3739961,4007694⟩,
  ⟨3739843,4007582⟩,
  ⟨3739724,4007471⟩,
  ⟨3739605,4007360⟩,
  ⟨3739487,4007248⟩,
  ⟨3739368,4007137⟩,
  ⟨3739250,4007025⟩,
  ⟨3739131,4006914⟩,
  ⟨3739013,4006802⟩,
  ⟨3738894,4006691⟩,
  ⟨3738776,4006580⟩,
  ⟨3738657,4006468⟩,
  ⟨3738539,4006357⟩,
  ⟨3738421,4006246⟩,
  ⟨3738302,4006135⟩,
  ⟨3738184,4006024⟩,
  ⟨3738066,4005912⟩,
  ⟨3737947,4005801⟩,
  ⟨3737829,4005690⟩,
  ⟨3737711,4005579⟩
]

theorem screenA106600Block04224_04256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04224 screenA106600Boundary04256 screenA106600Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4224 screenA106600Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04256_04288 : List CellEndpoint := [
  ⟨3737593,4005468⟩,
  ⟨3737474,4005357⟩,
  ⟨3737356,4005246⟩,
  ⟨3737238,4005135⟩,
  ⟨3737120,4005024⟩,
  ⟨3737002,4004913⟩,
  ⟨3736884,4004802⟩,
  ⟨3736766,4004691⟩,
  ⟨3736648,4004580⟩,
  ⟨3736530,4004469⟩,
  ⟨3736412,4004358⟩,
  ⟨3736294,4004248⟩,
  ⟨3736176,4004137⟩,
  ⟨3736058,4004026⟩,
  ⟨3735940,4003915⟩,
  ⟨3735822,4003804⟩,
  ⟨3735705,4003694⟩,
  ⟨3735587,4003583⟩,
  ⟨3735469,4003472⟩,
  ⟨3735351,4003362⟩,
  ⟨3735233,4003251⟩,
  ⟨3735116,4003141⟩,
  ⟨3734998,4003030⟩,
  ⟨3734880,4002919⟩,
  ⟨3734763,4002809⟩,
  ⟨3734645,4002698⟩,
  ⟨3734528,4002588⟩,
  ⟨3734410,4002477⟩,
  ⟨3734293,4002367⟩,
  ⟨3734175,4002257⟩,
  ⟨3734058,4002146⟩,
  ⟨3733940,4002036⟩
]

theorem screenA106600Block04256_04288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04256 screenA106600Boundary04288 screenA106600Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4256 screenA106600Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04288_04320 : List CellEndpoint := [
  ⟨3733823,4001925⟩,
  ⟨3733705,4001815⟩,
  ⟨3733588,4001705⟩,
  ⟨3733470,4001595⟩,
  ⟨3733353,4001484⟩,
  ⟨3733236,4001374⟩,
  ⟨3733119,4001264⟩,
  ⟨3733001,4001154⟩,
  ⟨3732884,4001044⟩,
  ⟨3732767,4000933⟩,
  ⟨3732650,4000823⟩,
  ⟨3732532,4000713⟩,
  ⟨3732415,4000603⟩,
  ⟨3732298,4000493⟩,
  ⟨3732181,4000383⟩,
  ⟨3732064,4000273⟩,
  ⟨3731947,4000163⟩,
  ⟨3731830,4000053⟩,
  ⟨3731713,3999943⟩,
  ⟨3731596,3999833⟩,
  ⟨3731479,3999723⟩,
  ⟨3731362,3999614⟩,
  ⟨3731245,3999504⟩,
  ⟨3731128,3999394⟩,
  ⟨3731011,3999284⟩,
  ⟨3730895,3999174⟩,
  ⟨3730778,3999065⟩,
  ⟨3730661,3998955⟩,
  ⟨3730544,3998845⟩,
  ⟨3730427,3998736⟩,
  ⟨3730311,3998626⟩,
  ⟨3730194,3998516⟩
]

theorem screenA106600Block04288_04320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04288 screenA106600Boundary04320 screenA106600Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4288 screenA106600Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04320_04352 : List CellEndpoint := [
  ⟨3730077,3998407⟩,
  ⟨3729961,3998297⟩,
  ⟨3729844,3998187⟩,
  ⟨3729727,3998078⟩,
  ⟨3729611,3997968⟩,
  ⟨3729494,3997859⟩,
  ⟨3729378,3997749⟩,
  ⟨3729261,3997640⟩,
  ⟨3729145,3997531⟩,
  ⟨3729028,3997421⟩,
  ⟨3728912,3997312⟩,
  ⟨3728795,3997202⟩,
  ⟨3728679,3997093⟩,
  ⟨3728563,3996984⟩,
  ⟨3728446,3996874⟩,
  ⟨3728330,3996765⟩,
  ⟨3728214,3996656⟩,
  ⟨3728097,3996547⟩,
  ⟨3727981,3996437⟩,
  ⟨3727865,3996328⟩,
  ⟨3727749,3996219⟩,
  ⟨3727633,3996110⟩,
  ⟨3727516,3996001⟩,
  ⟨3727400,3995892⟩,
  ⟨3727284,3995783⟩,
  ⟨3727168,3995674⟩,
  ⟨3727052,3995565⟩,
  ⟨3726936,3995456⟩,
  ⟨3726820,3995347⟩,
  ⟨3726704,3995238⟩,
  ⟨3726588,3995129⟩,
  ⟨3726472,3995020⟩
]

theorem screenA106600Block04320_04352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04320 screenA106600Boundary04352 screenA106600Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4320 screenA106600Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04352_04384 : List CellEndpoint := [
  ⟨3726356,3994911⟩,
  ⟨3726240,3994802⟩,
  ⟨3726124,3994693⟩,
  ⟨3726009,3994584⟩,
  ⟨3725893,3994476⟩,
  ⟨3725777,3994367⟩,
  ⟨3725661,3994258⟩,
  ⟨3725545,3994149⟩,
  ⟨3725430,3994041⟩,
  ⟨3725314,3993932⟩,
  ⟨3725198,3993823⟩,
  ⟨3725083,3993715⟩,
  ⟨3724967,3993606⟩,
  ⟨3724851,3993497⟩,
  ⟨3724736,3993389⟩,
  ⟨3724620,3993280⟩,
  ⟨3724505,3993172⟩,
  ⟨3724389,3993063⟩,
  ⟨3724274,3992955⟩,
  ⟨3724158,3992846⟩,
  ⟨3724043,3992738⟩,
  ⟨3723927,3992629⟩,
  ⟨3723812,3992521⟩,
  ⟨3723697,3992413⟩,
  ⟨3723581,3992304⟩,
  ⟨3723466,3992196⟩,
  ⟨3723351,3992088⟩,
  ⟨3723235,3991979⟩,
  ⟨3723120,3991871⟩,
  ⟨3723005,3991763⟩,
  ⟨3722889,3991655⟩,
  ⟨3722774,3991546⟩
]

theorem screenA106600Block04352_04384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04352 screenA106600Boundary04384 screenA106600Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4352 screenA106600Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04384_04416 : List CellEndpoint := [
  ⟨3722659,3991438⟩,
  ⟨3722544,3991330⟩,
  ⟨3722429,3991222⟩,
  ⟨3722314,3991114⟩,
  ⟨3722199,3991006⟩,
  ⟨3722084,3990898⟩,
  ⟨3721969,3990790⟩,
  ⟨3721854,3990681⟩,
  ⟨3721739,3990573⟩,
  ⟨3721624,3990465⟩,
  ⟨3721509,3990358⟩,
  ⟨3721394,3990250⟩,
  ⟨3721279,3990142⟩,
  ⟨3721164,3990034⟩,
  ⟨3721049,3989926⟩,
  ⟨3720934,3989818⟩,
  ⟨3720819,3989710⟩,
  ⟨3720705,3989602⟩,
  ⟨3720590,3989495⟩,
  ⟨3720475,3989387⟩,
  ⟨3720360,3989279⟩,
  ⟨3720246,3989171⟩,
  ⟨3720131,3989064⟩,
  ⟨3720016,3988956⟩,
  ⟨3719902,3988848⟩,
  ⟨3719787,3988741⟩,
  ⟨3719673,3988633⟩,
  ⟨3719558,3988526⟩,
  ⟨3719443,3988418⟩,
  ⟨3719329,3988310⟩,
  ⟨3719214,3988203⟩,
  ⟨3719100,3988095⟩
]

theorem screenA106600Block04384_04416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04384 screenA106600Boundary04416 screenA106600Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4384 screenA106600Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04416_04448 : List CellEndpoint := [
  ⟨3718985,3987988⟩,
  ⟨3718871,3987880⟩,
  ⟨3718757,3987773⟩,
  ⟨3718642,3987666⟩,
  ⟨3718528,3987558⟩,
  ⟨3718414,3987451⟩,
  ⟨3718299,3987343⟩,
  ⟨3718185,3987236⟩,
  ⟨3718071,3987129⟩,
  ⟨3717956,3987022⟩,
  ⟨3717842,3986914⟩,
  ⟨3717728,3986807⟩,
  ⟨3717614,3986700⟩,
  ⟨3717500,3986593⟩,
  ⟨3717386,3986485⟩,
  ⟨3717272,3986378⟩,
  ⟨3717157,3986271⟩,
  ⟨3717043,3986164⟩,
  ⟨3716929,3986057⟩,
  ⟨3716815,3985950⟩,
  ⟨3716701,3985843⟩,
  ⟨3716587,3985736⟩,
  ⟨3716473,3985629⟩,
  ⟨3716359,3985522⟩,
  ⟨3716246,3985415⟩,
  ⟨3716132,3985308⟩,
  ⟨3716018,3985201⟩,
  ⟨3715904,3985094⟩,
  ⟨3715790,3984987⟩,
  ⟨3715676,3984880⟩,
  ⟨3715563,3984774⟩,
  ⟨3715449,3984667⟩
]

theorem screenA106600Block04416_04448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04416 screenA106600Boundary04448 screenA106600Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4416 screenA106600Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04448_04480 : List CellEndpoint := [
  ⟨3715335,3984560⟩,
  ⟨3715221,3984453⟩,
  ⟨3715108,3984346⟩,
  ⟨3714994,3984240⟩,
  ⟨3714880,3984133⟩,
  ⟨3714767,3984026⟩,
  ⟨3714653,3983920⟩,
  ⟨3714540,3983813⟩,
  ⟨3714426,3983706⟩,
  ⟨3714313,3983600⟩,
  ⟨3714199,3983493⟩,
  ⟨3714086,3983387⟩,
  ⟨3713972,3983280⟩,
  ⟨3713859,3983174⟩,
  ⟨3713745,3983067⟩,
  ⟨3713632,3982961⟩,
  ⟨3713519,3982854⟩,
  ⟨3713405,3982748⟩,
  ⟨3713292,3982641⟩,
  ⟨3713179,3982535⟩,
  ⟨3713065,3982429⟩,
  ⟨3712952,3982322⟩,
  ⟨3712839,3982216⟩,
  ⟨3712726,3982110⟩,
  ⟨3712612,3982003⟩,
  ⟨3712499,3981897⟩,
  ⟨3712386,3981791⟩,
  ⟨3712273,3981685⟩,
  ⟨3712160,3981578⟩,
  ⟨3712047,3981472⟩,
  ⟨3711934,3981366⟩,
  ⟨3711821,3981260⟩
]

theorem screenA106600Block04448_04480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04448 screenA106600Boundary04480 screenA106600Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4448 screenA106600Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04480_04512 : List CellEndpoint := [
  ⟨3711708,3981154⟩,
  ⟨3711595,3981048⟩,
  ⟨3711482,3980942⟩,
  ⟨3711369,3980836⟩,
  ⟨3711256,3980730⟩,
  ⟨3711143,3980624⟩,
  ⟨3711030,3980518⟩,
  ⟨3710917,3980412⟩,
  ⟨3710804,3980306⟩,
  ⟨3710692,3980200⟩,
  ⟨3710579,3980094⟩,
  ⟨3710466,3979988⟩,
  ⟨3710353,3979882⟩,
  ⟨3710241,3979776⟩,
  ⟨3710128,3979671⟩,
  ⟨3710015,3979565⟩,
  ⟨3709903,3979459⟩,
  ⟨3709790,3979353⟩,
  ⟨3709677,3979247⟩,
  ⟨3709565,3979142⟩,
  ⟨3709452,3979036⟩,
  ⟨3709340,3978930⟩,
  ⟨3709227,3978825⟩,
  ⟨3709114,3978719⟩,
  ⟨3709002,3978614⟩,
  ⟨3708890,3978508⟩,
  ⟨3708777,3978402⟩,
  ⟨3708665,3978297⟩,
  ⟨3708552,3978191⟩,
  ⟨3708440,3978086⟩,
  ⟨3708328,3977980⟩,
  ⟨3708215,3977875⟩
]

theorem screenA106600Block04480_04512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04480 screenA106600Boundary04512 screenA106600Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4480 screenA106600Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04512_04544 : List CellEndpoint := [
  ⟨3708103,3977769⟩,
  ⟨3707991,3977664⟩,
  ⟨3707878,3977559⟩,
  ⟨3707766,3977453⟩,
  ⟨3707654,3977348⟩,
  ⟨3707542,3977243⟩,
  ⟨3707429,3977137⟩,
  ⟨3707317,3977032⟩,
  ⟨3707205,3976927⟩,
  ⟨3707093,3976821⟩,
  ⟨3706981,3976716⟩,
  ⟨3706869,3976611⟩,
  ⟨3706757,3976506⟩,
  ⟨3706645,3976401⟩,
  ⟨3706533,3976295⟩,
  ⟨3706421,3976190⟩,
  ⟨3706309,3976085⟩,
  ⟨3706197,3975980⟩,
  ⟨3706085,3975875⟩,
  ⟨3705973,3975770⟩,
  ⟨3705861,3975665⟩,
  ⟨3705749,3975560⟩,
  ⟨3705638,3975455⟩,
  ⟨3705526,3975350⟩,
  ⟨3705414,3975245⟩,
  ⟨3705302,3975140⟩,
  ⟨3705190,3975035⟩,
  ⟨3705079,3974930⟩,
  ⟨3704967,3974826⟩,
  ⟨3704855,3974721⟩,
  ⟨3704744,3974616⟩,
  ⟨3704632,3974511⟩
]

theorem screenA106600Block04512_04544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04512 screenA106600Boundary04544 screenA106600Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4512 screenA106600Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04544_04576 : List CellEndpoint := [
  ⟨3704520,3974406⟩,
  ⟨3704409,3974302⟩,
  ⟨3704297,3974197⟩,
  ⟨3704186,3974092⟩,
  ⟨3704074,3973987⟩,
  ⟨3703963,3973883⟩,
  ⟨3703851,3973778⟩,
  ⟨3703740,3973674⟩,
  ⟨3703628,3973569⟩,
  ⟨3703517,3973464⟩,
  ⟨3703405,3973360⟩,
  ⟨3703294,3973255⟩,
  ⟨3703183,3973151⟩,
  ⟨3703071,3973046⟩,
  ⟨3702960,3972942⟩,
  ⟨3702849,3972837⟩,
  ⟨3702737,3972733⟩,
  ⟨3702626,3972628⟩,
  ⟨3702515,3972524⟩,
  ⟨3702404,3972420⟩,
  ⟨3702292,3972315⟩,
  ⟨3702181,3972211⟩,
  ⟨3702070,3972107⟩,
  ⟨3701959,3972002⟩,
  ⟨3701848,3971898⟩,
  ⟨3701737,3971794⟩,
  ⟨3701626,3971689⟩,
  ⟨3701515,3971585⟩,
  ⟨3701404,3971481⟩,
  ⟨3701293,3971377⟩,
  ⟨3701182,3971273⟩,
  ⟨3701071,3971168⟩
]

theorem screenA106600Block04544_04576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04544 screenA106600Boundary04576 screenA106600Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4544 screenA106600Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04576_04608 : List CellEndpoint := [
  ⟨3700960,3971064⟩,
  ⟨3700849,3970960⟩,
  ⟨3700738,3970856⟩,
  ⟨3700627,3970752⟩,
  ⟨3700516,3970648⟩,
  ⟨3700405,3970544⟩,
  ⟨3700295,3970440⟩,
  ⟨3700184,3970336⟩,
  ⟨3700073,3970232⟩,
  ⟨3699962,3970128⟩,
  ⟨3699852,3970024⟩,
  ⟨3699741,3969920⟩,
  ⟨3699630,3969816⟩,
  ⟨3699520,3969713⟩,
  ⟨3699409,3969609⟩,
  ⟨3699298,3969505⟩,
  ⟨3699188,3969401⟩,
  ⟨3699077,3969297⟩,
  ⟨3698967,3969194⟩,
  ⟨3698856,3969090⟩,
  ⟨3698746,3968986⟩,
  ⟨3698635,3968882⟩,
  ⟨3698525,3968779⟩,
  ⟨3698414,3968675⟩,
  ⟨3698304,3968572⟩,
  ⟨3698193,3968468⟩,
  ⟨3698083,3968364⟩,
  ⟨3697973,3968261⟩,
  ⟨3697862,3968157⟩,
  ⟨3697752,3968054⟩,
  ⟨3697642,3967950⟩,
  ⟨3697531,3967847⟩
]

theorem screenA106600Block04576_04608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04576 screenA106600Boundary04608 screenA106600Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 4576 screenA106600Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows04096_04160 : List CellEndpoint := screenA106600Rows04096_04128++screenA106600Rows04128_04160
theorem screenA106600Block04096_04160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary04160 screenA106600Rows04096_04160 :=
  screenA106600Block04096_04128.append screenA106600Block04128_04160

def screenA106600Rows04160_04224 : List CellEndpoint := screenA106600Rows04160_04192++screenA106600Rows04192_04224
theorem screenA106600Block04160_04224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04160 screenA106600Boundary04224 screenA106600Rows04160_04224 :=
  screenA106600Block04160_04192.append screenA106600Block04192_04224

def screenA106600Rows04096_04224 : List CellEndpoint := screenA106600Rows04096_04160++screenA106600Rows04160_04224
theorem screenA106600Block04096_04224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary04224 screenA106600Rows04096_04224 :=
  screenA106600Block04096_04160.append screenA106600Block04160_04224

def screenA106600Rows04224_04288 : List CellEndpoint := screenA106600Rows04224_04256++screenA106600Rows04256_04288
theorem screenA106600Block04224_04288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04224 screenA106600Boundary04288 screenA106600Rows04224_04288 :=
  screenA106600Block04224_04256.append screenA106600Block04256_04288

def screenA106600Rows04288_04352 : List CellEndpoint := screenA106600Rows04288_04320++screenA106600Rows04320_04352
theorem screenA106600Block04288_04352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04288 screenA106600Boundary04352 screenA106600Rows04288_04352 :=
  screenA106600Block04288_04320.append screenA106600Block04320_04352

def screenA106600Rows04224_04352 : List CellEndpoint := screenA106600Rows04224_04288++screenA106600Rows04288_04352
theorem screenA106600Block04224_04352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04224 screenA106600Boundary04352 screenA106600Rows04224_04352 :=
  screenA106600Block04224_04288.append screenA106600Block04288_04352

def screenA106600Rows04096_04352 : List CellEndpoint := screenA106600Rows04096_04224++screenA106600Rows04224_04352
theorem screenA106600Block04096_04352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary04352 screenA106600Rows04096_04352 :=
  screenA106600Block04096_04224.append screenA106600Block04224_04352

def screenA106600Rows04352_04416 : List CellEndpoint := screenA106600Rows04352_04384++screenA106600Rows04384_04416
theorem screenA106600Block04352_04416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04352 screenA106600Boundary04416 screenA106600Rows04352_04416 :=
  screenA106600Block04352_04384.append screenA106600Block04384_04416

def screenA106600Rows04416_04480 : List CellEndpoint := screenA106600Rows04416_04448++screenA106600Rows04448_04480
theorem screenA106600Block04416_04480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04416 screenA106600Boundary04480 screenA106600Rows04416_04480 :=
  screenA106600Block04416_04448.append screenA106600Block04448_04480

def screenA106600Rows04352_04480 : List CellEndpoint := screenA106600Rows04352_04416++screenA106600Rows04416_04480
theorem screenA106600Block04352_04480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04352 screenA106600Boundary04480 screenA106600Rows04352_04480 :=
  screenA106600Block04352_04416.append screenA106600Block04416_04480

def screenA106600Rows04480_04544 : List CellEndpoint := screenA106600Rows04480_04512++screenA106600Rows04512_04544
theorem screenA106600Block04480_04544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04480 screenA106600Boundary04544 screenA106600Rows04480_04544 :=
  screenA106600Block04480_04512.append screenA106600Block04512_04544

def screenA106600Rows04544_04608 : List CellEndpoint := screenA106600Rows04544_04576++screenA106600Rows04576_04608
theorem screenA106600Block04544_04608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04544 screenA106600Boundary04608 screenA106600Rows04544_04608 :=
  screenA106600Block04544_04576.append screenA106600Block04576_04608

def screenA106600Rows04480_04608 : List CellEndpoint := screenA106600Rows04480_04544++screenA106600Rows04544_04608
theorem screenA106600Block04480_04608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04480 screenA106600Boundary04608 screenA106600Rows04480_04608 :=
  screenA106600Block04480_04544.append screenA106600Block04544_04608

def screenA106600Rows04352_04608 : List CellEndpoint := screenA106600Rows04352_04480++screenA106600Rows04480_04608
theorem screenA106600Block04352_04608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04352 screenA106600Boundary04608 screenA106600Rows04352_04608 :=
  screenA106600Block04352_04480.append screenA106600Block04480_04608

def screenA106600Rows04096_04608 : List CellEndpoint := screenA106600Rows04096_04352++screenA106600Rows04352_04608
theorem screenA106600Block04096_04608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary04608 screenA106600Rows04096_04608 :=
  screenA106600Block04096_04352.append screenA106600Block04352_04608

end V8.RealModel.ScreenGrid
