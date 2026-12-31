import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows10240_10272 : List CellEndpoint := [
  ⟨3751058,4019334⟩,
  ⟨3751008,4019288⟩,
  ⟨3750958,4019242⟩,
  ⟨3750909,4019196⟩,
  ⟨3750859,4019150⟩,
  ⟨3750809,4019104⟩,
  ⟨3750760,4019058⟩,
  ⟨3750710,4019012⟩,
  ⟨3750660,4018966⟩,
  ⟨3750611,4018920⟩,
  ⟨3750561,4018874⟩,
  ⟨3750511,4018828⟩,
  ⟨3750462,4018782⟩,
  ⟨3750412,4018736⟩,
  ⟨3750363,4018690⟩,
  ⟨3750313,4018644⟩,
  ⟨3750263,4018598⟩,
  ⟨3750214,4018552⟩,
  ⟨3750164,4018506⟩,
  ⟨3750114,4018461⟩,
  ⟨3750065,4018415⟩,
  ⟨3750015,4018369⟩,
  ⟨3749966,4018323⟩,
  ⟨3749916,4018277⟩,
  ⟨3749867,4018231⟩,
  ⟨3749817,4018185⟩,
  ⟨3749767,4018139⟩,
  ⟨3749718,4018093⟩,
  ⟨3749668,4018047⟩,
  ⟨3749619,4018001⟩,
  ⟨3749569,4017955⟩,
  ⟨3749520,4017909⟩
]

theorem screenB592400Block10240_10272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary10272 screenB592400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10240 screenB592400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10272_10304 : List CellEndpoint := [
  ⟨3749470,4017864⟩,
  ⟨3749420,4017818⟩,
  ⟨3749371,4017772⟩,
  ⟨3749321,4017726⟩,
  ⟨3749272,4017680⟩,
  ⟨3749222,4017634⟩,
  ⟨3749173,4017588⟩,
  ⟨3749123,4017542⟩,
  ⟨3749074,4017497⟩,
  ⟨3749024,4017451⟩,
  ⟨3748975,4017405⟩,
  ⟨3748925,4017359⟩,
  ⟨3748876,4017313⟩,
  ⟨3748826,4017267⟩,
  ⟨3748777,4017221⟩,
  ⟨3748727,4017176⟩,
  ⟨3748678,4017130⟩,
  ⟨3748628,4017084⟩,
  ⟨3748579,4017038⟩,
  ⟨3748529,4016992⟩,
  ⟨3748480,4016947⟩,
  ⟨3748430,4016901⟩,
  ⟨3748381,4016855⟩,
  ⟨3748331,4016809⟩,
  ⟨3748282,4016763⟩,
  ⟨3748232,4016718⟩,
  ⟨3748183,4016672⟩,
  ⟨3748133,4016626⟩,
  ⟨3748084,4016580⟩,
  ⟨3748034,4016534⟩,
  ⟨3747985,4016489⟩,
  ⟨3747936,4016443⟩
]

theorem screenB592400Block10272_10304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10272 screenB592400Boundary10304 screenB592400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10272 screenB592400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10304_10336 : List CellEndpoint := [
  ⟨3747886,4016397⟩,
  ⟨3747837,4016351⟩,
  ⟨3747787,4016306⟩,
  ⟨3747738,4016260⟩,
  ⟨3747688,4016214⟩,
  ⟨3747639,4016168⟩,
  ⟨3747590,4016123⟩,
  ⟨3747540,4016077⟩,
  ⟨3747491,4016031⟩,
  ⟨3747441,4015985⟩,
  ⟨3747392,4015940⟩,
  ⟨3747343,4015894⟩,
  ⟨3747293,4015848⟩,
  ⟨3747244,4015802⟩,
  ⟨3747194,4015757⟩,
  ⟨3747145,4015711⟩,
  ⟨3747096,4015665⟩,
  ⟨3747046,4015620⟩,
  ⟨3746997,4015574⟩,
  ⟨3746948,4015528⟩,
  ⟨3746898,4015483⟩,
  ⟨3746849,4015437⟩,
  ⟨3746799,4015391⟩,
  ⟨3746750,4015346⟩,
  ⟨3746701,4015300⟩,
  ⟨3746651,4015254⟩,
  ⟨3746602,4015209⟩,
  ⟨3746553,4015163⟩,
  ⟨3746503,4015117⟩,
  ⟨3746454,4015072⟩,
  ⟨3746405,4015026⟩,
  ⟨3746356,4014980⟩
]

theorem screenB592400Block10304_10336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10304 screenB592400Boundary10336 screenB592400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10304 screenB592400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10336_10368 : List CellEndpoint := [
  ⟨3746306,4014935⟩,
  ⟨3746257,4014889⟩,
  ⟨3746208,4014843⟩,
  ⟨3746158,4014798⟩,
  ⟨3746109,4014752⟩,
  ⟨3746060,4014706⟩,
  ⟨3746010,4014661⟩,
  ⟨3745961,4014615⟩,
  ⟨3745912,4014570⟩,
  ⟨3745863,4014524⟩,
  ⟨3745813,4014478⟩,
  ⟨3745764,4014433⟩,
  ⟨3745715,4014387⟩,
  ⟨3745666,4014342⟩,
  ⟨3745616,4014296⟩,
  ⟨3745567,4014250⟩,
  ⟨3745518,4014205⟩,
  ⟨3745469,4014159⟩,
  ⟨3745419,4014114⟩,
  ⟨3745370,4014068⟩,
  ⟨3745321,4014023⟩,
  ⟨3745272,4013977⟩,
  ⟨3745222,4013932⟩,
  ⟨3745173,4013886⟩,
  ⟨3745124,4013840⟩,
  ⟨3745075,4013795⟩,
  ⟨3745026,4013749⟩,
  ⟨3744976,4013704⟩,
  ⟨3744927,4013658⟩,
  ⟨3744878,4013613⟩,
  ⟨3744829,4013567⟩,
  ⟨3744780,4013522⟩
]

theorem screenB592400Block10336_10368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10336 screenB592400Boundary10368 screenB592400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10336 screenB592400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10368_10400 : List CellEndpoint := [
  ⟨3744730,4013476⟩,
  ⟨3744681,4013431⟩,
  ⟨3744632,4013385⟩,
  ⟨3744583,4013340⟩,
  ⟨3744534,4013294⟩,
  ⟨3744484,4013249⟩,
  ⟨3744435,4013203⟩,
  ⟨3744386,4013158⟩,
  ⟨3744337,4013112⟩,
  ⟨3744288,4013067⟩,
  ⟨3744239,4013021⟩,
  ⟨3744190,4012976⟩,
  ⟨3744140,4012930⟩,
  ⟨3744091,4012885⟩,
  ⟨3744042,4012839⟩,
  ⟨3743993,4012794⟩,
  ⟨3743944,4012749⟩,
  ⟨3743895,4012703⟩,
  ⟨3743846,4012658⟩,
  ⟨3743797,4012612⟩,
  ⟨3743748,4012567⟩,
  ⟨3743698,4012521⟩,
  ⟨3743649,4012476⟩,
  ⟨3743600,4012430⟩,
  ⟨3743551,4012385⟩,
  ⟨3743502,4012340⟩,
  ⟨3743453,4012294⟩,
  ⟨3743404,4012249⟩,
  ⟨3743355,4012203⟩,
  ⟨3743306,4012158⟩,
  ⟨3743257,4012113⟩,
  ⟨3743208,4012067⟩
]

theorem screenB592400Block10368_10400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10368 screenB592400Boundary10400 screenB592400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10368 screenB592400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10400_10432 : List CellEndpoint := [
  ⟨3743159,4012022⟩,
  ⟨3743110,4011976⟩,
  ⟨3743060,4011931⟩,
  ⟨3743011,4011886⟩,
  ⟨3742962,4011840⟩,
  ⟨3742913,4011795⟩,
  ⟨3742864,4011750⟩,
  ⟨3742815,4011704⟩,
  ⟨3742766,4011659⟩,
  ⟨3742717,4011614⟩,
  ⟨3742668,4011568⟩,
  ⟨3742619,4011523⟩,
  ⟨3742570,4011477⟩,
  ⟨3742521,4011432⟩,
  ⟨3742472,4011387⟩,
  ⟨3742423,4011341⟩,
  ⟨3742374,4011296⟩,
  ⟨3742325,4011251⟩,
  ⟨3742276,4011205⟩,
  ⟨3742227,4011160⟩,
  ⟨3742178,4011115⟩,
  ⟨3742129,4011070⟩,
  ⟨3742080,4011024⟩,
  ⟨3742031,4010979⟩,
  ⟨3741982,4010934⟩,
  ⟨3741933,4010888⟩,
  ⟨3741884,4010843⟩,
  ⟨3741835,4010798⟩,
  ⟨3741786,4010753⟩,
  ⟨3741737,4010707⟩,
  ⟨3741688,4010662⟩,
  ⟨3741640,4010617⟩
]

theorem screenB592400Block10400_10432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10400 screenB592400Boundary10432 screenB592400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10400 screenB592400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10432_10464 : List CellEndpoint := [
  ⟨3741591,4010571⟩,
  ⟨3741542,4010526⟩,
  ⟨3741493,4010481⟩,
  ⟨3741444,4010436⟩,
  ⟨3741395,4010390⟩,
  ⟨3741346,4010345⟩,
  ⟨3741297,4010300⟩,
  ⟨3741248,4010255⟩,
  ⟨3741199,4010209⟩,
  ⟨3741150,4010164⟩,
  ⟨3741101,4010119⟩,
  ⟨3741052,4010074⟩,
  ⟨3741004,4010029⟩,
  ⟨3740955,4009983⟩,
  ⟨3740906,4009938⟩,
  ⟨3740857,4009893⟩,
  ⟨3740808,4009848⟩,
  ⟨3740759,4009803⟩,
  ⟨3740710,4009757⟩,
  ⟨3740661,4009712⟩,
  ⟨3740613,4009667⟩,
  ⟨3740564,4009622⟩,
  ⟨3740515,4009577⟩,
  ⟨3740466,4009531⟩,
  ⟨3740417,4009486⟩,
  ⟨3740368,4009441⟩,
  ⟨3740320,4009396⟩,
  ⟨3740271,4009351⟩,
  ⟨3740222,4009306⟩,
  ⟨3740173,4009260⟩,
  ⟨3740124,4009215⟩,
  ⟨3740075,4009170⟩
]

theorem screenB592400Block10432_10464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10432 screenB592400Boundary10464 screenB592400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10432 screenB592400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10464_10496 : List CellEndpoint := [
  ⟨3740027,4009125⟩,
  ⟨3739978,4009080⟩,
  ⟨3739929,4009035⟩,
  ⟨3739880,4008990⟩,
  ⟨3739831,4008944⟩,
  ⟨3739783,4008899⟩,
  ⟨3739734,4008854⟩,
  ⟨3739685,4008809⟩,
  ⟨3739636,4008764⟩,
  ⟨3739587,4008719⟩,
  ⟨3739539,4008674⟩,
  ⟨3739490,4008629⟩,
  ⟨3739441,4008584⟩,
  ⟨3739392,4008539⟩,
  ⟨3739344,4008493⟩,
  ⟨3739295,4008448⟩,
  ⟨3739246,4008403⟩,
  ⟨3739197,4008358⟩,
  ⟨3739149,4008313⟩,
  ⟨3739100,4008268⟩,
  ⟨3739051,4008223⟩,
  ⟨3739002,4008178⟩,
  ⟨3738954,4008133⟩,
  ⟨3738905,4008088⟩,
  ⟨3738856,4008043⟩,
  ⟨3738808,4007998⟩,
  ⟨3738759,4007953⟩,
  ⟨3738710,4007908⟩,
  ⟨3738661,4007863⟩,
  ⟨3738613,4007818⟩,
  ⟨3738564,4007773⟩,
  ⟨3738515,4007728⟩
]

theorem screenB592400Block10464_10496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10464 screenB592400Boundary10496 screenB592400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10464 screenB592400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10496_10528 : List CellEndpoint := [
  ⟨3738467,4007683⟩,
  ⟨3738418,4007638⟩,
  ⟨3738369,4007593⟩,
  ⟨3738321,4007548⟩,
  ⟨3738272,4007503⟩,
  ⟨3738223,4007458⟩,
  ⟨3738175,4007413⟩,
  ⟨3738126,4007368⟩,
  ⟨3738077,4007323⟩,
  ⟨3738029,4007278⟩,
  ⟨3737980,4007233⟩,
  ⟨3737931,4007188⟩,
  ⟨3737883,4007143⟩,
  ⟨3737834,4007098⟩,
  ⟨3737785,4007053⟩,
  ⟨3737737,4007008⟩,
  ⟨3737688,4006963⟩,
  ⟨3737639,4006918⟩,
  ⟨3737591,4006873⟩,
  ⟨3737542,4006828⟩,
  ⟨3737494,4006783⟩,
  ⟨3737445,4006738⟩,
  ⟨3737396,4006693⟩,
  ⟨3737348,4006648⟩,
  ⟨3737299,4006603⟩,
  ⟨3737250,4006558⟩,
  ⟨3737202,4006513⟩,
  ⟨3737153,4006469⟩,
  ⟨3737105,4006424⟩,
  ⟨3737056,4006379⟩,
  ⟨3737007,4006334⟩,
  ⟨3736959,4006289⟩
]

theorem screenB592400Block10496_10528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10496 screenB592400Boundary10528 screenB592400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10496 screenB592400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10528_10560 : List CellEndpoint := [
  ⟨3736910,4006244⟩,
  ⟨3736862,4006199⟩,
  ⟨3736813,4006154⟩,
  ⟨3736765,4006109⟩,
  ⟨3736716,4006064⟩,
  ⟨3736667,4006020⟩,
  ⟨3736619,4005975⟩,
  ⟨3736570,4005930⟩,
  ⟨3736522,4005885⟩,
  ⟨3736473,4005840⟩,
  ⟨3736425,4005795⟩,
  ⟨3736376,4005750⟩,
  ⟨3736328,4005706⟩,
  ⟨3736279,4005661⟩,
  ⟨3736231,4005616⟩,
  ⟨3736182,4005571⟩,
  ⟨3736134,4005526⟩,
  ⟨3736085,4005481⟩,
  ⟨3736037,4005437⟩,
  ⟨3735988,4005392⟩,
  ⟨3735940,4005347⟩,
  ⟨3735891,4005302⟩,
  ⟨3735843,4005257⟩,
  ⟨3735794,4005212⟩,
  ⟨3735746,4005168⟩,
  ⟨3735697,4005123⟩,
  ⟨3735649,4005078⟩,
  ⟨3735600,4005033⟩,
  ⟨3735552,4004988⟩,
  ⟨3735503,4004944⟩,
  ⟨3735455,4004899⟩,
  ⟨3735406,4004854⟩
]

theorem screenB592400Block10528_10560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10528 screenB592400Boundary10560 screenB592400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10528 screenB592400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10560_10592 : List CellEndpoint := [
  ⟨3735358,4004809⟩,
  ⟨3735309,4004765⟩,
  ⟨3735261,4004720⟩,
  ⟨3735213,4004675⟩,
  ⟨3735164,4004630⟩,
  ⟨3735116,4004586⟩,
  ⟨3735067,4004541⟩,
  ⟨3735019,4004496⟩,
  ⟨3734970,4004451⟩,
  ⟨3734922,4004407⟩,
  ⟨3734874,4004362⟩,
  ⟨3734825,4004317⟩,
  ⟨3734777,4004272⟩,
  ⟨3734728,4004228⟩,
  ⟨3734680,4004183⟩,
  ⟨3734631,4004138⟩,
  ⟨3734583,4004093⟩,
  ⟨3734535,4004049⟩,
  ⟨3734486,4004004⟩,
  ⟨3734438,4003959⟩,
  ⟨3734390,4003915⟩,
  ⟨3734341,4003870⟩,
  ⟨3734293,4003825⟩,
  ⟨3734244,4003781⟩,
  ⟨3734196,4003736⟩,
  ⟨3734148,4003691⟩,
  ⟨3734099,4003647⟩,
  ⟨3734051,4003602⟩,
  ⟨3734003,4003557⟩,
  ⟨3733954,4003513⟩,
  ⟨3733906,4003468⟩,
  ⟨3733858,4003423⟩
]

theorem screenB592400Block10560_10592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10560 screenB592400Boundary10592 screenB592400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10560 screenB592400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10592_10624 : List CellEndpoint := [
  ⟨3733809,4003379⟩,
  ⟨3733761,4003334⟩,
  ⟨3733713,4003289⟩,
  ⟨3733664,4003245⟩,
  ⟨3733616,4003200⟩,
  ⟨3733568,4003155⟩,
  ⟨3733519,4003111⟩,
  ⟨3733471,4003066⟩,
  ⟨3733423,4003021⟩,
  ⟨3733374,4002977⟩,
  ⟨3733326,4002932⟩,
  ⟨3733278,4002888⟩,
  ⟨3733230,4002843⟩,
  ⟨3733181,4002798⟩,
  ⟨3733133,4002754⟩,
  ⟨3733085,4002709⟩,
  ⟨3733037,4002665⟩,
  ⟨3732988,4002620⟩,
  ⟨3732940,4002575⟩,
  ⟨3732892,4002531⟩,
  ⟨3732844,4002486⟩,
  ⟨3732795,4002442⟩,
  ⟨3732747,4002397⟩,
  ⟨3732699,4002353⟩,
  ⟨3732651,4002308⟩,
  ⟨3732602,4002263⟩,
  ⟨3732554,4002219⟩,
  ⟨3732506,4002174⟩,
  ⟨3732458,4002130⟩,
  ⟨3732409,4002085⟩,
  ⟨3732361,4002041⟩,
  ⟨3732313,4001996⟩
]

theorem screenB592400Block10592_10624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10592 screenB592400Boundary10624 screenB592400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10592 screenB592400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10624_10656 : List CellEndpoint := [
  ⟨3732265,4001952⟩,
  ⟨3732217,4001907⟩,
  ⟨3732168,4001863⟩,
  ⟨3732120,4001818⟩,
  ⟨3732072,4001774⟩,
  ⟨3732024,4001729⟩,
  ⟨3731976,4001685⟩,
  ⟨3731927,4001640⟩,
  ⟨3731879,4001596⟩,
  ⟨3731831,4001551⟩,
  ⟨3731783,4001507⟩,
  ⟨3731735,4001462⟩,
  ⟨3731686,4001418⟩,
  ⟨3731638,4001373⟩,
  ⟨3731590,4001329⟩,
  ⟨3731542,4001284⟩,
  ⟨3731494,4001240⟩,
  ⟨3731446,4001195⟩,
  ⟨3731397,4001151⟩,
  ⟨3731349,4001106⟩,
  ⟨3731301,4001062⟩,
  ⟨3731253,4001017⟩,
  ⟨3731205,4000973⟩,
  ⟨3731157,4000928⟩,
  ⟨3731109,4000884⟩,
  ⟨3731061,4000840⟩,
  ⟨3731012,4000795⟩,
  ⟨3730964,4000751⟩,
  ⟨3730916,4000706⟩,
  ⟨3730868,4000662⟩,
  ⟨3730820,4000617⟩,
  ⟨3730772,4000573⟩
]

theorem screenB592400Block10624_10656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10624 screenB592400Boundary10656 screenB592400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10624 screenB592400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10656_10688 : List CellEndpoint := [
  ⟨3730724,4000529⟩,
  ⟨3730676,4000484⟩,
  ⟨3730628,4000440⟩,
  ⟨3730579,4000395⟩,
  ⟨3730531,4000351⟩,
  ⟨3730483,4000307⟩,
  ⟨3730435,4000262⟩,
  ⟨3730387,4000218⟩,
  ⟨3730339,4000173⟩,
  ⟨3730291,4000129⟩,
  ⟨3730243,4000085⟩,
  ⟨3730195,4000040⟩,
  ⟨3730147,3999996⟩,
  ⟨3730099,3999952⟩,
  ⟨3730051,3999907⟩,
  ⟨3730003,3999863⟩,
  ⟨3729955,3999818⟩,
  ⟨3729907,3999774⟩,
  ⟨3729859,3999730⟩,
  ⟨3729811,3999685⟩,
  ⟨3729763,3999641⟩,
  ⟨3729714,3999597⟩,
  ⟨3729666,3999552⟩,
  ⟨3729618,3999508⟩,
  ⟨3729570,3999464⟩,
  ⟨3729522,3999419⟩,
  ⟨3729474,3999375⟩,
  ⟨3729426,3999331⟩,
  ⟨3729378,3999287⟩,
  ⟨3729330,3999242⟩,
  ⟨3729282,3999198⟩,
  ⟨3729234,3999154⟩
]

theorem screenB592400Block10656_10688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10656 screenB592400Boundary10688 screenB592400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10656 screenB592400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10688_10720 : List CellEndpoint := [
  ⟨3729186,3999109⟩,
  ⟨3729138,3999065⟩,
  ⟨3729090,3999021⟩,
  ⟨3729043,3998976⟩,
  ⟨3728995,3998932⟩,
  ⟨3728947,3998888⟩,
  ⟨3728899,3998844⟩,
  ⟨3728851,3998799⟩,
  ⟨3728803,3998755⟩,
  ⟨3728755,3998711⟩,
  ⟨3728707,3998667⟩,
  ⟨3728659,3998622⟩,
  ⟨3728611,3998578⟩,
  ⟨3728563,3998534⟩,
  ⟨3728515,3998490⟩,
  ⟨3728467,3998445⟩,
  ⟨3728419,3998401⟩,
  ⟨3728371,3998357⟩,
  ⟨3728323,3998313⟩,
  ⟨3728275,3998268⟩,
  ⟨3728228,3998224⟩,
  ⟨3728180,3998180⟩,
  ⟨3728132,3998136⟩,
  ⟨3728084,3998092⟩,
  ⟨3728036,3998047⟩,
  ⟨3727988,3998003⟩,
  ⟨3727940,3997959⟩,
  ⟨3727892,3997915⟩,
  ⟨3727844,3997871⟩,
  ⟨3727797,3997826⟩,
  ⟨3727749,3997782⟩,
  ⟨3727701,3997738⟩
]

theorem screenB592400Block10688_10720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10688 screenB592400Boundary10720 screenB592400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10688 screenB592400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10720_10752 : List CellEndpoint := [
  ⟨3727653,3997694⟩,
  ⟨3727605,3997650⟩,
  ⟨3727557,3997606⟩,
  ⟨3727509,3997561⟩,
  ⟨3727462,3997517⟩,
  ⟨3727414,3997473⟩,
  ⟨3727366,3997429⟩,
  ⟨3727318,3997385⟩,
  ⟨3727270,3997341⟩,
  ⟨3727222,3997296⟩,
  ⟨3727175,3997252⟩,
  ⟨3727127,3997208⟩,
  ⟨3727079,3997164⟩,
  ⟨3727031,3997120⟩,
  ⟨3726983,3997076⟩,
  ⟨3726935,3997032⟩,
  ⟨3726888,3996988⟩,
  ⟨3726840,3996943⟩,
  ⟨3726792,3996899⟩,
  ⟨3726744,3996855⟩,
  ⟨3726696,3996811⟩,
  ⟨3726649,3996767⟩,
  ⟨3726601,3996723⟩,
  ⟨3726553,3996679⟩,
  ⟨3726505,3996635⟩,
  ⟨3726458,3996591⟩,
  ⟨3726410,3996547⟩,
  ⟨3726362,3996502⟩,
  ⟨3726314,3996458⟩,
  ⟨3726267,3996414⟩,
  ⟨3726219,3996370⟩,
  ⟨3726171,3996326⟩
]

theorem screenB592400Block10720_10752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10720 screenB592400Boundary10752 screenB592400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10720 screenB592400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10752_10784 : List CellEndpoint := [
  ⟨3726123,3996282⟩,
  ⟨3726076,3996238⟩,
  ⟨3726028,3996194⟩,
  ⟨3725980,3996150⟩,
  ⟨3725932,3996106⟩,
  ⟨3725885,3996062⟩,
  ⟨3725837,3996018⟩,
  ⟨3725789,3995974⟩,
  ⟨3725741,3995930⟩,
  ⟨3725694,3995886⟩,
  ⟨3725646,3995842⟩,
  ⟨3725598,3995798⟩,
  ⟨3725551,3995754⟩,
  ⟨3725503,3995710⟩,
  ⟨3725455,3995666⟩,
  ⟨3725407,3995622⟩,
  ⟨3725360,3995578⟩,
  ⟨3725312,3995534⟩,
  ⟨3725264,3995490⟩,
  ⟨3725217,3995446⟩,
  ⟨3725169,3995402⟩,
  ⟨3725121,3995358⟩,
  ⟨3725074,3995314⟩,
  ⟨3725026,3995270⟩,
  ⟨3724978,3995226⟩,
  ⟨3724931,3995182⟩,
  ⟨3724883,3995138⟩,
  ⟨3724835,3995094⟩,
  ⟨3724788,3995050⟩,
  ⟨3724740,3995006⟩,
  ⟨3724692,3994962⟩,
  ⟨3724645,3994918⟩
]

theorem screenB592400Block10752_10784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10752 screenB592400Boundary10784 screenB592400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10752 screenB592400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10784_10816 : List CellEndpoint := [
  ⟨3724597,3994874⟩,
  ⟨3724550,3994830⟩,
  ⟨3724502,3994786⟩,
  ⟨3724454,3994742⟩,
  ⟨3724407,3994698⟩,
  ⟨3724359,3994655⟩,
  ⟨3724311,3994611⟩,
  ⟨3724264,3994567⟩,
  ⟨3724216,3994523⟩,
  ⟨3724169,3994479⟩,
  ⟨3724121,3994435⟩,
  ⟨3724073,3994391⟩,
  ⟨3724026,3994347⟩,
  ⟨3723978,3994303⟩,
  ⟨3723931,3994259⟩,
  ⟨3723883,3994216⟩,
  ⟨3723836,3994172⟩,
  ⟨3723788,3994128⟩,
  ⟨3723740,3994084⟩,
  ⟨3723693,3994040⟩,
  ⟨3723645,3993996⟩,
  ⟨3723598,3993952⟩,
  ⟨3723550,3993908⟩,
  ⟨3723503,3993865⟩,
  ⟨3723455,3993821⟩,
  ⟨3723408,3993777⟩,
  ⟨3723360,3993733⟩,
  ⟨3723312,3993689⟩,
  ⟨3723265,3993645⟩,
  ⟨3723217,3993601⟩,
  ⟨3723170,3993558⟩,
  ⟨3723122,3993514⟩
]

theorem screenB592400Block10784_10816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10784 screenB592400Boundary10816 screenB592400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10784 screenB592400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10816_10848 : List CellEndpoint := [
  ⟨3723075,3993470⟩,
  ⟨3723027,3993426⟩,
  ⟨3722980,3993382⟩,
  ⟨3722932,3993339⟩,
  ⟨3722885,3993295⟩,
  ⟨3722837,3993251⟩,
  ⟨3722790,3993207⟩,
  ⟨3722742,3993163⟩,
  ⟨3722695,3993119⟩,
  ⟨3722647,3993076⟩,
  ⟨3722600,3993032⟩,
  ⟨3722552,3992988⟩,
  ⟨3722505,3992944⟩,
  ⟨3722457,3992901⟩,
  ⟨3722410,3992857⟩,
  ⟨3722362,3992813⟩,
  ⟨3722315,3992769⟩,
  ⟨3722268,3992725⟩,
  ⟨3722220,3992682⟩,
  ⟨3722173,3992638⟩,
  ⟨3722125,3992594⟩,
  ⟨3722078,3992550⟩,
  ⟨3722030,3992507⟩,
  ⟨3721983,3992463⟩,
  ⟨3721935,3992419⟩,
  ⟨3721888,3992375⟩,
  ⟨3721841,3992332⟩,
  ⟨3721793,3992288⟩,
  ⟨3721746,3992244⟩,
  ⟨3721698,3992201⟩,
  ⟨3721651,3992157⟩,
  ⟨3721603,3992113⟩
]

theorem screenB592400Block10816_10848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10816 screenB592400Boundary10848 screenB592400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10816 screenB592400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10848_10880 : List CellEndpoint := [
  ⟨3721556,3992069⟩,
  ⟨3721509,3992026⟩,
  ⟨3721461,3991982⟩,
  ⟨3721414,3991938⟩,
  ⟨3721366,3991895⟩,
  ⟨3721319,3991851⟩,
  ⟨3721272,3991807⟩,
  ⟨3721224,3991764⟩,
  ⟨3721177,3991720⟩,
  ⟨3721130,3991676⟩,
  ⟨3721082,3991633⟩,
  ⟨3721035,3991589⟩,
  ⟨3720987,3991545⟩,
  ⟨3720940,3991502⟩,
  ⟨3720893,3991458⟩,
  ⟨3720845,3991414⟩,
  ⟨3720798,3991371⟩,
  ⟨3720751,3991327⟩,
  ⟨3720703,3991283⟩,
  ⟨3720656,3991240⟩,
  ⟨3720609,3991196⟩,
  ⟨3720561,3991152⟩,
  ⟨3720514,3991109⟩,
  ⟨3720467,3991065⟩,
  ⟨3720419,3991021⟩,
  ⟨3720372,3990978⟩,
  ⟨3720325,3990934⟩,
  ⟨3720277,3990891⟩,
  ⟨3720230,3990847⟩,
  ⟨3720183,3990803⟩,
  ⟨3720135,3990760⟩,
  ⟨3720088,3990716⟩
]

theorem screenB592400Block10848_10880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10848 screenB592400Boundary10880 screenB592400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10848 screenB592400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10880_10912 : List CellEndpoint := [
  ⟨3720041,3990673⟩,
  ⟨3719994,3990629⟩,
  ⟨3719946,3990585⟩,
  ⟨3719899,3990542⟩,
  ⟨3719852,3990498⟩,
  ⟨3719804,3990455⟩,
  ⟨3719757,3990411⟩,
  ⟨3719710,3990368⟩,
  ⟨3719663,3990324⟩,
  ⟨3719615,3990280⟩,
  ⟨3719568,3990237⟩,
  ⟨3719521,3990193⟩,
  ⟨3719474,3990150⟩,
  ⟨3719426,3990106⟩,
  ⟨3719379,3990063⟩,
  ⟨3719332,3990019⟩,
  ⟨3719285,3989976⟩,
  ⟨3719237,3989932⟩,
  ⟨3719190,3989888⟩,
  ⟨3719143,3989845⟩,
  ⟨3719096,3989801⟩,
  ⟨3719049,3989758⟩,
  ⟨3719001,3989714⟩,
  ⟨3718954,3989671⟩,
  ⟨3718907,3989627⟩,
  ⟨3718860,3989584⟩,
  ⟨3718813,3989540⟩,
  ⟨3718765,3989497⟩,
  ⟨3718718,3989453⟩,
  ⟨3718671,3989410⟩,
  ⟨3718624,3989366⟩,
  ⟨3718577,3989323⟩
]

theorem screenB592400Block10880_10912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10880 screenB592400Boundary10912 screenB592400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10880 screenB592400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10912_10944 : List CellEndpoint := [
  ⟨3718529,3989279⟩,
  ⟨3718482,3989236⟩,
  ⟨3718435,3989192⟩,
  ⟨3718388,3989149⟩,
  ⟨3718341,3989106⟩,
  ⟨3718294,3989062⟩,
  ⟨3718246,3989019⟩,
  ⟨3718199,3988975⟩,
  ⟨3718152,3988932⟩,
  ⟨3718105,3988888⟩,
  ⟨3718058,3988845⟩,
  ⟨3718011,3988801⟩,
  ⟨3717964,3988758⟩,
  ⟨3717916,3988714⟩,
  ⟨3717869,3988671⟩,
  ⟨3717822,3988628⟩,
  ⟨3717775,3988584⟩,
  ⟨3717728,3988541⟩,
  ⟨3717681,3988497⟩,
  ⟨3717634,3988454⟩,
  ⟨3717587,3988411⟩,
  ⟨3717540,3988367⟩,
  ⟨3717492,3988324⟩,
  ⟨3717445,3988280⟩,
  ⟨3717398,3988237⟩,
  ⟨3717351,3988194⟩,
  ⟨3717304,3988150⟩,
  ⟨3717257,3988107⟩,
  ⟨3717210,3988063⟩,
  ⟨3717163,3988020⟩,
  ⟨3717116,3987977⟩,
  ⟨3717069,3987933⟩
]

theorem screenB592400Block10912_10944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10912 screenB592400Boundary10944 screenB592400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10912 screenB592400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10944_10976 : List CellEndpoint := [
  ⟨3717022,3987890⟩,
  ⟨3716974,3987847⟩,
  ⟨3716927,3987803⟩,
  ⟨3716880,3987760⟩,
  ⟨3716833,3987716⟩,
  ⟨3716786,3987673⟩,
  ⟨3716739,3987630⟩,
  ⟨3716692,3987586⟩,
  ⟨3716645,3987543⟩,
  ⟨3716598,3987500⟩,
  ⟨3716551,3987456⟩,
  ⟨3716504,3987413⟩,
  ⟨3716457,3987370⟩,
  ⟨3716410,3987326⟩,
  ⟨3716363,3987283⟩,
  ⟨3716316,3987240⟩,
  ⟨3716269,3987196⟩,
  ⟨3716222,3987153⟩,
  ⟨3716175,3987110⟩,
  ⟨3716128,3987067⟩,
  ⟨3716081,3987023⟩,
  ⟨3716034,3986980⟩,
  ⟨3715987,3986937⟩,
  ⟨3715940,3986893⟩,
  ⟨3715893,3986850⟩,
  ⟨3715846,3986807⟩,
  ⟨3715799,3986764⟩,
  ⟨3715752,3986720⟩,
  ⟨3715705,3986677⟩,
  ⟨3715658,3986634⟩,
  ⟨3715611,3986590⟩,
  ⟨3715564,3986547⟩
]

theorem screenB592400Block10944_10976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10944 screenB592400Boundary10976 screenB592400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10944 screenB592400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10976_11008 : List CellEndpoint := [
  ⟨3715517,3986504⟩,
  ⟨3715470,3986461⟩,
  ⟨3715423,3986417⟩,
  ⟨3715376,3986374⟩,
  ⟨3715329,3986331⟩,
  ⟨3715282,3986288⟩,
  ⟨3715235,3986245⟩,
  ⟨3715189,3986201⟩,
  ⟨3715142,3986158⟩,
  ⟨3715095,3986115⟩,
  ⟨3715048,3986072⟩,
  ⟨3715001,3986028⟩,
  ⟨3714954,3985985⟩,
  ⟨3714907,3985942⟩,
  ⟨3714860,3985899⟩,
  ⟨3714813,3985856⟩,
  ⟨3714766,3985812⟩,
  ⟨3714719,3985769⟩,
  ⟨3714672,3985726⟩,
  ⟨3714626,3985683⟩,
  ⟨3714579,3985640⟩,
  ⟨3714532,3985596⟩,
  ⟨3714485,3985553⟩,
  ⟨3714438,3985510⟩,
  ⟨3714391,3985467⟩,
  ⟨3714344,3985424⟩,
  ⟨3714297,3985381⟩,
  ⟨3714251,3985337⟩,
  ⟨3714204,3985294⟩,
  ⟨3714157,3985251⟩,
  ⟨3714110,3985208⟩,
  ⟨3714063,3985165⟩
]

theorem screenB592400Block10976_11008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10976 screenB592400Boundary11008 screenB592400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 10976 screenB592400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11008_11040 : List CellEndpoint := [
  ⟨3714016,3985122⟩,
  ⟨3713969,3985079⟩,
  ⟨3713923,3985035⟩,
  ⟨3713876,3984992⟩,
  ⟨3713829,3984949⟩,
  ⟨3713782,3984906⟩,
  ⟨3713735,3984863⟩,
  ⟨3713688,3984820⟩,
  ⟨3713642,3984777⟩,
  ⟨3713595,3984734⟩,
  ⟨3713548,3984690⟩,
  ⟨3713501,3984647⟩,
  ⟨3713454,3984604⟩,
  ⟨3713408,3984561⟩,
  ⟨3713361,3984518⟩,
  ⟨3713314,3984475⟩,
  ⟨3713267,3984432⟩,
  ⟨3713220,3984389⟩,
  ⟨3713174,3984346⟩,
  ⟨3713127,3984303⟩,
  ⟨3713080,3984260⟩,
  ⟨3713033,3984216⟩,
  ⟨3712986,3984173⟩,
  ⟨3712940,3984130⟩,
  ⟨3712893,3984087⟩,
  ⟨3712846,3984044⟩,
  ⟨3712799,3984001⟩,
  ⟨3712753,3983958⟩,
  ⟨3712706,3983915⟩,
  ⟨3712659,3983872⟩,
  ⟨3712612,3983829⟩,
  ⟨3712566,3983786⟩
]

theorem screenB592400Block11008_11040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11008 screenB592400Boundary11040 screenB592400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11008 screenB592400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11040_11072 : List CellEndpoint := [
  ⟨3712519,3983743⟩,
  ⟨3712472,3983700⟩,
  ⟨3712426,3983657⟩,
  ⟨3712379,3983614⟩,
  ⟨3712332,3983571⟩,
  ⟨3712285,3983528⟩,
  ⟨3712239,3983485⟩,
  ⟨3712192,3983442⟩,
  ⟨3712145,3983399⟩,
  ⟨3712099,3983356⟩,
  ⟨3712052,3983313⟩,
  ⟨3712005,3983270⟩,
  ⟨3711958,3983227⟩,
  ⟨3711912,3983184⟩,
  ⟨3711865,3983141⟩,
  ⟨3711818,3983098⟩,
  ⟨3711772,3983055⟩,
  ⟨3711725,3983012⟩,
  ⟨3711678,3982969⟩,
  ⟨3711632,3982926⟩,
  ⟨3711585,3982883⟩,
  ⟨3711538,3982840⟩,
  ⟨3711492,3982797⟩,
  ⟨3711445,3982754⟩,
  ⟨3711398,3982711⟩,
  ⟨3711352,3982668⟩,
  ⟨3711305,3982625⟩,
  ⟨3711259,3982582⟩,
  ⟨3711212,3982539⟩,
  ⟨3711165,3982497⟩,
  ⟨3711119,3982454⟩,
  ⟨3711072,3982411⟩
]

theorem screenB592400Block11040_11072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11040 screenB592400Boundary11072 screenB592400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11040 screenB592400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11072_11104 : List CellEndpoint := [
  ⟨3711025,3982368⟩,
  ⟨3710979,3982325⟩,
  ⟨3710932,3982282⟩,
  ⟨3710885,3982239⟩,
  ⟨3710839,3982196⟩,
  ⟨3710792,3982153⟩,
  ⟨3710746,3982110⟩,
  ⟨3710699,3982067⟩,
  ⟨3710652,3982025⟩,
  ⟨3710606,3981982⟩,
  ⟨3710559,3981939⟩,
  ⟨3710513,3981896⟩,
  ⟨3710466,3981853⟩,
  ⟨3710419,3981810⟩,
  ⟨3710373,3981767⟩,
  ⟨3710326,3981724⟩,
  ⟨3710280,3981681⟩,
  ⟨3710233,3981639⟩,
  ⟨3710186,3981596⟩,
  ⟨3710140,3981553⟩,
  ⟨3710093,3981510⟩,
  ⟨3710047,3981467⟩,
  ⟨3710000,3981424⟩,
  ⟨3709954,3981382⟩,
  ⟨3709907,3981339⟩,
  ⟨3709861,3981296⟩,
  ⟨3709814,3981253⟩,
  ⟨3709768,3981210⟩,
  ⟨3709721,3981167⟩,
  ⟨3709674,3981125⟩,
  ⟨3709628,3981082⟩,
  ⟨3709581,3981039⟩
]

theorem screenB592400Block11072_11104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11072 screenB592400Boundary11104 screenB592400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11072 screenB592400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11104_11136 : List CellEndpoint := [
  ⟨3709535,3980996⟩,
  ⟨3709488,3980953⟩,
  ⟨3709442,3980911⟩,
  ⟨3709395,3980868⟩,
  ⟨3709349,3980825⟩,
  ⟨3709302,3980782⟩,
  ⟨3709256,3980739⟩,
  ⟨3709209,3980697⟩,
  ⟨3709163,3980654⟩,
  ⟨3709116,3980611⟩,
  ⟨3709070,3980568⟩,
  ⟨3709023,3980525⟩,
  ⟨3708977,3980483⟩,
  ⟨3708930,3980440⟩,
  ⟨3708884,3980397⟩,
  ⟨3708837,3980354⟩,
  ⟨3708791,3980312⟩,
  ⟨3708745,3980269⟩,
  ⟨3708698,3980226⟩,
  ⟨3708652,3980183⟩,
  ⟨3708605,3980141⟩,
  ⟨3708559,3980098⟩,
  ⟨3708512,3980055⟩,
  ⟨3708466,3980012⟩,
  ⟨3708419,3979970⟩,
  ⟨3708373,3979927⟩,
  ⟨3708326,3979884⟩,
  ⟨3708280,3979842⟩,
  ⟨3708234,3979799⟩,
  ⟨3708187,3979756⟩,
  ⟨3708141,3979713⟩,
  ⟨3708094,3979671⟩
]

theorem screenB592400Block11104_11136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11104 screenB592400Boundary11136 screenB592400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11104 screenB592400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11136_11168 : List CellEndpoint := [
  ⟨3708048,3979628⟩,
  ⟨3708002,3979585⟩,
  ⟨3707955,3979543⟩,
  ⟨3707909,3979500⟩,
  ⟨3707862,3979457⟩,
  ⟨3707816,3979415⟩,
  ⟨3707770,3979372⟩,
  ⟨3707723,3979329⟩,
  ⟨3707677,3979287⟩,
  ⟨3707630,3979244⟩,
  ⟨3707584,3979201⟩,
  ⟨3707538,3979159⟩,
  ⟨3707491,3979116⟩,
  ⟨3707445,3979073⟩,
  ⟨3707399,3979031⟩,
  ⟨3707352,3978988⟩,
  ⟨3707306,3978945⟩,
  ⟨3707260,3978903⟩,
  ⟨3707213,3978860⟩,
  ⟨3707167,3978817⟩,
  ⟨3707120,3978775⟩,
  ⟨3707074,3978732⟩,
  ⟨3707028,3978689⟩,
  ⟨3706981,3978647⟩,
  ⟨3706935,3978604⟩,
  ⟨3706889,3978562⟩,
  ⟨3706843,3978519⟩,
  ⟨3706796,3978476⟩,
  ⟨3706750,3978434⟩,
  ⟨3706704,3978391⟩,
  ⟨3706657,3978349⟩,
  ⟨3706611,3978306⟩
]

theorem screenB592400Block11136_11168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11136 screenB592400Boundary11168 screenB592400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11136 screenB592400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11168_11200 : List CellEndpoint := [
  ⟨3706565,3978263⟩,
  ⟨3706518,3978221⟩,
  ⟨3706472,3978178⟩,
  ⟨3706426,3978136⟩,
  ⟨3706380,3978093⟩,
  ⟨3706333,3978051⟩,
  ⟨3706287,3978008⟩,
  ⟨3706241,3977965⟩,
  ⟨3706194,3977923⟩,
  ⟨3706148,3977880⟩,
  ⟨3706102,3977838⟩,
  ⟨3706056,3977795⟩,
  ⟨3706009,3977753⟩,
  ⟨3705963,3977710⟩,
  ⟨3705917,3977667⟩,
  ⟨3705871,3977625⟩,
  ⟨3705824,3977582⟩,
  ⟨3705778,3977540⟩,
  ⟨3705732,3977497⟩,
  ⟨3705686,3977455⟩,
  ⟨3705639,3977412⟩,
  ⟨3705593,3977370⟩,
  ⟨3705547,3977327⟩,
  ⟨3705501,3977285⟩,
  ⟨3705454,3977242⟩,
  ⟨3705408,3977200⟩,
  ⟨3705362,3977157⟩,
  ⟨3705316,3977115⟩,
  ⟨3705270,3977072⟩,
  ⟨3705223,3977030⟩,
  ⟨3705177,3976987⟩,
  ⟨3705131,3976945⟩
]

theorem screenB592400Block11168_11200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11168 screenB592400Boundary11200 screenB592400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11168 screenB592400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11200_11232 : List CellEndpoint := [
  ⟨3705085,3976902⟩,
  ⟨3705039,3976860⟩,
  ⟨3704992,3976817⟩,
  ⟨3704946,3976775⟩,
  ⟨3704900,3976732⟩,
  ⟨3704854,3976690⟩,
  ⟨3704808,3976647⟩,
  ⟨3704761,3976605⟩,
  ⟨3704715,3976563⟩,
  ⟨3704669,3976520⟩,
  ⟨3704623,3976478⟩,
  ⟨3704577,3976435⟩,
  ⟨3704531,3976393⟩,
  ⟨3704485,3976350⟩,
  ⟨3704438,3976308⟩,
  ⟨3704392,3976265⟩,
  ⟨3704346,3976223⟩,
  ⟨3704300,3976181⟩,
  ⟨3704254,3976138⟩,
  ⟨3704208,3976096⟩,
  ⟨3704161,3976053⟩,
  ⟨3704115,3976011⟩,
  ⟨3704069,3975969⟩,
  ⟨3704023,3975926⟩,
  ⟨3703977,3975884⟩,
  ⟨3703931,3975841⟩,
  ⟨3703885,3975799⟩,
  ⟨3703839,3975757⟩,
  ⟨3703793,3975714⟩,
  ⟨3703746,3975672⟩,
  ⟨3703700,3975629⟩,
  ⟨3703654,3975587⟩
]

theorem screenB592400Block11200_11232 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11200 screenB592400Boundary11232 screenB592400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11200 screenB592400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11232_11264 : List CellEndpoint := [
  ⟨3703608,3975545⟩,
  ⟨3703562,3975502⟩,
  ⟨3703516,3975460⟩,
  ⟨3703470,3975418⟩,
  ⟨3703424,3975375⟩,
  ⟨3703378,3975333⟩,
  ⟨3703332,3975290⟩,
  ⟨3703286,3975248⟩,
  ⟨3703239,3975206⟩,
  ⟨3703193,3975163⟩,
  ⟨3703147,3975121⟩,
  ⟨3703101,3975079⟩,
  ⟨3703055,3975036⟩,
  ⟨3703009,3974994⟩,
  ⟨3702963,3974952⟩,
  ⟨3702917,3974909⟩,
  ⟨3702871,3974867⟩,
  ⟨3702825,3974825⟩,
  ⟨3702779,3974782⟩,
  ⟨3702733,3974740⟩,
  ⟨3702687,3974698⟩,
  ⟨3702641,3974656⟩,
  ⟨3702595,3974613⟩,
  ⟨3702549,3974571⟩,
  ⟨3702503,3974529⟩,
  ⟨3702457,3974486⟩,
  ⟨3702411,3974444⟩,
  ⟨3702365,3974402⟩,
  ⟨3702319,3974360⟩,
  ⟨3702273,3974317⟩,
  ⟨3702227,3974275⟩,
  ⟨3702181,3974233⟩
]

theorem screenB592400Block11232_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11232 screenB592400Boundary11264 screenB592400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11232 screenB592400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows10240_10304 : List CellEndpoint := screenB592400Rows10240_10272++screenB592400Rows10272_10304
theorem screenB592400Block10240_10304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary10304 screenB592400Rows10240_10304 :=
  screenB592400Block10240_10272.append screenB592400Block10272_10304

def screenB592400Rows10304_10368 : List CellEndpoint := screenB592400Rows10304_10336++screenB592400Rows10336_10368
theorem screenB592400Block10304_10368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10304 screenB592400Boundary10368 screenB592400Rows10304_10368 :=
  screenB592400Block10304_10336.append screenB592400Block10336_10368

def screenB592400Rows10240_10368 : List CellEndpoint := screenB592400Rows10240_10304++screenB592400Rows10304_10368
theorem screenB592400Block10240_10368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary10368 screenB592400Rows10240_10368 :=
  screenB592400Block10240_10304.append screenB592400Block10304_10368

def screenB592400Rows10368_10432 : List CellEndpoint := screenB592400Rows10368_10400++screenB592400Rows10400_10432
theorem screenB592400Block10368_10432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10368 screenB592400Boundary10432 screenB592400Rows10368_10432 :=
  screenB592400Block10368_10400.append screenB592400Block10400_10432

def screenB592400Rows10432_10496 : List CellEndpoint := screenB592400Rows10432_10464++screenB592400Rows10464_10496
theorem screenB592400Block10432_10496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10432 screenB592400Boundary10496 screenB592400Rows10432_10496 :=
  screenB592400Block10432_10464.append screenB592400Block10464_10496

def screenB592400Rows10368_10496 : List CellEndpoint := screenB592400Rows10368_10432++screenB592400Rows10432_10496
theorem screenB592400Block10368_10496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10368 screenB592400Boundary10496 screenB592400Rows10368_10496 :=
  screenB592400Block10368_10432.append screenB592400Block10432_10496

def screenB592400Rows10240_10496 : List CellEndpoint := screenB592400Rows10240_10368++screenB592400Rows10368_10496
theorem screenB592400Block10240_10496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary10496 screenB592400Rows10240_10496 :=
  screenB592400Block10240_10368.append screenB592400Block10368_10496

def screenB592400Rows10496_10560 : List CellEndpoint := screenB592400Rows10496_10528++screenB592400Rows10528_10560
theorem screenB592400Block10496_10560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10496 screenB592400Boundary10560 screenB592400Rows10496_10560 :=
  screenB592400Block10496_10528.append screenB592400Block10528_10560

def screenB592400Rows10560_10624 : List CellEndpoint := screenB592400Rows10560_10592++screenB592400Rows10592_10624
theorem screenB592400Block10560_10624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10560 screenB592400Boundary10624 screenB592400Rows10560_10624 :=
  screenB592400Block10560_10592.append screenB592400Block10592_10624

def screenB592400Rows10496_10624 : List CellEndpoint := screenB592400Rows10496_10560++screenB592400Rows10560_10624
theorem screenB592400Block10496_10624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10496 screenB592400Boundary10624 screenB592400Rows10496_10624 :=
  screenB592400Block10496_10560.append screenB592400Block10560_10624

def screenB592400Rows10624_10688 : List CellEndpoint := screenB592400Rows10624_10656++screenB592400Rows10656_10688
theorem screenB592400Block10624_10688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10624 screenB592400Boundary10688 screenB592400Rows10624_10688 :=
  screenB592400Block10624_10656.append screenB592400Block10656_10688

def screenB592400Rows10688_10752 : List CellEndpoint := screenB592400Rows10688_10720++screenB592400Rows10720_10752
theorem screenB592400Block10688_10752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10688 screenB592400Boundary10752 screenB592400Rows10688_10752 :=
  screenB592400Block10688_10720.append screenB592400Block10720_10752

def screenB592400Rows10624_10752 : List CellEndpoint := screenB592400Rows10624_10688++screenB592400Rows10688_10752
theorem screenB592400Block10624_10752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10624 screenB592400Boundary10752 screenB592400Rows10624_10752 :=
  screenB592400Block10624_10688.append screenB592400Block10688_10752

def screenB592400Rows10496_10752 : List CellEndpoint := screenB592400Rows10496_10624++screenB592400Rows10624_10752
theorem screenB592400Block10496_10752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10496 screenB592400Boundary10752 screenB592400Rows10496_10752 :=
  screenB592400Block10496_10624.append screenB592400Block10624_10752

def screenB592400Rows10240_10752 : List CellEndpoint := screenB592400Rows10240_10496++screenB592400Rows10496_10752
theorem screenB592400Block10240_10752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary10752 screenB592400Rows10240_10752 :=
  screenB592400Block10240_10496.append screenB592400Block10496_10752

def screenB592400Rows10752_10816 : List CellEndpoint := screenB592400Rows10752_10784++screenB592400Rows10784_10816
theorem screenB592400Block10752_10816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10752 screenB592400Boundary10816 screenB592400Rows10752_10816 :=
  screenB592400Block10752_10784.append screenB592400Block10784_10816

def screenB592400Rows10816_10880 : List CellEndpoint := screenB592400Rows10816_10848++screenB592400Rows10848_10880
theorem screenB592400Block10816_10880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10816 screenB592400Boundary10880 screenB592400Rows10816_10880 :=
  screenB592400Block10816_10848.append screenB592400Block10848_10880

def screenB592400Rows10752_10880 : List CellEndpoint := screenB592400Rows10752_10816++screenB592400Rows10816_10880
theorem screenB592400Block10752_10880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10752 screenB592400Boundary10880 screenB592400Rows10752_10880 :=
  screenB592400Block10752_10816.append screenB592400Block10816_10880

def screenB592400Rows10880_10944 : List CellEndpoint := screenB592400Rows10880_10912++screenB592400Rows10912_10944
theorem screenB592400Block10880_10944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10880 screenB592400Boundary10944 screenB592400Rows10880_10944 :=
  screenB592400Block10880_10912.append screenB592400Block10912_10944

def screenB592400Rows10944_11008 : List CellEndpoint := screenB592400Rows10944_10976++screenB592400Rows10976_11008
theorem screenB592400Block10944_11008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10944 screenB592400Boundary11008 screenB592400Rows10944_11008 :=
  screenB592400Block10944_10976.append screenB592400Block10976_11008

def screenB592400Rows10880_11008 : List CellEndpoint := screenB592400Rows10880_10944++screenB592400Rows10944_11008
theorem screenB592400Block10880_11008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10880 screenB592400Boundary11008 screenB592400Rows10880_11008 :=
  screenB592400Block10880_10944.append screenB592400Block10944_11008

def screenB592400Rows10752_11008 : List CellEndpoint := screenB592400Rows10752_10880++screenB592400Rows10880_11008
theorem screenB592400Block10752_11008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10752 screenB592400Boundary11008 screenB592400Rows10752_11008 :=
  screenB592400Block10752_10880.append screenB592400Block10880_11008

def screenB592400Rows11008_11072 : List CellEndpoint := screenB592400Rows11008_11040++screenB592400Rows11040_11072
theorem screenB592400Block11008_11072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11008 screenB592400Boundary11072 screenB592400Rows11008_11072 :=
  screenB592400Block11008_11040.append screenB592400Block11040_11072

def screenB592400Rows11072_11136 : List CellEndpoint := screenB592400Rows11072_11104++screenB592400Rows11104_11136
theorem screenB592400Block11072_11136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11072 screenB592400Boundary11136 screenB592400Rows11072_11136 :=
  screenB592400Block11072_11104.append screenB592400Block11104_11136

def screenB592400Rows11008_11136 : List CellEndpoint := screenB592400Rows11008_11072++screenB592400Rows11072_11136
theorem screenB592400Block11008_11136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11008 screenB592400Boundary11136 screenB592400Rows11008_11136 :=
  screenB592400Block11008_11072.append screenB592400Block11072_11136

def screenB592400Rows11136_11200 : List CellEndpoint := screenB592400Rows11136_11168++screenB592400Rows11168_11200
theorem screenB592400Block11136_11200 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11136 screenB592400Boundary11200 screenB592400Rows11136_11200 :=
  screenB592400Block11136_11168.append screenB592400Block11168_11200

def screenB592400Rows11200_11264 : List CellEndpoint := screenB592400Rows11200_11232++screenB592400Rows11232_11264
theorem screenB592400Block11200_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11200 screenB592400Boundary11264 screenB592400Rows11200_11264 :=
  screenB592400Block11200_11232.append screenB592400Block11232_11264

def screenB592400Rows11136_11264 : List CellEndpoint := screenB592400Rows11136_11200++screenB592400Rows11200_11264
theorem screenB592400Block11136_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11136 screenB592400Boundary11264 screenB592400Rows11136_11264 :=
  screenB592400Block11136_11200.append screenB592400Block11200_11264

def screenB592400Rows11008_11264 : List CellEndpoint := screenB592400Rows11008_11136++screenB592400Rows11136_11264
theorem screenB592400Block11008_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11008 screenB592400Boundary11264 screenB592400Rows11008_11264 :=
  screenB592400Block11008_11136.append screenB592400Block11136_11264

def screenB592400Rows10752_11264 : List CellEndpoint := screenB592400Rows10752_11008++screenB592400Rows11008_11264
theorem screenB592400Block10752_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10752 screenB592400Boundary11264 screenB592400Rows10752_11264 :=
  screenB592400Block10752_11008.append screenB592400Block11008_11264

def screenB592400Rows10240_11264 : List CellEndpoint := screenB592400Rows10240_10752++screenB592400Rows10752_11264
theorem screenB592400Block10240_11264 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary11264 screenB592400Rows10240_11264 :=
  screenB592400Block10240_10752.append screenB592400Block10752_11264

end V8.RealModel.ScreenGrid
