import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows10240_10272 : List CellEndpoint := [
  ⟨3744677,4013427⟩,
  ⟨3744627,4013381⟩,
  ⟨3744577,4013335⟩,
  ⟨3744527,4013289⟩,
  ⟨3744477,4013243⟩,
  ⟨3744428,4013197⟩,
  ⟨3744378,4013151⟩,
  ⟨3744328,4013105⟩,
  ⟨3744278,4013059⟩,
  ⟨3744229,4013012⟩,
  ⟨3744179,4012966⟩,
  ⟨3744129,4012920⟩,
  ⟨3744079,4012874⟩,
  ⟨3744030,4012828⟩,
  ⟨3743980,4012782⟩,
  ⟨3743930,4012736⟩,
  ⟨3743880,4012690⟩,
  ⟨3743831,4012644⟩,
  ⟨3743781,4012598⟩,
  ⟨3743731,4012552⟩,
  ⟨3743681,4012506⟩,
  ⟨3743632,4012460⟩,
  ⟨3743582,4012414⟩,
  ⟨3743532,4012368⟩,
  ⟨3743483,4012322⟩,
  ⟨3743433,4012276⟩,
  ⟨3743383,4012230⟩,
  ⟨3743334,4012184⟩,
  ⟨3743284,4012138⟩,
  ⟨3743234,4012092⟩,
  ⟨3743185,4012046⟩,
  ⟨3743135,4012000⟩
]

theorem screenB577900Block10240_10272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary10272 screenB577900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10240 screenB577900Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10272_10304 : List CellEndpoint := [
  ⟨3743085,4011954⟩,
  ⟨3743035,4011909⟩,
  ⟨3742986,4011863⟩,
  ⟨3742936,4011817⟩,
  ⟨3742886,4011771⟩,
  ⟨3742837,4011725⟩,
  ⟨3742787,4011679⟩,
  ⟨3742738,4011633⟩,
  ⟨3742688,4011587⟩,
  ⟨3742638,4011541⟩,
  ⟨3742589,4011495⟩,
  ⟨3742539,4011449⟩,
  ⟨3742489,4011403⟩,
  ⟨3742440,4011357⟩,
  ⟨3742390,4011312⟩,
  ⟨3742340,4011266⟩,
  ⟨3742291,4011220⟩,
  ⟨3742241,4011174⟩,
  ⟨3742192,4011128⟩,
  ⟨3742142,4011082⟩,
  ⟨3742092,4011036⟩,
  ⟨3742043,4010990⟩,
  ⟨3741993,4010944⟩,
  ⟨3741944,4010899⟩,
  ⟨3741894,4010853⟩,
  ⟨3741845,4010807⟩,
  ⟨3741795,4010761⟩,
  ⟨3741745,4010715⟩,
  ⟨3741696,4010669⟩,
  ⟨3741646,4010624⟩,
  ⟨3741597,4010578⟩,
  ⟨3741547,4010532⟩
]

theorem screenB577900Block10272_10304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10272 screenB577900Boundary10304 screenB577900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10272 screenB577900Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10304_10336 : List CellEndpoint := [
  ⟨3741498,4010486⟩,
  ⟨3741448,4010440⟩,
  ⟨3741399,4010394⟩,
  ⟨3741349,4010349⟩,
  ⟨3741299,4010303⟩,
  ⟨3741250,4010257⟩,
  ⟨3741200,4010211⟩,
  ⟨3741151,4010165⟩,
  ⟨3741101,4010120⟩,
  ⟨3741052,4010074⟩,
  ⟨3741002,4010028⟩,
  ⟨3740953,4009982⟩,
  ⟨3740903,4009936⟩,
  ⟨3740854,4009891⟩,
  ⟨3740804,4009845⟩,
  ⟨3740755,4009799⟩,
  ⟨3740705,4009753⟩,
  ⟨3740656,4009708⟩,
  ⟨3740606,4009662⟩,
  ⟨3740557,4009616⟩,
  ⟨3740507,4009570⟩,
  ⟨3740458,4009525⟩,
  ⟨3740409,4009479⟩,
  ⟨3740359,4009433⟩,
  ⟨3740310,4009387⟩,
  ⟨3740260,4009342⟩,
  ⟨3740211,4009296⟩,
  ⟨3740161,4009250⟩,
  ⟨3740112,4009204⟩,
  ⟨3740062,4009159⟩,
  ⟨3740013,4009113⟩,
  ⟨3739964,4009067⟩
]

theorem screenB577900Block10304_10336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10304 screenB577900Boundary10336 screenB577900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10304 screenB577900Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10336_10368 : List CellEndpoint := [
  ⟨3739914,4009022⟩,
  ⟨3739865,4008976⟩,
  ⟨3739815,4008930⟩,
  ⟨3739766,4008885⟩,
  ⟨3739717,4008839⟩,
  ⟨3739667,4008793⟩,
  ⟨3739618,4008748⟩,
  ⟨3739568,4008702⟩,
  ⟨3739519,4008656⟩,
  ⟨3739470,4008610⟩,
  ⟨3739420,4008565⟩,
  ⟨3739371,4008519⟩,
  ⟨3739321,4008474⟩,
  ⟨3739272,4008428⟩,
  ⟨3739223,4008382⟩,
  ⟨3739173,4008337⟩,
  ⟨3739124,4008291⟩,
  ⟨3739075,4008245⟩,
  ⟨3739025,4008200⟩,
  ⟨3738976,4008154⟩,
  ⟨3738927,4008108⟩,
  ⟨3738877,4008063⟩,
  ⟨3738828,4008017⟩,
  ⟨3738779,4007972⟩,
  ⟨3738729,4007926⟩,
  ⟨3738680,4007880⟩,
  ⟨3738631,4007835⟩,
  ⟨3738581,4007789⟩,
  ⟨3738532,4007744⟩,
  ⟨3738483,4007698⟩,
  ⟨3738433,4007652⟩,
  ⟨3738384,4007607⟩
]

theorem screenB577900Block10336_10368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10336 screenB577900Boundary10368 screenB577900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10336 screenB577900Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10368_10400 : List CellEndpoint := [
  ⟨3738335,4007561⟩,
  ⟨3738286,4007516⟩,
  ⟨3738236,4007470⟩,
  ⟨3738187,4007425⟩,
  ⟨3738138,4007379⟩,
  ⟨3738088,4007333⟩,
  ⟨3738039,4007288⟩,
  ⟨3737990,4007242⟩,
  ⟨3737941,4007197⟩,
  ⟨3737891,4007151⟩,
  ⟨3737842,4007106⟩,
  ⟨3737793,4007060⟩,
  ⟨3737744,4007015⟩,
  ⟨3737694,4006969⟩,
  ⟨3737645,4006924⟩,
  ⟨3737596,4006878⟩,
  ⟨3737547,4006833⟩,
  ⟨3737497,4006787⟩,
  ⟨3737448,4006742⟩,
  ⟨3737399,4006696⟩,
  ⟨3737350,4006651⟩,
  ⟨3737300,4006605⟩,
  ⟨3737251,4006560⟩,
  ⟨3737202,4006514⟩,
  ⟨3737153,4006469⟩,
  ⟨3737104,4006423⟩,
  ⟨3737054,4006378⟩,
  ⟨3737005,4006332⟩,
  ⟨3736956,4006287⟩,
  ⟨3736907,4006241⟩,
  ⟨3736858,4006196⟩,
  ⟨3736808,4006150⟩
]

theorem screenB577900Block10368_10400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10368 screenB577900Boundary10400 screenB577900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10368 screenB577900Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10400_10432 : List CellEndpoint := [
  ⟨3736759,4006105⟩,
  ⟨3736710,4006060⟩,
  ⟨3736661,4006014⟩,
  ⟨3736612,4005969⟩,
  ⟨3736563,4005923⟩,
  ⟨3736513,4005878⟩,
  ⟨3736464,4005832⟩,
  ⟨3736415,4005787⟩,
  ⟨3736366,4005741⟩,
  ⟨3736317,4005696⟩,
  ⟨3736268,4005651⟩,
  ⟨3736219,4005605⟩,
  ⟨3736169,4005560⟩,
  ⟨3736120,4005514⟩,
  ⟨3736071,4005469⟩,
  ⟨3736022,4005424⟩,
  ⟨3735973,4005378⟩,
  ⟨3735924,4005333⟩,
  ⟨3735875,4005288⟩,
  ⟨3735826,4005242⟩,
  ⟨3735777,4005197⟩,
  ⟨3735727,4005151⟩,
  ⟨3735678,4005106⟩,
  ⟨3735629,4005061⟩,
  ⟨3735580,4005015⟩,
  ⟨3735531,4004970⟩,
  ⟨3735482,4004925⟩,
  ⟨3735433,4004879⟩,
  ⟨3735384,4004834⟩,
  ⟨3735335,4004789⟩,
  ⟨3735286,4004743⟩,
  ⟨3735237,4004698⟩
]

theorem screenB577900Block10400_10432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10400 screenB577900Boundary10432 screenB577900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10400 screenB577900Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10432_10464 : List CellEndpoint := [
  ⟨3735188,4004653⟩,
  ⟨3735139,4004607⟩,
  ⟨3735090,4004562⟩,
  ⟨3735041,4004517⟩,
  ⟨3734991,4004471⟩,
  ⟨3734942,4004426⟩,
  ⟨3734893,4004381⟩,
  ⟨3734844,4004335⟩,
  ⟨3734795,4004290⟩,
  ⟨3734746,4004245⟩,
  ⟨3734697,4004200⟩,
  ⟨3734648,4004154⟩,
  ⟨3734599,4004109⟩,
  ⟨3734550,4004064⟩,
  ⟨3734501,4004018⟩,
  ⟨3734452,4003973⟩,
  ⟨3734403,4003928⟩,
  ⟨3734354,4003883⟩,
  ⟨3734305,4003837⟩,
  ⟨3734256,4003792⟩,
  ⟨3734207,4003747⟩,
  ⟨3734158,4003702⟩,
  ⟨3734109,4003656⟩,
  ⟨3734061,4003611⟩,
  ⟨3734012,4003566⟩,
  ⟨3733963,4003521⟩,
  ⟨3733914,4003476⟩,
  ⟨3733865,4003430⟩,
  ⟨3733816,4003385⟩,
  ⟨3733767,4003340⟩,
  ⟨3733718,4003295⟩,
  ⟨3733669,4003249⟩
]

theorem screenB577900Block10432_10464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10432 screenB577900Boundary10464 screenB577900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10432 screenB577900Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10464_10496 : List CellEndpoint := [
  ⟨3733620,4003204⟩,
  ⟨3733571,4003159⟩,
  ⟨3733522,4003114⟩,
  ⟨3733473,4003069⟩,
  ⟨3733424,4003024⟩,
  ⟨3733375,4002978⟩,
  ⟨3733327,4002933⟩,
  ⟨3733278,4002888⟩,
  ⟨3733229,4002843⟩,
  ⟨3733180,4002798⟩,
  ⟨3733131,4002752⟩,
  ⟨3733082,4002707⟩,
  ⟨3733033,4002662⟩,
  ⟨3732984,4002617⟩,
  ⟨3732936,4002572⟩,
  ⟨3732887,4002527⟩,
  ⟨3732838,4002482⟩,
  ⟨3732789,4002436⟩,
  ⟨3732740,4002391⟩,
  ⟨3732691,4002346⟩,
  ⟨3732642,4002301⟩,
  ⟨3732594,4002256⟩,
  ⟨3732545,4002211⟩,
  ⟨3732496,4002166⟩,
  ⟨3732447,4002121⟩,
  ⟨3732398,4002076⟩,
  ⟨3732349,4002030⟩,
  ⟨3732301,4001985⟩,
  ⟨3732252,4001940⟩,
  ⟨3732203,4001895⟩,
  ⟨3732154,4001850⟩,
  ⟨3732105,4001805⟩
]

theorem screenB577900Block10464_10496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10464 screenB577900Boundary10496 screenB577900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10464 screenB577900Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10496_10528 : List CellEndpoint := [
  ⟨3732056,4001760⟩,
  ⟨3732008,4001715⟩,
  ⟨3731959,4001670⟩,
  ⟨3731910,4001625⟩,
  ⟨3731861,4001580⟩,
  ⟨3731813,4001535⟩,
  ⟨3731764,4001489⟩,
  ⟨3731715,4001444⟩,
  ⟨3731666,4001399⟩,
  ⟨3731617,4001354⟩,
  ⟨3731569,4001309⟩,
  ⟨3731520,4001264⟩,
  ⟨3731471,4001219⟩,
  ⟨3731422,4001174⟩,
  ⟨3731374,4001129⟩,
  ⟨3731325,4001084⟩,
  ⟨3731276,4001039⟩,
  ⟨3731227,4000994⟩,
  ⟨3731179,4000949⟩,
  ⟨3731130,4000904⟩,
  ⟨3731081,4000859⟩,
  ⟨3731032,4000814⟩,
  ⟨3730984,4000769⟩,
  ⟨3730935,4000724⟩,
  ⟨3730886,4000679⟩,
  ⟨3730837,4000634⟩,
  ⟨3730789,4000589⟩,
  ⟨3730740,4000544⟩,
  ⟨3730691,4000499⟩,
  ⟨3730643,4000454⟩,
  ⟨3730594,4000409⟩,
  ⟨3730545,4000364⟩
]

theorem screenB577900Block10496_10528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10496 screenB577900Boundary10528 screenB577900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10496 screenB577900Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10528_10560 : List CellEndpoint := [
  ⟨3730497,4000319⟩,
  ⟨3730448,4000274⟩,
  ⟨3730399,4000230⟩,
  ⟨3730351,4000185⟩,
  ⟨3730302,4000140⟩,
  ⟨3730253,4000095⟩,
  ⟨3730205,4000050⟩,
  ⟨3730156,4000005⟩,
  ⟨3730107,3999960⟩,
  ⟨3730059,3999915⟩,
  ⟨3730010,3999870⟩,
  ⟨3729961,3999825⟩,
  ⟨3729913,3999780⟩,
  ⟨3729864,3999735⟩,
  ⟨3729815,3999690⟩,
  ⟨3729767,3999646⟩,
  ⟨3729718,3999601⟩,
  ⟨3729669,3999556⟩,
  ⟨3729621,3999511⟩,
  ⟨3729572,3999466⟩,
  ⟨3729524,3999421⟩,
  ⟨3729475,3999376⟩,
  ⟨3729426,3999331⟩,
  ⟨3729378,3999286⟩,
  ⟨3729329,3999242⟩,
  ⟨3729281,3999197⟩,
  ⟨3729232,3999152⟩,
  ⟨3729183,3999107⟩,
  ⟨3729135,3999062⟩,
  ⟨3729086,3999017⟩,
  ⟨3729038,3998973⟩,
  ⟨3728989,3998928⟩
]

theorem screenB577900Block10528_10560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10528 screenB577900Boundary10560 screenB577900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10528 screenB577900Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10560_10592 : List CellEndpoint := [
  ⟨3728940,3998883⟩,
  ⟨3728892,3998838⟩,
  ⟨3728843,3998793⟩,
  ⟨3728795,3998748⟩,
  ⟨3728746,3998704⟩,
  ⟨3728698,3998659⟩,
  ⟨3728649,3998614⟩,
  ⟨3728601,3998569⟩,
  ⟨3728552,3998524⟩,
  ⟨3728504,3998480⟩,
  ⟨3728455,3998435⟩,
  ⟨3728406,3998390⟩,
  ⟨3728358,3998345⟩,
  ⟨3728309,3998300⟩,
  ⟨3728261,3998256⟩,
  ⟨3728212,3998211⟩,
  ⟨3728164,3998166⟩,
  ⟨3728115,3998121⟩,
  ⟨3728067,3998076⟩,
  ⟨3728018,3998032⟩,
  ⟨3727970,3997987⟩,
  ⟨3727921,3997942⟩,
  ⟨3727873,3997897⟩,
  ⟨3727824,3997853⟩,
  ⟨3727776,3997808⟩,
  ⟨3727728,3997763⟩,
  ⟨3727679,3997719⟩,
  ⟨3727631,3997674⟩,
  ⟨3727582,3997629⟩,
  ⟨3727534,3997584⟩,
  ⟨3727485,3997540⟩,
  ⟨3727437,3997495⟩
]

theorem screenB577900Block10560_10592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10560 screenB577900Boundary10592 screenB577900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10560 screenB577900Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10592_10624 : List CellEndpoint := [
  ⟨3727388,3997450⟩,
  ⟨3727340,3997405⟩,
  ⟨3727291,3997361⟩,
  ⟨3727243,3997316⟩,
  ⟨3727195,3997271⟩,
  ⟨3727146,3997227⟩,
  ⟨3727098,3997182⟩,
  ⟨3727049,3997137⟩,
  ⟨3727001,3997093⟩,
  ⟨3726952,3997048⟩,
  ⟨3726904,3997003⟩,
  ⟨3726856,3996959⟩,
  ⟨3726807,3996914⟩,
  ⟨3726759,3996869⟩,
  ⟨3726710,3996825⟩,
  ⟨3726662,3996780⟩,
  ⟨3726614,3996735⟩,
  ⟨3726565,3996691⟩,
  ⟨3726517,3996646⟩,
  ⟨3726469,3996601⟩,
  ⟨3726420,3996557⟩,
  ⟨3726372,3996512⟩,
  ⟨3726323,3996467⟩,
  ⟨3726275,3996423⟩,
  ⟨3726227,3996378⟩,
  ⟨3726178,3996334⟩,
  ⟨3726130,3996289⟩,
  ⟨3726082,3996244⟩,
  ⟨3726033,3996200⟩,
  ⟨3725985,3996155⟩,
  ⟨3725937,3996111⟩,
  ⟨3725888,3996066⟩
]

theorem screenB577900Block10592_10624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10592 screenB577900Boundary10624 screenB577900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10592 screenB577900Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10624_10656 : List CellEndpoint := [
  ⟨3725840,3996021⟩,
  ⟨3725792,3995977⟩,
  ⟨3725743,3995932⟩,
  ⟨3725695,3995888⟩,
  ⟨3725647,3995843⟩,
  ⟨3725598,3995798⟩,
  ⟨3725550,3995754⟩,
  ⟨3725502,3995709⟩,
  ⟨3725454,3995665⟩,
  ⟨3725405,3995620⟩,
  ⟨3725357,3995576⟩,
  ⟨3725309,3995531⟩,
  ⟨3725260,3995487⟩,
  ⟨3725212,3995442⟩,
  ⟨3725164,3995397⟩,
  ⟨3725116,3995353⟩,
  ⟨3725067,3995308⟩,
  ⟨3725019,3995264⟩,
  ⟨3724971,3995219⟩,
  ⟨3724922,3995175⟩,
  ⟨3724874,3995130⟩,
  ⟨3724826,3995086⟩,
  ⟨3724778,3995041⟩,
  ⟨3724729,3994997⟩,
  ⟨3724681,3994952⟩,
  ⟨3724633,3994908⟩,
  ⟨3724585,3994863⟩,
  ⟨3724537,3994819⟩,
  ⟨3724488,3994774⟩,
  ⟨3724440,3994730⟩,
  ⟨3724392,3994685⟩,
  ⟨3724344,3994641⟩
]

theorem screenB577900Block10624_10656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10624 screenB577900Boundary10656 screenB577900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10624 screenB577900Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10656_10688 : List CellEndpoint := [
  ⟨3724295,3994596⟩,
  ⟨3724247,3994552⟩,
  ⟨3724199,3994507⟩,
  ⟨3724151,3994463⟩,
  ⟨3724103,3994419⟩,
  ⟨3724054,3994374⟩,
  ⟨3724006,3994330⟩,
  ⟨3723958,3994285⟩,
  ⟨3723910,3994241⟩,
  ⟨3723862,3994196⟩,
  ⟨3723814,3994152⟩,
  ⟨3723765,3994107⟩,
  ⟨3723717,3994063⟩,
  ⟨3723669,3994019⟩,
  ⟨3723621,3993974⟩,
  ⟨3723573,3993930⟩,
  ⟨3723525,3993885⟩,
  ⟨3723476,3993841⟩,
  ⟨3723428,3993796⟩,
  ⟨3723380,3993752⟩,
  ⟨3723332,3993708⟩,
  ⟨3723284,3993663⟩,
  ⟨3723236,3993619⟩,
  ⟨3723188,3993575⟩,
  ⟨3723139,3993530⟩,
  ⟨3723091,3993486⟩,
  ⟨3723043,3993441⟩,
  ⟨3722995,3993397⟩,
  ⟨3722947,3993353⟩,
  ⟨3722899,3993308⟩,
  ⟨3722851,3993264⟩,
  ⟨3722803,3993220⟩
]

theorem screenB577900Block10656_10688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10656 screenB577900Boundary10688 screenB577900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10656 screenB577900Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10688_10720 : List CellEndpoint := [
  ⟨3722755,3993175⟩,
  ⟨3722707,3993131⟩,
  ⟨3722658,3993087⟩,
  ⟨3722610,3993042⟩,
  ⟨3722562,3992998⟩,
  ⟨3722514,3992953⟩,
  ⟨3722466,3992909⟩,
  ⟨3722418,3992865⟩,
  ⟨3722370,3992820⟩,
  ⟨3722322,3992776⟩,
  ⟨3722274,3992732⟩,
  ⟨3722226,3992688⟩,
  ⟨3722178,3992643⟩,
  ⟨3722130,3992599⟩,
  ⟨3722082,3992555⟩,
  ⟨3722034,3992510⟩,
  ⟨3721986,3992466⟩,
  ⟨3721938,3992422⟩,
  ⟨3721890,3992377⟩,
  ⟨3721841,3992333⟩,
  ⟨3721793,3992289⟩,
  ⟨3721745,3992245⟩,
  ⟨3721697,3992200⟩,
  ⟨3721649,3992156⟩,
  ⟨3721601,3992112⟩,
  ⟨3721553,3992068⟩,
  ⟨3721505,3992023⟩,
  ⟨3721457,3991979⟩,
  ⟨3721409,3991935⟩,
  ⟨3721361,3991891⟩,
  ⟨3721313,3991846⟩,
  ⟨3721265,3991802⟩
]

theorem screenB577900Block10688_10720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10688 screenB577900Boundary10720 screenB577900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10688 screenB577900Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10720_10752 : List CellEndpoint := [
  ⟨3721217,3991758⟩,
  ⟨3721169,3991714⟩,
  ⟨3721122,3991669⟩,
  ⟨3721074,3991625⟩,
  ⟨3721026,3991581⟩,
  ⟨3720978,3991537⟩,
  ⟨3720930,3991492⟩,
  ⟨3720882,3991448⟩,
  ⟨3720834,3991404⟩,
  ⟨3720786,3991360⟩,
  ⟨3720738,3991316⟩,
  ⟨3720690,3991271⟩,
  ⟨3720642,3991227⟩,
  ⟨3720594,3991183⟩,
  ⟨3720546,3991139⟩,
  ⟨3720498,3991095⟩,
  ⟨3720450,3991051⟩,
  ⟨3720402,3991006⟩,
  ⟨3720354,3990962⟩,
  ⟨3720307,3990918⟩,
  ⟨3720259,3990874⟩,
  ⟨3720211,3990830⟩,
  ⟨3720163,3990786⟩,
  ⟨3720115,3990741⟩,
  ⟨3720067,3990697⟩,
  ⟨3720019,3990653⟩,
  ⟨3719971,3990609⟩,
  ⟨3719923,3990565⟩,
  ⟨3719876,3990521⟩,
  ⟨3719828,3990477⟩,
  ⟨3719780,3990432⟩,
  ⟨3719732,3990388⟩
]

theorem screenB577900Block10720_10752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10720 screenB577900Boundary10752 screenB577900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10720 screenB577900Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10752_10784 : List CellEndpoint := [
  ⟨3719684,3990344⟩,
  ⟨3719636,3990300⟩,
  ⟨3719588,3990256⟩,
  ⟨3719540,3990212⟩,
  ⟨3719493,3990168⟩,
  ⟨3719445,3990124⟩,
  ⟨3719397,3990080⟩,
  ⟨3719349,3990036⟩,
  ⟨3719301,3989991⟩,
  ⟨3719253,3989947⟩,
  ⟨3719206,3989903⟩,
  ⟨3719158,3989859⟩,
  ⟨3719110,3989815⟩,
  ⟨3719062,3989771⟩,
  ⟨3719014,3989727⟩,
  ⟨3718967,3989683⟩,
  ⟨3718919,3989639⟩,
  ⟨3718871,3989595⟩,
  ⟨3718823,3989551⟩,
  ⟨3718775,3989507⟩,
  ⟨3718728,3989463⟩,
  ⟨3718680,3989419⟩,
  ⟨3718632,3989375⟩,
  ⟨3718584,3989331⟩,
  ⟨3718536,3989286⟩,
  ⟨3718489,3989242⟩,
  ⟨3718441,3989198⟩,
  ⟨3718393,3989154⟩,
  ⟨3718345,3989110⟩,
  ⟨3718298,3989066⟩,
  ⟨3718250,3989022⟩,
  ⟨3718202,3988978⟩
]

theorem screenB577900Block10752_10784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10752 screenB577900Boundary10784 screenB577900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10752 screenB577900Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10784_10816 : List CellEndpoint := [
  ⟨3718154,3988934⟩,
  ⟨3718107,3988890⟩,
  ⟨3718059,3988846⟩,
  ⟨3718011,3988802⟩,
  ⟨3717964,3988758⟩,
  ⟨3717916,3988714⟩,
  ⟨3717868,3988670⟩,
  ⟨3717820,3988626⟩,
  ⟨3717773,3988582⟩,
  ⟨3717725,3988539⟩,
  ⟨3717677,3988495⟩,
  ⟨3717630,3988451⟩,
  ⟨3717582,3988407⟩,
  ⟨3717534,3988363⟩,
  ⟨3717486,3988319⟩,
  ⟨3717439,3988275⟩,
  ⟨3717391,3988231⟩,
  ⟨3717343,3988187⟩,
  ⟨3717296,3988143⟩,
  ⟨3717248,3988099⟩,
  ⟨3717200,3988055⟩,
  ⟨3717153,3988011⟩,
  ⟨3717105,3987967⟩,
  ⟨3717057,3987923⟩,
  ⟨3717010,3987879⟩,
  ⟨3716962,3987836⟩,
  ⟨3716914,3987792⟩,
  ⟨3716867,3987748⟩,
  ⟨3716819,3987704⟩,
  ⟨3716771,3987660⟩,
  ⟨3716724,3987616⟩,
  ⟨3716676,3987572⟩
]

theorem screenB577900Block10784_10816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10784 screenB577900Boundary10816 screenB577900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10784 screenB577900Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10816_10848 : List CellEndpoint := [
  ⟨3716628,3987528⟩,
  ⟨3716581,3987484⟩,
  ⟨3716533,3987440⟩,
  ⟨3716486,3987397⟩,
  ⟨3716438,3987353⟩,
  ⟨3716390,3987309⟩,
  ⟨3716343,3987265⟩,
  ⟨3716295,3987221⟩,
  ⟨3716247,3987177⟩,
  ⟨3716200,3987133⟩,
  ⟨3716152,3987090⟩,
  ⟨3716105,3987046⟩,
  ⟨3716057,3987002⟩,
  ⟨3716010,3986958⟩,
  ⟨3715962,3986914⟩,
  ⟨3715914,3986870⟩,
  ⟨3715867,3986827⟩,
  ⟨3715819,3986783⟩,
  ⟨3715772,3986739⟩,
  ⟨3715724,3986695⟩,
  ⟨3715676,3986651⟩,
  ⟨3715629,3986608⟩,
  ⟨3715581,3986564⟩,
  ⟨3715534,3986520⟩,
  ⟨3715486,3986476⟩,
  ⟨3715439,3986432⟩,
  ⟨3715391,3986389⟩,
  ⟨3715344,3986345⟩,
  ⟨3715296,3986301⟩,
  ⟨3715249,3986257⟩,
  ⟨3715201,3986213⟩,
  ⟨3715154,3986170⟩
]

theorem screenB577900Block10816_10848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10816 screenB577900Boundary10848 screenB577900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10816 screenB577900Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10848_10880 : List CellEndpoint := [
  ⟨3715106,3986126⟩,
  ⟨3715059,3986082⟩,
  ⟨3715011,3986038⟩,
  ⟨3714964,3985995⟩,
  ⟨3714916,3985951⟩,
  ⟨3714869,3985907⟩,
  ⟨3714821,3985863⟩,
  ⟨3714774,3985820⟩,
  ⟨3714726,3985776⟩,
  ⟨3714679,3985732⟩,
  ⟨3714631,3985688⟩,
  ⟨3714584,3985645⟩,
  ⟨3714536,3985601⟩,
  ⟨3714489,3985557⟩,
  ⟨3714441,3985513⟩,
  ⟨3714394,3985470⟩,
  ⟨3714346,3985426⟩,
  ⟨3714299,3985382⟩,
  ⟨3714251,3985339⟩,
  ⟨3714204,3985295⟩,
  ⟨3714156,3985251⟩,
  ⟨3714109,3985208⟩,
  ⟨3714061,3985164⟩,
  ⟨3714014,3985120⟩,
  ⟨3713967,3985076⟩,
  ⟨3713919,3985033⟩,
  ⟨3713872,3984989⟩,
  ⟨3713824,3984945⟩,
  ⟨3713777,3984902⟩,
  ⟨3713729,3984858⟩,
  ⟨3713682,3984814⟩,
  ⟨3713635,3984771⟩
]

theorem screenB577900Block10848_10880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10848 screenB577900Boundary10880 screenB577900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10848 screenB577900Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10880_10912 : List CellEndpoint := [
  ⟨3713587,3984727⟩,
  ⟨3713540,3984683⟩,
  ⟨3713492,3984640⟩,
  ⟨3713445,3984596⟩,
  ⟨3713398,3984553⟩,
  ⟨3713350,3984509⟩,
  ⟨3713303,3984465⟩,
  ⟨3713256,3984422⟩,
  ⟨3713208,3984378⟩,
  ⟨3713161,3984334⟩,
  ⟨3713113,3984291⟩,
  ⟨3713066,3984247⟩,
  ⟨3713019,3984204⟩,
  ⟨3712971,3984160⟩,
  ⟨3712924,3984116⟩,
  ⟨3712877,3984073⟩,
  ⟨3712829,3984029⟩,
  ⟨3712782,3983986⟩,
  ⟨3712735,3983942⟩,
  ⟨3712687,3983898⟩,
  ⟨3712640,3983855⟩,
  ⟨3712593,3983811⟩,
  ⟨3712545,3983768⟩,
  ⟨3712498,3983724⟩,
  ⟨3712451,3983680⟩,
  ⟨3712403,3983637⟩,
  ⟨3712356,3983593⟩,
  ⟨3712309,3983550⟩,
  ⟨3712261,3983506⟩,
  ⟨3712214,3983463⟩,
  ⟨3712167,3983419⟩,
  ⟨3712119,3983376⟩
]

theorem screenB577900Block10880_10912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10880 screenB577900Boundary10912 screenB577900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10880 screenB577900Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10912_10944 : List CellEndpoint := [
  ⟨3712072,3983332⟩,
  ⟨3712025,3983289⟩,
  ⟨3711978,3983245⟩,
  ⟨3711930,3983201⟩,
  ⟨3711883,3983158⟩,
  ⟨3711836,3983114⟩,
  ⟨3711789,3983071⟩,
  ⟨3711741,3983027⟩,
  ⟨3711694,3982984⟩,
  ⟨3711647,3982940⟩,
  ⟨3711600,3982897⟩,
  ⟨3711552,3982853⟩,
  ⟨3711505,3982810⟩,
  ⟨3711458,3982766⟩,
  ⟨3711411,3982723⟩,
  ⟨3711363,3982679⟩,
  ⟨3711316,3982636⟩,
  ⟨3711269,3982592⟩,
  ⟨3711222,3982549⟩,
  ⟨3711174,3982505⟩,
  ⟨3711127,3982462⟩,
  ⟨3711080,3982419⟩,
  ⟨3711033,3982375⟩,
  ⟨3710985,3982332⟩,
  ⟨3710938,3982288⟩,
  ⟨3710891,3982245⟩,
  ⟨3710844,3982201⟩,
  ⟨3710797,3982158⟩,
  ⟨3710749,3982114⟩,
  ⟨3710702,3982071⟩,
  ⟨3710655,3982028⟩,
  ⟨3710608,3981984⟩
]

theorem screenB577900Block10912_10944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10912 screenB577900Boundary10944 screenB577900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10912 screenB577900Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10944_10976 : List CellEndpoint := [
  ⟨3710561,3981941⟩,
  ⟨3710513,3981897⟩,
  ⟨3710466,3981854⟩,
  ⟨3710419,3981810⟩,
  ⟨3710372,3981767⟩,
  ⟨3710325,3981724⟩,
  ⟨3710278,3981680⟩,
  ⟨3710230,3981637⟩,
  ⟨3710183,3981593⟩,
  ⟨3710136,3981550⟩,
  ⟨3710089,3981507⟩,
  ⟨3710042,3981463⟩,
  ⟨3709995,3981420⟩,
  ⟨3709948,3981376⟩,
  ⟨3709900,3981333⟩,
  ⟨3709853,3981290⟩,
  ⟨3709806,3981246⟩,
  ⟨3709759,3981203⟩,
  ⟨3709712,3981160⟩,
  ⟨3709665,3981116⟩,
  ⟨3709618,3981073⟩,
  ⟨3709571,3981030⟩,
  ⟨3709523,3980986⟩,
  ⟨3709476,3980943⟩,
  ⟨3709429,3980899⟩,
  ⟨3709382,3980856⟩,
  ⟨3709335,3980813⟩,
  ⟨3709288,3980769⟩,
  ⟨3709241,3980726⟩,
  ⟨3709194,3980683⟩,
  ⟨3709147,3980640⟩,
  ⟨3709100,3980596⟩
]

theorem screenB577900Block10944_10976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10944 screenB577900Boundary10976 screenB577900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10944 screenB577900Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10976_11008 : List CellEndpoint := [
  ⟨3709053,3980553⟩,
  ⟨3709006,3980510⟩,
  ⟨3708958,3980466⟩,
  ⟨3708911,3980423⟩,
  ⟨3708864,3980380⟩,
  ⟨3708817,3980336⟩,
  ⟨3708770,3980293⟩,
  ⟨3708723,3980250⟩,
  ⟨3708676,3980206⟩,
  ⟨3708629,3980163⟩,
  ⟨3708582,3980120⟩,
  ⟨3708535,3980077⟩,
  ⟨3708488,3980033⟩,
  ⟨3708441,3979990⟩,
  ⟨3708394,3979947⟩,
  ⟨3708347,3979904⟩,
  ⟨3708300,3979860⟩,
  ⟨3708253,3979817⟩,
  ⟨3708206,3979774⟩,
  ⟨3708159,3979731⟩,
  ⟨3708112,3979687⟩,
  ⟨3708065,3979644⟩,
  ⟨3708018,3979601⟩,
  ⟨3707971,3979558⟩,
  ⟨3707924,3979514⟩,
  ⟨3707877,3979471⟩,
  ⟨3707830,3979428⟩,
  ⟨3707783,3979385⟩,
  ⟨3707736,3979342⟩,
  ⟨3707689,3979298⟩,
  ⟨3707642,3979255⟩,
  ⟨3707595,3979212⟩
]

theorem screenB577900Block10976_11008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10976 screenB577900Boundary11008 screenB577900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 10976 screenB577900Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11008_11040 : List CellEndpoint := [
  ⟨3707548,3979169⟩,
  ⟨3707501,3979126⟩,
  ⟨3707454,3979082⟩,
  ⟨3707407,3979039⟩,
  ⟨3707360,3978996⟩,
  ⟨3707313,3978953⟩,
  ⟨3707266,3978910⟩,
  ⟨3707220,3978866⟩,
  ⟨3707173,3978823⟩,
  ⟨3707126,3978780⟩,
  ⟨3707079,3978737⟩,
  ⟨3707032,3978694⟩,
  ⟨3706985,3978651⟩,
  ⟨3706938,3978607⟩,
  ⟨3706891,3978564⟩,
  ⟨3706844,3978521⟩,
  ⟨3706797,3978478⟩,
  ⟨3706750,3978435⟩,
  ⟨3706704,3978392⟩,
  ⟨3706657,3978349⟩,
  ⟨3706610,3978305⟩,
  ⟨3706563,3978262⟩,
  ⟨3706516,3978219⟩,
  ⟨3706469,3978176⟩,
  ⟨3706422,3978133⟩,
  ⟨3706375,3978090⟩,
  ⟨3706329,3978047⟩,
  ⟨3706282,3978004⟩,
  ⟨3706235,3977960⟩,
  ⟨3706188,3977917⟩,
  ⟨3706141,3977874⟩,
  ⟨3706094,3977831⟩
]

theorem screenB577900Block11008_11040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11008 screenB577900Boundary11040 screenB577900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11008 screenB577900Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11040_11072 : List CellEndpoint := [
  ⟨3706047,3977788⟩,
  ⟨3706001,3977745⟩,
  ⟨3705954,3977702⟩,
  ⟨3705907,3977659⟩,
  ⟨3705860,3977616⟩,
  ⟨3705813,3977573⟩,
  ⟨3705766,3977530⟩,
  ⟨3705720,3977487⟩,
  ⟨3705673,3977444⟩,
  ⟨3705626,3977400⟩,
  ⟨3705579,3977357⟩,
  ⟨3705532,3977314⟩,
  ⟨3705485,3977271⟩,
  ⟨3705439,3977228⟩,
  ⟨3705392,3977185⟩,
  ⟨3705345,3977142⟩,
  ⟨3705298,3977099⟩,
  ⟨3705251,3977056⟩,
  ⟨3705205,3977013⟩,
  ⟨3705158,3976970⟩,
  ⟨3705111,3976927⟩,
  ⟨3705064,3976884⟩,
  ⟨3705018,3976841⟩,
  ⟨3704971,3976798⟩,
  ⟨3704924,3976755⟩,
  ⟨3704877,3976712⟩,
  ⟨3704830,3976669⟩,
  ⟨3704784,3976626⟩,
  ⟨3704737,3976583⟩,
  ⟨3704690,3976540⟩,
  ⟨3704643,3976497⟩,
  ⟨3704597,3976454⟩
]

theorem screenB577900Block11040_11072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11040 screenB577900Boundary11072 screenB577900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11040 screenB577900Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11072_11104 : List CellEndpoint := [
  ⟨3704550,3976411⟩,
  ⟨3704503,3976368⟩,
  ⟨3704457,3976325⟩,
  ⟨3704410,3976282⟩,
  ⟨3704363,3976239⟩,
  ⟨3704316,3976196⟩,
  ⟨3704270,3976153⟩,
  ⟨3704223,3976110⟩,
  ⟨3704176,3976067⟩,
  ⟨3704129,3976024⟩,
  ⟨3704083,3975981⟩,
  ⟨3704036,3975939⟩,
  ⟨3703989,3975896⟩,
  ⟨3703943,3975853⟩,
  ⟨3703896,3975810⟩,
  ⟨3703849,3975767⟩,
  ⟨3703803,3975724⟩,
  ⟨3703756,3975681⟩,
  ⟨3703709,3975638⟩,
  ⟨3703662,3975595⟩,
  ⟨3703616,3975552⟩,
  ⟨3703569,3975509⟩,
  ⟨3703522,3975466⟩,
  ⟨3703476,3975424⟩,
  ⟨3703429,3975381⟩,
  ⟨3703382,3975338⟩,
  ⟨3703336,3975295⟩,
  ⟨3703289,3975252⟩,
  ⟨3703242,3975209⟩,
  ⟨3703196,3975166⟩,
  ⟨3703149,3975123⟩,
  ⟨3703103,3975080⟩
]

theorem screenB577900Block11072_11104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11072 screenB577900Boundary11104 screenB577900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11072 screenB577900Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11104_11136 : List CellEndpoint := [
  ⟨3703056,3975038⟩,
  ⟨3703009,3974995⟩,
  ⟨3702963,3974952⟩,
  ⟨3702916,3974909⟩,
  ⟨3702869,3974866⟩,
  ⟨3702823,3974823⟩,
  ⟨3702776,3974780⟩,
  ⟨3702730,3974738⟩,
  ⟨3702683,3974695⟩,
  ⟨3702636,3974652⟩,
  ⟨3702590,3974609⟩,
  ⟨3702543,3974566⟩,
  ⟨3702497,3974523⟩,
  ⟨3702450,3974481⟩,
  ⟨3702403,3974438⟩,
  ⟨3702357,3974395⟩,
  ⟨3702310,3974352⟩,
  ⟨3702264,3974309⟩,
  ⟨3702217,3974267⟩,
  ⟨3702170,3974224⟩,
  ⟨3702124,3974181⟩,
  ⟨3702077,3974138⟩,
  ⟨3702031,3974095⟩,
  ⟨3701984,3974053⟩,
  ⟨3701938,3974010⟩,
  ⟨3701891,3973967⟩,
  ⟨3701845,3973924⟩,
  ⟨3701798,3973881⟩,
  ⟨3701752,3973839⟩,
  ⟨3701705,3973796⟩,
  ⟨3701658,3973753⟩,
  ⟨3701612,3973710⟩
]

theorem screenB577900Block11104_11136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11104 screenB577900Boundary11136 screenB577900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11104 screenB577900Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11136_11168 : List CellEndpoint := [
  ⟨3701565,3973668⟩,
  ⟨3701519,3973625⟩,
  ⟨3701472,3973582⟩,
  ⟨3701426,3973539⟩,
  ⟨3701379,3973497⟩,
  ⟨3701333,3973454⟩,
  ⟨3701286,3973411⟩,
  ⟨3701240,3973368⟩,
  ⟨3701193,3973326⟩,
  ⟨3701147,3973283⟩,
  ⟨3701100,3973240⟩,
  ⟨3701054,3973198⟩,
  ⟨3701007,3973155⟩,
  ⟨3700961,3973112⟩,
  ⟨3700914,3973069⟩,
  ⟨3700868,3973027⟩,
  ⟨3700821,3972984⟩,
  ⟨3700775,3972941⟩,
  ⟨3700729,3972899⟩,
  ⟨3700682,3972856⟩,
  ⟨3700636,3972813⟩,
  ⟨3700589,3972771⟩,
  ⟨3700543,3972728⟩,
  ⟨3700496,3972685⟩,
  ⟨3700450,3972642⟩,
  ⟨3700403,3972600⟩,
  ⟨3700357,3972557⟩,
  ⟨3700311,3972514⟩,
  ⟨3700264,3972472⟩,
  ⟨3700218,3972429⟩,
  ⟨3700171,3972386⟩,
  ⟨3700125,3972344⟩
]

theorem screenB577900Block11136_11168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11136 screenB577900Boundary11168 screenB577900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11136 screenB577900Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11168_11200 : List CellEndpoint := [
  ⟨3700078,3972301⟩,
  ⟨3700032,3972259⟩,
  ⟨3699986,3972216⟩,
  ⟨3699939,3972173⟩,
  ⟨3699893,3972131⟩,
  ⟨3699846,3972088⟩,
  ⟨3699800,3972045⟩,
  ⟨3699754,3972003⟩,
  ⟨3699707,3971960⟩,
  ⟨3699661,3971918⟩,
  ⟨3699615,3971875⟩,
  ⟨3699568,3971832⟩,
  ⟨3699522,3971790⟩,
  ⟨3699475,3971747⟩,
  ⟨3699429,3971704⟩,
  ⟨3699383,3971662⟩,
  ⟨3699336,3971619⟩,
  ⟨3699290,3971577⟩,
  ⟨3699244,3971534⟩,
  ⟨3699197,3971492⟩,
  ⟨3699151,3971449⟩,
  ⟨3699105,3971406⟩,
  ⟨3699058,3971364⟩,
  ⟨3699012,3971321⟩,
  ⟨3698966,3971279⟩,
  ⟨3698919,3971236⟩,
  ⟨3698873,3971194⟩,
  ⟨3698827,3971151⟩,
  ⟨3698780,3971108⟩,
  ⟨3698734,3971066⟩,
  ⟨3698688,3971023⟩,
  ⟨3698641,3970981⟩
]

theorem screenB577900Block11168_11200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11168 screenB577900Boundary11200 screenB577900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11168 screenB577900Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11200_11232 : List CellEndpoint := [
  ⟨3698595,3970938⟩,
  ⟨3698549,3970896⟩,
  ⟨3698502,3970853⟩,
  ⟨3698456,3970811⟩,
  ⟨3698410,3970768⟩,
  ⟨3698364,3970726⟩,
  ⟨3698317,3970683⟩,
  ⟨3698271,3970641⟩,
  ⟨3698225,3970598⟩,
  ⟨3698178,3970556⟩,
  ⟨3698132,3970513⟩,
  ⟨3698086,3970471⟩,
  ⟨3698040,3970428⟩,
  ⟨3697993,3970386⟩,
  ⟨3697947,3970343⟩,
  ⟨3697901,3970301⟩,
  ⟨3697854,3970258⟩,
  ⟨3697808,3970216⟩,
  ⟨3697762,3970173⟩,
  ⟨3697716,3970131⟩,
  ⟨3697669,3970088⟩,
  ⟨3697623,3970046⟩,
  ⟨3697577,3970003⟩,
  ⟨3697531,3969961⟩,
  ⟨3697484,3969918⟩,
  ⟨3697438,3969876⟩,
  ⟨3697392,3969833⟩,
  ⟨3697346,3969791⟩,
  ⟨3697300,3969748⟩,
  ⟨3697253,3969706⟩,
  ⟨3697207,3969664⟩,
  ⟨3697161,3969621⟩
]

theorem screenB577900Block11200_11232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11200 screenB577900Boundary11232 screenB577900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11200 screenB577900Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11232_11264 : List CellEndpoint := [
  ⟨3697115,3969579⟩,
  ⟨3697068,3969536⟩,
  ⟨3697022,3969494⟩,
  ⟨3696976,3969451⟩,
  ⟨3696930,3969409⟩,
  ⟨3696884,3969367⟩,
  ⟨3696838,3969324⟩,
  ⟨3696791,3969282⟩,
  ⟨3696745,3969239⟩,
  ⟨3696699,3969197⟩,
  ⟨3696653,3969155⟩,
  ⟨3696607,3969112⟩,
  ⟨3696560,3969070⟩,
  ⟨3696514,3969027⟩,
  ⟨3696468,3968985⟩,
  ⟨3696422,3968943⟩,
  ⟨3696376,3968900⟩,
  ⟨3696330,3968858⟩,
  ⟨3696284,3968816⟩,
  ⟨3696237,3968773⟩,
  ⟨3696191,3968731⟩,
  ⟨3696145,3968688⟩,
  ⟨3696099,3968646⟩,
  ⟨3696053,3968604⟩,
  ⟨3696007,3968561⟩,
  ⟨3695961,3968519⟩,
  ⟨3695914,3968477⟩,
  ⟨3695868,3968434⟩,
  ⟨3695822,3968392⟩,
  ⟨3695776,3968350⟩,
  ⟨3695730,3968307⟩,
  ⟨3695684,3968265⟩
]

theorem screenB577900Block11232_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11232 screenB577900Boundary11264 screenB577900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11232 screenB577900Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows10240_10304 : List CellEndpoint := screenB577900Rows10240_10272++screenB577900Rows10272_10304
theorem screenB577900Block10240_10304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary10304 screenB577900Rows10240_10304 :=
  screenB577900Block10240_10272.append screenB577900Block10272_10304

def screenB577900Rows10304_10368 : List CellEndpoint := screenB577900Rows10304_10336++screenB577900Rows10336_10368
theorem screenB577900Block10304_10368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10304 screenB577900Boundary10368 screenB577900Rows10304_10368 :=
  screenB577900Block10304_10336.append screenB577900Block10336_10368

def screenB577900Rows10240_10368 : List CellEndpoint := screenB577900Rows10240_10304++screenB577900Rows10304_10368
theorem screenB577900Block10240_10368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary10368 screenB577900Rows10240_10368 :=
  screenB577900Block10240_10304.append screenB577900Block10304_10368

def screenB577900Rows10368_10432 : List CellEndpoint := screenB577900Rows10368_10400++screenB577900Rows10400_10432
theorem screenB577900Block10368_10432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10368 screenB577900Boundary10432 screenB577900Rows10368_10432 :=
  screenB577900Block10368_10400.append screenB577900Block10400_10432

def screenB577900Rows10432_10496 : List CellEndpoint := screenB577900Rows10432_10464++screenB577900Rows10464_10496
theorem screenB577900Block10432_10496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10432 screenB577900Boundary10496 screenB577900Rows10432_10496 :=
  screenB577900Block10432_10464.append screenB577900Block10464_10496

def screenB577900Rows10368_10496 : List CellEndpoint := screenB577900Rows10368_10432++screenB577900Rows10432_10496
theorem screenB577900Block10368_10496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10368 screenB577900Boundary10496 screenB577900Rows10368_10496 :=
  screenB577900Block10368_10432.append screenB577900Block10432_10496

def screenB577900Rows10240_10496 : List CellEndpoint := screenB577900Rows10240_10368++screenB577900Rows10368_10496
theorem screenB577900Block10240_10496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary10496 screenB577900Rows10240_10496 :=
  screenB577900Block10240_10368.append screenB577900Block10368_10496

def screenB577900Rows10496_10560 : List CellEndpoint := screenB577900Rows10496_10528++screenB577900Rows10528_10560
theorem screenB577900Block10496_10560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10496 screenB577900Boundary10560 screenB577900Rows10496_10560 :=
  screenB577900Block10496_10528.append screenB577900Block10528_10560

def screenB577900Rows10560_10624 : List CellEndpoint := screenB577900Rows10560_10592++screenB577900Rows10592_10624
theorem screenB577900Block10560_10624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10560 screenB577900Boundary10624 screenB577900Rows10560_10624 :=
  screenB577900Block10560_10592.append screenB577900Block10592_10624

def screenB577900Rows10496_10624 : List CellEndpoint := screenB577900Rows10496_10560++screenB577900Rows10560_10624
theorem screenB577900Block10496_10624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10496 screenB577900Boundary10624 screenB577900Rows10496_10624 :=
  screenB577900Block10496_10560.append screenB577900Block10560_10624

def screenB577900Rows10624_10688 : List CellEndpoint := screenB577900Rows10624_10656++screenB577900Rows10656_10688
theorem screenB577900Block10624_10688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10624 screenB577900Boundary10688 screenB577900Rows10624_10688 :=
  screenB577900Block10624_10656.append screenB577900Block10656_10688

def screenB577900Rows10688_10752 : List CellEndpoint := screenB577900Rows10688_10720++screenB577900Rows10720_10752
theorem screenB577900Block10688_10752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10688 screenB577900Boundary10752 screenB577900Rows10688_10752 :=
  screenB577900Block10688_10720.append screenB577900Block10720_10752

def screenB577900Rows10624_10752 : List CellEndpoint := screenB577900Rows10624_10688++screenB577900Rows10688_10752
theorem screenB577900Block10624_10752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10624 screenB577900Boundary10752 screenB577900Rows10624_10752 :=
  screenB577900Block10624_10688.append screenB577900Block10688_10752

def screenB577900Rows10496_10752 : List CellEndpoint := screenB577900Rows10496_10624++screenB577900Rows10624_10752
theorem screenB577900Block10496_10752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10496 screenB577900Boundary10752 screenB577900Rows10496_10752 :=
  screenB577900Block10496_10624.append screenB577900Block10624_10752

def screenB577900Rows10240_10752 : List CellEndpoint := screenB577900Rows10240_10496++screenB577900Rows10496_10752
theorem screenB577900Block10240_10752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary10752 screenB577900Rows10240_10752 :=
  screenB577900Block10240_10496.append screenB577900Block10496_10752

def screenB577900Rows10752_10816 : List CellEndpoint := screenB577900Rows10752_10784++screenB577900Rows10784_10816
theorem screenB577900Block10752_10816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10752 screenB577900Boundary10816 screenB577900Rows10752_10816 :=
  screenB577900Block10752_10784.append screenB577900Block10784_10816

def screenB577900Rows10816_10880 : List CellEndpoint := screenB577900Rows10816_10848++screenB577900Rows10848_10880
theorem screenB577900Block10816_10880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10816 screenB577900Boundary10880 screenB577900Rows10816_10880 :=
  screenB577900Block10816_10848.append screenB577900Block10848_10880

def screenB577900Rows10752_10880 : List CellEndpoint := screenB577900Rows10752_10816++screenB577900Rows10816_10880
theorem screenB577900Block10752_10880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10752 screenB577900Boundary10880 screenB577900Rows10752_10880 :=
  screenB577900Block10752_10816.append screenB577900Block10816_10880

def screenB577900Rows10880_10944 : List CellEndpoint := screenB577900Rows10880_10912++screenB577900Rows10912_10944
theorem screenB577900Block10880_10944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10880 screenB577900Boundary10944 screenB577900Rows10880_10944 :=
  screenB577900Block10880_10912.append screenB577900Block10912_10944

def screenB577900Rows10944_11008 : List CellEndpoint := screenB577900Rows10944_10976++screenB577900Rows10976_11008
theorem screenB577900Block10944_11008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10944 screenB577900Boundary11008 screenB577900Rows10944_11008 :=
  screenB577900Block10944_10976.append screenB577900Block10976_11008

def screenB577900Rows10880_11008 : List CellEndpoint := screenB577900Rows10880_10944++screenB577900Rows10944_11008
theorem screenB577900Block10880_11008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10880 screenB577900Boundary11008 screenB577900Rows10880_11008 :=
  screenB577900Block10880_10944.append screenB577900Block10944_11008

def screenB577900Rows10752_11008 : List CellEndpoint := screenB577900Rows10752_10880++screenB577900Rows10880_11008
theorem screenB577900Block10752_11008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10752 screenB577900Boundary11008 screenB577900Rows10752_11008 :=
  screenB577900Block10752_10880.append screenB577900Block10880_11008

def screenB577900Rows11008_11072 : List CellEndpoint := screenB577900Rows11008_11040++screenB577900Rows11040_11072
theorem screenB577900Block11008_11072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11008 screenB577900Boundary11072 screenB577900Rows11008_11072 :=
  screenB577900Block11008_11040.append screenB577900Block11040_11072

def screenB577900Rows11072_11136 : List CellEndpoint := screenB577900Rows11072_11104++screenB577900Rows11104_11136
theorem screenB577900Block11072_11136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11072 screenB577900Boundary11136 screenB577900Rows11072_11136 :=
  screenB577900Block11072_11104.append screenB577900Block11104_11136

def screenB577900Rows11008_11136 : List CellEndpoint := screenB577900Rows11008_11072++screenB577900Rows11072_11136
theorem screenB577900Block11008_11136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11008 screenB577900Boundary11136 screenB577900Rows11008_11136 :=
  screenB577900Block11008_11072.append screenB577900Block11072_11136

def screenB577900Rows11136_11200 : List CellEndpoint := screenB577900Rows11136_11168++screenB577900Rows11168_11200
theorem screenB577900Block11136_11200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11136 screenB577900Boundary11200 screenB577900Rows11136_11200 :=
  screenB577900Block11136_11168.append screenB577900Block11168_11200

def screenB577900Rows11200_11264 : List CellEndpoint := screenB577900Rows11200_11232++screenB577900Rows11232_11264
theorem screenB577900Block11200_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11200 screenB577900Boundary11264 screenB577900Rows11200_11264 :=
  screenB577900Block11200_11232.append screenB577900Block11232_11264

def screenB577900Rows11136_11264 : List CellEndpoint := screenB577900Rows11136_11200++screenB577900Rows11200_11264
theorem screenB577900Block11136_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11136 screenB577900Boundary11264 screenB577900Rows11136_11264 :=
  screenB577900Block11136_11200.append screenB577900Block11200_11264

def screenB577900Rows11008_11264 : List CellEndpoint := screenB577900Rows11008_11136++screenB577900Rows11136_11264
theorem screenB577900Block11008_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11008 screenB577900Boundary11264 screenB577900Rows11008_11264 :=
  screenB577900Block11008_11136.append screenB577900Block11136_11264

def screenB577900Rows10752_11264 : List CellEndpoint := screenB577900Rows10752_11008++screenB577900Rows11008_11264
theorem screenB577900Block10752_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10752 screenB577900Boundary11264 screenB577900Rows10752_11264 :=
  screenB577900Block10752_11008.append screenB577900Block11008_11264

def screenB577900Rows10240_11264 : List CellEndpoint := screenB577900Rows10240_10752++screenB577900Rows10752_11264
theorem screenB577900Block10240_11264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary11264 screenB577900Rows10240_11264 :=
  screenB577900Block10240_10752.append screenB577900Block10752_11264

end V8.RealModel.ScreenGrid
