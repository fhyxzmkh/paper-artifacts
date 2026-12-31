import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows11008_11040 : List CellEndpoint := [
  ⟨3204367,3513622⟩,
  ⟨3204313,3513573⟩,
  ⟨3204259,3513525⟩,
  ⟨3204205,3513477⟩,
  ⟨3204150,3513428⟩,
  ⟨3204096,3513380⟩,
  ⟨3204042,3513332⟩,
  ⟨3203988,3513284⟩,
  ⟨3203934,3513236⟩,
  ⟨3203880,3513187⟩,
  ⟨3203825,3513139⟩,
  ⟨3203771,3513091⟩,
  ⟨3203717,3513043⟩,
  ⟨3203663,3512994⟩,
  ⟨3203609,3512946⟩,
  ⟨3203555,3512898⟩,
  ⟨3203500,3512850⟩,
  ⟨3203446,3512802⟩,
  ⟨3203392,3512753⟩,
  ⟨3203338,3512705⟩,
  ⟨3203284,3512657⟩,
  ⟨3203230,3512609⟩,
  ⟨3203176,3512561⟩,
  ⟨3203122,3512512⟩,
  ⟨3203067,3512464⟩,
  ⟨3203013,3512416⟩,
  ⟨3202959,3512368⟩,
  ⟨3202905,3512320⟩,
  ⟨3202851,3512272⟩,
  ⟨3202797,3512223⟩,
  ⟨3202743,3512175⟩,
  ⟨3202689,3512127⟩
]

theorem screenExample100000Block11008_11040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11008 screenExample100000Boundary11040 screenExample100000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11008 screenExample100000Rows11008_11040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11040_11072 : List CellEndpoint := [
  ⟨3202635,3512079⟩,
  ⟨3202581,3512031⟩,
  ⟨3202527,3511983⟩,
  ⟨3202472,3511935⟩,
  ⟨3202418,3511886⟩,
  ⟨3202364,3511838⟩,
  ⟨3202310,3511790⟩,
  ⟨3202256,3511742⟩,
  ⟨3202202,3511694⟩,
  ⟨3202148,3511646⟩,
  ⟨3202094,3511598⟩,
  ⟨3202040,3511550⟩,
  ⟨3201986,3511501⟩,
  ⟨3201932,3511453⟩,
  ⟨3201878,3511405⟩,
  ⟨3201824,3511357⟩,
  ⟨3201770,3511309⟩,
  ⟨3201716,3511261⟩,
  ⟨3201662,3511213⟩,
  ⟨3201608,3511165⟩,
  ⟨3201554,3511117⟩,
  ⟨3201500,3511069⟩,
  ⟨3201446,3511021⟩,
  ⟨3201392,3510973⟩,
  ⟨3201338,3510925⟩,
  ⟨3201284,3510876⟩,
  ⟨3201230,3510828⟩,
  ⟨3201176,3510780⟩,
  ⟨3201122,3510732⟩,
  ⟨3201068,3510684⟩,
  ⟨3201014,3510636⟩,
  ⟨3200960,3510588⟩
]

theorem screenExample100000Block11040_11072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11040 screenExample100000Boundary11072 screenExample100000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11040 screenExample100000Rows11040_11072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11072_11104 : List CellEndpoint := [
  ⟨3200906,3510540⟩,
  ⟨3200852,3510492⟩,
  ⟨3200798,3510444⟩,
  ⟨3200744,3510396⟩,
  ⟨3200690,3510348⟩,
  ⟨3200636,3510300⟩,
  ⟨3200582,3510252⟩,
  ⟨3200528,3510204⟩,
  ⟨3200474,3510156⟩,
  ⟨3200420,3510108⟩,
  ⟨3200366,3510060⟩,
  ⟨3200313,3510012⟩,
  ⟨3200259,3509964⟩,
  ⟨3200205,3509916⟩,
  ⟨3200151,3509868⟩,
  ⟨3200097,3509820⟩,
  ⟨3200043,3509772⟩,
  ⟨3199989,3509724⟩,
  ⟨3199935,3509676⟩,
  ⟨3199881,3509628⟩,
  ⟨3199827,3509580⟩,
  ⟨3199773,3509533⟩,
  ⟨3199720,3509485⟩,
  ⟨3199666,3509437⟩,
  ⟨3199612,3509389⟩,
  ⟨3199558,3509341⟩,
  ⟨3199504,3509293⟩,
  ⟨3199450,3509245⟩,
  ⟨3199396,3509197⟩,
  ⟨3199342,3509149⟩,
  ⟨3199289,3509101⟩,
  ⟨3199235,3509053⟩
]

theorem screenExample100000Block11072_11104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11072 screenExample100000Boundary11104 screenExample100000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11072 screenExample100000Rows11072_11104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11104_11136 : List CellEndpoint := [
  ⟨3199181,3509005⟩,
  ⟨3199127,3508957⟩,
  ⟨3199073,3508910⟩,
  ⟨3199019,3508862⟩,
  ⟨3198965,3508814⟩,
  ⟨3198912,3508766⟩,
  ⟨3198858,3508718⟩,
  ⟨3198804,3508670⟩,
  ⟨3198750,3508622⟩,
  ⟨3198696,3508574⟩,
  ⟨3198643,3508527⟩,
  ⟨3198589,3508479⟩,
  ⟨3198535,3508431⟩,
  ⟨3198481,3508383⟩,
  ⟨3198427,3508335⟩,
  ⟨3198373,3508287⟩,
  ⟨3198320,3508239⟩,
  ⟨3198266,3508192⟩,
  ⟨3198212,3508144⟩,
  ⟨3198158,3508096⟩,
  ⟨3198105,3508048⟩,
  ⟨3198051,3508000⟩,
  ⟨3197997,3507952⟩,
  ⟨3197943,3507905⟩,
  ⟨3197890,3507857⟩,
  ⟨3197836,3507809⟩,
  ⟨3197782,3507761⟩,
  ⟨3197728,3507713⟩,
  ⟨3197674,3507666⟩,
  ⟨3197621,3507618⟩,
  ⟨3197567,3507570⟩,
  ⟨3197513,3507522⟩
]

theorem screenExample100000Block11104_11136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11104 screenExample100000Boundary11136 screenExample100000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11104 screenExample100000Rows11104_11136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11136_11168 : List CellEndpoint := [
  ⟨3197460,3507474⟩,
  ⟨3197406,3507427⟩,
  ⟨3197352,3507379⟩,
  ⟨3197298,3507331⟩,
  ⟨3197245,3507283⟩,
  ⟨3197191,3507235⟩,
  ⟨3197137,3507188⟩,
  ⟨3197083,3507140⟩,
  ⟨3197030,3507092⟩,
  ⟨3196976,3507044⟩,
  ⟨3196922,3506997⟩,
  ⟨3196869,3506949⟩,
  ⟨3196815,3506901⟩,
  ⟨3196761,3506853⟩,
  ⟨3196708,3506806⟩,
  ⟨3196654,3506758⟩,
  ⟨3196600,3506710⟩,
  ⟨3196547,3506663⟩,
  ⟨3196493,3506615⟩,
  ⟨3196439,3506567⟩,
  ⟨3196386,3506519⟩,
  ⟨3196332,3506472⟩,
  ⟨3196278,3506424⟩,
  ⟨3196225,3506376⟩,
  ⟨3196171,3506329⟩,
  ⟨3196117,3506281⟩,
  ⟨3196064,3506233⟩,
  ⟨3196010,3506185⟩,
  ⟨3195956,3506138⟩,
  ⟨3195903,3506090⟩,
  ⟨3195849,3506042⟩,
  ⟨3195795,3505995⟩
]

theorem screenExample100000Block11136_11168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11136 screenExample100000Boundary11168 screenExample100000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11136 screenExample100000Rows11136_11168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11168_11200 : List CellEndpoint := [
  ⟨3195742,3505947⟩,
  ⟨3195688,3505899⟩,
  ⟨3195635,3505852⟩,
  ⟨3195581,3505804⟩,
  ⟨3195527,3505756⟩,
  ⟨3195474,3505709⟩,
  ⟨3195420,3505661⟩,
  ⟨3195367,3505614⟩,
  ⟨3195313,3505566⟩,
  ⟨3195259,3505518⟩,
  ⟨3195206,3505471⟩,
  ⟨3195152,3505423⟩,
  ⟨3195099,3505375⟩,
  ⟨3195045,3505328⟩,
  ⟨3194992,3505280⟩,
  ⟨3194938,3505233⟩,
  ⟨3194884,3505185⟩,
  ⟨3194831,3505137⟩,
  ⟨3194777,3505090⟩,
  ⟨3194724,3505042⟩,
  ⟨3194670,3504995⟩,
  ⟨3194617,3504947⟩,
  ⟨3194563,3504899⟩,
  ⟨3194510,3504852⟩,
  ⟨3194456,3504804⟩,
  ⟨3194402,3504757⟩,
  ⟨3194349,3504709⟩,
  ⟨3194295,3504661⟩,
  ⟨3194242,3504614⟩,
  ⟨3194188,3504566⟩,
  ⟨3194135,3504519⟩,
  ⟨3194081,3504471⟩
]

theorem screenExample100000Block11168_11200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11168 screenExample100000Boundary11200 screenExample100000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11168 screenExample100000Rows11168_11200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11200_11232 : List CellEndpoint := [
  ⟨3194028,3504424⟩,
  ⟨3193974,3504376⟩,
  ⟨3193921,3504329⟩,
  ⟨3193867,3504281⟩,
  ⟨3193814,3504234⟩,
  ⟨3193760,3504186⟩,
  ⟨3193707,3504138⟩,
  ⟨3193653,3504091⟩,
  ⟨3193600,3504043⟩,
  ⟨3193546,3503996⟩,
  ⟨3193493,3503948⟩,
  ⟨3193439,3503901⟩,
  ⟨3193386,3503853⟩,
  ⟨3193333,3503806⟩,
  ⟨3193279,3503758⟩,
  ⟨3193226,3503711⟩,
  ⟨3193172,3503663⟩,
  ⟨3193119,3503616⟩,
  ⟨3193065,3503568⟩,
  ⟨3193012,3503521⟩,
  ⟨3192958,3503473⟩,
  ⟨3192905,3503426⟩,
  ⟨3192852,3503378⟩,
  ⟨3192798,3503331⟩,
  ⟨3192745,3503284⟩,
  ⟨3192691,3503236⟩,
  ⟨3192638,3503189⟩,
  ⟨3192585,3503141⟩,
  ⟨3192531,3503094⟩,
  ⟨3192478,3503046⟩,
  ⟨3192424,3502999⟩,
  ⟨3192371,3502951⟩
]

theorem screenExample100000Block11200_11232 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11200 screenExample100000Boundary11232 screenExample100000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11200 screenExample100000Rows11200_11232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11232_11264 : List CellEndpoint := [
  ⟨3192318,3502904⟩,
  ⟨3192264,3502857⟩,
  ⟨3192211,3502809⟩,
  ⟨3192157,3502762⟩,
  ⟨3192104,3502714⟩,
  ⟨3192051,3502667⟩,
  ⟨3191997,3502619⟩,
  ⟨3191944,3502572⟩,
  ⟨3191891,3502525⟩,
  ⟨3191837,3502477⟩,
  ⟨3191784,3502430⟩,
  ⟨3191730,3502382⟩,
  ⟨3191677,3502335⟩,
  ⟨3191624,3502288⟩,
  ⟨3191570,3502240⟩,
  ⟨3191517,3502193⟩,
  ⟨3191464,3502146⟩,
  ⟨3191410,3502098⟩,
  ⟨3191357,3502051⟩,
  ⟨3191304,3502003⟩,
  ⟨3191250,3501956⟩,
  ⟨3191197,3501909⟩,
  ⟨3191144,3501861⟩,
  ⟨3191090,3501814⟩,
  ⟨3191037,3501767⟩,
  ⟨3190984,3501719⟩,
  ⟨3190931,3501672⟩,
  ⟨3190877,3501625⟩,
  ⟨3190824,3501577⟩,
  ⟨3190771,3501530⟩,
  ⟨3190717,3501483⟩,
  ⟨3190664,3501435⟩
]

theorem screenExample100000Block11232_11264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11232 screenExample100000Boundary11264 screenExample100000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 11232 screenExample100000Rows11232_11264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows11008_11072 : List CellEndpoint := screenExample100000Rows11008_11040++screenExample100000Rows11040_11072
theorem screenExample100000Block11008_11072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11008 screenExample100000Boundary11072 screenExample100000Rows11008_11072 :=
  screenExample100000Block11008_11040.append screenExample100000Block11040_11072

def screenExample100000Rows11072_11136 : List CellEndpoint := screenExample100000Rows11072_11104++screenExample100000Rows11104_11136
theorem screenExample100000Block11072_11136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11072 screenExample100000Boundary11136 screenExample100000Rows11072_11136 :=
  screenExample100000Block11072_11104.append screenExample100000Block11104_11136

def screenExample100000Rows11008_11136 : List CellEndpoint := screenExample100000Rows11008_11072++screenExample100000Rows11072_11136
theorem screenExample100000Block11008_11136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11008 screenExample100000Boundary11136 screenExample100000Rows11008_11136 :=
  screenExample100000Block11008_11072.append screenExample100000Block11072_11136

def screenExample100000Rows11136_11200 : List CellEndpoint := screenExample100000Rows11136_11168++screenExample100000Rows11168_11200
theorem screenExample100000Block11136_11200 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11136 screenExample100000Boundary11200 screenExample100000Rows11136_11200 :=
  screenExample100000Block11136_11168.append screenExample100000Block11168_11200

def screenExample100000Rows11200_11264 : List CellEndpoint := screenExample100000Rows11200_11232++screenExample100000Rows11232_11264
theorem screenExample100000Block11200_11264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11200 screenExample100000Boundary11264 screenExample100000Rows11200_11264 :=
  screenExample100000Block11200_11232.append screenExample100000Block11232_11264

def screenExample100000Rows11136_11264 : List CellEndpoint := screenExample100000Rows11136_11200++screenExample100000Rows11200_11264
theorem screenExample100000Block11136_11264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11136 screenExample100000Boundary11264 screenExample100000Rows11136_11264 :=
  screenExample100000Block11136_11200.append screenExample100000Block11200_11264

def screenExample100000Rows11008_11264 : List CellEndpoint := screenExample100000Rows11008_11136++screenExample100000Rows11136_11264
theorem screenExample100000Block11008_11264 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary11008 screenExample100000Boundary11264 screenExample100000Rows11008_11264 :=
  screenExample100000Block11008_11136.append screenExample100000Block11136_11264

end V8.RealModel.ScreenGrid
