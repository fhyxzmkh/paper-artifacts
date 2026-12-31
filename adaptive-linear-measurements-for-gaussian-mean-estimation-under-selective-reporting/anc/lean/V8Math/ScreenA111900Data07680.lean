import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows07680_07712 : List CellEndpoint := [
  ⟨3441952,3729536⟩,
  ⟨3441881,3729470⟩,
  ⟨3441810,3729405⟩,
  ⟨3441739,3729339⟩,
  ⟨3441668,3729273⟩,
  ⟨3441597,3729208⟩,
  ⟨3441526,3729142⟩,
  ⟨3441455,3729077⟩,
  ⟨3441384,3729011⟩,
  ⟨3441313,3728946⟩,
  ⟨3441242,3728880⟩,
  ⟨3441171,3728815⟩,
  ⟨3441100,3728749⟩,
  ⟨3441030,3728683⟩,
  ⟨3440959,3728618⟩,
  ⟨3440888,3728552⟩,
  ⟨3440817,3728487⟩,
  ⟨3440746,3728421⟩,
  ⟨3440675,3728356⟩,
  ⟨3440604,3728290⟩,
  ⟨3440533,3728225⟩,
  ⟨3440462,3728160⟩,
  ⟨3440391,3728094⟩,
  ⟨3440321,3728029⟩,
  ⟨3440250,3727963⟩,
  ⟨3440179,3727898⟩,
  ⟨3440108,3727832⟩,
  ⟨3440037,3727767⟩,
  ⟨3439966,3727701⟩,
  ⟨3439896,3727636⟩,
  ⟨3439825,3727571⟩,
  ⟨3439754,3727505⟩
]

theorem screenA111900Block07680_07712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07680 screenA111900Boundary07712 screenA111900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7680 screenA111900Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07712_07744 : List CellEndpoint := [
  ⟨3439683,3727440⟩,
  ⟨3439612,3727374⟩,
  ⟨3439542,3727309⟩,
  ⟨3439471,3727244⟩,
  ⟨3439400,3727178⟩,
  ⟨3439329,3727113⟩,
  ⟨3439259,3727048⟩,
  ⟨3439188,3726982⟩,
  ⟨3439117,3726917⟩,
  ⟨3439046,3726852⟩,
  ⟨3438976,3726786⟩,
  ⟨3438905,3726721⟩,
  ⟨3438834,3726656⟩,
  ⟨3438764,3726591⟩,
  ⟨3438693,3726525⟩,
  ⟨3438622,3726460⟩,
  ⟨3438551,3726395⟩,
  ⟨3438481,3726329⟩,
  ⟨3438410,3726264⟩,
  ⟨3438340,3726199⟩,
  ⟨3438269,3726134⟩,
  ⟨3438198,3726068⟩,
  ⟨3438128,3726003⟩,
  ⟨3438057,3725938⟩,
  ⟨3437986,3725873⟩,
  ⟨3437916,3725808⟩,
  ⟨3437845,3725742⟩,
  ⟨3437774,3725677⟩,
  ⟨3437704,3725612⟩,
  ⟨3437633,3725547⟩,
  ⟨3437563,3725482⟩,
  ⟨3437492,3725417⟩
]

theorem screenA111900Block07712_07744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07712 screenA111900Boundary07744 screenA111900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7712 screenA111900Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07744_07776 : List CellEndpoint := [
  ⟨3437422,3725351⟩,
  ⟨3437351,3725286⟩,
  ⟨3437280,3725221⟩,
  ⟨3437210,3725156⟩,
  ⟨3437139,3725091⟩,
  ⟨3437069,3725026⟩,
  ⟨3436998,3724961⟩,
  ⟨3436928,3724896⟩,
  ⟨3436857,3724831⟩,
  ⟨3436787,3724765⟩,
  ⟨3436716,3724700⟩,
  ⟨3436646,3724635⟩,
  ⟨3436575,3724570⟩,
  ⟨3436505,3724505⟩,
  ⟨3436434,3724440⟩,
  ⟨3436364,3724375⟩,
  ⟨3436294,3724310⟩,
  ⟨3436223,3724245⟩,
  ⟨3436153,3724180⟩,
  ⟨3436082,3724115⟩,
  ⟨3436012,3724050⟩,
  ⟨3435941,3723985⟩,
  ⟨3435871,3723920⟩,
  ⟨3435801,3723855⟩,
  ⟨3435730,3723790⟩,
  ⟨3435660,3723725⟩,
  ⟨3435590,3723660⟩,
  ⟨3435519,3723595⟩,
  ⟨3435449,3723530⟩,
  ⟨3435378,3723465⟩,
  ⟨3435308,3723400⟩,
  ⟨3435238,3723335⟩
]

theorem screenA111900Block07744_07776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07744 screenA111900Boundary07776 screenA111900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7744 screenA111900Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07776_07808 : List CellEndpoint := [
  ⟨3435167,3723271⟩,
  ⟨3435097,3723206⟩,
  ⟨3435027,3723141⟩,
  ⟨3434957,3723076⟩,
  ⟨3434886,3723011⟩,
  ⟨3434816,3722946⟩,
  ⟨3434746,3722881⟩,
  ⟨3434675,3722816⟩,
  ⟨3434605,3722752⟩,
  ⟨3434535,3722687⟩,
  ⟨3434465,3722622⟩,
  ⟨3434394,3722557⟩,
  ⟨3434324,3722492⟩,
  ⟨3434254,3722427⟩,
  ⟨3434184,3722363⟩,
  ⟨3434114,3722298⟩,
  ⟨3434043,3722233⟩,
  ⟨3433973,3722168⟩,
  ⟨3433903,3722103⟩,
  ⟨3433833,3722039⟩,
  ⟨3433763,3721974⟩,
  ⟨3433692,3721909⟩,
  ⟨3433622,3721844⟩,
  ⟨3433552,3721780⟩,
  ⟨3433482,3721715⟩,
  ⟨3433412,3721650⟩,
  ⟨3433342,3721585⟩,
  ⟨3433272,3721521⟩,
  ⟨3433202,3721456⟩,
  ⟨3433131,3721391⟩,
  ⟨3433061,3721327⟩,
  ⟨3432991,3721262⟩
]

theorem screenA111900Block07776_07808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07776 screenA111900Boundary07808 screenA111900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7776 screenA111900Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07808_07840 : List CellEndpoint := [
  ⟨3432921,3721197⟩,
  ⟨3432851,3721133⟩,
  ⟨3432781,3721068⟩,
  ⟨3432711,3721003⟩,
  ⟨3432641,3720939⟩,
  ⟨3432571,3720874⟩,
  ⟨3432501,3720809⟩,
  ⟨3432431,3720745⟩,
  ⟨3432361,3720680⟩,
  ⟨3432291,3720615⟩,
  ⟨3432221,3720551⟩,
  ⟨3432151,3720486⟩,
  ⟨3432081,3720422⟩,
  ⟨3432011,3720357⟩,
  ⟨3431941,3720293⟩,
  ⟨3431871,3720228⟩,
  ⟨3431801,3720163⟩,
  ⟨3431731,3720099⟩,
  ⟨3431661,3720034⟩,
  ⟨3431591,3719970⟩,
  ⟨3431521,3719905⟩,
  ⟨3431451,3719841⟩,
  ⟨3431381,3719776⟩,
  ⟨3431312,3719712⟩,
  ⟨3431242,3719647⟩,
  ⟨3431172,3719583⟩,
  ⟨3431102,3719518⟩,
  ⟨3431032,3719454⟩,
  ⟨3430962,3719389⟩,
  ⟨3430892,3719325⟩,
  ⟨3430822,3719260⟩,
  ⟨3430752,3719196⟩
]

theorem screenA111900Block07808_07840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07808 screenA111900Boundary07840 screenA111900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7808 screenA111900Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07840_07872 : List CellEndpoint := [
  ⟨3430683,3719131⟩,
  ⟨3430613,3719067⟩,
  ⟨3430543,3719002⟩,
  ⟨3430473,3718938⟩,
  ⟨3430403,3718874⟩,
  ⟨3430333,3718809⟩,
  ⟨3430264,3718745⟩,
  ⟨3430194,3718680⟩,
  ⟨3430124,3718616⟩,
  ⟨3430054,3718552⟩,
  ⟨3429984,3718487⟩,
  ⟨3429915,3718423⟩,
  ⟨3429845,3718359⟩,
  ⟨3429775,3718294⟩,
  ⟨3429705,3718230⟩,
  ⟨3429636,3718166⟩,
  ⟨3429566,3718101⟩,
  ⟨3429496,3718037⟩,
  ⟨3429426,3717973⟩,
  ⟨3429357,3717908⟩,
  ⟨3429287,3717844⟩,
  ⟨3429217,3717780⟩,
  ⟨3429148,3717715⟩,
  ⟨3429078,3717651⟩,
  ⟨3429008,3717587⟩,
  ⟨3428939,3717523⟩,
  ⟨3428869,3717458⟩,
  ⟨3428799,3717394⟩,
  ⟨3428730,3717330⟩,
  ⟨3428660,3717266⟩,
  ⟨3428590,3717201⟩,
  ⟨3428521,3717137⟩
]

theorem screenA111900Block07840_07872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07840 screenA111900Boundary07872 screenA111900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7840 screenA111900Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07872_07904 : List CellEndpoint := [
  ⟨3428451,3717073⟩,
  ⟨3428381,3717009⟩,
  ⟨3428312,3716944⟩,
  ⟨3428242,3716880⟩,
  ⟨3428173,3716816⟩,
  ⟨3428103,3716752⟩,
  ⟨3428034,3716688⟩,
  ⟨3427964,3716624⟩,
  ⟨3427894,3716559⟩,
  ⟨3427825,3716495⟩,
  ⟨3427755,3716431⟩,
  ⟨3427686,3716367⟩,
  ⟨3427616,3716303⟩,
  ⟨3427547,3716239⟩,
  ⟨3427477,3716175⟩,
  ⟨3427408,3716111⟩,
  ⟨3427338,3716046⟩,
  ⟨3427269,3715982⟩,
  ⟨3427199,3715918⟩,
  ⟨3427130,3715854⟩,
  ⟨3427060,3715790⟩,
  ⟨3426991,3715726⟩,
  ⟨3426921,3715662⟩,
  ⟨3426852,3715598⟩,
  ⟨3426782,3715534⟩,
  ⟨3426713,3715470⟩,
  ⟨3426644,3715406⟩,
  ⟨3426574,3715342⟩,
  ⟨3426505,3715278⟩,
  ⟨3426435,3715214⟩,
  ⟨3426366,3715150⟩,
  ⟨3426297,3715086⟩
]

theorem screenA111900Block07872_07904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07872 screenA111900Boundary07904 screenA111900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7872 screenA111900Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07904_07936 : List CellEndpoint := [
  ⟨3426227,3715022⟩,
  ⟨3426158,3714958⟩,
  ⟨3426088,3714894⟩,
  ⟨3426019,3714830⟩,
  ⟨3425950,3714766⟩,
  ⟨3425880,3714702⟩,
  ⟨3425811,3714638⟩,
  ⟨3425742,3714574⟩,
  ⟨3425672,3714510⟩,
  ⟨3425603,3714446⟩,
  ⟨3425534,3714382⟩,
  ⟨3425465,3714318⟩,
  ⟨3425395,3714254⟩,
  ⟨3425326,3714191⟩,
  ⟨3425257,3714127⟩,
  ⟨3425187,3714063⟩,
  ⟨3425118,3713999⟩,
  ⟨3425049,3713935⟩,
  ⟨3424980,3713871⟩,
  ⟨3424910,3713807⟩,
  ⟨3424841,3713744⟩,
  ⟨3424772,3713680⟩,
  ⟨3424703,3713616⟩,
  ⟨3424633,3713552⟩,
  ⟨3424564,3713488⟩,
  ⟨3424495,3713424⟩,
  ⟨3424426,3713361⟩,
  ⟨3424357,3713297⟩,
  ⟨3424287,3713233⟩,
  ⟨3424218,3713169⟩,
  ⟨3424149,3713105⟩,
  ⟨3424080,3713042⟩
]

theorem screenA111900Block07904_07936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07904 screenA111900Boundary07936 screenA111900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7904 screenA111900Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07936_07968 : List CellEndpoint := [
  ⟨3424011,3712978⟩,
  ⟨3423942,3712914⟩,
  ⟨3423872,3712850⟩,
  ⟨3423803,3712787⟩,
  ⟨3423734,3712723⟩,
  ⟨3423665,3712659⟩,
  ⟨3423596,3712595⟩,
  ⟨3423527,3712532⟩,
  ⟨3423458,3712468⟩,
  ⟨3423389,3712404⟩,
  ⟨3423320,3712341⟩,
  ⟨3423251,3712277⟩,
  ⟨3423181,3712213⟩,
  ⟨3423112,3712150⟩,
  ⟨3423043,3712086⟩,
  ⟨3422974,3712022⟩,
  ⟨3422905,3711959⟩,
  ⟨3422836,3711895⟩,
  ⟨3422767,3711831⟩,
  ⟨3422698,3711768⟩,
  ⟨3422629,3711704⟩,
  ⟨3422560,3711641⟩,
  ⟨3422491,3711577⟩,
  ⟨3422422,3711513⟩,
  ⟨3422353,3711450⟩,
  ⟨3422284,3711386⟩,
  ⟨3422215,3711323⟩,
  ⟨3422146,3711259⟩,
  ⟨3422077,3711195⟩,
  ⟨3422008,3711132⟩,
  ⟨3421939,3711068⟩,
  ⟨3421870,3711005⟩
]

theorem screenA111900Block07936_07968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07936 screenA111900Boundary07968 screenA111900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7936 screenA111900Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07968_08000 : List CellEndpoint := [
  ⟨3421802,3710941⟩,
  ⟨3421733,3710878⟩,
  ⟨3421664,3710814⟩,
  ⟨3421595,3710751⟩,
  ⟨3421526,3710687⟩,
  ⟨3421457,3710624⟩,
  ⟨3421388,3710560⟩,
  ⟨3421319,3710497⟩,
  ⟨3421250,3710433⟩,
  ⟨3421181,3710370⟩,
  ⟨3421113,3710306⟩,
  ⟨3421044,3710243⟩,
  ⟨3420975,3710179⟩,
  ⟨3420906,3710116⟩,
  ⟨3420837,3710053⟩,
  ⟨3420768,3709989⟩,
  ⟨3420700,3709926⟩,
  ⟨3420631,3709862⟩,
  ⟨3420562,3709799⟩,
  ⟨3420493,3709735⟩,
  ⟨3420424,3709672⟩,
  ⟨3420356,3709609⟩,
  ⟨3420287,3709545⟩,
  ⟨3420218,3709482⟩,
  ⟨3420149,3709419⟩,
  ⟨3420081,3709355⟩,
  ⟨3420012,3709292⟩,
  ⟨3419943,3709228⟩,
  ⟨3419874,3709165⟩,
  ⟨3419806,3709102⟩,
  ⟨3419737,3709038⟩,
  ⟨3419668,3708975⟩
]

theorem screenA111900Block07968_08000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07968 screenA111900Boundary08000 screenA111900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 7968 screenA111900Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08000_08032 : List CellEndpoint := [
  ⟨3419600,3708912⟩,
  ⟨3419531,3708849⟩,
  ⟨3419462,3708785⟩,
  ⟨3419393,3708722⟩,
  ⟨3419325,3708659⟩,
  ⟨3419256,3708595⟩,
  ⟨3419187,3708532⟩,
  ⟨3419119,3708469⟩,
  ⟨3419050,3708406⟩,
  ⟨3418981,3708342⟩,
  ⟨3418913,3708279⟩,
  ⟨3418844,3708216⟩,
  ⟨3418776,3708153⟩,
  ⟨3418707,3708089⟩,
  ⟨3418638,3708026⟩,
  ⟨3418570,3707963⟩,
  ⟨3418501,3707900⟩,
  ⟨3418433,3707837⟩,
  ⟨3418364,3707773⟩,
  ⟨3418295,3707710⟩,
  ⟨3418227,3707647⟩,
  ⟨3418158,3707584⟩,
  ⟨3418090,3707521⟩,
  ⟨3418021,3707458⟩,
  ⟨3417953,3707394⟩,
  ⟨3417884,3707331⟩,
  ⟨3417816,3707268⟩,
  ⟨3417747,3707205⟩,
  ⟨3417679,3707142⟩,
  ⟨3417610,3707079⟩,
  ⟨3417542,3707016⟩,
  ⟨3417473,3706953⟩
]

theorem screenA111900Block08000_08032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08000 screenA111900Boundary08032 screenA111900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8000 screenA111900Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08032_08064 : List CellEndpoint := [
  ⟨3417405,3706890⟩,
  ⟨3417336,3706826⟩,
  ⟨3417268,3706763⟩,
  ⟨3417199,3706700⟩,
  ⟨3417131,3706637⟩,
  ⟨3417062,3706574⟩,
  ⟨3416994,3706511⟩,
  ⟨3416926,3706448⟩,
  ⟨3416857,3706385⟩,
  ⟨3416789,3706322⟩,
  ⟨3416720,3706259⟩,
  ⟨3416652,3706196⟩,
  ⟨3416583,3706133⟩,
  ⟨3416515,3706070⟩,
  ⟨3416447,3706007⟩,
  ⟨3416378,3705944⟩,
  ⟨3416310,3705881⟩,
  ⟨3416242,3705818⟩,
  ⟨3416173,3705755⟩,
  ⟨3416105,3705692⟩,
  ⟨3416037,3705629⟩,
  ⟨3415968,3705566⟩,
  ⟨3415900,3705503⟩,
  ⟨3415832,3705440⟩,
  ⟨3415763,3705377⟩,
  ⟨3415695,3705314⟩,
  ⟨3415627,3705252⟩,
  ⟨3415558,3705189⟩,
  ⟨3415490,3705126⟩,
  ⟨3415422,3705063⟩,
  ⟨3415354,3705000⟩,
  ⟨3415285,3704937⟩
]

theorem screenA111900Block08032_08064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08032 screenA111900Boundary08064 screenA111900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8032 screenA111900Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08064_08096 : List CellEndpoint := [
  ⟨3415217,3704874⟩,
  ⟨3415149,3704811⟩,
  ⟨3415081,3704749⟩,
  ⟨3415012,3704686⟩,
  ⟨3414944,3704623⟩,
  ⟨3414876,3704560⟩,
  ⟨3414808,3704497⟩,
  ⟨3414739,3704434⟩,
  ⟨3414671,3704372⟩,
  ⟨3414603,3704309⟩,
  ⟨3414535,3704246⟩,
  ⟨3414467,3704183⟩,
  ⟨3414398,3704120⟩,
  ⟨3414330,3704058⟩,
  ⟨3414262,3703995⟩,
  ⟨3414194,3703932⟩,
  ⟨3414126,3703869⟩,
  ⟨3414058,3703806⟩,
  ⟨3413990,3703744⟩,
  ⟨3413921,3703681⟩,
  ⟨3413853,3703618⟩,
  ⟨3413785,3703556⟩,
  ⟨3413717,3703493⟩,
  ⟨3413649,3703430⟩,
  ⟨3413581,3703367⟩,
  ⟨3413513,3703305⟩,
  ⟨3413445,3703242⟩,
  ⟨3413377,3703179⟩,
  ⟨3413309,3703117⟩,
  ⟨3413241,3703054⟩,
  ⟨3413172,3702991⟩,
  ⟨3413104,3702929⟩
]

theorem screenA111900Block08064_08096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08064 screenA111900Boundary08096 screenA111900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8064 screenA111900Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08096_08128 : List CellEndpoint := [
  ⟨3413036,3702866⟩,
  ⟨3412968,3702803⟩,
  ⟨3412900,3702741⟩,
  ⟨3412832,3702678⟩,
  ⟨3412764,3702615⟩,
  ⟨3412696,3702553⟩,
  ⟨3412628,3702490⟩,
  ⟨3412560,3702428⟩,
  ⟨3412492,3702365⟩,
  ⟨3412424,3702302⟩,
  ⟨3412356,3702240⟩,
  ⟨3412288,3702177⟩,
  ⟨3412220,3702115⟩,
  ⟨3412152,3702052⟩,
  ⟨3412085,3701990⟩,
  ⟨3412017,3701927⟩,
  ⟨3411949,3701864⟩,
  ⟨3411881,3701802⟩,
  ⟨3411813,3701739⟩,
  ⟨3411745,3701677⟩,
  ⟨3411677,3701614⟩,
  ⟨3411609,3701552⟩,
  ⟨3411541,3701489⟩,
  ⟨3411473,3701427⟩,
  ⟨3411406,3701364⟩,
  ⟨3411338,3701302⟩,
  ⟨3411270,3701239⟩,
  ⟨3411202,3701177⟩,
  ⟨3411134,3701114⟩,
  ⟨3411066,3701052⟩,
  ⟨3410998,3700990⟩,
  ⟨3410931,3700927⟩
]

theorem screenA111900Block08096_08128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08096 screenA111900Boundary08128 screenA111900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8096 screenA111900Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08128_08160 : List CellEndpoint := [
  ⟨3410863,3700865⟩,
  ⟨3410795,3700802⟩,
  ⟨3410727,3700740⟩,
  ⟨3410659,3700677⟩,
  ⟨3410592,3700615⟩,
  ⟨3410524,3700553⟩,
  ⟨3410456,3700490⟩,
  ⟨3410388,3700428⟩,
  ⟨3410320,3700365⟩,
  ⟨3410253,3700303⟩,
  ⟨3410185,3700241⟩,
  ⟨3410117,3700178⟩,
  ⟨3410049,3700116⟩,
  ⟨3409982,3700054⟩,
  ⟨3409914,3699991⟩,
  ⟨3409846,3699929⟩,
  ⟨3409779,3699867⟩,
  ⟨3409711,3699804⟩,
  ⟨3409643,3699742⟩,
  ⟨3409575,3699680⟩,
  ⟨3409508,3699617⟩,
  ⟨3409440,3699555⟩,
  ⟨3409372,3699493⟩,
  ⟨3409305,3699431⟩,
  ⟨3409237,3699368⟩,
  ⟨3409169,3699306⟩,
  ⟨3409102,3699244⟩,
  ⟨3409034,3699181⟩,
  ⟨3408967,3699119⟩,
  ⟨3408899,3699057⟩,
  ⟨3408831,3698995⟩,
  ⟨3408764,3698933⟩
]

theorem screenA111900Block08128_08160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08128 screenA111900Boundary08160 screenA111900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8128 screenA111900Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08160_08192 : List CellEndpoint := [
  ⟨3408696,3698870⟩,
  ⟨3408628,3698808⟩,
  ⟨3408561,3698746⟩,
  ⟨3408493,3698684⟩,
  ⟨3408426,3698621⟩,
  ⟨3408358,3698559⟩,
  ⟨3408291,3698497⟩,
  ⟨3408223,3698435⟩,
  ⟨3408155,3698373⟩,
  ⟨3408088,3698311⟩,
  ⟨3408020,3698248⟩,
  ⟨3407953,3698186⟩,
  ⟨3407885,3698124⟩,
  ⟨3407818,3698062⟩,
  ⟨3407750,3698000⟩,
  ⟨3407683,3697938⟩,
  ⟨3407615,3697876⟩,
  ⟨3407548,3697814⟩,
  ⟨3407480,3697751⟩,
  ⟨3407413,3697689⟩,
  ⟨3407345,3697627⟩,
  ⟨3407278,3697565⟩,
  ⟨3407211,3697503⟩,
  ⟨3407143,3697441⟩,
  ⟨3407076,3697379⟩,
  ⟨3407008,3697317⟩,
  ⟨3406941,3697255⟩,
  ⟨3406873,3697193⟩,
  ⟨3406806,3697131⟩,
  ⟨3406739,3697069⟩,
  ⟨3406671,3697007⟩,
  ⟨3406604,3696945⟩
]

theorem screenA111900Block08160_08192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08160 screenA111900Boundary08192 screenA111900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8160 screenA111900Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows07680_07744 : List CellEndpoint := screenA111900Rows07680_07712++screenA111900Rows07712_07744
theorem screenA111900Block07680_07744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07680 screenA111900Boundary07744 screenA111900Rows07680_07744 :=
  screenA111900Block07680_07712.append screenA111900Block07712_07744

def screenA111900Rows07744_07808 : List CellEndpoint := screenA111900Rows07744_07776++screenA111900Rows07776_07808
theorem screenA111900Block07744_07808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07744 screenA111900Boundary07808 screenA111900Rows07744_07808 :=
  screenA111900Block07744_07776.append screenA111900Block07776_07808

def screenA111900Rows07680_07808 : List CellEndpoint := screenA111900Rows07680_07744++screenA111900Rows07744_07808
theorem screenA111900Block07680_07808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07680 screenA111900Boundary07808 screenA111900Rows07680_07808 :=
  screenA111900Block07680_07744.append screenA111900Block07744_07808

def screenA111900Rows07808_07872 : List CellEndpoint := screenA111900Rows07808_07840++screenA111900Rows07840_07872
theorem screenA111900Block07808_07872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07808 screenA111900Boundary07872 screenA111900Rows07808_07872 :=
  screenA111900Block07808_07840.append screenA111900Block07840_07872

def screenA111900Rows07872_07936 : List CellEndpoint := screenA111900Rows07872_07904++screenA111900Rows07904_07936
theorem screenA111900Block07872_07936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07872 screenA111900Boundary07936 screenA111900Rows07872_07936 :=
  screenA111900Block07872_07904.append screenA111900Block07904_07936

def screenA111900Rows07808_07936 : List CellEndpoint := screenA111900Rows07808_07872++screenA111900Rows07872_07936
theorem screenA111900Block07808_07936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07808 screenA111900Boundary07936 screenA111900Rows07808_07936 :=
  screenA111900Block07808_07872.append screenA111900Block07872_07936

def screenA111900Rows07680_07936 : List CellEndpoint := screenA111900Rows07680_07808++screenA111900Rows07808_07936
theorem screenA111900Block07680_07936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07680 screenA111900Boundary07936 screenA111900Rows07680_07936 :=
  screenA111900Block07680_07808.append screenA111900Block07808_07936

def screenA111900Rows07936_08000 : List CellEndpoint := screenA111900Rows07936_07968++screenA111900Rows07968_08000
theorem screenA111900Block07936_08000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07936 screenA111900Boundary08000 screenA111900Rows07936_08000 :=
  screenA111900Block07936_07968.append screenA111900Block07968_08000

def screenA111900Rows08000_08064 : List CellEndpoint := screenA111900Rows08000_08032++screenA111900Rows08032_08064
theorem screenA111900Block08000_08064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08000 screenA111900Boundary08064 screenA111900Rows08000_08064 :=
  screenA111900Block08000_08032.append screenA111900Block08032_08064

def screenA111900Rows07936_08064 : List CellEndpoint := screenA111900Rows07936_08000++screenA111900Rows08000_08064
theorem screenA111900Block07936_08064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07936 screenA111900Boundary08064 screenA111900Rows07936_08064 :=
  screenA111900Block07936_08000.append screenA111900Block08000_08064

def screenA111900Rows08064_08128 : List CellEndpoint := screenA111900Rows08064_08096++screenA111900Rows08096_08128
theorem screenA111900Block08064_08128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08064 screenA111900Boundary08128 screenA111900Rows08064_08128 :=
  screenA111900Block08064_08096.append screenA111900Block08096_08128

def screenA111900Rows08128_08192 : List CellEndpoint := screenA111900Rows08128_08160++screenA111900Rows08160_08192
theorem screenA111900Block08128_08192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08128 screenA111900Boundary08192 screenA111900Rows08128_08192 :=
  screenA111900Block08128_08160.append screenA111900Block08160_08192

def screenA111900Rows08064_08192 : List CellEndpoint := screenA111900Rows08064_08128++screenA111900Rows08128_08192
theorem screenA111900Block08064_08192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08064 screenA111900Boundary08192 screenA111900Rows08064_08192 :=
  screenA111900Block08064_08128.append screenA111900Block08128_08192

def screenA111900Rows07936_08192 : List CellEndpoint := screenA111900Rows07936_08064++screenA111900Rows08064_08192
theorem screenA111900Block07936_08192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07936 screenA111900Boundary08192 screenA111900Rows07936_08192 :=
  screenA111900Block07936_08064.append screenA111900Block08064_08192

def screenA111900Rows07680_08192 : List CellEndpoint := screenA111900Rows07680_07936++screenA111900Rows07936_08192
theorem screenA111900Block07680_08192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary07680 screenA111900Boundary08192 screenA111900Rows07680_08192 :=
  screenA111900Block07680_07936.append screenA111900Block07936_08192

end V8.RealModel.ScreenGrid
