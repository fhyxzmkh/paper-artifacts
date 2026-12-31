import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows10240_10272 : List CellEndpoint := [
  ⟨3247132,3551863⟩,
  ⟨3247075,3551812⟩,
  ⟨3247017,3551761⟩,
  ⟨3246960,3551709⟩,
  ⟨3246903,3551658⟩,
  ⟨3246846,3551606⟩,
  ⟨3246789,3551555⟩,
  ⟨3246731,3551504⟩,
  ⟨3246674,3551452⟩,
  ⟨3246617,3551401⟩,
  ⟨3246560,3551350⟩,
  ⟨3246503,3551298⟩,
  ⟨3246445,3551247⟩,
  ⟨3246388,3551196⟩,
  ⟨3246331,3551144⟩,
  ⟨3246274,3551093⟩,
  ⟨3246217,3551042⟩,
  ⟨3246160,3550990⟩,
  ⟨3246102,3550939⟩,
  ⟨3246045,3550888⟩,
  ⟨3245988,3550836⟩,
  ⟨3245931,3550785⟩,
  ⟨3245874,3550734⟩,
  ⟨3245817,3550682⟩,
  ⟨3245759,3550631⟩,
  ⟨3245702,3550580⟩,
  ⟨3245645,3550529⟩,
  ⟨3245588,3550477⟩,
  ⟨3245531,3550426⟩,
  ⟨3245474,3550375⟩,
  ⟨3245417,3550323⟩,
  ⟨3245360,3550272⟩
]

theorem screenExample100000Block10240_10272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10240 screenExample100000Boundary10272 screenExample100000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10240 screenExample100000Rows10240_10272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10272_10304 : List CellEndpoint := [
  ⟨3245302,3550221⟩,
  ⟨3245245,3550170⟩,
  ⟨3245188,3550118⟩,
  ⟨3245131,3550067⟩,
  ⟨3245074,3550016⟩,
  ⟨3245017,3549965⟩,
  ⟨3244960,3549914⟩,
  ⟨3244903,3549862⟩,
  ⟨3244846,3549811⟩,
  ⟨3244789,3549760⟩,
  ⟨3244732,3549709⟩,
  ⟨3244674,3549657⟩,
  ⟨3244617,3549606⟩,
  ⟨3244560,3549555⟩,
  ⟨3244503,3549504⟩,
  ⟨3244446,3549453⟩,
  ⟨3244389,3549401⟩,
  ⟨3244332,3549350⟩,
  ⟨3244275,3549299⟩,
  ⟨3244218,3549248⟩,
  ⟨3244161,3549197⟩,
  ⟨3244104,3549146⟩,
  ⟨3244047,3549094⟩,
  ⟨3243990,3549043⟩,
  ⟨3243933,3548992⟩,
  ⟨3243876,3548941⟩,
  ⟨3243819,3548890⟩,
  ⟨3243762,3548839⟩,
  ⟨3243705,3548788⟩,
  ⟨3243648,3548736⟩,
  ⟨3243591,3548685⟩,
  ⟨3243534,3548634⟩
]

theorem screenExample100000Block10272_10304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10272 screenExample100000Boundary10304 screenExample100000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10272 screenExample100000Rows10272_10304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10304_10336 : List CellEndpoint := [
  ⟨3243477,3548583⟩,
  ⟨3243420,3548532⟩,
  ⟨3243363,3548481⟩,
  ⟨3243306,3548430⟩,
  ⟨3243249,3548379⟩,
  ⟨3243192,3548328⟩,
  ⟨3243136,3548276⟩,
  ⟨3243079,3548225⟩,
  ⟨3243022,3548174⟩,
  ⟨3242965,3548123⟩,
  ⟨3242908,3548072⟩,
  ⟨3242851,3548021⟩,
  ⟨3242794,3547970⟩,
  ⟨3242737,3547919⟩,
  ⟨3242680,3547868⟩,
  ⟨3242623,3547817⟩,
  ⟨3242566,3547766⟩,
  ⟨3242509,3547715⟩,
  ⟨3242453,3547664⟩,
  ⟨3242396,3547613⟩,
  ⟨3242339,3547562⟩,
  ⟨3242282,3547511⟩,
  ⟨3242225,3547460⟩,
  ⟨3242168,3547409⟩,
  ⟨3242111,3547357⟩,
  ⟨3242054,3547306⟩,
  ⟨3241998,3547255⟩,
  ⟨3241941,3547204⟩,
  ⟨3241884,3547153⟩,
  ⟨3241827,3547102⟩,
  ⟨3241770,3547051⟩,
  ⟨3241713,3547001⟩
]

theorem screenExample100000Block10304_10336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10304 screenExample100000Boundary10336 screenExample100000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10304 screenExample100000Rows10304_10336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10336_10368 : List CellEndpoint := [
  ⟨3241657,3546950⟩,
  ⟨3241600,3546899⟩,
  ⟨3241543,3546848⟩,
  ⟨3241486,3546797⟩,
  ⟨3241429,3546746⟩,
  ⟨3241372,3546695⟩,
  ⟨3241316,3546644⟩,
  ⟨3241259,3546593⟩,
  ⟨3241202,3546542⟩,
  ⟨3241145,3546491⟩,
  ⟨3241088,3546440⟩,
  ⟨3241032,3546389⟩,
  ⟨3240975,3546338⟩,
  ⟨3240918,3546287⟩,
  ⟨3240861,3546236⟩,
  ⟨3240804,3546185⟩,
  ⟨3240748,3546134⟩,
  ⟨3240691,3546084⟩,
  ⟨3240634,3546033⟩,
  ⟨3240577,3545982⟩,
  ⟨3240521,3545931⟩,
  ⟨3240464,3545880⟩,
  ⟨3240407,3545829⟩,
  ⟨3240350,3545778⟩,
  ⟨3240294,3545727⟩,
  ⟨3240237,3545676⟩,
  ⟨3240180,3545626⟩,
  ⟨3240123,3545575⟩,
  ⟨3240067,3545524⟩,
  ⟨3240010,3545473⟩,
  ⟨3239953,3545422⟩,
  ⟨3239897,3545371⟩
]

theorem screenExample100000Block10336_10368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10336 screenExample100000Boundary10368 screenExample100000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10336 screenExample100000Rows10336_10368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10368_10400 : List CellEndpoint := [
  ⟨3239840,3545320⟩,
  ⟨3239783,3545270⟩,
  ⟨3239727,3545219⟩,
  ⟨3239670,3545168⟩,
  ⟨3239613,3545117⟩,
  ⟨3239556,3545066⟩,
  ⟨3239500,3545015⟩,
  ⟨3239443,3544965⟩,
  ⟨3239386,3544914⟩,
  ⟨3239330,3544863⟩,
  ⟨3239273,3544812⟩,
  ⟨3239216,3544761⟩,
  ⟨3239160,3544711⟩,
  ⟨3239103,3544660⟩,
  ⟨3239046,3544609⟩,
  ⟨3238990,3544558⟩,
  ⟨3238933,3544507⟩,
  ⟨3238877,3544457⟩,
  ⟨3238820,3544406⟩,
  ⟨3238763,3544355⟩,
  ⟨3238707,3544304⟩,
  ⟨3238650,3544254⟩,
  ⟨3238593,3544203⟩,
  ⟨3238537,3544152⟩,
  ⟨3238480,3544101⟩,
  ⟨3238424,3544051⟩,
  ⟨3238367,3544000⟩,
  ⟨3238310,3543949⟩,
  ⟨3238254,3543899⟩,
  ⟨3238197,3543848⟩,
  ⟨3238141,3543797⟩,
  ⟨3238084,3543746⟩
]

theorem screenExample100000Block10368_10400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10368 screenExample100000Boundary10400 screenExample100000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10368 screenExample100000Rows10368_10400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10400_10432 : List CellEndpoint := [
  ⟨3238028,3543696⟩,
  ⟨3237971,3543645⟩,
  ⟨3237914,3543594⟩,
  ⟨3237858,3543544⟩,
  ⟨3237801,3543493⟩,
  ⟨3237745,3543442⟩,
  ⟨3237688,3543391⟩,
  ⟨3237632,3543341⟩,
  ⟨3237575,3543290⟩,
  ⟨3237519,3543239⟩,
  ⟨3237462,3543189⟩,
  ⟨3237406,3543138⟩,
  ⟨3237349,3543087⟩,
  ⟨3237293,3543037⟩,
  ⟨3237236,3542986⟩,
  ⟨3237180,3542936⟩,
  ⟨3237123,3542885⟩,
  ⟨3237066,3542834⟩,
  ⟨3237010,3542784⟩,
  ⟨3236953,3542733⟩,
  ⟨3236897,3542682⟩,
  ⟨3236841,3542632⟩,
  ⟨3236784,3542581⟩,
  ⟨3236728,3542531⟩,
  ⟨3236671,3542480⟩,
  ⟨3236615,3542429⟩,
  ⟨3236558,3542379⟩,
  ⟨3236502,3542328⟩,
  ⟨3236445,3542278⟩,
  ⟨3236389,3542227⟩,
  ⟨3236332,3542176⟩,
  ⟨3236276,3542126⟩
]

theorem screenExample100000Block10400_10432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10400 screenExample100000Boundary10432 screenExample100000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10400 screenExample100000Rows10400_10432 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10432_10464 : List CellEndpoint := [
  ⟨3236219,3542075⟩,
  ⟨3236163,3542025⟩,
  ⟨3236107,3541974⟩,
  ⟨3236050,3541924⟩,
  ⟨3235994,3541873⟩,
  ⟨3235937,3541822⟩,
  ⟨3235881,3541772⟩,
  ⟨3235824,3541721⟩,
  ⟨3235768,3541671⟩,
  ⟨3235712,3541620⟩,
  ⟨3235655,3541570⟩,
  ⟨3235599,3541519⟩,
  ⟨3235543,3541469⟩,
  ⟨3235486,3541418⟩,
  ⟨3235430,3541368⟩,
  ⟨3235373,3541317⟩,
  ⟨3235317,3541267⟩,
  ⟨3235261,3541216⟩,
  ⟨3235204,3541166⟩,
  ⟨3235148,3541115⟩,
  ⟨3235092,3541065⟩,
  ⟨3235035,3541014⟩,
  ⟨3234979,3540964⟩,
  ⟨3234922,3540913⟩,
  ⟨3234866,3540863⟩,
  ⟨3234810,3540812⟩,
  ⟨3234753,3540762⟩,
  ⟨3234697,3540711⟩,
  ⟨3234641,3540661⟩,
  ⟨3234584,3540610⟩,
  ⟨3234528,3540560⟩,
  ⟨3234472,3540510⟩
]

theorem screenExample100000Block10432_10464 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10432 screenExample100000Boundary10464 screenExample100000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10432 screenExample100000Rows10432_10464 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10464_10496 : List CellEndpoint := [
  ⟨3234416,3540459⟩,
  ⟨3234359,3540409⟩,
  ⟨3234303,3540358⟩,
  ⟨3234247,3540308⟩,
  ⟨3234190,3540257⟩,
  ⟨3234134,3540207⟩,
  ⟨3234078,3540157⟩,
  ⟨3234021,3540106⟩,
  ⟨3233965,3540056⟩,
  ⟨3233909,3540005⟩,
  ⟨3233853,3539955⟩,
  ⟨3233796,3539905⟩,
  ⟨3233740,3539854⟩,
  ⟨3233684,3539804⟩,
  ⟨3233628,3539753⟩,
  ⟨3233571,3539703⟩,
  ⟨3233515,3539653⟩,
  ⟨3233459,3539602⟩,
  ⟨3233403,3539552⟩,
  ⟨3233346,3539502⟩,
  ⟨3233290,3539451⟩,
  ⟨3233234,3539401⟩,
  ⟨3233178,3539351⟩,
  ⟨3233122,3539300⟩,
  ⟨3233065,3539250⟩,
  ⟨3233009,3539200⟩,
  ⟨3232953,3539149⟩,
  ⟨3232897,3539099⟩,
  ⟨3232841,3539049⟩,
  ⟨3232784,3538998⟩,
  ⟨3232728,3538948⟩,
  ⟨3232672,3538898⟩
]

theorem screenExample100000Block10464_10496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10464 screenExample100000Boundary10496 screenExample100000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10464 screenExample100000Rows10464_10496 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10240_10304 : List CellEndpoint := screenExample100000Rows10240_10272++screenExample100000Rows10272_10304
theorem screenExample100000Block10240_10304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10240 screenExample100000Boundary10304 screenExample100000Rows10240_10304 :=
  screenExample100000Block10240_10272.append screenExample100000Block10272_10304

def screenExample100000Rows10304_10368 : List CellEndpoint := screenExample100000Rows10304_10336++screenExample100000Rows10336_10368
theorem screenExample100000Block10304_10368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10304 screenExample100000Boundary10368 screenExample100000Rows10304_10368 :=
  screenExample100000Block10304_10336.append screenExample100000Block10336_10368

def screenExample100000Rows10240_10368 : List CellEndpoint := screenExample100000Rows10240_10304++screenExample100000Rows10304_10368
theorem screenExample100000Block10240_10368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10240 screenExample100000Boundary10368 screenExample100000Rows10240_10368 :=
  screenExample100000Block10240_10304.append screenExample100000Block10304_10368

def screenExample100000Rows10368_10432 : List CellEndpoint := screenExample100000Rows10368_10400++screenExample100000Rows10400_10432
theorem screenExample100000Block10368_10432 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10368 screenExample100000Boundary10432 screenExample100000Rows10368_10432 :=
  screenExample100000Block10368_10400.append screenExample100000Block10400_10432

def screenExample100000Rows10432_10496 : List CellEndpoint := screenExample100000Rows10432_10464++screenExample100000Rows10464_10496
theorem screenExample100000Block10432_10496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10432 screenExample100000Boundary10496 screenExample100000Rows10432_10496 :=
  screenExample100000Block10432_10464.append screenExample100000Block10464_10496

def screenExample100000Rows10368_10496 : List CellEndpoint := screenExample100000Rows10368_10432++screenExample100000Rows10432_10496
theorem screenExample100000Block10368_10496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10368 screenExample100000Boundary10496 screenExample100000Rows10368_10496 :=
  screenExample100000Block10368_10432.append screenExample100000Block10432_10496

def screenExample100000Rows10240_10496 : List CellEndpoint := screenExample100000Rows10240_10368++screenExample100000Rows10368_10496
theorem screenExample100000Block10240_10496 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10240 screenExample100000Boundary10496 screenExample100000Rows10240_10496 :=
  screenExample100000Block10240_10368.append screenExample100000Block10368_10496

end V8.RealModel.ScreenGrid
