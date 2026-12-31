import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows13312_13344 : List CellEndpoint := [
  ⟨3108531,3429124⟩,
  ⟨3108485,3429083⟩,
  ⟨3108438,3429042⟩,
  ⟨3108391,3429001⟩,
  ⟨3108344,3428961⟩,
  ⟨3108298,3428920⟩,
  ⟨3108251,3428879⟩,
  ⟨3108204,3428838⟩,
  ⟨3108157,3428798⟩,
  ⟨3108111,3428757⟩,
  ⟨3108064,3428716⟩,
  ⟨3108017,3428675⟩,
  ⟨3107971,3428635⟩,
  ⟨3107924,3428594⟩,
  ⟨3107877,3428553⟩,
  ⟨3107831,3428512⟩,
  ⟨3107784,3428472⟩,
  ⟨3107737,3428431⟩,
  ⟨3107690,3428390⟩,
  ⟨3107644,3428349⟩,
  ⟨3107597,3428309⟩,
  ⟨3107550,3428268⟩,
  ⟨3107504,3428227⟩,
  ⟨3107457,3428187⟩,
  ⟨3107410,3428146⟩,
  ⟨3107364,3428105⟩,
  ⟨3107317,3428064⟩,
  ⟨3107270,3428024⟩,
  ⟨3107224,3427983⟩,
  ⟨3107177,3427942⟩,
  ⟨3107130,3427902⟩,
  ⟨3107084,3427861⟩
]

theorem screenA106600Block13312_13344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary13344 screenA106600Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13312 screenA106600Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13344_13376 : List CellEndpoint := [
  ⟨3107037,3427820⟩,
  ⟨3106991,3427780⟩,
  ⟨3106944,3427739⟩,
  ⟨3106897,3427698⟩,
  ⟨3106851,3427657⟩,
  ⟨3106804,3427617⟩,
  ⟨3106757,3427576⟩,
  ⟨3106711,3427535⟩,
  ⟨3106664,3427495⟩,
  ⟨3106617,3427454⟩,
  ⟨3106571,3427413⟩,
  ⟨3106524,3427373⟩,
  ⟨3106478,3427332⟩,
  ⟨3106431,3427291⟩,
  ⟨3106384,3427251⟩,
  ⟨3106338,3427210⟩,
  ⟨3106291,3427170⟩,
  ⟨3106245,3427129⟩,
  ⟨3106198,3427088⟩,
  ⟨3106151,3427048⟩,
  ⟨3106105,3427007⟩,
  ⟨3106058,3426966⟩,
  ⟨3106012,3426926⟩,
  ⟨3105965,3426885⟩,
  ⟨3105918,3426844⟩,
  ⟨3105872,3426804⟩,
  ⟨3105825,3426763⟩,
  ⟨3105779,3426723⟩,
  ⟨3105732,3426682⟩,
  ⟨3105685,3426641⟩,
  ⟨3105639,3426601⟩,
  ⟨3105592,3426560⟩
]

theorem screenA106600Block13344_13376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13344 screenA106600Boundary13376 screenA106600Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13344 screenA106600Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13376_13408 : List CellEndpoint := [
  ⟨3105546,3426519⟩,
  ⟨3105499,3426479⟩,
  ⟨3105453,3426438⟩,
  ⟨3105406,3426398⟩,
  ⟨3105359,3426357⟩,
  ⟨3105313,3426316⟩,
  ⟨3105266,3426276⟩,
  ⟨3105220,3426235⟩,
  ⟨3105173,3426195⟩,
  ⟨3105127,3426154⟩,
  ⟨3105080,3426114⟩,
  ⟨3105034,3426073⟩,
  ⟨3104987,3426032⟩,
  ⟨3104940,3425992⟩,
  ⟨3104894,3425951⟩,
  ⟨3104847,3425911⟩,
  ⟨3104801,3425870⟩,
  ⟨3104754,3425830⟩,
  ⟨3104708,3425789⟩,
  ⟨3104661,3425748⟩,
  ⟨3104615,3425708⟩,
  ⟨3104568,3425667⟩,
  ⟨3104522,3425627⟩,
  ⟨3104475,3425586⟩,
  ⟨3104429,3425546⟩,
  ⟨3104382,3425505⟩,
  ⟨3104336,3425465⟩,
  ⟨3104289,3425424⟩,
  ⟨3104243,3425384⟩,
  ⟨3104196,3425343⟩,
  ⟨3104150,3425302⟩,
  ⟨3104103,3425262⟩
]

theorem screenA106600Block13376_13408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13376 screenA106600Boundary13408 screenA106600Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13376 screenA106600Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13408_13440 : List CellEndpoint := [
  ⟨3104057,3425221⟩,
  ⟨3104010,3425181⟩,
  ⟨3103964,3425140⟩,
  ⟨3103917,3425100⟩,
  ⟨3103871,3425059⟩,
  ⟨3103824,3425019⟩,
  ⟨3103778,3424978⟩,
  ⟨3103731,3424938⟩,
  ⟨3103685,3424897⟩,
  ⟨3103638,3424857⟩,
  ⟨3103592,3424816⟩,
  ⟨3103545,3424776⟩,
  ⟨3103499,3424735⟩,
  ⟨3103453,3424695⟩,
  ⟨3103406,3424654⟩,
  ⟨3103360,3424614⟩,
  ⟨3103313,3424573⟩,
  ⟨3103267,3424533⟩,
  ⟨3103220,3424492⟩,
  ⟨3103174,3424452⟩,
  ⟨3103127,3424411⟩,
  ⟨3103081,3424371⟩,
  ⟨3103035,3424330⟩,
  ⟨3102988,3424290⟩,
  ⟨3102942,3424250⟩,
  ⟨3102895,3424209⟩,
  ⟨3102849,3424169⟩,
  ⟨3102802,3424128⟩,
  ⟨3102756,3424088⟩,
  ⟨3102710,3424047⟩,
  ⟨3102663,3424007⟩,
  ⟨3102617,3423966⟩
]

theorem screenA106600Block13408_13440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13408 screenA106600Boundary13440 screenA106600Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13408 screenA106600Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13440_13472 : List CellEndpoint := [
  ⟨3102570,3423926⟩,
  ⟨3102524,3423886⟩,
  ⟨3102477,3423845⟩,
  ⟨3102431,3423805⟩,
  ⟨3102385,3423764⟩,
  ⟨3102338,3423724⟩,
  ⟨3102292,3423683⟩,
  ⟨3102245,3423643⟩,
  ⟨3102199,3423603⟩,
  ⟨3102153,3423562⟩,
  ⟨3102106,3423522⟩,
  ⟨3102060,3423481⟩,
  ⟨3102014,3423441⟩,
  ⟨3101967,3423400⟩,
  ⟨3101921,3423360⟩,
  ⟨3101874,3423320⟩,
  ⟨3101828,3423279⟩,
  ⟨3101782,3423239⟩,
  ⟨3101735,3423198⟩,
  ⟨3101689,3423158⟩,
  ⟨3101643,3423118⟩,
  ⟨3101596,3423077⟩,
  ⟨3101550,3423037⟩,
  ⟨3101504,3422997⟩,
  ⟨3101457,3422956⟩,
  ⟨3101411,3422916⟩,
  ⟨3101364,3422875⟩,
  ⟨3101318,3422835⟩,
  ⟨3101272,3422795⟩,
  ⟨3101225,3422754⟩,
  ⟨3101179,3422714⟩,
  ⟨3101133,3422674⟩
]

theorem screenA106600Block13440_13472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13440 screenA106600Boundary13472 screenA106600Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13440 screenA106600Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13472_13504 : List CellEndpoint := [
  ⟨3101086,3422633⟩,
  ⟨3101040,3422593⟩,
  ⟨3100994,3422552⟩,
  ⟨3100947,3422512⟩,
  ⟨3100901,3422472⟩,
  ⟨3100855,3422431⟩,
  ⟨3100809,3422391⟩,
  ⟨3100762,3422351⟩,
  ⟨3100716,3422310⟩,
  ⟨3100670,3422270⟩,
  ⟨3100623,3422230⟩,
  ⟨3100577,3422189⟩,
  ⟨3100531,3422149⟩,
  ⟨3100484,3422109⟩,
  ⟨3100438,3422068⟩,
  ⟨3100392,3422028⟩,
  ⟨3100345,3421988⟩,
  ⟨3100299,3421947⟩,
  ⟨3100253,3421907⟩,
  ⟨3100207,3421867⟩,
  ⟨3100160,3421827⟩,
  ⟨3100114,3421786⟩,
  ⟨3100068,3421746⟩,
  ⟨3100021,3421706⟩,
  ⟨3099975,3421665⟩,
  ⟨3099929,3421625⟩,
  ⟨3099883,3421585⟩,
  ⟨3099836,3421544⟩,
  ⟨3099790,3421504⟩,
  ⟨3099744,3421464⟩,
  ⟨3099698,3421424⟩,
  ⟨3099651,3421383⟩
]

theorem screenA106600Block13472_13504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13472 screenA106600Boundary13504 screenA106600Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13472 screenA106600Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13504_13536 : List CellEndpoint := [
  ⟨3099605,3421343⟩,
  ⟨3099559,3421303⟩,
  ⟨3099513,3421263⟩,
  ⟨3099466,3421222⟩,
  ⟨3099420,3421182⟩,
  ⟨3099374,3421142⟩,
  ⟨3099328,3421101⟩,
  ⟨3099281,3421061⟩,
  ⟨3099235,3421021⟩,
  ⟨3099189,3420981⟩,
  ⟨3099143,3420940⟩,
  ⟨3099096,3420900⟩,
  ⟨3099050,3420860⟩,
  ⟨3099004,3420820⟩,
  ⟨3098958,3420779⟩,
  ⟨3098911,3420739⟩,
  ⟨3098865,3420699⟩,
  ⟨3098819,3420659⟩,
  ⟨3098773,3420619⟩,
  ⟨3098727,3420578⟩,
  ⟨3098680,3420538⟩,
  ⟨3098634,3420498⟩,
  ⟨3098588,3420458⟩,
  ⟨3098542,3420417⟩,
  ⟨3098496,3420377⟩,
  ⟨3098449,3420337⟩,
  ⟨3098403,3420297⟩,
  ⟨3098357,3420257⟩,
  ⟨3098311,3420216⟩,
  ⟨3098265,3420176⟩,
  ⟨3098219,3420136⟩,
  ⟨3098172,3420096⟩
]

theorem screenA106600Block13504_13536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13504 screenA106600Boundary13536 screenA106600Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13504 screenA106600Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13536_13568 : List CellEndpoint := [
  ⟨3098126,3420056⟩,
  ⟨3098080,3420015⟩,
  ⟨3098034,3419975⟩,
  ⟨3097988,3419935⟩,
  ⟨3097942,3419895⟩,
  ⟨3097895,3419855⟩,
  ⟨3097849,3419814⟩,
  ⟨3097803,3419774⟩,
  ⟨3097757,3419734⟩,
  ⟨3097711,3419694⟩,
  ⟨3097665,3419654⟩,
  ⟨3097618,3419614⟩,
  ⟨3097572,3419573⟩,
  ⟨3097526,3419533⟩,
  ⟨3097480,3419493⟩,
  ⟨3097434,3419453⟩,
  ⟨3097388,3419413⟩,
  ⟨3097342,3419373⟩,
  ⟨3097295,3419332⟩,
  ⟨3097249,3419292⟩,
  ⟨3097203,3419252⟩,
  ⟨3097157,3419212⟩,
  ⟨3097111,3419172⟩,
  ⟨3097065,3419132⟩,
  ⟨3097019,3419092⟩,
  ⟨3096973,3419052⟩,
  ⟨3096927,3419011⟩,
  ⟨3096880,3418971⟩,
  ⟨3096834,3418931⟩,
  ⟨3096788,3418891⟩,
  ⟨3096742,3418851⟩,
  ⟨3096696,3418811⟩
]

theorem screenA106600Block13536_13568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13536 screenA106600Boundary13568 screenA106600Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13536 screenA106600Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13568_13600 : List CellEndpoint := [
  ⟨3096650,3418771⟩,
  ⟨3096604,3418731⟩,
  ⟨3096558,3418690⟩,
  ⟨3096512,3418650⟩,
  ⟨3096466,3418610⟩,
  ⟨3096420,3418570⟩,
  ⟨3096373,3418530⟩,
  ⟨3096327,3418490⟩,
  ⟨3096281,3418450⟩,
  ⟨3096235,3418410⟩,
  ⟨3096189,3418370⟩,
  ⟨3096143,3418330⟩,
  ⟨3096097,3418290⟩,
  ⟨3096051,3418249⟩,
  ⟨3096005,3418209⟩,
  ⟨3095959,3418169⟩,
  ⟨3095913,3418129⟩,
  ⟨3095867,3418089⟩,
  ⟨3095821,3418049⟩,
  ⟨3095775,3418009⟩,
  ⟨3095729,3417969⟩,
  ⟨3095683,3417929⟩,
  ⟨3095637,3417889⟩,
  ⟨3095590,3417849⟩,
  ⟨3095544,3417809⟩,
  ⟨3095498,3417769⟩,
  ⟨3095452,3417729⟩,
  ⟨3095406,3417689⟩,
  ⟨3095360,3417649⟩,
  ⟨3095314,3417608⟩,
  ⟨3095268,3417568⟩,
  ⟨3095222,3417528⟩
]

theorem screenA106600Block13568_13600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13568 screenA106600Boundary13600 screenA106600Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13568 screenA106600Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13600_13632 : List CellEndpoint := [
  ⟨3095176,3417488⟩,
  ⟨3095130,3417448⟩,
  ⟨3095084,3417408⟩,
  ⟨3095038,3417368⟩,
  ⟨3094992,3417328⟩,
  ⟨3094946,3417288⟩,
  ⟨3094900,3417248⟩,
  ⟨3094854,3417208⟩,
  ⟨3094808,3417168⟩,
  ⟨3094762,3417128⟩,
  ⟨3094716,3417088⟩,
  ⟨3094670,3417048⟩,
  ⟨3094624,3417008⟩,
  ⟨3094578,3416968⟩,
  ⟨3094532,3416928⟩,
  ⟨3094486,3416888⟩,
  ⟨3094440,3416848⟩,
  ⟨3094394,3416808⟩,
  ⟨3094348,3416768⟩,
  ⟨3094302,3416728⟩,
  ⟨3094256,3416688⟩,
  ⟨3094210,3416648⟩,
  ⟨3094164,3416608⟩,
  ⟨3094118,3416568⟩,
  ⟨3094072,3416528⟩,
  ⟨3094026,3416488⟩,
  ⟨3093980,3416448⟩,
  ⟨3093935,3416408⟩,
  ⟨3093889,3416369⟩,
  ⟨3093843,3416329⟩,
  ⟨3093797,3416289⟩,
  ⟨3093751,3416249⟩
]

theorem screenA106600Block13600_13632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13600 screenA106600Boundary13632 screenA106600Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13600 screenA106600Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13632_13664 : List CellEndpoint := [
  ⟨3093705,3416209⟩,
  ⟨3093659,3416169⟩,
  ⟨3093613,3416129⟩,
  ⟨3093567,3416089⟩,
  ⟨3093521,3416049⟩,
  ⟨3093475,3416009⟩,
  ⟨3093429,3415969⟩,
  ⟨3093383,3415929⟩,
  ⟨3093337,3415889⟩,
  ⟨3093291,3415849⟩,
  ⟨3093245,3415809⟩,
  ⟨3093200,3415769⟩,
  ⟨3093154,3415729⟩,
  ⟨3093108,3415690⟩,
  ⟨3093062,3415650⟩,
  ⟨3093016,3415610⟩,
  ⟨3092970,3415570⟩,
  ⟨3092924,3415530⟩,
  ⟨3092878,3415490⟩,
  ⟨3092832,3415450⟩,
  ⟨3092786,3415410⟩,
  ⟨3092741,3415370⟩,
  ⟨3092695,3415330⟩,
  ⟨3092649,3415291⟩,
  ⟨3092603,3415251⟩,
  ⟨3092557,3415211⟩,
  ⟨3092511,3415171⟩,
  ⟨3092465,3415131⟩,
  ⟨3092419,3415091⟩,
  ⟨3092373,3415051⟩,
  ⟨3092328,3415011⟩,
  ⟨3092282,3414971⟩
]

theorem screenA106600Block13632_13664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13632 screenA106600Boundary13664 screenA106600Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13632 screenA106600Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13664_13696 : List CellEndpoint := [
  ⟨3092236,3414932⟩,
  ⟨3092190,3414892⟩,
  ⟨3092144,3414852⟩,
  ⟨3092098,3414812⟩,
  ⟨3092052,3414772⟩,
  ⟨3092007,3414732⟩,
  ⟨3091961,3414692⟩,
  ⟨3091915,3414653⟩,
  ⟨3091869,3414613⟩,
  ⟨3091823,3414573⟩,
  ⟨3091777,3414533⟩,
  ⟨3091732,3414493⟩,
  ⟨3091686,3414453⟩,
  ⟨3091640,3414414⟩,
  ⟨3091594,3414374⟩,
  ⟨3091548,3414334⟩,
  ⟨3091502,3414294⟩,
  ⟨3091457,3414254⟩,
  ⟨3091411,3414214⟩,
  ⟨3091365,3414175⟩,
  ⟨3091319,3414135⟩,
  ⟨3091273,3414095⟩,
  ⟨3091227,3414055⟩,
  ⟨3091182,3414015⟩,
  ⟨3091136,3413975⟩,
  ⟨3091090,3413936⟩,
  ⟨3091044,3413896⟩,
  ⟨3090998,3413856⟩,
  ⟨3090953,3413816⟩,
  ⟨3090907,3413776⟩,
  ⟨3090861,3413737⟩,
  ⟨3090815,3413697⟩
]

theorem screenA106600Block13664_13696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13664 screenA106600Boundary13696 screenA106600Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13664 screenA106600Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13696_13728 : List CellEndpoint := [
  ⟨3090769,3413657⟩,
  ⟨3090724,3413617⟩,
  ⟨3090678,3413578⟩,
  ⟨3090632,3413538⟩,
  ⟨3090586,3413498⟩,
  ⟨3090541,3413458⟩,
  ⟨3090495,3413418⟩,
  ⟨3090449,3413379⟩,
  ⟨3090403,3413339⟩,
  ⟨3090358,3413299⟩,
  ⟨3090312,3413259⟩,
  ⟨3090266,3413220⟩,
  ⟨3090220,3413180⟩,
  ⟨3090175,3413140⟩,
  ⟨3090129,3413100⟩,
  ⟨3090083,3413061⟩,
  ⟨3090037,3413021⟩,
  ⟨3089992,3412981⟩,
  ⟨3089946,3412941⟩,
  ⟨3089900,3412902⟩,
  ⟨3089854,3412862⟩,
  ⟨3089809,3412822⟩,
  ⟨3089763,3412782⟩,
  ⟨3089717,3412743⟩,
  ⟨3089671,3412703⟩,
  ⟨3089626,3412663⟩,
  ⟨3089580,3412623⟩,
  ⟨3089534,3412584⟩,
  ⟨3089489,3412544⟩,
  ⟨3089443,3412504⟩,
  ⟨3089397,3412465⟩,
  ⟨3089351,3412425⟩
]

theorem screenA106600Block13696_13728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13696 screenA106600Boundary13728 screenA106600Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13696 screenA106600Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13728_13760 : List CellEndpoint := [
  ⟨3089306,3412385⟩,
  ⟨3089260,3412345⟩,
  ⟨3089214,3412306⟩,
  ⟨3089169,3412266⟩,
  ⟨3089123,3412226⟩,
  ⟨3089077,3412187⟩,
  ⟨3089031,3412147⟩,
  ⟨3088986,3412107⟩,
  ⟨3088940,3412068⟩,
  ⟨3088894,3412028⟩,
  ⟨3088849,3411988⟩,
  ⟨3088803,3411948⟩,
  ⟨3088757,3411909⟩,
  ⟨3088712,3411869⟩,
  ⟨3088666,3411829⟩,
  ⟨3088620,3411790⟩,
  ⟨3088575,3411750⟩,
  ⟨3088529,3411710⟩,
  ⟨3088483,3411671⟩,
  ⟨3088438,3411631⟩,
  ⟨3088392,3411591⟩,
  ⟨3088346,3411552⟩,
  ⟨3088301,3411512⟩,
  ⟨3088255,3411472⟩,
  ⟨3088209,3411433⟩,
  ⟨3088164,3411393⟩,
  ⟨3088118,3411353⟩,
  ⟨3088072,3411314⟩,
  ⟨3088027,3411274⟩,
  ⟨3087981,3411235⟩,
  ⟨3087935,3411195⟩,
  ⟨3087890,3411155⟩
]

theorem screenA106600Block13728_13760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13728 screenA106600Boundary13760 screenA106600Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13728 screenA106600Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13760_13792 : List CellEndpoint := [
  ⟨3087844,3411116⟩,
  ⟨3087799,3411076⟩,
  ⟨3087753,3411036⟩,
  ⟨3087707,3410997⟩,
  ⟨3087662,3410957⟩,
  ⟨3087616,3410918⟩,
  ⟨3087570,3410878⟩,
  ⟨3087525,3410838⟩,
  ⟨3087479,3410799⟩,
  ⟨3087434,3410759⟩,
  ⟨3087388,3410720⟩,
  ⟨3087342,3410680⟩,
  ⟨3087297,3410640⟩,
  ⟨3087251,3410601⟩,
  ⟨3087205,3410561⟩,
  ⟨3087160,3410522⟩,
  ⟨3087114,3410482⟩,
  ⟨3087069,3410442⟩,
  ⟨3087023,3410403⟩,
  ⟨3086978,3410363⟩,
  ⟨3086932,3410324⟩,
  ⟨3086886,3410284⟩,
  ⟨3086841,3410244⟩,
  ⟨3086795,3410205⟩,
  ⟨3086750,3410165⟩,
  ⟨3086704,3410126⟩,
  ⟨3086658,3410086⟩,
  ⟨3086613,3410047⟩,
  ⟨3086567,3410007⟩,
  ⟨3086522,3409967⟩,
  ⟨3086476,3409928⟩,
  ⟨3086431,3409888⟩
]

theorem screenA106600Block13760_13792 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13760 screenA106600Boundary13792 screenA106600Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13760 screenA106600Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13792_13824 : List CellEndpoint := [
  ⟨3086385,3409849⟩,
  ⟨3086339,3409809⟩,
  ⟨3086294,3409770⟩,
  ⟨3086248,3409730⟩,
  ⟨3086203,3409691⟩,
  ⟨3086157,3409651⟩,
  ⟨3086112,3409612⟩,
  ⟨3086066,3409572⟩,
  ⟨3086021,3409532⟩,
  ⟨3085975,3409493⟩,
  ⟨3085930,3409453⟩,
  ⟨3085884,3409414⟩,
  ⟨3085838,3409374⟩,
  ⟨3085793,3409335⟩,
  ⟨3085747,3409295⟩,
  ⟨3085702,3409256⟩,
  ⟨3085656,3409216⟩,
  ⟨3085611,3409177⟩,
  ⟨3085565,3409137⟩,
  ⟨3085520,3409098⟩,
  ⟨3085474,3409058⟩,
  ⟨3085429,3409019⟩,
  ⟨3085383,3408979⟩,
  ⟨3085338,3408940⟩,
  ⟨3085292,3408900⟩,
  ⟨3085247,3408861⟩,
  ⟨3085201,3408821⟩,
  ⟨3085156,3408782⟩,
  ⟨3085110,3408742⟩,
  ⟨3085065,3408703⟩,
  ⟨3085019,3408663⟩,
  ⟨3084974,3408624⟩
]

theorem screenA106600Block13792_13824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13792 screenA106600Boundary13824 screenA106600Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13792 screenA106600Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13312_13376 : List CellEndpoint := screenA106600Rows13312_13344++screenA106600Rows13344_13376
theorem screenA106600Block13312_13376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary13376 screenA106600Rows13312_13376 :=
  screenA106600Block13312_13344.append screenA106600Block13344_13376

def screenA106600Rows13376_13440 : List CellEndpoint := screenA106600Rows13376_13408++screenA106600Rows13408_13440
theorem screenA106600Block13376_13440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13376 screenA106600Boundary13440 screenA106600Rows13376_13440 :=
  screenA106600Block13376_13408.append screenA106600Block13408_13440

def screenA106600Rows13312_13440 : List CellEndpoint := screenA106600Rows13312_13376++screenA106600Rows13376_13440
theorem screenA106600Block13312_13440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary13440 screenA106600Rows13312_13440 :=
  screenA106600Block13312_13376.append screenA106600Block13376_13440

def screenA106600Rows13440_13504 : List CellEndpoint := screenA106600Rows13440_13472++screenA106600Rows13472_13504
theorem screenA106600Block13440_13504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13440 screenA106600Boundary13504 screenA106600Rows13440_13504 :=
  screenA106600Block13440_13472.append screenA106600Block13472_13504

def screenA106600Rows13504_13568 : List CellEndpoint := screenA106600Rows13504_13536++screenA106600Rows13536_13568
theorem screenA106600Block13504_13568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13504 screenA106600Boundary13568 screenA106600Rows13504_13568 :=
  screenA106600Block13504_13536.append screenA106600Block13536_13568

def screenA106600Rows13440_13568 : List CellEndpoint := screenA106600Rows13440_13504++screenA106600Rows13504_13568
theorem screenA106600Block13440_13568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13440 screenA106600Boundary13568 screenA106600Rows13440_13568 :=
  screenA106600Block13440_13504.append screenA106600Block13504_13568

def screenA106600Rows13312_13568 : List CellEndpoint := screenA106600Rows13312_13440++screenA106600Rows13440_13568
theorem screenA106600Block13312_13568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary13568 screenA106600Rows13312_13568 :=
  screenA106600Block13312_13440.append screenA106600Block13440_13568

def screenA106600Rows13568_13632 : List CellEndpoint := screenA106600Rows13568_13600++screenA106600Rows13600_13632
theorem screenA106600Block13568_13632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13568 screenA106600Boundary13632 screenA106600Rows13568_13632 :=
  screenA106600Block13568_13600.append screenA106600Block13600_13632

def screenA106600Rows13632_13696 : List CellEndpoint := screenA106600Rows13632_13664++screenA106600Rows13664_13696
theorem screenA106600Block13632_13696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13632 screenA106600Boundary13696 screenA106600Rows13632_13696 :=
  screenA106600Block13632_13664.append screenA106600Block13664_13696

def screenA106600Rows13568_13696 : List CellEndpoint := screenA106600Rows13568_13632++screenA106600Rows13632_13696
theorem screenA106600Block13568_13696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13568 screenA106600Boundary13696 screenA106600Rows13568_13696 :=
  screenA106600Block13568_13632.append screenA106600Block13632_13696

def screenA106600Rows13696_13760 : List CellEndpoint := screenA106600Rows13696_13728++screenA106600Rows13728_13760
theorem screenA106600Block13696_13760 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13696 screenA106600Boundary13760 screenA106600Rows13696_13760 :=
  screenA106600Block13696_13728.append screenA106600Block13728_13760

def screenA106600Rows13760_13824 : List CellEndpoint := screenA106600Rows13760_13792++screenA106600Rows13792_13824
theorem screenA106600Block13760_13824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13760 screenA106600Boundary13824 screenA106600Rows13760_13824 :=
  screenA106600Block13760_13792.append screenA106600Block13792_13824

def screenA106600Rows13696_13824 : List CellEndpoint := screenA106600Rows13696_13760++screenA106600Rows13760_13824
theorem screenA106600Block13696_13824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13696 screenA106600Boundary13824 screenA106600Rows13696_13824 :=
  screenA106600Block13696_13760.append screenA106600Block13760_13824

def screenA106600Rows13568_13824 : List CellEndpoint := screenA106600Rows13568_13696++screenA106600Rows13696_13824
theorem screenA106600Block13568_13824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13568 screenA106600Boundary13824 screenA106600Rows13568_13824 :=
  screenA106600Block13568_13696.append screenA106600Block13696_13824

def screenA106600Rows13312_13824 : List CellEndpoint := screenA106600Rows13312_13568++screenA106600Rows13568_13824
theorem screenA106600Block13312_13824 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary13824 screenA106600Rows13312_13824 :=
  screenA106600Block13312_13568.append screenA106600Block13568_13824

end V8.RealModel.ScreenGrid
