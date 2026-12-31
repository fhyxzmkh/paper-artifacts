import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows09216_09248 : List CellEndpoint := [
  ⟨3591361,3869229⟩,
  ⟨3591304,3869176⟩,
  ⟨3591247,3869123⟩,
  ⟨3591190,3869070⟩,
  ⟨3591133,3869017⟩,
  ⟨3591076,3868964⟩,
  ⟨3591018,3868911⟩,
  ⟨3590961,3868858⟩,
  ⟨3590904,3868805⟩,
  ⟨3590847,3868753⟩,
  ⟨3590790,3868700⟩,
  ⟨3590733,3868647⟩,
  ⟨3590676,3868594⟩,
  ⟨3590618,3868541⟩,
  ⟨3590561,3868488⟩,
  ⟨3590504,3868435⟩,
  ⟨3590447,3868383⟩,
  ⟨3590390,3868330⟩,
  ⟨3590333,3868277⟩,
  ⟨3590276,3868224⟩,
  ⟨3590219,3868171⟩,
  ⟨3590162,3868119⟩,
  ⟨3590105,3868066⟩,
  ⟨3590048,3868013⟩,
  ⟨3589990,3867960⟩,
  ⟨3589933,3867907⟩,
  ⟨3589876,3867855⟩,
  ⟨3589819,3867802⟩,
  ⟨3589762,3867749⟩,
  ⟨3589705,3867696⟩,
  ⟨3589648,3867643⟩,
  ⟨3589591,3867591⟩
]

theorem screenA268900Block09216_09248 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09216 screenA268900Boundary09248 screenA268900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9216 screenA268900Rows09216_09248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09248_09280 : List CellEndpoint := [
  ⟨3589534,3867538⟩,
  ⟨3589477,3867485⟩,
  ⟨3589420,3867432⟩,
  ⟨3589363,3867380⟩,
  ⟨3589306,3867327⟩,
  ⟨3589249,3867274⟩,
  ⟨3589192,3867221⟩,
  ⟨3589135,3867169⟩,
  ⟨3589078,3867116⟩,
  ⟨3589021,3867063⟩,
  ⟨3588964,3867011⟩,
  ⟨3588907,3866958⟩,
  ⟨3588850,3866905⟩,
  ⟨3588793,3866853⟩,
  ⟨3588736,3866800⟩,
  ⟨3588679,3866747⟩,
  ⟨3588623,3866694⟩,
  ⟨3588566,3866642⟩,
  ⟨3588509,3866589⟩,
  ⟨3588452,3866537⟩,
  ⟨3588395,3866484⟩,
  ⟨3588338,3866431⟩,
  ⟨3588281,3866379⟩,
  ⟨3588224,3866326⟩,
  ⟨3588167,3866273⟩,
  ⟨3588110,3866221⟩,
  ⟨3588053,3866168⟩,
  ⟨3587997,3866115⟩,
  ⟨3587940,3866063⟩,
  ⟨3587883,3866010⟩,
  ⟨3587826,3865958⟩,
  ⟨3587769,3865905⟩
]

theorem screenA268900Block09248_09280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09248 screenA268900Boundary09280 screenA268900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9248 screenA268900Rows09248_09280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09280_09312 : List CellEndpoint := [
  ⟨3587712,3865852⟩,
  ⟨3587655,3865800⟩,
  ⟨3587598,3865747⟩,
  ⟨3587542,3865695⟩,
  ⟨3587485,3865642⟩,
  ⟨3587428,3865589⟩,
  ⟨3587371,3865537⟩,
  ⟨3587314,3865484⟩,
  ⟨3587257,3865432⟩,
  ⟨3587201,3865379⟩,
  ⟨3587144,3865327⟩,
  ⟨3587087,3865274⟩,
  ⟨3587030,3865222⟩,
  ⟨3586973,3865169⟩,
  ⟨3586917,3865117⟩,
  ⟨3586860,3865064⟩,
  ⟨3586803,3865012⟩,
  ⟨3586746,3864959⟩,
  ⟨3586690,3864907⟩,
  ⟨3586633,3864854⟩,
  ⟨3586576,3864802⟩,
  ⟨3586519,3864749⟩,
  ⟨3586463,3864697⟩,
  ⟨3586406,3864644⟩,
  ⟨3586349,3864592⟩,
  ⟨3586292,3864539⟩,
  ⟨3586236,3864487⟩,
  ⟨3586179,3864434⟩,
  ⟨3586122,3864382⟩,
  ⟨3586065,3864329⟩,
  ⟨3586009,3864277⟩,
  ⟨3585952,3864224⟩
]

theorem screenA268900Block09280_09312 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09280 screenA268900Boundary09312 screenA268900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9280 screenA268900Rows09280_09312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09312_09344 : List CellEndpoint := [
  ⟨3585895,3864172⟩,
  ⟨3585839,3864120⟩,
  ⟨3585782,3864067⟩,
  ⟨3585725,3864015⟩,
  ⟨3585669,3863962⟩,
  ⟨3585612,3863910⟩,
  ⟨3585555,3863857⟩,
  ⟨3585499,3863805⟩,
  ⟨3585442,3863753⟩,
  ⟨3585385,3863700⟩,
  ⟨3585329,3863648⟩,
  ⟨3585272,3863596⟩,
  ⟨3585215,3863543⟩,
  ⟨3585159,3863491⟩,
  ⟨3585102,3863438⟩,
  ⟨3585045,3863386⟩,
  ⟨3584989,3863334⟩,
  ⟨3584932,3863281⟩,
  ⟨3584876,3863229⟩,
  ⟨3584819,3863177⟩,
  ⟨3584762,3863124⟩,
  ⟨3584706,3863072⟩,
  ⟨3584649,3863020⟩,
  ⟨3584593,3862967⟩,
  ⟨3584536,3862915⟩,
  ⟨3584479,3862863⟩,
  ⟨3584423,3862810⟩,
  ⟨3584366,3862758⟩,
  ⟨3584310,3862706⟩,
  ⟨3584253,3862654⟩,
  ⟨3584197,3862601⟩,
  ⟨3584140,3862549⟩
]

theorem screenA268900Block09312_09344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09312 screenA268900Boundary09344 screenA268900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9312 screenA268900Rows09312_09344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09344_09376 : List CellEndpoint := [
  ⟨3584084,3862497⟩,
  ⟨3584027,3862444⟩,
  ⟨3583971,3862392⟩,
  ⟨3583914,3862340⟩,
  ⟨3583858,3862288⟩,
  ⟨3583801,3862235⟩,
  ⟨3583745,3862183⟩,
  ⟨3583688,3862131⟩,
  ⟨3583632,3862079⟩,
  ⟨3583575,3862026⟩,
  ⟨3583519,3861974⟩,
  ⟨3583462,3861922⟩,
  ⟨3583406,3861870⟩,
  ⟨3583349,3861818⟩,
  ⟨3583293,3861765⟩,
  ⟨3583236,3861713⟩,
  ⟨3583180,3861661⟩,
  ⟨3583123,3861609⟩,
  ⟨3583067,3861557⟩,
  ⟨3583010,3861504⟩,
  ⟨3582954,3861452⟩,
  ⟨3582898,3861400⟩,
  ⟨3582841,3861348⟩,
  ⟨3582785,3861296⟩,
  ⟨3582728,3861244⟩,
  ⟨3582672,3861191⟩,
  ⟨3582615,3861139⟩,
  ⟨3582559,3861087⟩,
  ⟨3582503,3861035⟩,
  ⟨3582446,3860983⟩,
  ⟨3582390,3860931⟩,
  ⟨3582333,3860879⟩
]

theorem screenA268900Block09344_09376 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09344 screenA268900Boundary09376 screenA268900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9344 screenA268900Rows09344_09376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09376_09408 : List CellEndpoint := [
  ⟨3582277,3860827⟩,
  ⟨3582221,3860774⟩,
  ⟨3582164,3860722⟩,
  ⟨3582108,3860670⟩,
  ⟨3582052,3860618⟩,
  ⟨3581995,3860566⟩,
  ⟨3581939,3860514⟩,
  ⟨3581882,3860462⟩,
  ⟨3581826,3860410⟩,
  ⟨3581770,3860358⟩,
  ⟨3581713,3860306⟩,
  ⟨3581657,3860254⟩,
  ⟨3581601,3860201⟩,
  ⟨3581544,3860149⟩,
  ⟨3581488,3860097⟩,
  ⟨3581432,3860045⟩,
  ⟨3581376,3859993⟩,
  ⟨3581319,3859941⟩,
  ⟨3581263,3859889⟩,
  ⟨3581207,3859837⟩,
  ⟨3581150,3859785⟩,
  ⟨3581094,3859733⟩,
  ⟨3581038,3859681⟩,
  ⟨3580982,3859629⟩,
  ⟨3580925,3859577⟩,
  ⟨3580869,3859525⟩,
  ⟨3580813,3859473⟩,
  ⟨3580756,3859421⟩,
  ⟨3580700,3859369⟩,
  ⟨3580644,3859317⟩,
  ⟨3580588,3859265⟩,
  ⟨3580532,3859213⟩
]

theorem screenA268900Block09376_09408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09376 screenA268900Boundary09408 screenA268900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9376 screenA268900Rows09376_09408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09408_09440 : List CellEndpoint := [
  ⟨3580475,3859161⟩,
  ⟨3580419,3859109⟩,
  ⟨3580363,3859057⟩,
  ⟨3580307,3859006⟩,
  ⟨3580250,3858954⟩,
  ⟨3580194,3858902⟩,
  ⟨3580138,3858850⟩,
  ⟨3580082,3858798⟩,
  ⟨3580026,3858746⟩,
  ⟨3579969,3858694⟩,
  ⟨3579913,3858642⟩,
  ⟨3579857,3858590⟩,
  ⟨3579801,3858538⟩,
  ⟨3579745,3858486⟩,
  ⟨3579689,3858434⟩,
  ⟨3579633,3858383⟩,
  ⟨3579576,3858331⟩,
  ⟨3579520,3858279⟩,
  ⟨3579464,3858227⟩,
  ⟨3579408,3858175⟩,
  ⟨3579352,3858123⟩,
  ⟨3579296,3858071⟩,
  ⟨3579240,3858019⟩,
  ⟨3579183,3857968⟩,
  ⟨3579127,3857916⟩,
  ⟨3579071,3857864⟩,
  ⟨3579015,3857812⟩,
  ⟨3578959,3857760⟩,
  ⟨3578903,3857708⟩,
  ⟨3578847,3857657⟩,
  ⟨3578791,3857605⟩,
  ⟨3578735,3857553⟩
]

theorem screenA268900Block09408_09440 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09408 screenA268900Boundary09440 screenA268900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9408 screenA268900Rows09408_09440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09440_09472 : List CellEndpoint := [
  ⟨3578679,3857501⟩,
  ⟨3578623,3857449⟩,
  ⟨3578567,3857398⟩,
  ⟨3578510,3857346⟩,
  ⟨3578454,3857294⟩,
  ⟨3578398,3857242⟩,
  ⟨3578342,3857191⟩,
  ⟨3578286,3857139⟩,
  ⟨3578230,3857087⟩,
  ⟨3578174,3857035⟩,
  ⟨3578118,3856983⟩,
  ⟨3578062,3856932⟩,
  ⟨3578006,3856880⟩,
  ⟨3577950,3856828⟩,
  ⟨3577894,3856776⟩,
  ⟨3577838,3856725⟩,
  ⟨3577782,3856673⟩,
  ⟨3577726,3856621⟩,
  ⟨3577670,3856570⟩,
  ⟨3577614,3856518⟩,
  ⟨3577558,3856466⟩,
  ⟨3577502,3856414⟩,
  ⟨3577446,3856363⟩,
  ⟨3577390,3856311⟩,
  ⟨3577334,3856259⟩,
  ⟨3577278,3856208⟩,
  ⟨3577223,3856156⟩,
  ⟨3577167,3856104⟩,
  ⟨3577111,3856053⟩,
  ⟨3577055,3856001⟩,
  ⟨3576999,3855949⟩,
  ⟨3576943,3855898⟩
]

theorem screenA268900Block09440_09472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09440 screenA268900Boundary09472 screenA268900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9440 screenA268900Rows09440_09472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09216_09280 : List CellEndpoint := screenA268900Rows09216_09248++screenA268900Rows09248_09280
theorem screenA268900Block09216_09280 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09216 screenA268900Boundary09280 screenA268900Rows09216_09280 :=
  screenA268900Block09216_09248.append screenA268900Block09248_09280

def screenA268900Rows09280_09344 : List CellEndpoint := screenA268900Rows09280_09312++screenA268900Rows09312_09344
theorem screenA268900Block09280_09344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09280 screenA268900Boundary09344 screenA268900Rows09280_09344 :=
  screenA268900Block09280_09312.append screenA268900Block09312_09344

def screenA268900Rows09216_09344 : List CellEndpoint := screenA268900Rows09216_09280++screenA268900Rows09280_09344
theorem screenA268900Block09216_09344 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09216 screenA268900Boundary09344 screenA268900Rows09216_09344 :=
  screenA268900Block09216_09280.append screenA268900Block09280_09344

def screenA268900Rows09344_09408 : List CellEndpoint := screenA268900Rows09344_09376++screenA268900Rows09376_09408
theorem screenA268900Block09344_09408 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09344 screenA268900Boundary09408 screenA268900Rows09344_09408 :=
  screenA268900Block09344_09376.append screenA268900Block09376_09408

def screenA268900Rows09408_09472 : List CellEndpoint := screenA268900Rows09408_09440++screenA268900Rows09440_09472
theorem screenA268900Block09408_09472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09408 screenA268900Boundary09472 screenA268900Rows09408_09472 :=
  screenA268900Block09408_09440.append screenA268900Block09440_09472

def screenA268900Rows09344_09472 : List CellEndpoint := screenA268900Rows09344_09408++screenA268900Rows09408_09472
theorem screenA268900Block09344_09472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09344 screenA268900Boundary09472 screenA268900Rows09344_09472 :=
  screenA268900Block09344_09408.append screenA268900Block09408_09472

def screenA268900Rows09216_09472 : List CellEndpoint := screenA268900Rows09216_09344++screenA268900Rows09344_09472
theorem screenA268900Block09216_09472 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09216 screenA268900Boundary09472 screenA268900Rows09216_09472 :=
  screenA268900Block09216_09344.append screenA268900Block09344_09472

end V8.RealModel.ScreenGrid
