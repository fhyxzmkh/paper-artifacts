import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows09216_09248 : List CellEndpoint := [
  ⟨3319478,3617237⟩,
  ⟨3319416,3617181⟩,
  ⟨3319354,3617125⟩,
  ⟨3319292,3617069⟩,
  ⟨3319231,3617013⟩,
  ⟨3319169,3616956⟩,
  ⟨3319107,3616900⟩,
  ⟨3319045,3616844⟩,
  ⟨3318983,3616788⟩,
  ⟨3318922,3616732⟩,
  ⟨3318860,3616676⟩,
  ⟨3318798,3616619⟩,
  ⟨3318736,3616563⟩,
  ⟨3318675,3616507⟩,
  ⟨3318613,3616451⟩,
  ⟨3318551,3616395⟩,
  ⟨3318489,3616339⟩,
  ⟨3318428,3616283⟩,
  ⟨3318366,3616227⟩,
  ⟨3318304,3616171⟩,
  ⟨3318243,3616114⟩,
  ⟨3318181,3616058⟩,
  ⟨3318119,3616002⟩,
  ⟨3318058,3615946⟩,
  ⟨3317996,3615890⟩,
  ⟨3317934,3615834⟩,
  ⟨3317873,3615778⟩,
  ⟨3317811,3615722⟩,
  ⟨3317749,3615666⟩,
  ⟨3317688,3615610⟩,
  ⟨3317626,3615554⟩,
  ⟨3317564,3615498⟩
]

theorem screenA104000Block09216_09248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary09248 screenA104000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9216 screenA104000Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09248_09280 : List CellEndpoint := [
  ⟨3317503,3615442⟩,
  ⟨3317441,3615386⟩,
  ⟨3317379,3615330⟩,
  ⟨3317318,3615274⟩,
  ⟨3317256,3615218⟩,
  ⟨3317195,3615162⟩,
  ⟨3317133,3615106⟩,
  ⟨3317071,3615050⟩,
  ⟨3317010,3614994⟩,
  ⟨3316948,3614938⟩,
  ⟨3316887,3614882⟩,
  ⟨3316825,3614826⟩,
  ⟨3316763,3614770⟩,
  ⟨3316702,3614714⟩,
  ⟨3316640,3614658⟩,
  ⟨3316579,3614602⟩,
  ⟨3316517,3614546⟩,
  ⟨3316456,3614490⟩,
  ⟨3316394,3614434⟩,
  ⟨3316332,3614378⟩,
  ⟨3316271,3614323⟩,
  ⟨3316209,3614267⟩,
  ⟨3316148,3614211⟩,
  ⟨3316086,3614155⟩,
  ⟨3316025,3614099⟩,
  ⟨3315963,3614043⟩,
  ⟨3315902,3613987⟩,
  ⟨3315840,3613931⟩,
  ⟨3315779,3613875⟩,
  ⟨3315717,3613819⟩,
  ⟨3315656,3613764⟩,
  ⟨3315594,3613708⟩
]

theorem screenA104000Block09248_09280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09248 screenA104000Boundary09280 screenA104000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9248 screenA104000Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09280_09312 : List CellEndpoint := [
  ⟨3315533,3613652⟩,
  ⟨3315471,3613596⟩,
  ⟨3315410,3613540⟩,
  ⟨3315348,3613484⟩,
  ⟨3315287,3613429⟩,
  ⟨3315226,3613373⟩,
  ⟨3315164,3613317⟩,
  ⟨3315103,3613261⟩,
  ⟨3315041,3613205⟩,
  ⟨3314980,3613149⟩,
  ⟨3314918,3613094⟩,
  ⟨3314857,3613038⟩,
  ⟨3314796,3612982⟩,
  ⟨3314734,3612926⟩,
  ⟨3314673,3612870⟩,
  ⟨3314611,3612815⟩,
  ⟨3314550,3612759⟩,
  ⟨3314489,3612703⟩,
  ⟨3314427,3612647⟩,
  ⟨3314366,3612592⟩,
  ⟨3314304,3612536⟩,
  ⟨3314243,3612480⟩,
  ⟨3314182,3612424⟩,
  ⟨3314120,3612369⟩,
  ⟨3314059,3612313⟩,
  ⟨3313998,3612257⟩,
  ⟨3313936,3612202⟩,
  ⟨3313875,3612146⟩,
  ⟨3313814,3612090⟩,
  ⟨3313752,3612034⟩,
  ⟨3313691,3611979⟩,
  ⟨3313630,3611923⟩
]

theorem screenA104000Block09280_09312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09280 screenA104000Boundary09312 screenA104000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9280 screenA104000Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09312_09344 : List CellEndpoint := [
  ⟨3313568,3611867⟩,
  ⟨3313507,3611812⟩,
  ⟨3313446,3611756⟩,
  ⟨3313384,3611700⟩,
  ⟨3313323,3611645⟩,
  ⟨3313262,3611589⟩,
  ⟨3313201,3611533⟩,
  ⟨3313139,3611478⟩,
  ⟨3313078,3611422⟩,
  ⟨3313017,3611366⟩,
  ⟨3312955,3611311⟩,
  ⟨3312894,3611255⟩,
  ⟨3312833,3611199⟩,
  ⟨3312772,3611144⟩,
  ⟨3312710,3611088⟩,
  ⟨3312649,3611033⟩,
  ⟨3312588,3610977⟩,
  ⟨3312527,3610921⟩,
  ⟨3312466,3610866⟩,
  ⟨3312404,3610810⟩,
  ⟨3312343,3610755⟩,
  ⟨3312282,3610699⟩,
  ⟨3312221,3610644⟩,
  ⟨3312160,3610588⟩,
  ⟨3312098,3610532⟩,
  ⟨3312037,3610477⟩,
  ⟨3311976,3610421⟩,
  ⟨3311915,3610366⟩,
  ⟨3311854,3610310⟩,
  ⟨3311793,3610255⟩,
  ⟨3311731,3610199⟩,
  ⟨3311670,3610144⟩
]

theorem screenA104000Block09312_09344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09312 screenA104000Boundary09344 screenA104000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9312 screenA104000Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09344_09376 : List CellEndpoint := [
  ⟨3311609,3610088⟩,
  ⟨3311548,3610033⟩,
  ⟨3311487,3609977⟩,
  ⟨3311426,3609922⟩,
  ⟨3311365,3609866⟩,
  ⟨3311304,3609811⟩,
  ⟨3311242,3609755⟩,
  ⟨3311181,3609700⟩,
  ⟨3311120,3609644⟩,
  ⟨3311059,3609589⟩,
  ⟨3310998,3609533⟩,
  ⟨3310937,3609478⟩,
  ⟨3310876,3609422⟩,
  ⟨3310815,3609367⟩,
  ⟨3310754,3609311⟩,
  ⟨3310693,3609256⟩,
  ⟨3310631,3609200⟩,
  ⟨3310570,3609145⟩,
  ⟨3310509,3609090⟩,
  ⟨3310448,3609034⟩,
  ⟨3310387,3608979⟩,
  ⟨3310326,3608923⟩,
  ⟨3310265,3608868⟩,
  ⟨3310204,3608813⟩,
  ⟨3310143,3608757⟩,
  ⟨3310082,3608702⟩,
  ⟨3310021,3608646⟩,
  ⟨3309960,3608591⟩,
  ⟨3309899,3608536⟩,
  ⟨3309838,3608480⟩,
  ⟨3309777,3608425⟩,
  ⟨3309716,3608370⟩
]

theorem screenA104000Block09344_09376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09344 screenA104000Boundary09376 screenA104000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9344 screenA104000Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09376_09408 : List CellEndpoint := [
  ⟨3309655,3608314⟩,
  ⟨3309594,3608259⟩,
  ⟨3309533,3608203⟩,
  ⟨3309472,3608148⟩,
  ⟨3309411,3608093⟩,
  ⟨3309350,3608037⟩,
  ⟨3309289,3607982⟩,
  ⟨3309228,3607927⟩,
  ⟨3309167,3607872⟩,
  ⟨3309106,3607816⟩,
  ⟨3309045,3607761⟩,
  ⟨3308985,3607706⟩,
  ⟨3308924,3607650⟩,
  ⟨3308863,3607595⟩,
  ⟨3308802,3607540⟩,
  ⟨3308741,3607484⟩,
  ⟨3308680,3607429⟩,
  ⟨3308619,3607374⟩,
  ⟨3308558,3607319⟩,
  ⟨3308497,3607263⟩,
  ⟨3308436,3607208⟩,
  ⟨3308375,3607153⟩,
  ⟨3308315,3607098⟩,
  ⟨3308254,3607042⟩,
  ⟨3308193,3606987⟩,
  ⟨3308132,3606932⟩,
  ⟨3308071,3606877⟩,
  ⟨3308010,3606822⟩,
  ⟨3307949,3606766⟩,
  ⟨3307889,3606711⟩,
  ⟨3307828,3606656⟩,
  ⟨3307767,3606601⟩
]

theorem screenA104000Block09376_09408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09376 screenA104000Boundary09408 screenA104000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9376 screenA104000Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09408_09440 : List CellEndpoint := [
  ⟨3307706,3606546⟩,
  ⟨3307645,3606490⟩,
  ⟨3307585,3606435⟩,
  ⟨3307524,3606380⟩,
  ⟨3307463,3606325⟩,
  ⟨3307402,3606270⟩,
  ⟨3307341,3606214⟩,
  ⟨3307281,3606159⟩,
  ⟨3307220,3606104⟩,
  ⟨3307159,3606049⟩,
  ⟨3307098,3605994⟩,
  ⟨3307038,3605939⟩,
  ⟨3306977,3605884⟩,
  ⟨3306916,3605828⟩,
  ⟨3306855,3605773⟩,
  ⟨3306795,3605718⟩,
  ⟨3306734,3605663⟩,
  ⟨3306673,3605608⟩,
  ⟨3306612,3605553⟩,
  ⟨3306552,3605498⟩,
  ⟨3306491,3605443⟩,
  ⟨3306430,3605388⟩,
  ⟨3306370,3605333⟩,
  ⟨3306309,3605278⟩,
  ⟨3306248,3605222⟩,
  ⟨3306187,3605167⟩,
  ⟨3306127,3605112⟩,
  ⟨3306066,3605057⟩,
  ⟨3306005,3605002⟩,
  ⟨3305945,3604947⟩,
  ⟨3305884,3604892⟩,
  ⟨3305823,3604837⟩
]

theorem screenA104000Block09408_09440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09408 screenA104000Boundary09440 screenA104000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9408 screenA104000Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09440_09472 : List CellEndpoint := [
  ⟨3305763,3604782⟩,
  ⟨3305702,3604727⟩,
  ⟨3305641,3604672⟩,
  ⟨3305581,3604617⟩,
  ⟨3305520,3604562⟩,
  ⟨3305459,3604507⟩,
  ⟨3305399,3604452⟩,
  ⟨3305338,3604397⟩,
  ⟨3305278,3604342⟩,
  ⟨3305217,3604287⟩,
  ⟨3305156,3604232⟩,
  ⟨3305096,3604177⟩,
  ⟨3305035,3604122⟩,
  ⟨3304975,3604067⟩,
  ⟨3304914,3604012⟩,
  ⟨3304853,3603957⟩,
  ⟨3304793,3603902⟩,
  ⟨3304732,3603847⟩,
  ⟨3304672,3603792⟩,
  ⟨3304611,3603738⟩,
  ⟨3304551,3603683⟩,
  ⟨3304490,3603628⟩,
  ⟨3304429,3603573⟩,
  ⟨3304369,3603518⟩,
  ⟨3304308,3603463⟩,
  ⟨3304248,3603408⟩,
  ⟨3304187,3603353⟩,
  ⟨3304127,3603298⟩,
  ⟨3304066,3603243⟩,
  ⟨3304006,3603189⟩,
  ⟨3303945,3603134⟩,
  ⟨3303885,3603079⟩
]

theorem screenA104000Block09440_09472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09440 screenA104000Boundary09472 screenA104000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9440 screenA104000Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09472_09504 : List CellEndpoint := [
  ⟨3303824,3603024⟩,
  ⟨3303764,3602969⟩,
  ⟨3303703,3602914⟩,
  ⟨3303643,3602859⟩,
  ⟨3303582,3602804⟩,
  ⟨3303522,3602750⟩,
  ⟨3303461,3602695⟩,
  ⟨3303401,3602640⟩,
  ⟨3303340,3602585⟩,
  ⟨3303280,3602530⟩,
  ⟨3303219,3602476⟩,
  ⟨3303159,3602421⟩,
  ⟨3303098,3602366⟩,
  ⟨3303038,3602311⟩,
  ⟨3302978,3602256⟩,
  ⟨3302917,3602202⟩,
  ⟨3302857,3602147⟩,
  ⟨3302796,3602092⟩,
  ⟨3302736,3602037⟩,
  ⟨3302675,3601982⟩,
  ⟨3302615,3601928⟩,
  ⟨3302555,3601873⟩,
  ⟨3302494,3601818⟩,
  ⟨3302434,3601763⟩,
  ⟨3302373,3601709⟩,
  ⟨3302313,3601654⟩,
  ⟨3302253,3601599⟩,
  ⟨3302192,3601544⟩,
  ⟨3302132,3601490⟩,
  ⟨3302072,3601435⟩,
  ⟨3302011,3601380⟩,
  ⟨3301951,3601326⟩
]

theorem screenA104000Block09472_09504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09472 screenA104000Boundary09504 screenA104000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9472 screenA104000Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09504_09536 : List CellEndpoint := [
  ⟨3301891,3601271⟩,
  ⟨3301830,3601216⟩,
  ⟨3301770,3601161⟩,
  ⟨3301710,3601107⟩,
  ⟨3301649,3601052⟩,
  ⟨3301589,3600997⟩,
  ⟨3301529,3600943⟩,
  ⟨3301468,3600888⟩,
  ⟨3301408,3600833⟩,
  ⟨3301348,3600779⟩,
  ⟨3301287,3600724⟩,
  ⟨3301227,3600669⟩,
  ⟨3301167,3600615⟩,
  ⟨3301107,3600560⟩,
  ⟨3301046,3600506⟩,
  ⟨3300986,3600451⟩,
  ⟨3300926,3600396⟩,
  ⟨3300866,3600342⟩,
  ⟨3300805,3600287⟩,
  ⟨3300745,3600232⟩,
  ⟨3300685,3600178⟩,
  ⟨3300625,3600123⟩,
  ⟨3300564,3600069⟩,
  ⟨3300504,3600014⟩,
  ⟨3300444,3599959⟩,
  ⟨3300384,3599905⟩,
  ⟨3300323,3599850⟩,
  ⟨3300263,3599796⟩,
  ⟨3300203,3599741⟩,
  ⟨3300143,3599687⟩,
  ⟨3300083,3599632⟩,
  ⟨3300022,3599578⟩
]

theorem screenA104000Block09504_09536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09504 screenA104000Boundary09536 screenA104000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9504 screenA104000Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09536_09568 : List CellEndpoint := [
  ⟨3299962,3599523⟩,
  ⟨3299902,3599468⟩,
  ⟨3299842,3599414⟩,
  ⟨3299782,3599359⟩,
  ⟨3299722,3599305⟩,
  ⟨3299661,3599250⟩,
  ⟨3299601,3599196⟩,
  ⟨3299541,3599141⟩,
  ⟨3299481,3599087⟩,
  ⟨3299421,3599032⟩,
  ⟨3299361,3598978⟩,
  ⟨3299301,3598923⟩,
  ⟨3299241,3598869⟩,
  ⟨3299180,3598814⟩,
  ⟨3299120,3598760⟩,
  ⟨3299060,3598705⟩,
  ⟨3299000,3598651⟩,
  ⟨3298940,3598597⟩,
  ⟨3298880,3598542⟩,
  ⟨3298820,3598488⟩,
  ⟨3298760,3598433⟩,
  ⟨3298700,3598379⟩,
  ⟨3298640,3598324⟩,
  ⟨3298580,3598270⟩,
  ⟨3298519,3598215⟩,
  ⟨3298459,3598161⟩,
  ⟨3298399,3598107⟩,
  ⟨3298339,3598052⟩,
  ⟨3298279,3597998⟩,
  ⟨3298219,3597943⟩,
  ⟨3298159,3597889⟩,
  ⟨3298099,3597835⟩
]

theorem screenA104000Block09536_09568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09536 screenA104000Boundary09568 screenA104000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9536 screenA104000Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09568_09600 : List CellEndpoint := [
  ⟨3298039,3597780⟩,
  ⟨3297979,3597726⟩,
  ⟨3297919,3597671⟩,
  ⟨3297859,3597617⟩,
  ⟨3297799,3597563⟩,
  ⟨3297739,3597508⟩,
  ⟨3297679,3597454⟩,
  ⟨3297619,3597400⟩,
  ⟨3297559,3597345⟩,
  ⟨3297499,3597291⟩,
  ⟨3297439,3597237⟩,
  ⟨3297379,3597182⟩,
  ⟨3297319,3597128⟩,
  ⟨3297259,3597074⟩,
  ⟨3297199,3597019⟩,
  ⟨3297139,3596965⟩,
  ⟨3297079,3596911⟩,
  ⟨3297019,3596856⟩,
  ⟨3296959,3596802⟩,
  ⟨3296899,3596748⟩,
  ⟨3296839,3596694⟩,
  ⟨3296779,3596639⟩,
  ⟨3296720,3596585⟩,
  ⟨3296660,3596531⟩,
  ⟨3296600,3596476⟩,
  ⟨3296540,3596422⟩,
  ⟨3296480,3596368⟩,
  ⟨3296420,3596314⟩,
  ⟨3296360,3596259⟩,
  ⟨3296300,3596205⟩,
  ⟨3296240,3596151⟩,
  ⟨3296180,3596097⟩
]

theorem screenA104000Block09568_09600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09568 screenA104000Boundary09600 screenA104000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9568 screenA104000Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09600_09632 : List CellEndpoint := [
  ⟨3296121,3596043⟩,
  ⟨3296061,3595988⟩,
  ⟨3296001,3595934⟩,
  ⟨3295941,3595880⟩,
  ⟨3295881,3595826⟩,
  ⟨3295821,3595771⟩,
  ⟨3295761,3595717⟩,
  ⟨3295702,3595663⟩,
  ⟨3295642,3595609⟩,
  ⟨3295582,3595555⟩,
  ⟨3295522,3595501⟩,
  ⟨3295462,3595446⟩,
  ⟨3295402,3595392⟩,
  ⟨3295343,3595338⟩,
  ⟨3295283,3595284⟩,
  ⟨3295223,3595230⟩,
  ⟨3295163,3595176⟩,
  ⟨3295103,3595121⟩,
  ⟨3295044,3595067⟩,
  ⟨3294984,3595013⟩,
  ⟨3294924,3594959⟩,
  ⟨3294864,3594905⟩,
  ⟨3294805,3594851⟩,
  ⟨3294745,3594797⟩,
  ⟨3294685,3594743⟩,
  ⟨3294625,3594688⟩,
  ⟨3294565,3594634⟩,
  ⟨3294506,3594580⟩,
  ⟨3294446,3594526⟩,
  ⟨3294386,3594472⟩,
  ⟨3294327,3594418⟩,
  ⟨3294267,3594364⟩
]

theorem screenA104000Block09600_09632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09600 screenA104000Boundary09632 screenA104000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9600 screenA104000Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09632_09664 : List CellEndpoint := [
  ⟨3294207,3594310⟩,
  ⟨3294147,3594256⟩,
  ⟨3294088,3594202⟩,
  ⟨3294028,3594148⟩,
  ⟨3293968,3594094⟩,
  ⟨3293909,3594040⟩,
  ⟨3293849,3593986⟩,
  ⟨3293789,3593931⟩,
  ⟨3293730,3593877⟩,
  ⟨3293670,3593823⟩,
  ⟨3293610,3593769⟩,
  ⟨3293551,3593715⟩,
  ⟨3293491,3593661⟩,
  ⟨3293431,3593607⟩,
  ⟨3293372,3593553⟩,
  ⟨3293312,3593499⟩,
  ⟨3293252,3593445⟩,
  ⟨3293193,3593391⟩,
  ⟨3293133,3593337⟩,
  ⟨3293073,3593283⟩,
  ⟨3293014,3593229⟩,
  ⟨3292954,3593176⟩,
  ⟨3292895,3593122⟩,
  ⟨3292835,3593068⟩,
  ⟨3292775,3593014⟩,
  ⟨3292716,3592960⟩,
  ⟨3292656,3592906⟩,
  ⟨3292597,3592852⟩,
  ⟨3292537,3592798⟩,
  ⟨3292477,3592744⟩,
  ⟨3292418,3592690⟩,
  ⟨3292358,3592636⟩
]

theorem screenA104000Block09632_09664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09632 screenA104000Boundary09664 screenA104000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9632 screenA104000Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09664_09696 : List CellEndpoint := [
  ⟨3292299,3592582⟩,
  ⟨3292239,3592528⟩,
  ⟨3292180,3592474⟩,
  ⟨3292120,3592420⟩,
  ⟨3292061,3592367⟩,
  ⟨3292001,3592313⟩,
  ⟨3291941,3592259⟩,
  ⟨3291882,3592205⟩,
  ⟨3291822,3592151⟩,
  ⟨3291763,3592097⟩,
  ⟨3291703,3592043⟩,
  ⟨3291644,3591989⟩,
  ⟨3291584,3591936⟩,
  ⟨3291525,3591882⟩,
  ⟨3291465,3591828⟩,
  ⟨3291406,3591774⟩,
  ⟨3291346,3591720⟩,
  ⟨3291287,3591666⟩,
  ⟨3291227,3591613⟩,
  ⟨3291168,3591559⟩,
  ⟨3291109,3591505⟩,
  ⟨3291049,3591451⟩,
  ⟨3290990,3591397⟩,
  ⟨3290930,3591344⟩,
  ⟨3290871,3591290⟩,
  ⟨3290811,3591236⟩,
  ⟨3290752,3591182⟩,
  ⟨3290692,3591128⟩,
  ⟨3290633,3591075⟩,
  ⟨3290573,3591021⟩,
  ⟨3290514,3590967⟩,
  ⟨3290455,3590913⟩
]

theorem screenA104000Block09664_09696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09664 screenA104000Boundary09696 screenA104000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9664 screenA104000Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09696_09728 : List CellEndpoint := [
  ⟨3290395,3590860⟩,
  ⟨3290336,3590806⟩,
  ⟨3290276,3590752⟩,
  ⟨3290217,3590698⟩,
  ⟨3290158,3590645⟩,
  ⟨3290098,3590591⟩,
  ⟨3290039,3590537⟩,
  ⟨3289979,3590483⟩,
  ⟨3289920,3590430⟩,
  ⟨3289861,3590376⟩,
  ⟨3289801,3590322⟩,
  ⟨3289742,3590269⟩,
  ⟨3289682,3590215⟩,
  ⟨3289623,3590161⟩,
  ⟨3289564,3590107⟩,
  ⟨3289504,3590054⟩,
  ⟨3289445,3590000⟩,
  ⟨3289386,3589946⟩,
  ⟨3289326,3589893⟩,
  ⟨3289267,3589839⟩,
  ⟨3289208,3589785⟩,
  ⟨3289148,3589732⟩,
  ⟨3289089,3589678⟩,
  ⟨3289030,3589624⟩,
  ⟨3288971,3589571⟩,
  ⟨3288911,3589517⟩,
  ⟨3288852,3589464⟩,
  ⟨3288793,3589410⟩,
  ⟨3288733,3589356⟩,
  ⟨3288674,3589303⟩,
  ⟨3288615,3589249⟩,
  ⟨3288556,3589195⟩
]

theorem screenA104000Block09696_09728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09696 screenA104000Boundary09728 screenA104000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 9696 screenA104000Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows09216_09280 : List CellEndpoint := screenA104000Rows09216_09248++screenA104000Rows09248_09280
theorem screenA104000Block09216_09280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary09280 screenA104000Rows09216_09280 :=
  screenA104000Block09216_09248.append screenA104000Block09248_09280

def screenA104000Rows09280_09344 : List CellEndpoint := screenA104000Rows09280_09312++screenA104000Rows09312_09344
theorem screenA104000Block09280_09344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09280 screenA104000Boundary09344 screenA104000Rows09280_09344 :=
  screenA104000Block09280_09312.append screenA104000Block09312_09344

def screenA104000Rows09216_09344 : List CellEndpoint := screenA104000Rows09216_09280++screenA104000Rows09280_09344
theorem screenA104000Block09216_09344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary09344 screenA104000Rows09216_09344 :=
  screenA104000Block09216_09280.append screenA104000Block09280_09344

def screenA104000Rows09344_09408 : List CellEndpoint := screenA104000Rows09344_09376++screenA104000Rows09376_09408
theorem screenA104000Block09344_09408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09344 screenA104000Boundary09408 screenA104000Rows09344_09408 :=
  screenA104000Block09344_09376.append screenA104000Block09376_09408

def screenA104000Rows09408_09472 : List CellEndpoint := screenA104000Rows09408_09440++screenA104000Rows09440_09472
theorem screenA104000Block09408_09472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09408 screenA104000Boundary09472 screenA104000Rows09408_09472 :=
  screenA104000Block09408_09440.append screenA104000Block09440_09472

def screenA104000Rows09344_09472 : List CellEndpoint := screenA104000Rows09344_09408++screenA104000Rows09408_09472
theorem screenA104000Block09344_09472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09344 screenA104000Boundary09472 screenA104000Rows09344_09472 :=
  screenA104000Block09344_09408.append screenA104000Block09408_09472

def screenA104000Rows09216_09472 : List CellEndpoint := screenA104000Rows09216_09344++screenA104000Rows09344_09472
theorem screenA104000Block09216_09472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary09472 screenA104000Rows09216_09472 :=
  screenA104000Block09216_09344.append screenA104000Block09344_09472

def screenA104000Rows09472_09536 : List CellEndpoint := screenA104000Rows09472_09504++screenA104000Rows09504_09536
theorem screenA104000Block09472_09536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09472 screenA104000Boundary09536 screenA104000Rows09472_09536 :=
  screenA104000Block09472_09504.append screenA104000Block09504_09536

def screenA104000Rows09536_09600 : List CellEndpoint := screenA104000Rows09536_09568++screenA104000Rows09568_09600
theorem screenA104000Block09536_09600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09536 screenA104000Boundary09600 screenA104000Rows09536_09600 :=
  screenA104000Block09536_09568.append screenA104000Block09568_09600

def screenA104000Rows09472_09600 : List CellEndpoint := screenA104000Rows09472_09536++screenA104000Rows09536_09600
theorem screenA104000Block09472_09600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09472 screenA104000Boundary09600 screenA104000Rows09472_09600 :=
  screenA104000Block09472_09536.append screenA104000Block09536_09600

def screenA104000Rows09600_09664 : List CellEndpoint := screenA104000Rows09600_09632++screenA104000Rows09632_09664
theorem screenA104000Block09600_09664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09600 screenA104000Boundary09664 screenA104000Rows09600_09664 :=
  screenA104000Block09600_09632.append screenA104000Block09632_09664

def screenA104000Rows09664_09728 : List CellEndpoint := screenA104000Rows09664_09696++screenA104000Rows09696_09728
theorem screenA104000Block09664_09728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09664 screenA104000Boundary09728 screenA104000Rows09664_09728 :=
  screenA104000Block09664_09696.append screenA104000Block09696_09728

def screenA104000Rows09600_09728 : List CellEndpoint := screenA104000Rows09600_09664++screenA104000Rows09664_09728
theorem screenA104000Block09600_09728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09600 screenA104000Boundary09728 screenA104000Rows09600_09728 :=
  screenA104000Block09600_09664.append screenA104000Block09664_09728

def screenA104000Rows09472_09728 : List CellEndpoint := screenA104000Rows09472_09600++screenA104000Rows09600_09728
theorem screenA104000Block09472_09728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09472 screenA104000Boundary09728 screenA104000Rows09472_09728 :=
  screenA104000Block09472_09600.append screenA104000Block09600_09728

def screenA104000Rows09216_09728 : List CellEndpoint := screenA104000Rows09216_09472++screenA104000Rows09472_09728
theorem screenA104000Block09216_09728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary09728 screenA104000Rows09216_09728 :=
  screenA104000Block09216_09472.append screenA104000Block09472_09728

end V8.RealModel.ScreenGrid
