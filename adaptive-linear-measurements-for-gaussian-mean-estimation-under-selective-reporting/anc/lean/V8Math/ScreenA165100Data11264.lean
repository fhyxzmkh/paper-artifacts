import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows11264_11296 : List CellEndpoint := [
  ⟨3342935,3640767⟩,
  ⟨3342884,3640721⟩,
  ⟨3342833,3640675⟩,
  ⟨3342782,3640630⟩,
  ⟨3342732,3640584⟩,
  ⟨3342681,3640538⟩,
  ⟨3342630,3640492⟩,
  ⟨3342580,3640447⟩,
  ⟨3342529,3640401⟩,
  ⟨3342478,3640355⟩,
  ⟨3342427,3640310⟩,
  ⟨3342377,3640264⟩,
  ⟨3342326,3640218⟩,
  ⟨3342275,3640173⟩,
  ⟨3342225,3640127⟩,
  ⟨3342174,3640081⟩,
  ⟨3342123,3640036⟩,
  ⟨3342072,3639990⟩,
  ⟨3342022,3639944⟩,
  ⟨3341971,3639899⟩,
  ⟨3341920,3639853⟩,
  ⟨3341870,3639808⟩,
  ⟨3341819,3639762⟩,
  ⟨3341768,3639716⟩,
  ⟨3341718,3639671⟩,
  ⟨3341667,3639625⟩,
  ⟨3341616,3639579⟩,
  ⟨3341566,3639534⟩,
  ⟨3341515,3639488⟩,
  ⟨3341464,3639443⟩,
  ⟨3341414,3639397⟩,
  ⟨3341363,3639351⟩
]

theorem screenA165100Block11264_11296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary11296 screenA165100Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11264 screenA165100Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11296_11328 : List CellEndpoint := [
  ⟨3341313,3639306⟩,
  ⟨3341262,3639260⟩,
  ⟨3341211,3639215⟩,
  ⟨3341161,3639169⟩,
  ⟨3341110,3639123⟩,
  ⟨3341059,3639078⟩,
  ⟨3341009,3639032⟩,
  ⟨3340958,3638987⟩,
  ⟨3340908,3638941⟩,
  ⟨3340857,3638896⟩,
  ⟨3340806,3638850⟩,
  ⟨3340756,3638804⟩,
  ⟨3340705,3638759⟩,
  ⟨3340655,3638713⟩,
  ⟨3340604,3638668⟩,
  ⟨3340553,3638622⟩,
  ⟨3340503,3638577⟩,
  ⟨3340452,3638531⟩,
  ⟨3340402,3638486⟩,
  ⟨3340351,3638440⟩,
  ⟨3340300,3638394⟩,
  ⟨3340250,3638349⟩,
  ⟨3340199,3638303⟩,
  ⟨3340149,3638258⟩,
  ⟨3340098,3638212⟩,
  ⟨3340048,3638167⟩,
  ⟨3339997,3638121⟩,
  ⟨3339946,3638076⟩,
  ⟨3339896,3638030⟩,
  ⟨3339845,3637985⟩,
  ⟨3339795,3637939⟩,
  ⟨3339744,3637894⟩
]

theorem screenA165100Block11296_11328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11296 screenA165100Boundary11328 screenA165100Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11296 screenA165100Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11328_11360 : List CellEndpoint := [
  ⟨3339694,3637848⟩,
  ⟨3339643,3637803⟩,
  ⟨3339593,3637757⟩,
  ⟨3339542,3637712⟩,
  ⟨3339492,3637667⟩,
  ⟨3339441,3637621⟩,
  ⟨3339391,3637576⟩,
  ⟨3339340,3637530⟩,
  ⟨3339290,3637485⟩,
  ⟨3339239,3637439⟩,
  ⟨3339189,3637394⟩,
  ⟨3339138,3637348⟩,
  ⟨3339088,3637303⟩,
  ⟨3339037,3637257⟩,
  ⟨3338987,3637212⟩,
  ⟨3338936,3637167⟩,
  ⟨3338886,3637121⟩,
  ⟨3338835,3637076⟩,
  ⟨3338785,3637030⟩,
  ⟨3338734,3636985⟩,
  ⟨3338684,3636939⟩,
  ⟨3338633,3636894⟩,
  ⟨3338583,3636849⟩,
  ⟨3338533,3636803⟩,
  ⟨3338482,3636758⟩,
  ⟨3338432,3636712⟩,
  ⟨3338381,3636667⟩,
  ⟨3338331,3636622⟩,
  ⟨3338280,3636576⟩,
  ⟨3338230,3636531⟩,
  ⟨3338179,3636485⟩,
  ⟨3338129,3636440⟩
]

theorem screenA165100Block11328_11360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11328 screenA165100Boundary11360 screenA165100Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11328 screenA165100Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11360_11392 : List CellEndpoint := [
  ⟨3338079,3636395⟩,
  ⟨3338028,3636349⟩,
  ⟨3337978,3636304⟩,
  ⟨3337927,3636259⟩,
  ⟨3337877,3636213⟩,
  ⟨3337827,3636168⟩,
  ⟨3337776,3636123⟩,
  ⟨3337726,3636077⟩,
  ⟨3337675,3636032⟩,
  ⟨3337625,3635986⟩,
  ⟨3337575,3635941⟩,
  ⟨3337524,3635896⟩,
  ⟨3337474,3635850⟩,
  ⟨3337423,3635805⟩,
  ⟨3337373,3635760⟩,
  ⟨3337323,3635715⟩,
  ⟨3337272,3635669⟩,
  ⟨3337222,3635624⟩,
  ⟨3337172,3635579⟩,
  ⟨3337121,3635533⟩,
  ⟨3337071,3635488⟩,
  ⟨3337021,3635443⟩,
  ⟨3336970,3635397⟩,
  ⟨3336920,3635352⟩,
  ⟨3336869,3635307⟩,
  ⟨3336819,3635261⟩,
  ⟨3336769,3635216⟩,
  ⟨3336718,3635171⟩,
  ⟨3336668,3635126⟩,
  ⟨3336618,3635080⟩,
  ⟨3336567,3635035⟩,
  ⟨3336517,3634990⟩
]

theorem screenA165100Block11360_11392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11360 screenA165100Boundary11392 screenA165100Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11360 screenA165100Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11392_11424 : List CellEndpoint := [
  ⟨3336467,3634945⟩,
  ⟨3336417,3634899⟩,
  ⟨3336366,3634854⟩,
  ⟨3336316,3634809⟩,
  ⟨3336266,3634764⟩,
  ⟨3336215,3634718⟩,
  ⟨3336165,3634673⟩,
  ⟨3336115,3634628⟩,
  ⟨3336064,3634583⟩,
  ⟨3336014,3634537⟩,
  ⟨3335964,3634492⟩,
  ⟨3335914,3634447⟩,
  ⟨3335863,3634402⟩,
  ⟨3335813,3634356⟩,
  ⟨3335763,3634311⟩,
  ⟨3335713,3634266⟩,
  ⟨3335662,3634221⟩,
  ⟨3335612,3634176⟩,
  ⟨3335562,3634130⟩,
  ⟨3335512,3634085⟩,
  ⟨3335461,3634040⟩,
  ⟨3335411,3633995⟩,
  ⟨3335361,3633950⟩,
  ⟨3335311,3633904⟩,
  ⟨3335260,3633859⟩,
  ⟨3335210,3633814⟩,
  ⟨3335160,3633769⟩,
  ⟨3335110,3633724⟩,
  ⟨3335059,3633679⟩,
  ⟨3335009,3633633⟩,
  ⟨3334959,3633588⟩,
  ⟨3334909,3633543⟩
]

theorem screenA165100Block11392_11424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11392 screenA165100Boundary11424 screenA165100Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11392 screenA165100Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11424_11456 : List CellEndpoint := [
  ⟨3334859,3633498⟩,
  ⟨3334808,3633453⟩,
  ⟨3334758,3633408⟩,
  ⟨3334708,3633363⟩,
  ⟨3334658,3633317⟩,
  ⟨3334608,3633272⟩,
  ⟨3334557,3633227⟩,
  ⟨3334507,3633182⟩,
  ⟨3334457,3633137⟩,
  ⟨3334407,3633092⟩,
  ⟨3334357,3633047⟩,
  ⟨3334307,3633002⟩,
  ⟨3334256,3632956⟩,
  ⟨3334206,3632911⟩,
  ⟨3334156,3632866⟩,
  ⟨3334106,3632821⟩,
  ⟨3334056,3632776⟩,
  ⟨3334006,3632731⟩,
  ⟨3333956,3632686⟩,
  ⟨3333905,3632641⟩,
  ⟨3333855,3632596⟩,
  ⟨3333805,3632551⟩,
  ⟨3333755,3632506⟩,
  ⟨3333705,3632460⟩,
  ⟨3333655,3632415⟩,
  ⟨3333605,3632370⟩,
  ⟨3333554,3632325⟩,
  ⟨3333504,3632280⟩,
  ⟨3333454,3632235⟩,
  ⟨3333404,3632190⟩,
  ⟨3333354,3632145⟩,
  ⟨3333304,3632100⟩
]

theorem screenA165100Block11424_11456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11424 screenA165100Boundary11456 screenA165100Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11424 screenA165100Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11456_11488 : List CellEndpoint := [
  ⟨3333254,3632055⟩,
  ⟨3333204,3632010⟩,
  ⟨3333154,3631965⟩,
  ⟨3333104,3631920⟩,
  ⟨3333054,3631875⟩,
  ⟨3333003,3631830⟩,
  ⟨3332953,3631785⟩,
  ⟨3332903,3631740⟩,
  ⟨3332853,3631695⟩,
  ⟨3332803,3631650⟩,
  ⟨3332753,3631605⟩,
  ⟨3332703,3631560⟩,
  ⟨3332653,3631515⟩,
  ⟨3332603,3631470⟩,
  ⟨3332553,3631425⟩,
  ⟨3332503,3631380⟩,
  ⟨3332453,3631335⟩,
  ⟨3332403,3631290⟩,
  ⟨3332353,3631245⟩,
  ⟨3332303,3631200⟩,
  ⟨3332253,3631155⟩,
  ⟨3332203,3631110⟩,
  ⟨3332153,3631065⟩,
  ⟨3332103,3631020⟩,
  ⟨3332053,3630975⟩,
  ⟨3332003,3630930⟩,
  ⟨3331953,3630885⟩,
  ⟨3331903,3630840⟩,
  ⟨3331853,3630795⟩,
  ⟨3331803,3630750⟩,
  ⟨3331753,3630705⟩,
  ⟨3331703,3630660⟩
]

theorem screenA165100Block11456_11488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11456 screenA165100Boundary11488 screenA165100Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11456 screenA165100Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11488_11520 : List CellEndpoint := [
  ⟨3331653,3630615⟩,
  ⟨3331603,3630570⟩,
  ⟨3331553,3630526⟩,
  ⟨3331503,3630481⟩,
  ⟨3331453,3630436⟩,
  ⟨3331403,3630391⟩,
  ⟨3331353,3630346⟩,
  ⟨3331303,3630301⟩,
  ⟨3331253,3630256⟩,
  ⟨3331203,3630211⟩,
  ⟨3331153,3630166⟩,
  ⟨3331103,3630121⟩,
  ⟨3331053,3630077⟩,
  ⟨3331003,3630032⟩,
  ⟨3330953,3629987⟩,
  ⟨3330903,3629942⟩,
  ⟨3330853,3629897⟩,
  ⟨3330803,3629852⟩,
  ⟨3330753,3629807⟩,
  ⟨3330703,3629762⟩,
  ⟨3330654,3629717⟩,
  ⟨3330604,3629673⟩,
  ⟨3330554,3629628⟩,
  ⟨3330504,3629583⟩,
  ⟨3330454,3629538⟩,
  ⟨3330404,3629493⟩,
  ⟨3330354,3629448⟩,
  ⟨3330304,3629404⟩,
  ⟨3330254,3629359⟩,
  ⟨3330204,3629314⟩,
  ⟨3330154,3629269⟩,
  ⟨3330105,3629224⟩
]

theorem screenA165100Block11488_11520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11488 screenA165100Boundary11520 screenA165100Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11488 screenA165100Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11520_11552 : List CellEndpoint := [
  ⟨3330055,3629179⟩,
  ⟨3330005,3629135⟩,
  ⟨3329955,3629090⟩,
  ⟨3329905,3629045⟩,
  ⟨3329855,3629000⟩,
  ⟨3329805,3628955⟩,
  ⟨3329755,3628911⟩,
  ⟨3329706,3628866⟩,
  ⟨3329656,3628821⟩,
  ⟨3329606,3628776⟩,
  ⟨3329556,3628731⟩,
  ⟨3329506,3628687⟩,
  ⟨3329456,3628642⟩,
  ⟨3329406,3628597⟩,
  ⟨3329357,3628552⟩,
  ⟨3329307,3628507⟩,
  ⟨3329257,3628463⟩,
  ⟨3329207,3628418⟩,
  ⟨3329157,3628373⟩,
  ⟨3329108,3628328⟩,
  ⟨3329058,3628284⟩,
  ⟨3329008,3628239⟩,
  ⟨3328958,3628194⟩,
  ⟨3328908,3628149⟩,
  ⟨3328858,3628105⟩,
  ⟨3328809,3628060⟩,
  ⟨3328759,3628015⟩,
  ⟨3328709,3627970⟩,
  ⟨3328659,3627926⟩,
  ⟨3328609,3627881⟩,
  ⟨3328560,3627836⟩,
  ⟨3328510,3627792⟩
]

theorem screenA165100Block11520_11552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11520 screenA165100Boundary11552 screenA165100Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11520 screenA165100Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11552_11584 : List CellEndpoint := [
  ⟨3328460,3627747⟩,
  ⟨3328410,3627702⟩,
  ⟨3328361,3627657⟩,
  ⟨3328311,3627613⟩,
  ⟨3328261,3627568⟩,
  ⟨3328211,3627523⟩,
  ⟨3328162,3627479⟩,
  ⟨3328112,3627434⟩,
  ⟨3328062,3627389⟩,
  ⟨3328012,3627345⟩,
  ⟨3327963,3627300⟩,
  ⟨3327913,3627255⟩,
  ⟨3327863,3627211⟩,
  ⟨3327813,3627166⟩,
  ⟨3327764,3627121⟩,
  ⟨3327714,3627077⟩,
  ⟨3327664,3627032⟩,
  ⟨3327614,3626987⟩,
  ⟨3327565,3626943⟩,
  ⟨3327515,3626898⟩,
  ⟨3327465,3626853⟩,
  ⟨3327416,3626809⟩,
  ⟨3327366,3626764⟩,
  ⟨3327316,3626719⟩,
  ⟨3327266,3626675⟩,
  ⟨3327217,3626630⟩,
  ⟨3327167,3626585⟩,
  ⟨3327117,3626541⟩,
  ⟨3327068,3626496⟩,
  ⟨3327018,3626452⟩,
  ⟨3326968,3626407⟩,
  ⟨3326919,3626362⟩
]

theorem screenA165100Block11552_11584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11552 screenA165100Boundary11584 screenA165100Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11552 screenA165100Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11584_11616 : List CellEndpoint := [
  ⟨3326869,3626318⟩,
  ⟨3326819,3626273⟩,
  ⟨3326770,3626229⟩,
  ⟨3326720,3626184⟩,
  ⟨3326670,3626139⟩,
  ⟨3326621,3626095⟩,
  ⟨3326571,3626050⟩,
  ⟨3326521,3626006⟩,
  ⟨3326472,3625961⟩,
  ⟨3326422,3625916⟩,
  ⟨3326372,3625872⟩,
  ⟨3326323,3625827⟩,
  ⟨3326273,3625783⟩,
  ⟨3326224,3625738⟩,
  ⟨3326174,3625694⟩,
  ⟨3326124,3625649⟩,
  ⟨3326075,3625605⟩,
  ⟨3326025,3625560⟩,
  ⟨3325975,3625515⟩,
  ⟨3325926,3625471⟩,
  ⟨3325876,3625426⟩,
  ⟨3325827,3625382⟩,
  ⟨3325777,3625337⟩,
  ⟨3325727,3625293⟩,
  ⟨3325678,3625248⟩,
  ⟨3325628,3625204⟩,
  ⟨3325579,3625159⟩,
  ⟨3325529,3625115⟩,
  ⟨3325480,3625070⟩,
  ⟨3325430,3625026⟩,
  ⟨3325380,3624981⟩,
  ⟨3325331,3624937⟩
]

theorem screenA165100Block11584_11616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11584 screenA165100Boundary11616 screenA165100Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11584 screenA165100Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11616_11648 : List CellEndpoint := [
  ⟨3325281,3624892⟩,
  ⟨3325232,3624848⟩,
  ⟨3325182,3624803⟩,
  ⟨3325133,3624759⟩,
  ⟨3325083,3624714⟩,
  ⟨3325034,3624670⟩,
  ⟨3324984,3624625⟩,
  ⟨3324934,3624581⟩,
  ⟨3324885,3624536⟩,
  ⟨3324835,3624492⟩,
  ⟨3324786,3624447⟩,
  ⟨3324736,3624403⟩,
  ⟨3324687,3624358⟩,
  ⟨3324637,3624314⟩,
  ⟨3324588,3624269⟩,
  ⟨3324538,3624225⟩,
  ⟨3324489,3624181⟩,
  ⟨3324439,3624136⟩,
  ⟨3324390,3624092⟩,
  ⟨3324340,3624047⟩,
  ⟨3324291,3624003⟩,
  ⟨3324241,3623958⟩,
  ⟨3324192,3623914⟩,
  ⟨3324142,3623870⟩,
  ⟨3324093,3623825⟩,
  ⟨3324043,3623781⟩,
  ⟨3323994,3623736⟩,
  ⟨3323944,3623692⟩,
  ⟨3323895,3623648⟩,
  ⟨3323845,3623603⟩,
  ⟨3323796,3623559⟩,
  ⟨3323746,3623514⟩
]

theorem screenA165100Block11616_11648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11616 screenA165100Boundary11648 screenA165100Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11616 screenA165100Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11648_11680 : List CellEndpoint := [
  ⟨3323697,3623470⟩,
  ⟨3323647,3623426⟩,
  ⟨3323598,3623381⟩,
  ⟨3323549,3623337⟩,
  ⟨3323499,3623292⟩,
  ⟨3323450,3623248⟩,
  ⟨3323400,3623204⟩,
  ⟨3323351,3623159⟩,
  ⟨3323301,3623115⟩,
  ⟨3323252,3623071⟩,
  ⟨3323202,3623026⟩,
  ⟨3323153,3622982⟩,
  ⟨3323104,3622937⟩,
  ⟨3323054,3622893⟩,
  ⟨3323005,3622849⟩,
  ⟨3322955,3622804⟩,
  ⟨3322906,3622760⟩,
  ⟨3322856,3622716⟩,
  ⟨3322807,3622671⟩,
  ⟨3322758,3622627⟩,
  ⟨3322708,3622583⟩,
  ⟨3322659,3622538⟩,
  ⟨3322609,3622494⟩,
  ⟨3322560,3622450⟩,
  ⟨3322511,3622406⟩,
  ⟨3322461,3622361⟩,
  ⟨3322412,3622317⟩,
  ⟨3322363,3622273⟩,
  ⟨3322313,3622228⟩,
  ⟨3322264,3622184⟩,
  ⟨3322214,3622140⟩,
  ⟨3322165,3622095⟩
]

theorem screenA165100Block11648_11680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11648 screenA165100Boundary11680 screenA165100Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11648 screenA165100Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11680_11712 : List CellEndpoint := [
  ⟨3322116,3622051⟩,
  ⟨3322066,3622007⟩,
  ⟨3322017,3621963⟩,
  ⟨3321968,3621918⟩,
  ⟨3321918,3621874⟩,
  ⟨3321869,3621830⟩,
  ⟨3321820,3621785⟩,
  ⟨3321770,3621741⟩,
  ⟨3321721,3621697⟩,
  ⟨3321672,3621653⟩,
  ⟨3321622,3621608⟩,
  ⟨3321573,3621564⟩,
  ⟨3321524,3621520⟩,
  ⟨3321474,3621476⟩,
  ⟨3321425,3621431⟩,
  ⟨3321376,3621387⟩,
  ⟨3321326,3621343⟩,
  ⟨3321277,3621299⟩,
  ⟨3321228,3621255⟩,
  ⟨3321179,3621210⟩,
  ⟨3321129,3621166⟩,
  ⟨3321080,3621122⟩,
  ⟨3321031,3621078⟩,
  ⟨3320981,3621033⟩,
  ⟨3320932,3620989⟩,
  ⟨3320883,3620945⟩,
  ⟨3320834,3620901⟩,
  ⟨3320784,3620857⟩,
  ⟨3320735,3620812⟩,
  ⟨3320686,3620768⟩,
  ⟨3320636,3620724⟩,
  ⟨3320587,3620680⟩
]

theorem screenA165100Block11680_11712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11680 screenA165100Boundary11712 screenA165100Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11680 screenA165100Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11712_11744 : List CellEndpoint := [
  ⟨3320538,3620636⟩,
  ⟨3320489,3620592⟩,
  ⟨3320439,3620547⟩,
  ⟨3320390,3620503⟩,
  ⟨3320341,3620459⟩,
  ⟨3320292,3620415⟩,
  ⟨3320242,3620371⟩,
  ⟨3320193,3620327⟩,
  ⟨3320144,3620282⟩,
  ⟨3320095,3620238⟩,
  ⟨3320046,3620194⟩,
  ⟨3319996,3620150⟩,
  ⟨3319947,3620106⟩,
  ⟨3319898,3620062⟩,
  ⟨3319849,3620018⟩,
  ⟨3319799,3619973⟩,
  ⟨3319750,3619929⟩,
  ⟨3319701,3619885⟩,
  ⟨3319652,3619841⟩,
  ⟨3319603,3619797⟩,
  ⟨3319553,3619753⟩,
  ⟨3319504,3619709⟩,
  ⟨3319455,3619665⟩,
  ⟨3319406,3619620⟩,
  ⟨3319357,3619576⟩,
  ⟨3319308,3619532⟩,
  ⟨3319258,3619488⟩,
  ⟨3319209,3619444⟩,
  ⟨3319160,3619400⟩,
  ⟨3319111,3619356⟩,
  ⟨3319062,3619312⟩,
  ⟨3319013,3619268⟩
]

theorem screenA165100Block11712_11744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11712 screenA165100Boundary11744 screenA165100Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11712 screenA165100Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11744_11776 : List CellEndpoint := [
  ⟨3318963,3619224⟩,
  ⟨3318914,3619180⟩,
  ⟨3318865,3619136⟩,
  ⟨3318816,3619091⟩,
  ⟨3318767,3619047⟩,
  ⟨3318718,3619003⟩,
  ⟨3318669,3618959⟩,
  ⟨3318620,3618915⟩,
  ⟨3318570,3618871⟩,
  ⟨3318521,3618827⟩,
  ⟨3318472,3618783⟩,
  ⟨3318423,3618739⟩,
  ⟨3318374,3618695⟩,
  ⟨3318325,3618651⟩,
  ⟨3318276,3618607⟩,
  ⟨3318227,3618563⟩,
  ⟨3318178,3618519⟩,
  ⟨3318128,3618475⟩,
  ⟨3318079,3618431⟩,
  ⟨3318030,3618387⟩,
  ⟨3317981,3618343⟩,
  ⟨3317932,3618299⟩,
  ⟨3317883,3618255⟩,
  ⟨3317834,3618211⟩,
  ⟨3317785,3618167⟩,
  ⟨3317736,3618123⟩,
  ⟨3317687,3618079⟩,
  ⟨3317638,3618035⟩,
  ⟨3317589,3617991⟩,
  ⟨3317539,3617947⟩,
  ⟨3317490,3617903⟩,
  ⟨3317441,3617859⟩
]

theorem screenA165100Block11744_11776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11744 screenA165100Boundary11776 screenA165100Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11744 screenA165100Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11264_11328 : List CellEndpoint := screenA165100Rows11264_11296++screenA165100Rows11296_11328
theorem screenA165100Block11264_11328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary11328 screenA165100Rows11264_11328 :=
  screenA165100Block11264_11296.append screenA165100Block11296_11328

def screenA165100Rows11328_11392 : List CellEndpoint := screenA165100Rows11328_11360++screenA165100Rows11360_11392
theorem screenA165100Block11328_11392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11328 screenA165100Boundary11392 screenA165100Rows11328_11392 :=
  screenA165100Block11328_11360.append screenA165100Block11360_11392

def screenA165100Rows11264_11392 : List CellEndpoint := screenA165100Rows11264_11328++screenA165100Rows11328_11392
theorem screenA165100Block11264_11392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary11392 screenA165100Rows11264_11392 :=
  screenA165100Block11264_11328.append screenA165100Block11328_11392

def screenA165100Rows11392_11456 : List CellEndpoint := screenA165100Rows11392_11424++screenA165100Rows11424_11456
theorem screenA165100Block11392_11456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11392 screenA165100Boundary11456 screenA165100Rows11392_11456 :=
  screenA165100Block11392_11424.append screenA165100Block11424_11456

def screenA165100Rows11456_11520 : List CellEndpoint := screenA165100Rows11456_11488++screenA165100Rows11488_11520
theorem screenA165100Block11456_11520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11456 screenA165100Boundary11520 screenA165100Rows11456_11520 :=
  screenA165100Block11456_11488.append screenA165100Block11488_11520

def screenA165100Rows11392_11520 : List CellEndpoint := screenA165100Rows11392_11456++screenA165100Rows11456_11520
theorem screenA165100Block11392_11520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11392 screenA165100Boundary11520 screenA165100Rows11392_11520 :=
  screenA165100Block11392_11456.append screenA165100Block11456_11520

def screenA165100Rows11264_11520 : List CellEndpoint := screenA165100Rows11264_11392++screenA165100Rows11392_11520
theorem screenA165100Block11264_11520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary11520 screenA165100Rows11264_11520 :=
  screenA165100Block11264_11392.append screenA165100Block11392_11520

def screenA165100Rows11520_11584 : List CellEndpoint := screenA165100Rows11520_11552++screenA165100Rows11552_11584
theorem screenA165100Block11520_11584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11520 screenA165100Boundary11584 screenA165100Rows11520_11584 :=
  screenA165100Block11520_11552.append screenA165100Block11552_11584

def screenA165100Rows11584_11648 : List CellEndpoint := screenA165100Rows11584_11616++screenA165100Rows11616_11648
theorem screenA165100Block11584_11648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11584 screenA165100Boundary11648 screenA165100Rows11584_11648 :=
  screenA165100Block11584_11616.append screenA165100Block11616_11648

def screenA165100Rows11520_11648 : List CellEndpoint := screenA165100Rows11520_11584++screenA165100Rows11584_11648
theorem screenA165100Block11520_11648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11520 screenA165100Boundary11648 screenA165100Rows11520_11648 :=
  screenA165100Block11520_11584.append screenA165100Block11584_11648

def screenA165100Rows11648_11712 : List CellEndpoint := screenA165100Rows11648_11680++screenA165100Rows11680_11712
theorem screenA165100Block11648_11712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11648 screenA165100Boundary11712 screenA165100Rows11648_11712 :=
  screenA165100Block11648_11680.append screenA165100Block11680_11712

def screenA165100Rows11712_11776 : List CellEndpoint := screenA165100Rows11712_11744++screenA165100Rows11744_11776
theorem screenA165100Block11712_11776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11712 screenA165100Boundary11776 screenA165100Rows11712_11776 :=
  screenA165100Block11712_11744.append screenA165100Block11744_11776

def screenA165100Rows11648_11776 : List CellEndpoint := screenA165100Rows11648_11712++screenA165100Rows11712_11776
theorem screenA165100Block11648_11776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11648 screenA165100Boundary11776 screenA165100Rows11648_11776 :=
  screenA165100Block11648_11712.append screenA165100Block11712_11776

def screenA165100Rows11520_11776 : List CellEndpoint := screenA165100Rows11520_11648++screenA165100Rows11648_11776
theorem screenA165100Block11520_11776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11520 screenA165100Boundary11776 screenA165100Rows11520_11776 :=
  screenA165100Block11520_11648.append screenA165100Block11648_11776

def screenA165100Rows11264_11776 : List CellEndpoint := screenA165100Rows11264_11520++screenA165100Rows11520_11776
theorem screenA165100Block11264_11776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary11776 screenA165100Rows11264_11776 :=
  screenA165100Block11264_11520.append screenA165100Block11520_11776

end V8.RealModel.ScreenGrid
