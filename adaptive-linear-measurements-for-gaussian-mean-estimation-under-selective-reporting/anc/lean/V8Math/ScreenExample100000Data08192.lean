import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows08192_08224 : List CellEndpoint := [
  ⟨3374679,3667631⟩,
  ⟨3374611,3667568⟩,
  ⟨3374542,3667506⟩,
  ⟨3374474,3667443⟩,
  ⟨3374406,3667381⟩,
  ⟨3374338,3667318⟩,
  ⟨3374270,3667256⟩,
  ⟨3374202,3667194⟩,
  ⟨3374134,3667131⟩,
  ⟨3374066,3667069⟩,
  ⟨3373998,3667006⟩,
  ⟨3373930,3666944⟩,
  ⟨3373862,3666882⟩,
  ⟨3373793,3666819⟩,
  ⟨3373725,3666757⟩,
  ⟨3373657,3666695⟩,
  ⟨3373589,3666632⟩,
  ⟨3373521,3666570⟩,
  ⟨3373453,3666508⟩,
  ⟨3373385,3666445⟩,
  ⟨3373317,3666383⟩,
  ⟨3373249,3666321⟩,
  ⟨3373181,3666258⟩,
  ⟨3373113,3666196⟩,
  ⟨3373045,3666134⟩,
  ⟨3372977,3666072⟩,
  ⟨3372909,3666009⟩,
  ⟨3372841,3665947⟩,
  ⟨3372773,3665885⟩,
  ⟨3372705,3665822⟩,
  ⟨3372638,3665760⟩,
  ⟨3372570,3665698⟩
]

theorem screenExample100000Block08192_08224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08192 screenExample100000Boundary08224 screenExample100000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8192 screenExample100000Rows08192_08224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08224_08256 : List CellEndpoint := [
  ⟨3372502,3665636⟩,
  ⟨3372434,3665574⟩,
  ⟨3372366,3665511⟩,
  ⟨3372298,3665449⟩,
  ⟨3372230,3665387⟩,
  ⟨3372162,3665325⟩,
  ⟨3372094,3665262⟩,
  ⟨3372026,3665200⟩,
  ⟨3371958,3665138⟩,
  ⟨3371891,3665076⟩,
  ⟨3371823,3665014⟩,
  ⟨3371755,3664952⟩,
  ⟨3371687,3664889⟩,
  ⟨3371619,3664827⟩,
  ⟨3371551,3664765⟩,
  ⟨3371483,3664703⟩,
  ⟨3371416,3664641⟩,
  ⟨3371348,3664579⟩,
  ⟨3371280,3664517⟩,
  ⟨3371212,3664455⟩,
  ⟨3371144,3664392⟩,
  ⟨3371077,3664330⟩,
  ⟨3371009,3664268⟩,
  ⟨3370941,3664206⟩,
  ⟨3370873,3664144⟩,
  ⟨3370806,3664082⟩,
  ⟨3370738,3664020⟩,
  ⟨3370670,3663958⟩,
  ⟨3370602,3663896⟩,
  ⟨3370535,3663834⟩,
  ⟨3370467,3663772⟩,
  ⟨3370399,3663710⟩
]

theorem screenExample100000Block08224_08256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08224 screenExample100000Boundary08256 screenExample100000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8224 screenExample100000Rows08224_08256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08256_08288 : List CellEndpoint := [
  ⟨3370331,3663648⟩,
  ⟨3370264,3663586⟩,
  ⟨3370196,3663524⟩,
  ⟨3370128,3663462⟩,
  ⟨3370061,3663400⟩,
  ⟨3369993,3663338⟩,
  ⟨3369925,3663276⟩,
  ⟨3369858,3663214⟩,
  ⟨3369790,3663152⟩,
  ⟨3369722,3663090⟩,
  ⟨3369655,3663028⟩,
  ⟨3369587,3662966⟩,
  ⟨3369519,3662904⟩,
  ⟨3369452,3662842⟩,
  ⟨3369384,3662780⟩,
  ⟨3369316,3662718⟩,
  ⟨3369249,3662656⟩,
  ⟨3369181,3662594⟩,
  ⟨3369114,3662532⟩,
  ⟨3369046,3662471⟩,
  ⟨3368979,3662409⟩,
  ⟨3368911,3662347⟩,
  ⟨3368843,3662285⟩,
  ⟨3368776,3662223⟩,
  ⟨3368708,3662161⟩,
  ⟨3368641,3662099⟩,
  ⟨3368573,3662037⟩,
  ⟨3368506,3661976⟩,
  ⟨3368438,3661914⟩,
  ⟨3368371,3661852⟩,
  ⟨3368303,3661790⟩,
  ⟨3368236,3661728⟩
]

theorem screenExample100000Block08256_08288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08256 screenExample100000Boundary08288 screenExample100000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8256 screenExample100000Rows08256_08288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08288_08320 : List CellEndpoint := [
  ⟨3368168,3661667⟩,
  ⟨3368101,3661605⟩,
  ⟨3368033,3661543⟩,
  ⟨3367966,3661481⟩,
  ⟨3367898,3661419⟩,
  ⟨3367831,3661358⟩,
  ⟨3367763,3661296⟩,
  ⟨3367696,3661234⟩,
  ⟨3367628,3661172⟩,
  ⟨3367561,3661110⟩,
  ⟨3367493,3661049⟩,
  ⟨3367426,3660987⟩,
  ⟨3367359,3660925⟩,
  ⟨3367291,3660864⟩,
  ⟨3367224,3660802⟩,
  ⟨3367156,3660740⟩,
  ⟨3367089,3660678⟩,
  ⟨3367022,3660617⟩,
  ⟨3366954,3660555⟩,
  ⟨3366887,3660493⟩,
  ⟨3366819,3660432⟩,
  ⟨3366752,3660370⟩,
  ⟨3366685,3660308⟩,
  ⟨3366617,3660247⟩,
  ⟨3366550,3660185⟩,
  ⟨3366483,3660123⟩,
  ⟨3366415,3660062⟩,
  ⟨3366348,3660000⟩,
  ⟨3366281,3659938⟩,
  ⟨3366213,3659877⟩,
  ⟨3366146,3659815⟩,
  ⟨3366079,3659754⟩
]

theorem screenExample100000Block08288_08320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08288 screenExample100000Boundary08320 screenExample100000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8288 screenExample100000Rows08288_08320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08320_08352 : List CellEndpoint := [
  ⟨3366011,3659692⟩,
  ⟨3365944,3659630⟩,
  ⟨3365877,3659569⟩,
  ⟨3365809,3659507⟩,
  ⟨3365742,3659446⟩,
  ⟨3365675,3659384⟩,
  ⟨3365608,3659322⟩,
  ⟨3365540,3659261⟩,
  ⟨3365473,3659199⟩,
  ⟨3365406,3659138⟩,
  ⟨3365339,3659076⟩,
  ⟨3365271,3659015⟩,
  ⟨3365204,3658953⟩,
  ⟨3365137,3658892⟩,
  ⟨3365070,3658830⟩,
  ⟨3365003,3658769⟩,
  ⟨3364935,3658707⟩,
  ⟨3364868,3658646⟩,
  ⟨3364801,3658584⟩,
  ⟨3364734,3658523⟩,
  ⟨3364667,3658461⟩,
  ⟨3364599,3658400⟩,
  ⟨3364532,3658338⟩,
  ⟨3364465,3658277⟩,
  ⟨3364398,3658215⟩,
  ⟨3364331,3658154⟩,
  ⟨3364264,3658093⟩,
  ⟨3364197,3658031⟩,
  ⟨3364129,3657970⟩,
  ⟨3364062,3657908⟩,
  ⟨3363995,3657847⟩,
  ⟨3363928,3657785⟩
]

theorem screenExample100000Block08320_08352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08320 screenExample100000Boundary08352 screenExample100000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8320 screenExample100000Rows08320_08352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08352_08384 : List CellEndpoint := [
  ⟨3363861,3657724⟩,
  ⟨3363794,3657663⟩,
  ⟨3363727,3657601⟩,
  ⟨3363660,3657540⟩,
  ⟨3363593,3657479⟩,
  ⟨3363526,3657417⟩,
  ⟨3363459,3657356⟩,
  ⟨3363392,3657294⟩,
  ⟨3363325,3657233⟩,
  ⟨3363258,3657172⟩,
  ⟨3363190,3657110⟩,
  ⟨3363123,3657049⟩,
  ⟨3363056,3656988⟩,
  ⟨3362989,3656926⟩,
  ⟨3362922,3656865⟩,
  ⟨3362855,3656804⟩,
  ⟨3362788,3656743⟩,
  ⟨3362721,3656681⟩,
  ⟨3362655,3656620⟩,
  ⟨3362588,3656559⟩,
  ⟨3362521,3656497⟩,
  ⟨3362454,3656436⟩,
  ⟨3362387,3656375⟩,
  ⟨3362320,3656314⟩,
  ⟨3362253,3656252⟩,
  ⟨3362186,3656191⟩,
  ⟨3362119,3656130⟩,
  ⟨3362052,3656069⟩,
  ⟨3361985,3656008⟩,
  ⟨3361918,3655946⟩,
  ⟨3361851,3655885⟩,
  ⟨3361784,3655824⟩
]

theorem screenExample100000Block08352_08384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08352 screenExample100000Boundary08384 screenExample100000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8352 screenExample100000Rows08352_08384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08384_08416 : List CellEndpoint := [
  ⟨3361718,3655763⟩,
  ⟨3361651,3655702⟩,
  ⟨3361584,3655640⟩,
  ⟨3361517,3655579⟩,
  ⟨3361450,3655518⟩,
  ⟨3361383,3655457⟩,
  ⟨3361316,3655396⟩,
  ⟨3361250,3655335⟩,
  ⟨3361183,3655273⟩,
  ⟨3361116,3655212⟩,
  ⟨3361049,3655151⟩,
  ⟨3360982,3655090⟩,
  ⟨3360916,3655029⟩,
  ⟨3360849,3654968⟩,
  ⟨3360782,3654907⟩,
  ⟨3360715,3654846⟩,
  ⟨3360648,3654784⟩,
  ⟨3360582,3654723⟩,
  ⟨3360515,3654662⟩,
  ⟨3360448,3654601⟩,
  ⟨3360381,3654540⟩,
  ⟨3360314,3654479⟩,
  ⟨3360248,3654418⟩,
  ⟨3360181,3654357⟩,
  ⟨3360114,3654296⟩,
  ⟨3360047,3654235⟩,
  ⟨3359981,3654174⟩,
  ⟨3359914,3654113⟩,
  ⟨3359847,3654052⟩,
  ⟨3359781,3653991⟩,
  ⟨3359714,3653930⟩,
  ⟨3359647,3653869⟩
]

theorem screenExample100000Block08384_08416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08384 screenExample100000Boundary08416 screenExample100000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8384 screenExample100000Rows08384_08416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08416_08448 : List CellEndpoint := [
  ⟨3359580,3653808⟩,
  ⟨3359514,3653747⟩,
  ⟨3359447,3653686⟩,
  ⟨3359380,3653625⟩,
  ⟨3359314,3653564⟩,
  ⟨3359247,3653503⟩,
  ⟨3359180,3653442⟩,
  ⟨3359114,3653381⟩,
  ⟨3359047,3653320⟩,
  ⟨3358981,3653259⟩,
  ⟨3358914,3653198⟩,
  ⟨3358847,3653137⟩,
  ⟨3358781,3653077⟩,
  ⟨3358714,3653016⟩,
  ⟨3358647,3652955⟩,
  ⟨3358581,3652894⟩,
  ⟨3358514,3652833⟩,
  ⟨3358448,3652772⟩,
  ⟨3358381,3652711⟩,
  ⟨3358315,3652650⟩,
  ⟨3358248,3652589⟩,
  ⟨3358181,3652529⟩,
  ⟨3358115,3652468⟩,
  ⟨3358048,3652407⟩,
  ⟨3357982,3652346⟩,
  ⟨3357915,3652285⟩,
  ⟨3357849,3652224⟩,
  ⟨3357782,3652164⟩,
  ⟨3357716,3652103⟩,
  ⟨3357649,3652042⟩,
  ⟨3357583,3651981⟩,
  ⟨3357516,3651920⟩
]

theorem screenExample100000Block08416_08448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08416 screenExample100000Boundary08448 screenExample100000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 8416 screenExample100000Rows08416_08448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows08192_08256 : List CellEndpoint := screenExample100000Rows08192_08224++screenExample100000Rows08224_08256
theorem screenExample100000Block08192_08256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08192 screenExample100000Boundary08256 screenExample100000Rows08192_08256 :=
  screenExample100000Block08192_08224.append screenExample100000Block08224_08256

def screenExample100000Rows08256_08320 : List CellEndpoint := screenExample100000Rows08256_08288++screenExample100000Rows08288_08320
theorem screenExample100000Block08256_08320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08256 screenExample100000Boundary08320 screenExample100000Rows08256_08320 :=
  screenExample100000Block08256_08288.append screenExample100000Block08288_08320

def screenExample100000Rows08192_08320 : List CellEndpoint := screenExample100000Rows08192_08256++screenExample100000Rows08256_08320
theorem screenExample100000Block08192_08320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08192 screenExample100000Boundary08320 screenExample100000Rows08192_08320 :=
  screenExample100000Block08192_08256.append screenExample100000Block08256_08320

def screenExample100000Rows08320_08384 : List CellEndpoint := screenExample100000Rows08320_08352++screenExample100000Rows08352_08384
theorem screenExample100000Block08320_08384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08320 screenExample100000Boundary08384 screenExample100000Rows08320_08384 :=
  screenExample100000Block08320_08352.append screenExample100000Block08352_08384

def screenExample100000Rows08384_08448 : List CellEndpoint := screenExample100000Rows08384_08416++screenExample100000Rows08416_08448
theorem screenExample100000Block08384_08448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08384 screenExample100000Boundary08448 screenExample100000Rows08384_08448 :=
  screenExample100000Block08384_08416.append screenExample100000Block08416_08448

def screenExample100000Rows08320_08448 : List CellEndpoint := screenExample100000Rows08320_08384++screenExample100000Rows08384_08448
theorem screenExample100000Block08320_08448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08320 screenExample100000Boundary08448 screenExample100000Rows08320_08448 :=
  screenExample100000Block08320_08384.append screenExample100000Block08384_08448

def screenExample100000Rows08192_08448 : List CellEndpoint := screenExample100000Rows08192_08320++screenExample100000Rows08320_08448
theorem screenExample100000Block08192_08448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary08192 screenExample100000Boundary08448 screenExample100000Rows08192_08448 :=
  screenExample100000Block08192_08320.append screenExample100000Block08320_08448

end V8.RealModel.ScreenGrid
