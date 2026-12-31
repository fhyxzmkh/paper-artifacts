import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows08704_08736 : List CellEndpoint := [
  ⟨3578287,3856773⟩,
  ⟨3578227,3856717⟩,
  ⟨3578166,3856661⟩,
  ⟨3578106,3856605⟩,
  ⟨3578045,3856548⟩,
  ⟨3577985,3856492⟩,
  ⟨3577924,3856436⟩,
  ⟨3577863,3856380⟩,
  ⟨3577803,3856324⟩,
  ⟨3577742,3856268⟩,
  ⟨3577682,3856212⟩,
  ⟨3577621,3856155⟩,
  ⟨3577561,3856099⟩,
  ⟨3577500,3856043⟩,
  ⟨3577440,3855987⟩,
  ⟨3577379,3855931⟩,
  ⟨3577319,3855875⟩,
  ⟨3577258,3855819⟩,
  ⟨3577198,3855763⟩,
  ⟨3577137,3855707⟩,
  ⟨3577077,3855651⟩,
  ⟨3577016,3855594⟩,
  ⟨3576956,3855538⟩,
  ⟨3576896,3855482⟩,
  ⟨3576835,3855426⟩,
  ⟨3576775,3855370⟩,
  ⟨3576714,3855314⟩,
  ⟨3576654,3855258⟩,
  ⟨3576593,3855202⟩,
  ⟨3576533,3855146⟩,
  ⟨3576473,3855090⟩,
  ⟨3576412,3855034⟩
]

theorem screenA230300Block08704_08736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08704 screenA230300Boundary08736 screenA230300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8704 screenA230300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08736_08768 : List CellEndpoint := [
  ⟨3576352,3854978⟩,
  ⟨3576291,3854922⟩,
  ⟨3576231,3854866⟩,
  ⟨3576171,3854810⟩,
  ⟨3576110,3854754⟩,
  ⟨3576050,3854698⟩,
  ⟨3575989,3854642⟩,
  ⟨3575929,3854586⟩,
  ⟨3575869,3854530⟩,
  ⟨3575808,3854474⟩,
  ⟨3575748,3854418⟩,
  ⟨3575688,3854362⟩,
  ⟨3575627,3854306⟩,
  ⟨3575567,3854250⟩,
  ⟨3575507,3854194⟩,
  ⟨3575446,3854139⟩,
  ⟨3575386,3854083⟩,
  ⟨3575326,3854027⟩,
  ⟨3575266,3853971⟩,
  ⟨3575205,3853915⟩,
  ⟨3575145,3853859⟩,
  ⟨3575085,3853803⟩,
  ⟨3575024,3853747⟩,
  ⟨3574964,3853691⟩,
  ⟨3574904,3853635⟩,
  ⟨3574844,3853580⟩,
  ⟨3574783,3853524⟩,
  ⟨3574723,3853468⟩,
  ⟨3574663,3853412⟩,
  ⟨3574603,3853356⟩,
  ⟨3574542,3853300⟩,
  ⟨3574482,3853244⟩
]

theorem screenA230300Block08736_08768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08736 screenA230300Boundary08768 screenA230300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8736 screenA230300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08768_08800 : List CellEndpoint := [
  ⟨3574422,3853189⟩,
  ⟨3574362,3853133⟩,
  ⟨3574302,3853077⟩,
  ⟨3574241,3853021⟩,
  ⟨3574181,3852965⟩,
  ⟨3574121,3852910⟩,
  ⟨3574061,3852854⟩,
  ⟨3574001,3852798⟩,
  ⟨3573940,3852742⟩,
  ⟨3573880,3852686⟩,
  ⟨3573820,3852631⟩,
  ⟨3573760,3852575⟩,
  ⟨3573700,3852519⟩,
  ⟨3573640,3852463⟩,
  ⟨3573579,3852408⟩,
  ⟨3573519,3852352⟩,
  ⟨3573459,3852296⟩,
  ⟨3573399,3852240⟩,
  ⟨3573339,3852185⟩,
  ⟨3573279,3852129⟩,
  ⟨3573219,3852073⟩,
  ⟨3573159,3852017⟩,
  ⟨3573099,3851962⟩,
  ⟨3573038,3851906⟩,
  ⟨3572978,3851850⟩,
  ⟨3572918,3851795⟩,
  ⟨3572858,3851739⟩,
  ⟨3572798,3851683⟩,
  ⟨3572738,3851628⟩,
  ⟨3572678,3851572⟩,
  ⟨3572618,3851516⟩,
  ⟨3572558,3851461⟩
]

theorem screenA230300Block08768_08800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08768 screenA230300Boundary08800 screenA230300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8768 screenA230300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08800_08832 : List CellEndpoint := [
  ⟨3572498,3851405⟩,
  ⟨3572438,3851349⟩,
  ⟨3572378,3851294⟩,
  ⟨3572318,3851238⟩,
  ⟨3572258,3851182⟩,
  ⟨3572198,3851127⟩,
  ⟨3572138,3851071⟩,
  ⟨3572078,3851016⟩,
  ⟨3572018,3850960⟩,
  ⟨3571958,3850904⟩,
  ⟨3571898,3850849⟩,
  ⟨3571838,3850793⟩,
  ⟨3571778,3850738⟩,
  ⟨3571718,3850682⟩,
  ⟨3571658,3850627⟩,
  ⟨3571598,3850571⟩,
  ⟨3571538,3850515⟩,
  ⟨3571478,3850460⟩,
  ⟨3571418,3850404⟩,
  ⟨3571358,3850349⟩,
  ⟨3571298,3850293⟩,
  ⟨3571238,3850238⟩,
  ⟨3571178,3850182⟩,
  ⟨3571119,3850127⟩,
  ⟨3571059,3850071⟩,
  ⟨3570999,3850016⟩,
  ⟨3570939,3849960⟩,
  ⟨3570879,3849905⟩,
  ⟨3570819,3849849⟩,
  ⟨3570759,3849794⟩,
  ⟨3570699,3849738⟩,
  ⟨3570639,3849683⟩
]

theorem screenA230300Block08800_08832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08800 screenA230300Boundary08832 screenA230300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8800 screenA230300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08832_08864 : List CellEndpoint := [
  ⟨3570580,3849627⟩,
  ⟨3570520,3849572⟩,
  ⟨3570460,3849516⟩,
  ⟨3570400,3849461⟩,
  ⟨3570340,3849405⟩,
  ⟨3570280,3849350⟩,
  ⟨3570221,3849294⟩,
  ⟨3570161,3849239⟩,
  ⟨3570101,3849184⟩,
  ⟨3570041,3849128⟩,
  ⟨3569981,3849073⟩,
  ⟨3569922,3849017⟩,
  ⟨3569862,3848962⟩,
  ⟨3569802,3848907⟩,
  ⟨3569742,3848851⟩,
  ⟨3569682,3848796⟩,
  ⟨3569623,3848740⟩,
  ⟨3569563,3848685⟩,
  ⟨3569503,3848630⟩,
  ⟨3569443,3848574⟩,
  ⟨3569384,3848519⟩,
  ⟨3569324,3848464⟩,
  ⟨3569264,3848408⟩,
  ⟨3569204,3848353⟩,
  ⟨3569145,3848298⟩,
  ⟨3569085,3848242⟩,
  ⟨3569025,3848187⟩,
  ⟨3568966,3848132⟩,
  ⟨3568906,3848076⟩,
  ⟨3568846,3848021⟩,
  ⟨3568787,3847966⟩,
  ⟨3568727,3847910⟩
]

theorem screenA230300Block08832_08864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08832 screenA230300Boundary08864 screenA230300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8832 screenA230300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08864_08896 : List CellEndpoint := [
  ⟨3568667,3847855⟩,
  ⟨3568607,3847800⟩,
  ⟨3568548,3847744⟩,
  ⟨3568488,3847689⟩,
  ⟨3568428,3847634⟩,
  ⟨3568369,3847579⟩,
  ⟨3568309,3847523⟩,
  ⟨3568250,3847468⟩,
  ⟨3568190,3847413⟩,
  ⟨3568130,3847358⟩,
  ⟨3568071,3847302⟩,
  ⟨3568011,3847247⟩,
  ⟨3567951,3847192⟩,
  ⟨3567892,3847137⟩,
  ⟨3567832,3847081⟩,
  ⟨3567773,3847026⟩,
  ⟨3567713,3846971⟩,
  ⟨3567653,3846916⟩,
  ⟨3567594,3846861⟩,
  ⟨3567534,3846805⟩,
  ⟨3567475,3846750⟩,
  ⟨3567415,3846695⟩,
  ⟨3567356,3846640⟩,
  ⟨3567296,3846585⟩,
  ⟨3567237,3846530⟩,
  ⟨3567177,3846474⟩,
  ⟨3567117,3846419⟩,
  ⟨3567058,3846364⟩,
  ⟨3566998,3846309⟩,
  ⟨3566939,3846254⟩,
  ⟨3566879,3846199⟩,
  ⟨3566820,3846144⟩
]

theorem screenA230300Block08864_08896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08864 screenA230300Boundary08896 screenA230300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8864 screenA230300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08896_08928 : List CellEndpoint := [
  ⟨3566760,3846089⟩,
  ⟨3566701,3846033⟩,
  ⟨3566641,3845978⟩,
  ⟨3566582,3845923⟩,
  ⟨3566522,3845868⟩,
  ⟨3566463,3845813⟩,
  ⟨3566403,3845758⟩,
  ⟨3566344,3845703⟩,
  ⟨3566285,3845648⟩,
  ⟨3566225,3845593⟩,
  ⟨3566166,3845538⟩,
  ⟨3566106,3845483⟩,
  ⟨3566047,3845428⟩,
  ⟨3565987,3845372⟩,
  ⟨3565928,3845317⟩,
  ⟨3565869,3845262⟩,
  ⟨3565809,3845207⟩,
  ⟨3565750,3845152⟩,
  ⟨3565690,3845097⟩,
  ⟨3565631,3845042⟩,
  ⟨3565572,3844987⟩,
  ⟨3565512,3844932⟩,
  ⟨3565453,3844877⟩,
  ⟨3565393,3844822⟩,
  ⟨3565334,3844767⟩,
  ⟨3565275,3844712⟩,
  ⟨3565215,3844657⟩,
  ⟨3565156,3844602⟩,
  ⟨3565097,3844547⟩,
  ⟨3565037,3844492⟩,
  ⟨3564978,3844438⟩,
  ⟨3564919,3844383⟩
]

theorem screenA230300Block08896_08928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08896 screenA230300Boundary08928 screenA230300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8896 screenA230300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08928_08960 : List CellEndpoint := [
  ⟨3564859,3844328⟩,
  ⟨3564800,3844273⟩,
  ⟨3564741,3844218⟩,
  ⟨3564681,3844163⟩,
  ⟨3564622,3844108⟩,
  ⟨3564563,3844053⟩,
  ⟨3564503,3843998⟩,
  ⟨3564444,3843943⟩,
  ⟨3564385,3843888⟩,
  ⟨3564326,3843833⟩,
  ⟨3564266,3843778⟩,
  ⟨3564207,3843724⟩,
  ⟨3564148,3843669⟩,
  ⟨3564089,3843614⟩,
  ⟨3564029,3843559⟩,
  ⟨3563970,3843504⟩,
  ⟨3563911,3843449⟩,
  ⟨3563852,3843394⟩,
  ⟨3563792,3843340⟩,
  ⟨3563733,3843285⟩,
  ⟨3563674,3843230⟩,
  ⟨3563615,3843175⟩,
  ⟨3563556,3843120⟩,
  ⟨3563496,3843065⟩,
  ⟨3563437,3843011⟩,
  ⟨3563378,3842956⟩,
  ⟨3563319,3842901⟩,
  ⟨3563260,3842846⟩,
  ⟨3563200,3842791⟩,
  ⟨3563141,3842737⟩,
  ⟨3563082,3842682⟩,
  ⟨3563023,3842627⟩
]

theorem screenA230300Block08928_08960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08928 screenA230300Boundary08960 screenA230300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8928 screenA230300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08960_08992 : List CellEndpoint := [
  ⟨3562964,3842572⟩,
  ⟨3562905,3842518⟩,
  ⟨3562845,3842463⟩,
  ⟨3562786,3842408⟩,
  ⟨3562727,3842353⟩,
  ⟨3562668,3842299⟩,
  ⟨3562609,3842244⟩,
  ⟨3562550,3842189⟩,
  ⟨3562491,3842134⟩,
  ⟨3562432,3842080⟩,
  ⟨3562373,3842025⟩,
  ⟨3562313,3841970⟩,
  ⟨3562254,3841916⟩,
  ⟨3562195,3841861⟩,
  ⟨3562136,3841806⟩,
  ⟨3562077,3841751⟩,
  ⟨3562018,3841697⟩,
  ⟨3561959,3841642⟩,
  ⟨3561900,3841587⟩,
  ⟨3561841,3841533⟩,
  ⟨3561782,3841478⟩,
  ⟨3561723,3841423⟩,
  ⟨3561664,3841369⟩,
  ⟨3561605,3841314⟩,
  ⟨3561546,3841259⟩,
  ⟨3561487,3841205⟩,
  ⟨3561428,3841150⟩,
  ⟨3561369,3841096⟩,
  ⟨3561310,3841041⟩,
  ⟨3561251,3840986⟩,
  ⟨3561192,3840932⟩,
  ⟨3561133,3840877⟩
]

theorem screenA230300Block08960_08992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08960 screenA230300Boundary08992 screenA230300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8960 screenA230300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08992_09024 : List CellEndpoint := [
  ⟨3561074,3840823⟩,
  ⟨3561015,3840768⟩,
  ⟨3560956,3840713⟩,
  ⟨3560897,3840659⟩,
  ⟨3560838,3840604⟩,
  ⟨3560779,3840550⟩,
  ⟨3560720,3840495⟩,
  ⟨3560661,3840441⟩,
  ⟨3560602,3840386⟩,
  ⟨3560543,3840331⟩,
  ⟨3560484,3840277⟩,
  ⟨3560425,3840222⟩,
  ⟨3560366,3840168⟩,
  ⟨3560308,3840113⟩,
  ⟨3560249,3840059⟩,
  ⟨3560190,3840004⟩,
  ⟨3560131,3839950⟩,
  ⟨3560072,3839895⟩,
  ⟨3560013,3839841⟩,
  ⟨3559954,3839786⟩,
  ⟨3559895,3839732⟩,
  ⟨3559837,3839677⟩,
  ⟨3559778,3839623⟩,
  ⟨3559719,3839568⟩,
  ⟨3559660,3839514⟩,
  ⟨3559601,3839459⟩,
  ⟨3559542,3839405⟩,
  ⟨3559483,3839350⟩,
  ⟨3559425,3839296⟩,
  ⟨3559366,3839242⟩,
  ⟨3559307,3839187⟩,
  ⟨3559248,3839133⟩
]

theorem screenA230300Block08992_09024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08992 screenA230300Boundary09024 screenA230300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8992 screenA230300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09024_09056 : List CellEndpoint := [
  ⟨3559189,3839078⟩,
  ⟨3559131,3839024⟩,
  ⟨3559072,3838969⟩,
  ⟨3559013,3838915⟩,
  ⟨3558954,3838861⟩,
  ⟨3558895,3838806⟩,
  ⟨3558837,3838752⟩,
  ⟨3558778,3838697⟩,
  ⟨3558719,3838643⟩,
  ⟨3558660,3838589⟩,
  ⟨3558602,3838534⟩,
  ⟨3558543,3838480⟩,
  ⟨3558484,3838426⟩,
  ⟨3558425,3838371⟩,
  ⟨3558367,3838317⟩,
  ⟨3558308,3838263⟩,
  ⟨3558249,3838208⟩,
  ⟨3558191,3838154⟩,
  ⟨3558132,3838100⟩,
  ⟨3558073,3838045⟩,
  ⟨3558014,3837991⟩,
  ⟨3557956,3837937⟩,
  ⟨3557897,3837882⟩,
  ⟨3557838,3837828⟩,
  ⟨3557780,3837774⟩,
  ⟨3557721,3837719⟩,
  ⟨3557662,3837665⟩,
  ⟨3557604,3837611⟩,
  ⟨3557545,3837557⟩,
  ⟨3557486,3837502⟩,
  ⟨3557428,3837448⟩,
  ⟨3557369,3837394⟩
]

theorem screenA230300Block09024_09056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09024 screenA230300Boundary09056 screenA230300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9024 screenA230300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09056_09088 : List CellEndpoint := [
  ⟨3557311,3837340⟩,
  ⟨3557252,3837285⟩,
  ⟨3557193,3837231⟩,
  ⟨3557135,3837177⟩,
  ⟨3557076,3837123⟩,
  ⟨3557017,3837068⟩,
  ⟨3556959,3837014⟩,
  ⟨3556900,3836960⟩,
  ⟨3556842,3836906⟩,
  ⟨3556783,3836851⟩,
  ⟨3556724,3836797⟩,
  ⟨3556666,3836743⟩,
  ⟨3556607,3836689⟩,
  ⟨3556549,3836635⟩,
  ⟨3556490,3836581⟩,
  ⟨3556432,3836526⟩,
  ⟨3556373,3836472⟩,
  ⟨3556315,3836418⟩,
  ⟨3556256,3836364⟩,
  ⟨3556198,3836310⟩,
  ⟨3556139,3836256⟩,
  ⟨3556080,3836201⟩,
  ⟨3556022,3836147⟩,
  ⟨3555963,3836093⟩,
  ⟨3555905,3836039⟩,
  ⟨3555846,3835985⟩,
  ⟨3555788,3835931⟩,
  ⟨3555729,3835877⟩,
  ⟨3555671,3835823⟩,
  ⟨3555612,3835768⟩,
  ⟨3555554,3835714⟩,
  ⟨3555496,3835660⟩
]

theorem screenA230300Block09056_09088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09056 screenA230300Boundary09088 screenA230300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9056 screenA230300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09088_09120 : List CellEndpoint := [
  ⟨3555437,3835606⟩,
  ⟨3555379,3835552⟩,
  ⟨3555320,3835498⟩,
  ⟨3555262,3835444⟩,
  ⟨3555203,3835390⟩,
  ⟨3555145,3835336⟩,
  ⟨3555086,3835282⟩,
  ⟨3555028,3835228⟩,
  ⟨3554970,3835174⟩,
  ⟨3554911,3835120⟩,
  ⟨3554853,3835066⟩,
  ⟨3554794,3835012⟩,
  ⟨3554736,3834958⟩,
  ⟨3554678,3834904⟩,
  ⟨3554619,3834850⟩,
  ⟨3554561,3834796⟩,
  ⟨3554502,3834742⟩,
  ⟨3554444,3834688⟩,
  ⟨3554386,3834634⟩,
  ⟨3554327,3834580⟩,
  ⟨3554269,3834526⟩,
  ⟨3554211,3834472⟩,
  ⟨3554152,3834418⟩,
  ⟨3554094,3834364⟩,
  ⟨3554036,3834310⟩,
  ⟨3553977,3834256⟩,
  ⟨3553919,3834202⟩,
  ⟨3553861,3834148⟩,
  ⟨3553802,3834094⟩,
  ⟨3553744,3834040⟩,
  ⟨3553686,3833986⟩,
  ⟨3553627,3833932⟩
]

theorem screenA230300Block09088_09120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09088 screenA230300Boundary09120 screenA230300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9088 screenA230300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09120_09152 : List CellEndpoint := [
  ⟨3553569,3833878⟩,
  ⟨3553511,3833824⟩,
  ⟨3553452,3833770⟩,
  ⟨3553394,3833716⟩,
  ⟨3553336,3833663⟩,
  ⟨3553278,3833609⟩,
  ⟨3553219,3833555⟩,
  ⟨3553161,3833501⟩,
  ⟨3553103,3833447⟩,
  ⟨3553045,3833393⟩,
  ⟨3552986,3833339⟩,
  ⟨3552928,3833285⟩,
  ⟨3552870,3833232⟩,
  ⟨3552812,3833178⟩,
  ⟨3552753,3833124⟩,
  ⟨3552695,3833070⟩,
  ⟨3552637,3833016⟩,
  ⟨3552579,3832962⟩,
  ⟨3552521,3832909⟩,
  ⟨3552462,3832855⟩,
  ⟨3552404,3832801⟩,
  ⟨3552346,3832747⟩,
  ⟨3552288,3832693⟩,
  ⟨3552230,3832640⟩,
  ⟨3552172,3832586⟩,
  ⟨3552113,3832532⟩,
  ⟨3552055,3832478⟩,
  ⟨3551997,3832424⟩,
  ⟨3551939,3832371⟩,
  ⟨3551881,3832317⟩,
  ⟨3551823,3832263⟩,
  ⟨3551765,3832209⟩
]

theorem screenA230300Block09120_09152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09120 screenA230300Boundary09152 screenA230300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9120 screenA230300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09152_09184 : List CellEndpoint := [
  ⟨3551706,3832156⟩,
  ⟨3551648,3832102⟩,
  ⟨3551590,3832048⟩,
  ⟨3551532,3831994⟩,
  ⟨3551474,3831941⟩,
  ⟨3551416,3831887⟩,
  ⟨3551358,3831833⟩,
  ⟨3551300,3831779⟩,
  ⟨3551242,3831726⟩,
  ⟨3551184,3831672⟩,
  ⟨3551126,3831618⟩,
  ⟨3551067,3831565⟩,
  ⟨3551009,3831511⟩,
  ⟨3550951,3831457⟩,
  ⟨3550893,3831404⟩,
  ⟨3550835,3831350⟩,
  ⟨3550777,3831296⟩,
  ⟨3550719,3831243⟩,
  ⟨3550661,3831189⟩,
  ⟨3550603,3831135⟩,
  ⟨3550545,3831082⟩,
  ⟨3550487,3831028⟩,
  ⟨3550429,3830974⟩,
  ⟨3550371,3830921⟩,
  ⟨3550313,3830867⟩,
  ⟨3550255,3830814⟩,
  ⟨3550197,3830760⟩,
  ⟨3550139,3830706⟩,
  ⟨3550081,3830653⟩,
  ⟨3550023,3830599⟩,
  ⟨3549965,3830545⟩,
  ⟨3549907,3830492⟩
]

theorem screenA230300Block09152_09184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09152 screenA230300Boundary09184 screenA230300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9152 screenA230300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows09184_09216 : List CellEndpoint := [
  ⟨3549849,3830438⟩,
  ⟨3549791,3830385⟩,
  ⟨3549733,3830331⟩,
  ⟨3549675,3830278⟩,
  ⟨3549617,3830224⟩,
  ⟨3549559,3830170⟩,
  ⟨3549501,3830117⟩,
  ⟨3549444,3830063⟩,
  ⟨3549386,3830010⟩,
  ⟨3549328,3829956⟩,
  ⟨3549270,3829903⟩,
  ⟨3549212,3829849⟩,
  ⟨3549154,3829796⟩,
  ⟨3549096,3829742⟩,
  ⟨3549038,3829689⟩,
  ⟨3548980,3829635⟩,
  ⟨3548922,3829582⟩,
  ⟨3548865,3829528⟩,
  ⟨3548807,3829475⟩,
  ⟨3548749,3829421⟩,
  ⟨3548691,3829368⟩,
  ⟨3548633,3829314⟩,
  ⟨3548575,3829261⟩,
  ⟨3548518,3829207⟩,
  ⟨3548460,3829154⟩,
  ⟨3548402,3829100⟩,
  ⟨3548344,3829047⟩,
  ⟨3548286,3828993⟩,
  ⟨3548228,3828940⟩,
  ⟨3548171,3828887⟩,
  ⟨3548113,3828833⟩,
  ⟨3548055,3828780⟩
]

theorem screenA230300Block09184_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09184 screenA230300Boundary09216 screenA230300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 9184 screenA230300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08704_08768 : List CellEndpoint := screenA230300Rows08704_08736++screenA230300Rows08736_08768
theorem screenA230300Block08704_08768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08704 screenA230300Boundary08768 screenA230300Rows08704_08768 :=
  screenA230300Block08704_08736.append screenA230300Block08736_08768

def screenA230300Rows08768_08832 : List CellEndpoint := screenA230300Rows08768_08800++screenA230300Rows08800_08832
theorem screenA230300Block08768_08832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08768 screenA230300Boundary08832 screenA230300Rows08768_08832 :=
  screenA230300Block08768_08800.append screenA230300Block08800_08832

def screenA230300Rows08704_08832 : List CellEndpoint := screenA230300Rows08704_08768++screenA230300Rows08768_08832
theorem screenA230300Block08704_08832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08704 screenA230300Boundary08832 screenA230300Rows08704_08832 :=
  screenA230300Block08704_08768.append screenA230300Block08768_08832

def screenA230300Rows08832_08896 : List CellEndpoint := screenA230300Rows08832_08864++screenA230300Rows08864_08896
theorem screenA230300Block08832_08896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08832 screenA230300Boundary08896 screenA230300Rows08832_08896 :=
  screenA230300Block08832_08864.append screenA230300Block08864_08896

def screenA230300Rows08896_08960 : List CellEndpoint := screenA230300Rows08896_08928++screenA230300Rows08928_08960
theorem screenA230300Block08896_08960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08896 screenA230300Boundary08960 screenA230300Rows08896_08960 :=
  screenA230300Block08896_08928.append screenA230300Block08928_08960

def screenA230300Rows08832_08960 : List CellEndpoint := screenA230300Rows08832_08896++screenA230300Rows08896_08960
theorem screenA230300Block08832_08960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08832 screenA230300Boundary08960 screenA230300Rows08832_08960 :=
  screenA230300Block08832_08896.append screenA230300Block08896_08960

def screenA230300Rows08704_08960 : List CellEndpoint := screenA230300Rows08704_08832++screenA230300Rows08832_08960
theorem screenA230300Block08704_08960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08704 screenA230300Boundary08960 screenA230300Rows08704_08960 :=
  screenA230300Block08704_08832.append screenA230300Block08832_08960

def screenA230300Rows08960_09024 : List CellEndpoint := screenA230300Rows08960_08992++screenA230300Rows08992_09024
theorem screenA230300Block08960_09024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08960 screenA230300Boundary09024 screenA230300Rows08960_09024 :=
  screenA230300Block08960_08992.append screenA230300Block08992_09024

def screenA230300Rows09024_09088 : List CellEndpoint := screenA230300Rows09024_09056++screenA230300Rows09056_09088
theorem screenA230300Block09024_09088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09024 screenA230300Boundary09088 screenA230300Rows09024_09088 :=
  screenA230300Block09024_09056.append screenA230300Block09056_09088

def screenA230300Rows08960_09088 : List CellEndpoint := screenA230300Rows08960_09024++screenA230300Rows09024_09088
theorem screenA230300Block08960_09088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08960 screenA230300Boundary09088 screenA230300Rows08960_09088 :=
  screenA230300Block08960_09024.append screenA230300Block09024_09088

def screenA230300Rows09088_09152 : List CellEndpoint := screenA230300Rows09088_09120++screenA230300Rows09120_09152
theorem screenA230300Block09088_09152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09088 screenA230300Boundary09152 screenA230300Rows09088_09152 :=
  screenA230300Block09088_09120.append screenA230300Block09120_09152

def screenA230300Rows09152_09216 : List CellEndpoint := screenA230300Rows09152_09184++screenA230300Rows09184_09216
theorem screenA230300Block09152_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09152 screenA230300Boundary09216 screenA230300Rows09152_09216 :=
  screenA230300Block09152_09184.append screenA230300Block09184_09216

def screenA230300Rows09088_09216 : List CellEndpoint := screenA230300Rows09088_09152++screenA230300Rows09152_09216
theorem screenA230300Block09088_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09088 screenA230300Boundary09216 screenA230300Rows09088_09216 :=
  screenA230300Block09088_09152.append screenA230300Block09152_09216

def screenA230300Rows08960_09216 : List CellEndpoint := screenA230300Rows08960_09088++screenA230300Rows09088_09216
theorem screenA230300Block08960_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08960 screenA230300Boundary09216 screenA230300Rows08960_09216 :=
  screenA230300Block08960_09088.append screenA230300Block09088_09216

def screenA230300Rows08704_09216 : List CellEndpoint := screenA230300Rows08704_08960++screenA230300Rows08960_09216
theorem screenA230300Block08704_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08704 screenA230300Boundary09216 screenA230300Rows08704_09216 :=
  screenA230300Block08704_08960.append screenA230300Block08960_09216

end V8.RealModel.ScreenGrid
