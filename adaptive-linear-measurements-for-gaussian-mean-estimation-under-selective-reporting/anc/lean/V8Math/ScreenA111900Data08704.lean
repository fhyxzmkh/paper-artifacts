import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows08704_08736 : List CellEndpoint := [
  ⟨3372875,3665974⟩,
  ⟨3372811,3665916⟩,
  ⟨3372747,3665857⟩,
  ⟨3372683,3665798⟩,
  ⟨3372618,3665739⟩,
  ⟨3372554,3665681⟩,
  ⟨3372490,3665622⟩,
  ⟨3372426,3665563⟩,
  ⟨3372362,3665504⟩,
  ⟨3372298,3665446⟩,
  ⟨3372234,3665387⟩,
  ⟨3372170,3665328⟩,
  ⟨3372105,3665269⟩,
  ⟨3372041,3665211⟩,
  ⟨3371977,3665152⟩,
  ⟨3371913,3665093⟩,
  ⟨3371849,3665034⟩,
  ⟨3371785,3664976⟩,
  ⟨3371721,3664917⟩,
  ⟨3371657,3664858⟩,
  ⟨3371593,3664800⟩,
  ⟨3371529,3664741⟩,
  ⟨3371465,3664682⟩,
  ⟨3371401,3664624⟩,
  ⟨3371337,3664565⟩,
  ⟨3371273,3664506⟩,
  ⟨3371209,3664448⟩,
  ⟨3371145,3664389⟩,
  ⟨3371081,3664331⟩,
  ⟨3371017,3664272⟩,
  ⟨3370953,3664213⟩,
  ⟨3370889,3664155⟩
]

theorem screenA111900Block08704_08736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08704 screenA111900Boundary08736 screenA111900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8704 screenA111900Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08736_08768 : List CellEndpoint := [
  ⟨3370825,3664096⟩,
  ⟨3370761,3664037⟩,
  ⟨3370697,3663979⟩,
  ⟨3370633,3663920⟩,
  ⟨3370569,3663862⟩,
  ⟨3370505,3663803⟩,
  ⟨3370441,3663745⟩,
  ⟨3370377,3663686⟩,
  ⟨3370313,3663627⟩,
  ⟨3370249,3663569⟩,
  ⟨3370185,3663510⟩,
  ⟨3370121,3663452⟩,
  ⟨3370057,3663393⟩,
  ⟨3369993,3663335⟩,
  ⟨3369929,3663276⟩,
  ⟨3369866,3663218⟩,
  ⟨3369802,3663159⟩,
  ⟨3369738,3663101⟩,
  ⟨3369674,3663042⟩,
  ⟨3369610,3662984⟩,
  ⟨3369546,3662925⟩,
  ⟨3369482,3662867⟩,
  ⟨3369418,3662808⟩,
  ⟨3369355,3662750⟩,
  ⟨3369291,3662691⟩,
  ⟨3369227,3662633⟩,
  ⟨3369163,3662574⟩,
  ⟨3369099,3662516⟩,
  ⟨3369035,3662457⟩,
  ⟨3368972,3662399⟩,
  ⟨3368908,3662341⟩,
  ⟨3368844,3662282⟩
]

theorem screenA111900Block08736_08768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08736 screenA111900Boundary08768 screenA111900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8736 screenA111900Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08768_08800 : List CellEndpoint := [
  ⟨3368780,3662224⟩,
  ⟨3368716,3662165⟩,
  ⟨3368653,3662107⟩,
  ⟨3368589,3662048⟩,
  ⟨3368525,3661990⟩,
  ⟨3368461,3661932⟩,
  ⟨3368398,3661873⟩,
  ⟨3368334,3661815⟩,
  ⟨3368270,3661757⟩,
  ⟨3368206,3661698⟩,
  ⟨3368143,3661640⟩,
  ⟨3368079,3661581⟩,
  ⟨3368015,3661523⟩,
  ⟨3367952,3661465⟩,
  ⟨3367888,3661406⟩,
  ⟨3367824,3661348⟩,
  ⟨3367760,3661290⟩,
  ⟨3367697,3661231⟩,
  ⟨3367633,3661173⟩,
  ⟨3367569,3661115⟩,
  ⟨3367506,3661056⟩,
  ⟨3367442,3660998⟩,
  ⟨3367378,3660940⟩,
  ⟨3367315,3660882⟩,
  ⟨3367251,3660823⟩,
  ⟨3367187,3660765⟩,
  ⟨3367124,3660707⟩,
  ⟨3367060,3660649⟩,
  ⟨3366996,3660590⟩,
  ⟨3366933,3660532⟩,
  ⟨3366869,3660474⟩,
  ⟨3366806,3660416⟩
]

theorem screenA111900Block08768_08800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08768 screenA111900Boundary08800 screenA111900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8768 screenA111900Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08800_08832 : List CellEndpoint := [
  ⟨3366742,3660357⟩,
  ⟨3366678,3660299⟩,
  ⟨3366615,3660241⟩,
  ⟨3366551,3660183⟩,
  ⟨3366488,3660124⟩,
  ⟨3366424,3660066⟩,
  ⟨3366360,3660008⟩,
  ⟨3366297,3659950⟩,
  ⟨3366233,3659892⟩,
  ⟨3366170,3659833⟩,
  ⟨3366106,3659775⟩,
  ⟨3366043,3659717⟩,
  ⟨3365979,3659659⟩,
  ⟨3365915,3659601⟩,
  ⟨3365852,3659543⟩,
  ⟨3365788,3659484⟩,
  ⟨3365725,3659426⟩,
  ⟨3365661,3659368⟩,
  ⟨3365598,3659310⟩,
  ⟨3365534,3659252⟩,
  ⟨3365471,3659194⟩,
  ⟨3365407,3659136⟩,
  ⟨3365344,3659078⟩,
  ⟨3365280,3659019⟩,
  ⟨3365217,3658961⟩,
  ⟨3365153,3658903⟩,
  ⟨3365090,3658845⟩,
  ⟨3365026,3658787⟩,
  ⟨3364963,3658729⟩,
  ⟨3364900,3658671⟩,
  ⟨3364836,3658613⟩,
  ⟨3364773,3658555⟩
]

theorem screenA111900Block08800_08832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08800 screenA111900Boundary08832 screenA111900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8800 screenA111900Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08832_08864 : List CellEndpoint := [
  ⟨3364709,3658497⟩,
  ⟨3364646,3658439⟩,
  ⟨3364582,3658381⟩,
  ⟨3364519,3658323⟩,
  ⟨3364456,3658265⟩,
  ⟨3364392,3658207⟩,
  ⟨3364329,3658149⟩,
  ⟨3364265,3658091⟩,
  ⟨3364202,3658033⟩,
  ⟨3364139,3657975⟩,
  ⟨3364075,3657917⟩,
  ⟨3364012,3657859⟩,
  ⟨3363949,3657801⟩,
  ⟨3363885,3657743⟩,
  ⟨3363822,3657685⟩,
  ⟨3363759,3657627⟩,
  ⟨3363695,3657569⟩,
  ⟨3363632,3657511⟩,
  ⟨3363569,3657453⟩,
  ⟨3363505,3657395⟩,
  ⟨3363442,3657337⟩,
  ⟨3363379,3657279⟩,
  ⟨3363315,3657221⟩,
  ⟨3363252,3657163⟩,
  ⟨3363189,3657105⟩,
  ⟨3363125,3657047⟩,
  ⟨3363062,3656990⟩,
  ⟨3362999,3656932⟩,
  ⟨3362936,3656874⟩,
  ⟨3362872,3656816⟩,
  ⟨3362809,3656758⟩,
  ⟨3362746,3656700⟩
]

theorem screenA111900Block08832_08864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08832 screenA111900Boundary08864 screenA111900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8832 screenA111900Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08864_08896 : List CellEndpoint := [
  ⟨3362683,3656642⟩,
  ⟨3362619,3656584⟩,
  ⟨3362556,3656527⟩,
  ⟨3362493,3656469⟩,
  ⟨3362430,3656411⟩,
  ⟨3362367,3656353⟩,
  ⟨3362303,3656295⟩,
  ⟨3362240,3656237⟩,
  ⟨3362177,3656180⟩,
  ⟨3362114,3656122⟩,
  ⟨3362051,3656064⟩,
  ⟨3361987,3656006⟩,
  ⟨3361924,3655948⟩,
  ⟨3361861,3655891⟩,
  ⟨3361798,3655833⟩,
  ⟨3361735,3655775⟩,
  ⟨3361672,3655717⟩,
  ⟨3361608,3655659⟩,
  ⟨3361545,3655602⟩,
  ⟨3361482,3655544⟩,
  ⟨3361419,3655486⟩,
  ⟨3361356,3655428⟩,
  ⟨3361293,3655371⟩,
  ⟨3361230,3655313⟩,
  ⟨3361167,3655255⟩,
  ⟨3361104,3655197⟩,
  ⟨3361040,3655140⟩,
  ⟨3360977,3655082⟩,
  ⟨3360914,3655024⟩,
  ⟨3360851,3654967⟩,
  ⟨3360788,3654909⟩,
  ⟨3360725,3654851⟩
]

theorem screenA111900Block08864_08896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08864 screenA111900Boundary08896 screenA111900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8864 screenA111900Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08896_08928 : List CellEndpoint := [
  ⟨3360662,3654794⟩,
  ⟨3360599,3654736⟩,
  ⟨3360536,3654678⟩,
  ⟨3360473,3654621⟩,
  ⟨3360410,3654563⟩,
  ⟨3360347,3654505⟩,
  ⟨3360284,3654448⟩,
  ⟨3360221,3654390⟩,
  ⟨3360158,3654332⟩,
  ⟨3360095,3654275⟩,
  ⟨3360032,3654217⟩,
  ⟨3359969,3654159⟩,
  ⟨3359906,3654102⟩,
  ⟨3359843,3654044⟩,
  ⟨3359780,3653987⟩,
  ⟨3359717,3653929⟩,
  ⟨3359654,3653871⟩,
  ⟨3359591,3653814⟩,
  ⟨3359528,3653756⟩,
  ⟨3359465,3653699⟩,
  ⟨3359402,3653641⟩,
  ⟨3359339,3653584⟩,
  ⟨3359276,3653526⟩,
  ⟨3359213,3653468⟩,
  ⟨3359150,3653411⟩,
  ⟨3359087,3653353⟩,
  ⟨3359024,3653296⟩,
  ⟨3358961,3653238⟩,
  ⟨3358898,3653181⟩,
  ⟨3358835,3653123⟩,
  ⟨3358773,3653066⟩,
  ⟨3358710,3653008⟩
]

theorem screenA111900Block08896_08928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08896 screenA111900Boundary08928 screenA111900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8896 screenA111900Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08928_08960 : List CellEndpoint := [
  ⟨3358647,3652951⟩,
  ⟨3358584,3652893⟩,
  ⟨3358521,3652836⟩,
  ⟨3358458,3652778⟩,
  ⟨3358395,3652721⟩,
  ⟨3358332,3652663⟩,
  ⟨3358270,3652606⟩,
  ⟨3358207,3652548⟩,
  ⟨3358144,3652491⟩,
  ⟨3358081,3652433⟩,
  ⟨3358018,3652376⟩,
  ⟨3357955,3652319⟩,
  ⟨3357893,3652261⟩,
  ⟨3357830,3652204⟩,
  ⟨3357767,3652146⟩,
  ⟨3357704,3652089⟩,
  ⟨3357641,3652031⟩,
  ⟨3357579,3651974⟩,
  ⟨3357516,3651917⟩,
  ⟨3357453,3651859⟩,
  ⟨3357390,3651802⟩,
  ⟨3357327,3651744⟩,
  ⟨3357265,3651687⟩,
  ⟨3357202,3651630⟩,
  ⟨3357139,3651572⟩,
  ⟨3357077,3651515⟩,
  ⟨3357014,3651458⟩,
  ⟨3356951,3651400⟩,
  ⟨3356888,3651343⟩,
  ⟨3356826,3651286⟩,
  ⟨3356763,3651228⟩,
  ⟨3356700,3651171⟩
]

theorem screenA111900Block08928_08960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08928 screenA111900Boundary08960 screenA111900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8928 screenA111900Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08960_08992 : List CellEndpoint := [
  ⟨3356637,3651114⟩,
  ⟨3356575,3651056⟩,
  ⟨3356512,3650999⟩,
  ⟨3356449,3650942⟩,
  ⟨3356387,3650884⟩,
  ⟨3356324,3650827⟩,
  ⟨3356261,3650770⟩,
  ⟨3356199,3650712⟩,
  ⟨3356136,3650655⟩,
  ⟨3356073,3650598⟩,
  ⟨3356011,3650541⟩,
  ⟨3355948,3650483⟩,
  ⟨3355886,3650426⟩,
  ⟨3355823,3650369⟩,
  ⟨3355760,3650312⟩,
  ⟨3355698,3650254⟩,
  ⟨3355635,3650197⟩,
  ⟨3355572,3650140⟩,
  ⟨3355510,3650083⟩,
  ⟨3355447,3650025⟩,
  ⟨3355385,3649968⟩,
  ⟨3355322,3649911⟩,
  ⟨3355260,3649854⟩,
  ⟨3355197,3649797⟩,
  ⟨3355134,3649739⟩,
  ⟨3355072,3649682⟩,
  ⟨3355009,3649625⟩,
  ⟨3354947,3649568⟩,
  ⟨3354884,3649511⟩,
  ⟨3354822,3649454⟩,
  ⟨3354759,3649396⟩,
  ⟨3354697,3649339⟩
]

theorem screenA111900Block08960_08992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08960 screenA111900Boundary08992 screenA111900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8960 screenA111900Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08992_09024 : List CellEndpoint := [
  ⟨3354634,3649282⟩,
  ⟨3354572,3649225⟩,
  ⟨3354509,3649168⟩,
  ⟨3354446,3649111⟩,
  ⟨3354384,3649054⟩,
  ⟨3354321,3648997⟩,
  ⟨3354259,3648939⟩,
  ⟨3354196,3648882⟩,
  ⟨3354134,3648825⟩,
  ⟨3354072,3648768⟩,
  ⟨3354009,3648711⟩,
  ⟨3353947,3648654⟩,
  ⟨3353884,3648597⟩,
  ⟨3353822,3648540⟩,
  ⟨3353759,3648483⟩,
  ⟨3353697,3648426⟩,
  ⟨3353634,3648369⟩,
  ⟨3353572,3648312⟩,
  ⟨3353509,3648255⟩,
  ⟨3353447,3648197⟩,
  ⟨3353385,3648140⟩,
  ⟨3353322,3648083⟩,
  ⟨3353260,3648026⟩,
  ⟨3353197,3647969⟩,
  ⟨3353135,3647912⟩,
  ⟨3353073,3647855⟩,
  ⟨3353010,3647798⟩,
  ⟨3352948,3647741⟩,
  ⟨3352885,3647684⟩,
  ⟨3352823,3647627⟩,
  ⟨3352761,3647570⟩,
  ⟨3352698,3647513⟩
]

theorem screenA111900Block08992_09024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08992 screenA111900Boundary09024 screenA111900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 8992 screenA111900Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09024_09056 : List CellEndpoint := [
  ⟨3352636,3647456⟩,
  ⟨3352574,3647400⟩,
  ⟨3352511,3647343⟩,
  ⟨3352449,3647286⟩,
  ⟨3352387,3647229⟩,
  ⟨3352324,3647172⟩,
  ⟨3352262,3647115⟩,
  ⟨3352200,3647058⟩,
  ⟨3352137,3647001⟩,
  ⟨3352075,3646944⟩,
  ⟨3352013,3646887⟩,
  ⟨3351950,3646830⟩,
  ⟨3351888,3646773⟩,
  ⟨3351826,3646716⟩,
  ⟨3351764,3646660⟩,
  ⟨3351701,3646603⟩,
  ⟨3351639,3646546⟩,
  ⟨3351577,3646489⟩,
  ⟨3351515,3646432⟩,
  ⟨3351452,3646375⟩,
  ⟨3351390,3646318⟩,
  ⟨3351328,3646261⟩,
  ⟨3351266,3646205⟩,
  ⟨3351203,3646148⟩,
  ⟨3351141,3646091⟩,
  ⟨3351079,3646034⟩,
  ⟨3351017,3645977⟩,
  ⟨3350955,3645920⟩,
  ⟨3350892,3645864⟩,
  ⟨3350830,3645807⟩,
  ⟨3350768,3645750⟩,
  ⟨3350706,3645693⟩
]

theorem screenA111900Block09024_09056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09024 screenA111900Boundary09056 screenA111900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9024 screenA111900Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09056_09088 : List CellEndpoint := [
  ⟨3350644,3645636⟩,
  ⟨3350581,3645580⟩,
  ⟨3350519,3645523⟩,
  ⟨3350457,3645466⟩,
  ⟨3350395,3645409⟩,
  ⟨3350333,3645353⟩,
  ⟨3350271,3645296⟩,
  ⟨3350209,3645239⟩,
  ⟨3350146,3645182⟩,
  ⟨3350084,3645126⟩,
  ⟨3350022,3645069⟩,
  ⟨3349960,3645012⟩,
  ⟨3349898,3644955⟩,
  ⟨3349836,3644899⟩,
  ⟨3349774,3644842⟩,
  ⟨3349712,3644785⟩,
  ⟨3349650,3644729⟩,
  ⟨3349588,3644672⟩,
  ⟨3349526,3644615⟩,
  ⟨3349463,3644558⟩,
  ⟨3349401,3644502⟩,
  ⟨3349339,3644445⟩,
  ⟨3349277,3644388⟩,
  ⟨3349215,3644332⟩,
  ⟨3349153,3644275⟩,
  ⟨3349091,3644218⟩,
  ⟨3349029,3644162⟩,
  ⟨3348967,3644105⟩,
  ⟨3348905,3644049⟩,
  ⟨3348843,3643992⟩,
  ⟨3348781,3643935⟩,
  ⟨3348719,3643879⟩
]

theorem screenA111900Block09056_09088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09056 screenA111900Boundary09088 screenA111900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9056 screenA111900Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09088_09120 : List CellEndpoint := [
  ⟨3348657,3643822⟩,
  ⟨3348595,3643765⟩,
  ⟨3348533,3643709⟩,
  ⟨3348471,3643652⟩,
  ⟨3348409,3643596⟩,
  ⟨3348347,3643539⟩,
  ⟨3348285,3643482⟩,
  ⟨3348223,3643426⟩,
  ⟨3348161,3643369⟩,
  ⟨3348099,3643313⟩,
  ⟨3348037,3643256⟩,
  ⟨3347975,3643200⟩,
  ⟨3347913,3643143⟩,
  ⟨3347852,3643087⟩,
  ⟨3347790,3643030⟩,
  ⟨3347728,3642973⟩,
  ⟨3347666,3642917⟩,
  ⟨3347604,3642860⟩,
  ⟨3347542,3642804⟩,
  ⟨3347480,3642747⟩,
  ⟨3347418,3642691⟩,
  ⟨3347356,3642634⟩,
  ⟨3347294,3642578⟩,
  ⟨3347232,3642521⟩,
  ⟨3347171,3642465⟩,
  ⟨3347109,3642408⟩,
  ⟨3347047,3642352⟩,
  ⟨3346985,3642295⟩,
  ⟨3346923,3642239⟩,
  ⟨3346861,3642183⟩,
  ⟨3346799,3642126⟩,
  ⟨3346738,3642070⟩
]

theorem screenA111900Block09088_09120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09088 screenA111900Boundary09120 screenA111900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9088 screenA111900Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09120_09152 : List CellEndpoint := [
  ⟨3346676,3642013⟩,
  ⟨3346614,3641957⟩,
  ⟨3346552,3641900⟩,
  ⟨3346490,3641844⟩,
  ⟨3346429,3641787⟩,
  ⟨3346367,3641731⟩,
  ⟨3346305,3641675⟩,
  ⟨3346243,3641618⟩,
  ⟨3346181,3641562⟩,
  ⟨3346120,3641505⟩,
  ⟨3346058,3641449⟩,
  ⟨3345996,3641393⟩,
  ⟨3345934,3641336⟩,
  ⟨3345872,3641280⟩,
  ⟨3345811,3641224⟩,
  ⟨3345749,3641167⟩,
  ⟨3345687,3641111⟩,
  ⟨3345626,3641054⟩,
  ⟨3345564,3640998⟩,
  ⟨3345502,3640942⟩,
  ⟨3345440,3640885⟩,
  ⟨3345379,3640829⟩,
  ⟨3345317,3640773⟩,
  ⟨3345255,3640717⟩,
  ⟨3345193,3640660⟩,
  ⟨3345132,3640604⟩,
  ⟨3345070,3640548⟩,
  ⟨3345008,3640491⟩,
  ⟨3344947,3640435⟩,
  ⟨3344885,3640379⟩,
  ⟨3344823,3640322⟩,
  ⟨3344762,3640266⟩
]

theorem screenA111900Block09120_09152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09120 screenA111900Boundary09152 screenA111900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9120 screenA111900Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09152_09184 : List CellEndpoint := [
  ⟨3344700,3640210⟩,
  ⟨3344638,3640154⟩,
  ⟨3344577,3640097⟩,
  ⟨3344515,3640041⟩,
  ⟨3344453,3639985⟩,
  ⟨3344392,3639929⟩,
  ⟨3344330,3639872⟩,
  ⟨3344269,3639816⟩,
  ⟨3344207,3639760⟩,
  ⟨3344145,3639704⟩,
  ⟨3344084,3639647⟩,
  ⟨3344022,3639591⟩,
  ⟨3343961,3639535⟩,
  ⟨3343899,3639479⟩,
  ⟨3343837,3639423⟩,
  ⟨3343776,3639366⟩,
  ⟨3343714,3639310⟩,
  ⟨3343653,3639254⟩,
  ⟨3343591,3639198⟩,
  ⟨3343530,3639142⟩,
  ⟨3343468,3639086⟩,
  ⟨3343407,3639029⟩,
  ⟨3343345,3638973⟩,
  ⟨3343283,3638917⟩,
  ⟨3343222,3638861⟩,
  ⟨3343160,3638805⟩,
  ⟨3343099,3638749⟩,
  ⟨3343037,3638693⟩,
  ⟨3342976,3638637⟩,
  ⟨3342914,3638580⟩,
  ⟨3342853,3638524⟩,
  ⟨3342791,3638468⟩
]

theorem screenA111900Block09152_09184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09152 screenA111900Boundary09184 screenA111900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9152 screenA111900Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows09184_09216 : List CellEndpoint := [
  ⟨3342730,3638412⟩,
  ⟨3342668,3638356⟩,
  ⟨3342607,3638300⟩,
  ⟨3342545,3638244⟩,
  ⟨3342484,3638188⟩,
  ⟨3342423,3638132⟩,
  ⟨3342361,3638076⟩,
  ⟨3342300,3638020⟩,
  ⟨3342238,3637964⟩,
  ⟨3342177,3637907⟩,
  ⟨3342115,3637851⟩,
  ⟨3342054,3637795⟩,
  ⟨3341992,3637739⟩,
  ⟨3341931,3637683⟩,
  ⟨3341870,3637627⟩,
  ⟨3341808,3637571⟩,
  ⟨3341747,3637515⟩,
  ⟨3341685,3637459⟩,
  ⟨3341624,3637403⟩,
  ⟨3341563,3637347⟩,
  ⟨3341501,3637291⟩,
  ⟨3341440,3637235⟩,
  ⟨3341378,3637179⟩,
  ⟨3341317,3637123⟩,
  ⟨3341256,3637067⟩,
  ⟨3341194,3637011⟩,
  ⟨3341133,3636955⟩,
  ⟨3341072,3636899⟩,
  ⟨3341010,3636844⟩,
  ⟨3340949,3636788⟩,
  ⟨3340888,3636732⟩,
  ⟨3340826,3636676⟩
]

theorem screenA111900Block09184_09216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09184 screenA111900Boundary09216 screenA111900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 9184 screenA111900Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows08704_08768 : List CellEndpoint := screenA111900Rows08704_08736++screenA111900Rows08736_08768
theorem screenA111900Block08704_08768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08704 screenA111900Boundary08768 screenA111900Rows08704_08768 :=
  screenA111900Block08704_08736.append screenA111900Block08736_08768

def screenA111900Rows08768_08832 : List CellEndpoint := screenA111900Rows08768_08800++screenA111900Rows08800_08832
theorem screenA111900Block08768_08832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08768 screenA111900Boundary08832 screenA111900Rows08768_08832 :=
  screenA111900Block08768_08800.append screenA111900Block08800_08832

def screenA111900Rows08704_08832 : List CellEndpoint := screenA111900Rows08704_08768++screenA111900Rows08768_08832
theorem screenA111900Block08704_08832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08704 screenA111900Boundary08832 screenA111900Rows08704_08832 :=
  screenA111900Block08704_08768.append screenA111900Block08768_08832

def screenA111900Rows08832_08896 : List CellEndpoint := screenA111900Rows08832_08864++screenA111900Rows08864_08896
theorem screenA111900Block08832_08896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08832 screenA111900Boundary08896 screenA111900Rows08832_08896 :=
  screenA111900Block08832_08864.append screenA111900Block08864_08896

def screenA111900Rows08896_08960 : List CellEndpoint := screenA111900Rows08896_08928++screenA111900Rows08928_08960
theorem screenA111900Block08896_08960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08896 screenA111900Boundary08960 screenA111900Rows08896_08960 :=
  screenA111900Block08896_08928.append screenA111900Block08928_08960

def screenA111900Rows08832_08960 : List CellEndpoint := screenA111900Rows08832_08896++screenA111900Rows08896_08960
theorem screenA111900Block08832_08960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08832 screenA111900Boundary08960 screenA111900Rows08832_08960 :=
  screenA111900Block08832_08896.append screenA111900Block08896_08960

def screenA111900Rows08704_08960 : List CellEndpoint := screenA111900Rows08704_08832++screenA111900Rows08832_08960
theorem screenA111900Block08704_08960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08704 screenA111900Boundary08960 screenA111900Rows08704_08960 :=
  screenA111900Block08704_08832.append screenA111900Block08832_08960

def screenA111900Rows08960_09024 : List CellEndpoint := screenA111900Rows08960_08992++screenA111900Rows08992_09024
theorem screenA111900Block08960_09024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08960 screenA111900Boundary09024 screenA111900Rows08960_09024 :=
  screenA111900Block08960_08992.append screenA111900Block08992_09024

def screenA111900Rows09024_09088 : List CellEndpoint := screenA111900Rows09024_09056++screenA111900Rows09056_09088
theorem screenA111900Block09024_09088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09024 screenA111900Boundary09088 screenA111900Rows09024_09088 :=
  screenA111900Block09024_09056.append screenA111900Block09056_09088

def screenA111900Rows08960_09088 : List CellEndpoint := screenA111900Rows08960_09024++screenA111900Rows09024_09088
theorem screenA111900Block08960_09088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08960 screenA111900Boundary09088 screenA111900Rows08960_09088 :=
  screenA111900Block08960_09024.append screenA111900Block09024_09088

def screenA111900Rows09088_09152 : List CellEndpoint := screenA111900Rows09088_09120++screenA111900Rows09120_09152
theorem screenA111900Block09088_09152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09088 screenA111900Boundary09152 screenA111900Rows09088_09152 :=
  screenA111900Block09088_09120.append screenA111900Block09120_09152

def screenA111900Rows09152_09216 : List CellEndpoint := screenA111900Rows09152_09184++screenA111900Rows09184_09216
theorem screenA111900Block09152_09216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09152 screenA111900Boundary09216 screenA111900Rows09152_09216 :=
  screenA111900Block09152_09184.append screenA111900Block09184_09216

def screenA111900Rows09088_09216 : List CellEndpoint := screenA111900Rows09088_09152++screenA111900Rows09152_09216
theorem screenA111900Block09088_09216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary09088 screenA111900Boundary09216 screenA111900Rows09088_09216 :=
  screenA111900Block09088_09152.append screenA111900Block09152_09216

def screenA111900Rows08960_09216 : List CellEndpoint := screenA111900Rows08960_09088++screenA111900Rows09088_09216
theorem screenA111900Block08960_09216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08960 screenA111900Boundary09216 screenA111900Rows08960_09216 :=
  screenA111900Block08960_09088.append screenA111900Block09088_09216

def screenA111900Rows08704_09216 : List CellEndpoint := screenA111900Rows08704_08960++screenA111900Rows08960_09216
theorem screenA111900Block08704_09216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary08704 screenA111900Boundary09216 screenA111900Rows08704_09216 :=
  screenA111900Block08704_08960.append screenA111900Block08960_09216

end V8.RealModel.ScreenGrid
