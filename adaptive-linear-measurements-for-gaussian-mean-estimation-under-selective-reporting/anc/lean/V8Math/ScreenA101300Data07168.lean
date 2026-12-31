import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows07168_07200 : List CellEndpoint := [
  ⟨3451926,3738757⟩,
  ⟨3451850,3738687⟩,
  ⟨3451774,3738617⟩,
  ⟨3451698,3738546⟩,
  ⟨3451622,3738476⟩,
  ⟨3451547,3738406⟩,
  ⟨3451471,3738336⟩,
  ⟨3451395,3738266⟩,
  ⟨3451319,3738196⟩,
  ⟨3451243,3738126⟩,
  ⟨3451168,3738056⟩,
  ⟨3451092,3737986⟩,
  ⟨3451016,3737916⟩,
  ⟨3450940,3737846⟩,
  ⟨3450864,3737776⟩,
  ⟨3450789,3737706⟩,
  ⟨3450713,3737635⟩,
  ⟨3450637,3737565⟩,
  ⟨3450561,3737495⟩,
  ⟨3450486,3737425⟩,
  ⟨3450410,3737356⟩,
  ⟨3450334,3737286⟩,
  ⟨3450259,3737216⟩,
  ⟨3450183,3737146⟩,
  ⟨3450107,3737076⟩,
  ⟨3450032,3737006⟩,
  ⟨3449956,3736936⟩,
  ⟨3449880,3736866⟩,
  ⟨3449805,3736796⟩,
  ⟨3449729,3736726⟩,
  ⟨3449654,3736656⟩,
  ⟨3449578,3736586⟩
]

theorem screenA101300Block07168_07200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07168 screenA101300Boundary07200 screenA101300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7168 screenA101300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07200_07232 : List CellEndpoint := [
  ⟨3449502,3736516⟩,
  ⟨3449427,3736446⟩,
  ⟨3449351,3736377⟩,
  ⟨3449276,3736307⟩,
  ⟨3449200,3736237⟩,
  ⟨3449124,3736167⟩,
  ⟨3449049,3736097⟩,
  ⟨3448973,3736027⟩,
  ⟨3448898,3735958⟩,
  ⟨3448822,3735888⟩,
  ⟨3448747,3735818⟩,
  ⟨3448671,3735748⟩,
  ⟨3448596,3735678⟩,
  ⟨3448520,3735609⟩,
  ⟨3448445,3735539⟩,
  ⟨3448369,3735469⟩,
  ⟨3448294,3735399⟩,
  ⟨3448219,3735330⟩,
  ⟨3448143,3735260⟩,
  ⟨3448068,3735190⟩,
  ⟨3447992,3735120⟩,
  ⟨3447917,3735051⟩,
  ⟨3447841,3734981⟩,
  ⟨3447766,3734911⟩,
  ⟨3447691,3734842⟩,
  ⟨3447615,3734772⟩,
  ⟨3447540,3734702⟩,
  ⟨3447465,3734633⟩,
  ⟨3447389,3734563⟩,
  ⟨3447314,3734493⟩,
  ⟨3447239,3734424⟩,
  ⟨3447163,3734354⟩
]

theorem screenA101300Block07200_07232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07200 screenA101300Boundary07232 screenA101300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7200 screenA101300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07232_07264 : List CellEndpoint := [
  ⟨3447088,3734285⟩,
  ⟨3447013,3734215⟩,
  ⟨3446937,3734145⟩,
  ⟨3446862,3734076⟩,
  ⟨3446787,3734006⟩,
  ⟨3446711,3733937⟩,
  ⟨3446636,3733867⟩,
  ⟨3446561,3733797⟩,
  ⟨3446486,3733728⟩,
  ⟨3446410,3733658⟩,
  ⟨3446335,3733589⟩,
  ⟨3446260,3733519⟩,
  ⟨3446185,3733450⟩,
  ⟨3446110,3733380⟩,
  ⟨3446034,3733311⟩,
  ⟨3445959,3733241⟩,
  ⟨3445884,3733172⟩,
  ⟨3445809,3733102⟩,
  ⟨3445734,3733033⟩,
  ⟨3445659,3732964⟩,
  ⟨3445583,3732894⟩,
  ⟨3445508,3732825⟩,
  ⟨3445433,3732755⟩,
  ⟨3445358,3732686⟩,
  ⟨3445283,3732616⟩,
  ⟨3445208,3732547⟩,
  ⟨3445133,3732478⟩,
  ⟨3445058,3732408⟩,
  ⟨3444983,3732339⟩,
  ⟨3444908,3732269⟩,
  ⟨3444833,3732200⟩,
  ⟨3444757,3732131⟩
]

theorem screenA101300Block07232_07264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07232 screenA101300Boundary07264 screenA101300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7232 screenA101300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07264_07296 : List CellEndpoint := [
  ⟨3444682,3732061⟩,
  ⟨3444607,3731992⟩,
  ⟨3444532,3731923⟩,
  ⟨3444457,3731853⟩,
  ⟨3444382,3731784⟩,
  ⟨3444307,3731715⟩,
  ⟨3444232,3731646⟩,
  ⟨3444157,3731576⟩,
  ⟨3444082,3731507⟩,
  ⟨3444007,3731438⟩,
  ⟨3443932,3731368⟩,
  ⟨3443857,3731299⟩,
  ⟨3443782,3731230⟩,
  ⟨3443707,3731161⟩,
  ⟨3443633,3731091⟩,
  ⟨3443558,3731022⟩,
  ⟨3443483,3730953⟩,
  ⟨3443408,3730884⟩,
  ⟨3443333,3730815⟩,
  ⟨3443258,3730745⟩,
  ⟨3443183,3730676⟩,
  ⟨3443108,3730607⟩,
  ⟨3443033,3730538⟩,
  ⟨3442959,3730469⟩,
  ⟨3442884,3730400⟩,
  ⟨3442809,3730331⟩,
  ⟨3442734,3730261⟩,
  ⟨3442659,3730192⟩,
  ⟨3442584,3730123⟩,
  ⟨3442510,3730054⟩,
  ⟨3442435,3729985⟩,
  ⟨3442360,3729916⟩
]

theorem screenA101300Block07264_07296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07264 screenA101300Boundary07296 screenA101300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7264 screenA101300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07296_07328 : List CellEndpoint := [
  ⟨3442285,3729847⟩,
  ⟨3442211,3729778⟩,
  ⟨3442136,3729709⟩,
  ⟨3442061,3729640⟩,
  ⟨3441986,3729571⟩,
  ⟨3441912,3729502⟩,
  ⟨3441837,3729433⟩,
  ⟨3441762,3729364⟩,
  ⟨3441687,3729295⟩,
  ⟨3441613,3729226⟩,
  ⟨3441538,3729157⟩,
  ⟨3441463,3729088⟩,
  ⟨3441389,3729019⟩,
  ⟨3441314,3728950⟩,
  ⟨3441239,3728881⟩,
  ⟨3441165,3728812⟩,
  ⟨3441090,3728743⟩,
  ⟨3441015,3728674⟩,
  ⟨3440941,3728605⟩,
  ⟨3440866,3728536⟩,
  ⟨3440792,3728467⟩,
  ⟨3440717,3728398⟩,
  ⟨3440642,3728329⟩,
  ⟨3440568,3728260⟩,
  ⟨3440493,3728192⟩,
  ⟨3440419,3728123⟩,
  ⟨3440344,3728054⟩,
  ⟨3440270,3727985⟩,
  ⟨3440195,3727916⟩,
  ⟨3440121,3727847⟩,
  ⟨3440046,3727778⟩,
  ⟨3439972,3727710⟩
]

theorem screenA101300Block07296_07328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07296 screenA101300Boundary07328 screenA101300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7296 screenA101300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07328_07360 : List CellEndpoint := [
  ⟨3439897,3727641⟩,
  ⟨3439823,3727572⟩,
  ⟨3439748,3727503⟩,
  ⟨3439674,3727434⟩,
  ⟨3439599,3727366⟩,
  ⟨3439525,3727297⟩,
  ⟨3439450,3727228⟩,
  ⟨3439376,3727159⟩,
  ⟨3439301,3727091⟩,
  ⟨3439227,3727022⟩,
  ⟨3439153,3726953⟩,
  ⟨3439078,3726885⟩,
  ⟨3439004,3726816⟩,
  ⟨3438929,3726747⟩,
  ⟨3438855,3726678⟩,
  ⟨3438781,3726610⟩,
  ⟨3438706,3726541⟩,
  ⟨3438632,3726472⟩,
  ⟨3438558,3726404⟩,
  ⟨3438483,3726335⟩,
  ⟨3438409,3726266⟩,
  ⟨3438335,3726198⟩,
  ⟨3438260,3726129⟩,
  ⟨3438186,3726061⟩,
  ⟨3438112,3725992⟩,
  ⟨3438037,3725923⟩,
  ⟨3437963,3725855⟩,
  ⟨3437889,3725786⟩,
  ⟨3437815,3725718⟩,
  ⟨3437740,3725649⟩,
  ⟨3437666,3725580⟩,
  ⟨3437592,3725512⟩
]

theorem screenA101300Block07328_07360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07328 screenA101300Boundary07360 screenA101300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7328 screenA101300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07360_07392 : List CellEndpoint := [
  ⟨3437517,3725443⟩,
  ⟨3437443,3725375⟩,
  ⟨3437369,3725306⟩,
  ⟨3437295,3725238⟩,
  ⟨3437221,3725169⟩,
  ⟨3437146,3725101⟩,
  ⟨3437072,3725032⟩,
  ⟨3436998,3724964⟩,
  ⟨3436924,3724895⟩,
  ⟨3436850,3724827⟩,
  ⟨3436775,3724758⟩,
  ⟨3436701,3724690⟩,
  ⟨3436627,3724621⟩,
  ⟨3436553,3724553⟩,
  ⟨3436479,3724485⟩,
  ⟨3436405,3724416⟩,
  ⟨3436331,3724348⟩,
  ⟨3436257,3724279⟩,
  ⟨3436182,3724211⟩,
  ⟨3436108,3724143⟩,
  ⟨3436034,3724074⟩,
  ⟨3435960,3724006⟩,
  ⟨3435886,3723937⟩,
  ⟨3435812,3723869⟩,
  ⟨3435738,3723801⟩,
  ⟨3435664,3723732⟩,
  ⟨3435590,3723664⟩,
  ⟨3435516,3723596⟩,
  ⟨3435442,3723527⟩,
  ⟨3435368,3723459⟩,
  ⟨3435294,3723391⟩,
  ⟨3435220,3723322⟩
]

theorem screenA101300Block07360_07392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07360 screenA101300Boundary07392 screenA101300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7360 screenA101300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07392_07424 : List CellEndpoint := [
  ⟨3435146,3723254⟩,
  ⟨3435072,3723186⟩,
  ⟨3434998,3723118⟩,
  ⟨3434924,3723049⟩,
  ⟨3434850,3722981⟩,
  ⟨3434776,3722913⟩,
  ⟨3434702,3722845⟩,
  ⟨3434628,3722776⟩,
  ⟨3434555,3722708⟩,
  ⟨3434481,3722640⟩,
  ⟨3434407,3722572⟩,
  ⟨3434333,3722504⟩,
  ⟨3434259,3722435⟩,
  ⟨3434185,3722367⟩,
  ⟨3434111,3722299⟩,
  ⟨3434037,3722231⟩,
  ⟨3433964,3722163⟩,
  ⟨3433890,3722095⟩,
  ⟨3433816,3722026⟩,
  ⟨3433742,3721958⟩,
  ⟨3433668,3721890⟩,
  ⟨3433595,3721822⟩,
  ⟨3433521,3721754⟩,
  ⟨3433447,3721686⟩,
  ⟨3433373,3721618⟩,
  ⟨3433299,3721550⟩,
  ⟨3433226,3721482⟩,
  ⟨3433152,3721414⟩,
  ⟨3433078,3721345⟩,
  ⟨3433004,3721277⟩,
  ⟨3432931,3721209⟩,
  ⟨3432857,3721141⟩
]

theorem screenA101300Block07392_07424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07392 screenA101300Boundary07424 screenA101300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7392 screenA101300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07424_07456 : List CellEndpoint := [
  ⟨3432783,3721073⟩,
  ⟨3432710,3721005⟩,
  ⟨3432636,3720937⟩,
  ⟨3432562,3720869⟩,
  ⟨3432489,3720801⟩,
  ⟨3432415,3720733⟩,
  ⟨3432341,3720665⟩,
  ⟨3432268,3720597⟩,
  ⟨3432194,3720529⟩,
  ⟨3432120,3720461⟩,
  ⟨3432047,3720394⟩,
  ⟨3431973,3720326⟩,
  ⟨3431900,3720258⟩,
  ⟨3431826,3720190⟩,
  ⟨3431752,3720122⟩,
  ⟨3431679,3720054⟩,
  ⟨3431605,3719986⟩,
  ⟨3431532,3719918⟩,
  ⟨3431458,3719850⟩,
  ⟨3431385,3719782⟩,
  ⟨3431311,3719714⟩,
  ⟨3431237,3719647⟩,
  ⟨3431164,3719579⟩,
  ⟨3431090,3719511⟩,
  ⟨3431017,3719443⟩,
  ⟨3430943,3719375⟩,
  ⟨3430870,3719307⟩,
  ⟨3430796,3719240⟩,
  ⟨3430723,3719172⟩,
  ⟨3430649,3719104⟩,
  ⟨3430576,3719036⟩,
  ⟨3430502,3718969⟩
]

theorem screenA101300Block07424_07456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07424 screenA101300Boundary07456 screenA101300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7424 screenA101300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07456_07488 : List CellEndpoint := [
  ⟨3430429,3718901⟩,
  ⟨3430356,3718833⟩,
  ⟨3430282,3718765⟩,
  ⟨3430209,3718697⟩,
  ⟨3430135,3718630⟩,
  ⟨3430062,3718562⟩,
  ⟨3429988,3718494⟩,
  ⟨3429915,3718427⟩,
  ⟨3429842,3718359⟩,
  ⟨3429768,3718291⟩,
  ⟨3429695,3718223⟩,
  ⟨3429621,3718156⟩,
  ⟨3429548,3718088⟩,
  ⟨3429475,3718020⟩,
  ⟨3429401,3717953⟩,
  ⟨3429328,3717885⟩,
  ⟨3429255,3717818⟩,
  ⟨3429181,3717750⟩,
  ⟨3429108,3717682⟩,
  ⟨3429035,3717615⟩,
  ⟨3428961,3717547⟩,
  ⟨3428888,3717479⟩,
  ⟨3428815,3717412⟩,
  ⟨3428742,3717344⟩,
  ⟨3428668,3717277⟩,
  ⟨3428595,3717209⟩,
  ⟨3428522,3717142⟩,
  ⟨3428449,3717074⟩,
  ⟨3428375,3717006⟩,
  ⟨3428302,3716939⟩,
  ⟨3428229,3716871⟩,
  ⟨3428156,3716804⟩
]

theorem screenA101300Block07456_07488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07456 screenA101300Boundary07488 screenA101300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7456 screenA101300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07488_07520 : List CellEndpoint := [
  ⟨3428083,3716736⟩,
  ⟨3428009,3716669⟩,
  ⟨3427936,3716601⟩,
  ⟨3427863,3716534⟩,
  ⟨3427790,3716466⟩,
  ⟨3427717,3716399⟩,
  ⟨3427644,3716331⟩,
  ⟨3427570,3716264⟩,
  ⟨3427497,3716196⟩,
  ⟨3427424,3716129⟩,
  ⟨3427351,3716062⟩,
  ⟨3427278,3715994⟩,
  ⟨3427205,3715927⟩,
  ⟨3427132,3715859⟩,
  ⟨3427059,3715792⟩,
  ⟨3426986,3715725⟩,
  ⟨3426913,3715657⟩,
  ⟨3426840,3715590⟩,
  ⟨3426766,3715522⟩,
  ⟨3426693,3715455⟩,
  ⟨3426620,3715388⟩,
  ⟨3426547,3715320⟩,
  ⟨3426474,3715253⟩,
  ⟨3426401,3715186⟩,
  ⟨3426328,3715118⟩,
  ⟨3426255,3715051⟩,
  ⟨3426182,3714984⟩,
  ⟨3426109,3714916⟩,
  ⟨3426036,3714849⟩,
  ⟨3425963,3714782⟩,
  ⟨3425891,3714715⟩,
  ⟨3425818,3714647⟩
]

theorem screenA101300Block07488_07520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07488 screenA101300Boundary07520 screenA101300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7488 screenA101300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07520_07552 : List CellEndpoint := [
  ⟨3425745,3714580⟩,
  ⟨3425672,3714513⟩,
  ⟨3425599,3714446⟩,
  ⟨3425526,3714378⟩,
  ⟨3425453,3714311⟩,
  ⟨3425380,3714244⟩,
  ⟨3425307,3714177⟩,
  ⟨3425234,3714109⟩,
  ⟨3425161,3714042⟩,
  ⟨3425089,3713975⟩,
  ⟨3425016,3713908⟩,
  ⟨3424943,3713841⟩,
  ⟨3424870,3713773⟩,
  ⟨3424797,3713706⟩,
  ⟨3424724,3713639⟩,
  ⟨3424652,3713572⟩,
  ⟨3424579,3713505⟩,
  ⟨3424506,3713438⟩,
  ⟨3424433,3713371⟩,
  ⟨3424360,3713304⟩,
  ⟨3424288,3713236⟩,
  ⟨3424215,3713169⟩,
  ⟨3424142,3713102⟩,
  ⟨3424069,3713035⟩,
  ⟨3423997,3712968⟩,
  ⟨3423924,3712901⟩,
  ⟨3423851,3712834⟩,
  ⟨3423778,3712767⟩,
  ⟨3423706,3712700⟩,
  ⟨3423633,3712633⟩,
  ⟨3423560,3712566⟩,
  ⟨3423488,3712499⟩
]

theorem screenA101300Block07520_07552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07520 screenA101300Boundary07552 screenA101300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7520 screenA101300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07552_07584 : List CellEndpoint := [
  ⟨3423415,3712432⟩,
  ⟨3423342,3712365⟩,
  ⟨3423269,3712298⟩,
  ⟨3423197,3712231⟩,
  ⟨3423124,3712164⟩,
  ⟨3423052,3712097⟩,
  ⟨3422979,3712030⟩,
  ⟨3422906,3711963⟩,
  ⟨3422834,3711896⟩,
  ⟨3422761,3711829⟩,
  ⟨3422688,3711762⟩,
  ⟨3422616,3711695⟩,
  ⟨3422543,3711628⟩,
  ⟨3422471,3711561⟩,
  ⟨3422398,3711494⟩,
  ⟨3422325,3711428⟩,
  ⟨3422253,3711361⟩,
  ⟨3422180,3711294⟩,
  ⟨3422108,3711227⟩,
  ⟨3422035,3711160⟩,
  ⟨3421963,3711093⟩,
  ⟨3421890,3711026⟩,
  ⟨3421818,3710959⟩,
  ⟨3421745,3710893⟩,
  ⟨3421673,3710826⟩,
  ⟨3421600,3710759⟩,
  ⟨3421528,3710692⟩,
  ⟨3421455,3710625⟩,
  ⟨3421383,3710559⟩,
  ⟨3421310,3710492⟩,
  ⟨3421238,3710425⟩,
  ⟨3421165,3710358⟩
]

theorem screenA101300Block07552_07584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07552 screenA101300Boundary07584 screenA101300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7552 screenA101300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07584_07616 : List CellEndpoint := [
  ⟨3421093,3710292⟩,
  ⟨3421021,3710225⟩,
  ⟨3420948,3710158⟩,
  ⟨3420876,3710091⟩,
  ⟨3420803,3710025⟩,
  ⟨3420731,3709958⟩,
  ⟨3420658,3709891⟩,
  ⟨3420586,3709824⟩,
  ⟨3420514,3709758⟩,
  ⟨3420441,3709691⟩,
  ⟨3420369,3709624⟩,
  ⟨3420297,3709558⟩,
  ⟨3420224,3709491⟩,
  ⟨3420152,3709424⟩,
  ⟨3420080,3709358⟩,
  ⟨3420007,3709291⟩,
  ⟨3419935,3709224⟩,
  ⟨3419863,3709158⟩,
  ⟨3419790,3709091⟩,
  ⟨3419718,3709024⟩,
  ⟨3419646,3708958⟩,
  ⟨3419574,3708891⟩,
  ⟨3419501,3708825⟩,
  ⟨3419429,3708758⟩,
  ⟨3419357,3708692⟩,
  ⟨3419285,3708625⟩,
  ⟨3419212,3708558⟩,
  ⟨3419140,3708492⟩,
  ⟨3419068,3708425⟩,
  ⟨3418996,3708359⟩,
  ⟨3418923,3708292⟩,
  ⟨3418851,3708226⟩
]

theorem screenA101300Block07584_07616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07584 screenA101300Boundary07616 screenA101300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7584 screenA101300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07616_07648 : List CellEndpoint := [
  ⟨3418779,3708159⟩,
  ⟨3418707,3708093⟩,
  ⟨3418635,3708026⟩,
  ⟨3418563,3707960⟩,
  ⟨3418490,3707893⟩,
  ⟨3418418,3707827⟩,
  ⟨3418346,3707760⟩,
  ⟨3418274,3707694⟩,
  ⟨3418202,3707627⟩,
  ⟨3418130,3707561⟩,
  ⟨3418058,3707494⟩,
  ⟨3417986,3707428⟩,
  ⟨3417913,3707362⟩,
  ⟨3417841,3707295⟩,
  ⟨3417769,3707229⟩,
  ⟨3417697,3707162⟩,
  ⟨3417625,3707096⟩,
  ⟨3417553,3707030⟩,
  ⟨3417481,3706963⟩,
  ⟨3417409,3706897⟩,
  ⟨3417337,3706830⟩,
  ⟨3417265,3706764⟩,
  ⟨3417193,3706698⟩,
  ⟨3417121,3706631⟩,
  ⟨3417049,3706565⟩,
  ⟨3416977,3706499⟩,
  ⟨3416905,3706432⟩,
  ⟨3416833,3706366⟩,
  ⟨3416761,3706300⟩,
  ⟨3416689,3706234⟩,
  ⟨3416617,3706167⟩,
  ⟨3416545,3706101⟩
]

theorem screenA101300Block07616_07648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07616 screenA101300Boundary07648 screenA101300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7616 screenA101300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07648_07680 : List CellEndpoint := [
  ⟨3416473,3706035⟩,
  ⟨3416401,3705968⟩,
  ⟨3416329,3705902⟩,
  ⟨3416257,3705836⟩,
  ⟨3416186,3705770⟩,
  ⟨3416114,3705703⟩,
  ⟨3416042,3705637⟩,
  ⟨3415970,3705571⟩,
  ⟨3415898,3705505⟩,
  ⟨3415826,3705439⟩,
  ⟨3415754,3705372⟩,
  ⟨3415682,3705306⟩,
  ⟨3415611,3705240⟩,
  ⟨3415539,3705174⟩,
  ⟨3415467,3705108⟩,
  ⟨3415395,3705041⟩,
  ⟨3415323,3704975⟩,
  ⟨3415251,3704909⟩,
  ⟨3415180,3704843⟩,
  ⟨3415108,3704777⟩,
  ⟨3415036,3704711⟩,
  ⟨3414964,3704645⟩,
  ⟨3414892,3704579⟩,
  ⟨3414821,3704512⟩,
  ⟨3414749,3704446⟩,
  ⟨3414677,3704380⟩,
  ⟨3414605,3704314⟩,
  ⟨3414534,3704248⟩,
  ⟨3414462,3704182⟩,
  ⟨3414390,3704116⟩,
  ⟨3414319,3704050⟩,
  ⟨3414247,3703984⟩
]

theorem screenA101300Block07648_07680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07648 screenA101300Boundary07680 screenA101300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7648 screenA101300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07168_07232 : List CellEndpoint := screenA101300Rows07168_07200++screenA101300Rows07200_07232
theorem screenA101300Block07168_07232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07168 screenA101300Boundary07232 screenA101300Rows07168_07232 :=
  screenA101300Block07168_07200.append screenA101300Block07200_07232

def screenA101300Rows07232_07296 : List CellEndpoint := screenA101300Rows07232_07264++screenA101300Rows07264_07296
theorem screenA101300Block07232_07296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07232 screenA101300Boundary07296 screenA101300Rows07232_07296 :=
  screenA101300Block07232_07264.append screenA101300Block07264_07296

def screenA101300Rows07168_07296 : List CellEndpoint := screenA101300Rows07168_07232++screenA101300Rows07232_07296
theorem screenA101300Block07168_07296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07168 screenA101300Boundary07296 screenA101300Rows07168_07296 :=
  screenA101300Block07168_07232.append screenA101300Block07232_07296

def screenA101300Rows07296_07360 : List CellEndpoint := screenA101300Rows07296_07328++screenA101300Rows07328_07360
theorem screenA101300Block07296_07360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07296 screenA101300Boundary07360 screenA101300Rows07296_07360 :=
  screenA101300Block07296_07328.append screenA101300Block07328_07360

def screenA101300Rows07360_07424 : List CellEndpoint := screenA101300Rows07360_07392++screenA101300Rows07392_07424
theorem screenA101300Block07360_07424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07360 screenA101300Boundary07424 screenA101300Rows07360_07424 :=
  screenA101300Block07360_07392.append screenA101300Block07392_07424

def screenA101300Rows07296_07424 : List CellEndpoint := screenA101300Rows07296_07360++screenA101300Rows07360_07424
theorem screenA101300Block07296_07424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07296 screenA101300Boundary07424 screenA101300Rows07296_07424 :=
  screenA101300Block07296_07360.append screenA101300Block07360_07424

def screenA101300Rows07168_07424 : List CellEndpoint := screenA101300Rows07168_07296++screenA101300Rows07296_07424
theorem screenA101300Block07168_07424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07168 screenA101300Boundary07424 screenA101300Rows07168_07424 :=
  screenA101300Block07168_07296.append screenA101300Block07296_07424

def screenA101300Rows07424_07488 : List CellEndpoint := screenA101300Rows07424_07456++screenA101300Rows07456_07488
theorem screenA101300Block07424_07488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07424 screenA101300Boundary07488 screenA101300Rows07424_07488 :=
  screenA101300Block07424_07456.append screenA101300Block07456_07488

def screenA101300Rows07488_07552 : List CellEndpoint := screenA101300Rows07488_07520++screenA101300Rows07520_07552
theorem screenA101300Block07488_07552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07488 screenA101300Boundary07552 screenA101300Rows07488_07552 :=
  screenA101300Block07488_07520.append screenA101300Block07520_07552

def screenA101300Rows07424_07552 : List CellEndpoint := screenA101300Rows07424_07488++screenA101300Rows07488_07552
theorem screenA101300Block07424_07552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07424 screenA101300Boundary07552 screenA101300Rows07424_07552 :=
  screenA101300Block07424_07488.append screenA101300Block07488_07552

def screenA101300Rows07552_07616 : List CellEndpoint := screenA101300Rows07552_07584++screenA101300Rows07584_07616
theorem screenA101300Block07552_07616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07552 screenA101300Boundary07616 screenA101300Rows07552_07616 :=
  screenA101300Block07552_07584.append screenA101300Block07584_07616

def screenA101300Rows07616_07680 : List CellEndpoint := screenA101300Rows07616_07648++screenA101300Rows07648_07680
theorem screenA101300Block07616_07680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07616 screenA101300Boundary07680 screenA101300Rows07616_07680 :=
  screenA101300Block07616_07648.append screenA101300Block07648_07680

def screenA101300Rows07552_07680 : List CellEndpoint := screenA101300Rows07552_07616++screenA101300Rows07616_07680
theorem screenA101300Block07552_07680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07552 screenA101300Boundary07680 screenA101300Rows07552_07680 :=
  screenA101300Block07552_07616.append screenA101300Block07616_07680

def screenA101300Rows07424_07680 : List CellEndpoint := screenA101300Rows07424_07552++screenA101300Rows07552_07680
theorem screenA101300Block07424_07680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07424 screenA101300Boundary07680 screenA101300Rows07424_07680 :=
  screenA101300Block07424_07552.append screenA101300Block07552_07680

def screenA101300Rows07168_07680 : List CellEndpoint := screenA101300Rows07168_07424++screenA101300Rows07424_07680
theorem screenA101300Block07168_07680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07168 screenA101300Boundary07680 screenA101300Rows07168_07680 :=
  screenA101300Block07168_07424.append screenA101300Block07424_07680

end V8.RealModel.ScreenGrid
