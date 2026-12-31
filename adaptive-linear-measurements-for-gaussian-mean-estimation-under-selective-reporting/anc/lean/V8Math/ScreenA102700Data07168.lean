import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows07168_07200 : List CellEndpoint := [
  ⟨3455526,3742086⟩,
  ⟨3455450,3742016⟩,
  ⟨3455374,3741946⟩,
  ⟨3455298,3741876⟩,
  ⟨3455223,3741806⟩,
  ⟨3455147,3741735⟩,
  ⟨3455071,3741665⟩,
  ⟨3454995,3741595⟩,
  ⟨3454920,3741525⟩,
  ⟨3454844,3741455⟩,
  ⟨3454768,3741385⟩,
  ⟨3454693,3741315⟩,
  ⟨3454617,3741245⟩,
  ⟨3454541,3741175⟩,
  ⟨3454466,3741105⟩,
  ⟨3454390,3741035⟩,
  ⟨3454314,3740965⟩,
  ⟨3454239,3740895⟩,
  ⟨3454163,3740825⟩,
  ⟨3454087,3740756⟩,
  ⟨3454012,3740686⟩,
  ⟨3453936,3740616⟩,
  ⟨3453861,3740546⟩,
  ⟨3453785,3740476⟩,
  ⟨3453709,3740406⟩,
  ⟨3453634,3740336⟩,
  ⟨3453558,3740266⟩,
  ⟨3453483,3740196⟩,
  ⟨3453407,3740126⟩,
  ⟨3453332,3740057⟩,
  ⟨3453256,3739987⟩,
  ⟨3453181,3739917⟩
]

theorem screenA102700Block07168_07200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07168 screenA102700Boundary07200 screenA102700Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7168 screenA102700Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07200_07232 : List CellEndpoint := [
  ⟨3453105,3739847⟩,
  ⟨3453030,3739777⟩,
  ⟨3452954,3739707⟩,
  ⟨3452879,3739638⟩,
  ⟨3452803,3739568⟩,
  ⟨3452728,3739498⟩,
  ⟨3452652,3739428⟩,
  ⟨3452577,3739359⟩,
  ⟨3452501,3739289⟩,
  ⟨3452426,3739219⟩,
  ⟨3452351,3739149⟩,
  ⟨3452275,3739080⟩,
  ⟨3452200,3739010⟩,
  ⟨3452124,3738940⟩,
  ⟨3452049,3738870⟩,
  ⟨3451974,3738801⟩,
  ⟨3451898,3738731⟩,
  ⟨3451823,3738661⟩,
  ⟨3451748,3738592⟩,
  ⟨3451672,3738522⟩,
  ⟨3451597,3738452⟩,
  ⟨3451522,3738383⟩,
  ⟨3451446,3738313⟩,
  ⟨3451371,3738243⟩,
  ⟨3451296,3738174⟩,
  ⟨3451220,3738104⟩,
  ⟨3451145,3738035⟩,
  ⟨3451070,3737965⟩,
  ⟨3450994,3737895⟩,
  ⟨3450919,3737826⟩,
  ⟨3450844,3737756⟩,
  ⟨3450769,3737687⟩
]

theorem screenA102700Block07200_07232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07200 screenA102700Boundary07232 screenA102700Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7200 screenA102700Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07232_07264 : List CellEndpoint := [
  ⟨3450693,3737617⟩,
  ⟨3450618,3737548⟩,
  ⟨3450543,3737478⟩,
  ⟨3450468,3737408⟩,
  ⟨3450393,3737339⟩,
  ⟨3450317,3737269⟩,
  ⟨3450242,3737200⟩,
  ⟨3450167,3737130⟩,
  ⟨3450092,3737061⟩,
  ⟨3450017,3736991⟩,
  ⟨3449942,3736922⟩,
  ⟨3449866,3736852⟩,
  ⟨3449791,3736783⟩,
  ⟨3449716,3736714⟩,
  ⟨3449641,3736644⟩,
  ⟨3449566,3736575⟩,
  ⟨3449491,3736505⟩,
  ⟨3449416,3736436⟩,
  ⟨3449341,3736366⟩,
  ⟨3449266,3736297⟩,
  ⟨3449191,3736228⟩,
  ⟨3449116,3736158⟩,
  ⟨3449040,3736089⟩,
  ⟨3448965,3736020⟩,
  ⟨3448890,3735950⟩,
  ⟨3448815,3735881⟩,
  ⟨3448740,3735812⟩,
  ⟨3448665,3735742⟩,
  ⟨3448590,3735673⟩,
  ⟨3448515,3735604⟩,
  ⟨3448440,3735534⟩,
  ⟨3448366,3735465⟩
]

theorem screenA102700Block07232_07264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07232 screenA102700Boundary07264 screenA102700Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7232 screenA102700Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07264_07296 : List CellEndpoint := [
  ⟨3448291,3735396⟩,
  ⟨3448216,3735326⟩,
  ⟨3448141,3735257⟩,
  ⟨3448066,3735188⟩,
  ⟨3447991,3735119⟩,
  ⟨3447916,3735049⟩,
  ⟨3447841,3734980⟩,
  ⟨3447766,3734911⟩,
  ⟨3447691,3734842⟩,
  ⟨3447616,3734772⟩,
  ⟨3447541,3734703⟩,
  ⟨3447467,3734634⟩,
  ⟨3447392,3734565⟩,
  ⟨3447317,3734496⟩,
  ⟨3447242,3734427⟩,
  ⟨3447167,3734357⟩,
  ⟨3447092,3734288⟩,
  ⟨3447018,3734219⟩,
  ⟨3446943,3734150⟩,
  ⟨3446868,3734081⟩,
  ⟨3446793,3734012⟩,
  ⟨3446718,3733943⟩,
  ⟨3446644,3733873⟩,
  ⟨3446569,3733804⟩,
  ⟨3446494,3733735⟩,
  ⟨3446419,3733666⟩,
  ⟨3446345,3733597⟩,
  ⟨3446270,3733528⟩,
  ⟨3446195,3733459⟩,
  ⟨3446121,3733390⟩,
  ⟨3446046,3733321⟩,
  ⟨3445971,3733252⟩
]

theorem screenA102700Block07264_07296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07264 screenA102700Boundary07296 screenA102700Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7264 screenA102700Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07296_07328 : List CellEndpoint := [
  ⟨3445897,3733183⟩,
  ⟨3445822,3733114⟩,
  ⟨3445747,3733045⟩,
  ⟨3445673,3732976⟩,
  ⟨3445598,3732907⟩,
  ⟨3445523,3732838⟩,
  ⟨3445449,3732769⟩,
  ⟨3445374,3732700⟩,
  ⟨3445299,3732631⟩,
  ⟨3445225,3732562⟩,
  ⟨3445150,3732493⟩,
  ⟨3445076,3732424⟩,
  ⟨3445001,3732355⟩,
  ⟨3444926,3732286⟩,
  ⟨3444852,3732218⟩,
  ⟨3444777,3732149⟩,
  ⟨3444703,3732080⟩,
  ⟨3444628,3732011⟩,
  ⟨3444554,3731942⟩,
  ⟨3444479,3731873⟩,
  ⟨3444405,3731804⟩,
  ⟨3444330,3731735⟩,
  ⟨3444256,3731667⟩,
  ⟨3444181,3731598⟩,
  ⟨3444107,3731529⟩,
  ⟨3444032,3731460⟩,
  ⟨3443958,3731391⟩,
  ⟨3443883,3731323⟩,
  ⟨3443809,3731254⟩,
  ⟨3443734,3731185⟩,
  ⟨3443660,3731116⟩,
  ⟨3443585,3731047⟩
]

theorem screenA102700Block07296_07328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07296 screenA102700Boundary07328 screenA102700Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7296 screenA102700Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07328_07360 : List CellEndpoint := [
  ⟨3443511,3730979⟩,
  ⟨3443437,3730910⟩,
  ⟨3443362,3730841⟩,
  ⟨3443288,3730772⟩,
  ⟨3443213,3730704⟩,
  ⟨3443139,3730635⟩,
  ⟨3443065,3730566⟩,
  ⟨3442990,3730498⟩,
  ⟨3442916,3730429⟩,
  ⟨3442842,3730360⟩,
  ⟨3442767,3730292⟩,
  ⟨3442693,3730223⟩,
  ⟨3442619,3730154⟩,
  ⟨3442544,3730086⟩,
  ⟨3442470,3730017⟩,
  ⟨3442396,3729948⟩,
  ⟨3442321,3729880⟩,
  ⟨3442247,3729811⟩,
  ⟨3442173,3729743⟩,
  ⟨3442099,3729674⟩,
  ⟨3442024,3729605⟩,
  ⟨3441950,3729537⟩,
  ⟨3441876,3729468⟩,
  ⟨3441802,3729400⟩,
  ⟨3441727,3729331⟩,
  ⟨3441653,3729263⟩,
  ⟨3441579,3729194⟩,
  ⟨3441505,3729125⟩,
  ⟨3441431,3729057⟩,
  ⟨3441356,3728988⟩,
  ⟨3441282,3728920⟩,
  ⟨3441208,3728851⟩
]

theorem screenA102700Block07328_07360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07328 screenA102700Boundary07360 screenA102700Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7328 screenA102700Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07360_07392 : List CellEndpoint := [
  ⟨3441134,3728783⟩,
  ⟨3441060,3728714⟩,
  ⟨3440986,3728646⟩,
  ⟨3440912,3728577⟩,
  ⟨3440837,3728509⟩,
  ⟨3440763,3728441⟩,
  ⟨3440689,3728372⟩,
  ⟨3440615,3728304⟩,
  ⟨3440541,3728235⟩,
  ⟨3440467,3728167⟩,
  ⟨3440393,3728098⟩,
  ⟨3440319,3728030⟩,
  ⟨3440245,3727962⟩,
  ⟨3440171,3727893⟩,
  ⟨3440097,3727825⟩,
  ⟨3440023,3727757⟩,
  ⟨3439949,3727688⟩,
  ⟨3439875,3727620⟩,
  ⟨3439801,3727551⟩,
  ⟨3439727,3727483⟩,
  ⟨3439653,3727415⟩,
  ⟨3439579,3727346⟩,
  ⟨3439505,3727278⟩,
  ⟨3439431,3727210⟩,
  ⟨3439357,3727142⟩,
  ⟨3439283,3727073⟩,
  ⟨3439209,3727005⟩,
  ⟨3439135,3726937⟩,
  ⟨3439061,3726868⟩,
  ⟨3438987,3726800⟩,
  ⟨3438914,3726732⟩,
  ⟨3438840,3726664⟩
]

theorem screenA102700Block07360_07392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07360 screenA102700Boundary07392 screenA102700Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7360 screenA102700Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07392_07424 : List CellEndpoint := [
  ⟨3438766,3726595⟩,
  ⟨3438692,3726527⟩,
  ⟨3438618,3726459⟩,
  ⟨3438544,3726391⟩,
  ⟨3438470,3726323⟩,
  ⟨3438396,3726254⟩,
  ⟨3438323,3726186⟩,
  ⟨3438249,3726118⟩,
  ⟨3438175,3726050⟩,
  ⟨3438101,3725982⟩,
  ⟨3438027,3725914⟩,
  ⟨3437954,3725845⟩,
  ⟨3437880,3725777⟩,
  ⟨3437806,3725709⟩,
  ⟨3437732,3725641⟩,
  ⟨3437658,3725573⟩,
  ⟨3437585,3725505⟩,
  ⟨3437511,3725437⟩,
  ⟨3437437,3725369⟩,
  ⟨3437363,3725301⟩,
  ⟨3437290,3725233⟩,
  ⟨3437216,3725165⟩,
  ⟨3437142,3725096⟩,
  ⟨3437069,3725028⟩,
  ⟨3436995,3724960⟩,
  ⟨3436921,3724892⟩,
  ⟨3436847,3724824⟩,
  ⟨3436774,3724756⟩,
  ⟨3436700,3724688⟩,
  ⟨3436626,3724620⟩,
  ⟨3436553,3724552⟩,
  ⟨3436479,3724484⟩
]

theorem screenA102700Block07392_07424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07392 screenA102700Boundary07424 screenA102700Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7392 screenA102700Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07424_07456 : List CellEndpoint := [
  ⟨3436406,3724416⟩,
  ⟨3436332,3724348⟩,
  ⟨3436258,3724280⟩,
  ⟨3436185,3724213⟩,
  ⟨3436111,3724145⟩,
  ⟨3436038,3724077⟩,
  ⟨3435964,3724009⟩,
  ⟨3435890,3723941⟩,
  ⟨3435817,3723873⟩,
  ⟨3435743,3723805⟩,
  ⟨3435670,3723737⟩,
  ⟨3435596,3723669⟩,
  ⟨3435523,3723601⟩,
  ⟨3435449,3723533⟩,
  ⟨3435376,3723466⟩,
  ⟨3435302,3723398⟩,
  ⟨3435229,3723330⟩,
  ⟨3435155,3723262⟩,
  ⟨3435082,3723194⟩,
  ⟨3435008,3723126⟩,
  ⟨3434935,3723059⟩,
  ⟨3434861,3722991⟩,
  ⟨3434788,3722923⟩,
  ⟨3434714,3722855⟩,
  ⟨3434641,3722787⟩,
  ⟨3434568,3722720⟩,
  ⟨3434494,3722652⟩,
  ⟨3434421,3722584⟩,
  ⟨3434347,3722516⟩,
  ⟨3434274,3722449⟩,
  ⟨3434201,3722381⟩,
  ⟨3434127,3722313⟩
]

theorem screenA102700Block07424_07456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07424 screenA102700Boundary07456 screenA102700Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7424 screenA102700Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07456_07488 : List CellEndpoint := [
  ⟨3434054,3722246⟩,
  ⟨3433980,3722178⟩,
  ⟨3433907,3722110⟩,
  ⟨3433834,3722042⟩,
  ⟨3433760,3721975⟩,
  ⟨3433687,3721907⟩,
  ⟨3433614,3721839⟩,
  ⟨3433541,3721772⟩,
  ⟨3433467,3721704⟩,
  ⟨3433394,3721636⟩,
  ⟨3433321,3721569⟩,
  ⟨3433247,3721501⟩,
  ⟨3433174,3721434⟩,
  ⟨3433101,3721366⟩,
  ⟨3433028,3721298⟩,
  ⟨3432954,3721231⟩,
  ⟨3432881,3721163⟩,
  ⟨3432808,3721096⟩,
  ⟨3432735,3721028⟩,
  ⟨3432662,3720960⟩,
  ⟨3432588,3720893⟩,
  ⟨3432515,3720825⟩,
  ⟨3432442,3720758⟩,
  ⟨3432369,3720690⟩,
  ⟨3432296,3720623⟩,
  ⟨3432222,3720555⟩,
  ⟨3432149,3720488⟩,
  ⟨3432076,3720420⟩,
  ⟨3432003,3720353⟩,
  ⟨3431930,3720285⟩,
  ⟨3431857,3720218⟩,
  ⟨3431784,3720150⟩
]

theorem screenA102700Block07456_07488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07456 screenA102700Boundary07488 screenA102700Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7456 screenA102700Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07488_07520 : List CellEndpoint := [
  ⟨3431711,3720083⟩,
  ⟨3431638,3720015⟩,
  ⟨3431564,3719948⟩,
  ⟨3431491,3719881⟩,
  ⟨3431418,3719813⟩,
  ⟨3431345,3719746⟩,
  ⟨3431272,3719678⟩,
  ⟨3431199,3719611⟩,
  ⟨3431126,3719543⟩,
  ⟨3431053,3719476⟩,
  ⟨3430980,3719409⟩,
  ⟨3430907,3719341⟩,
  ⟨3430834,3719274⟩,
  ⟨3430761,3719207⟩,
  ⟨3430688,3719139⟩,
  ⟨3430615,3719072⟩,
  ⟨3430542,3719005⟩,
  ⟨3430469,3718937⟩,
  ⟨3430396,3718870⟩,
  ⟨3430323,3718803⟩,
  ⟨3430250,3718735⟩,
  ⟨3430177,3718668⟩,
  ⟨3430104,3718601⟩,
  ⟨3430031,3718533⟩,
  ⟨3429958,3718466⟩,
  ⟨3429885,3718399⟩,
  ⟨3429813,3718332⟩,
  ⟨3429740,3718264⟩,
  ⟨3429667,3718197⟩,
  ⟨3429594,3718130⟩,
  ⟨3429521,3718063⟩,
  ⟨3429448,3717995⟩
]

theorem screenA102700Block07488_07520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07488 screenA102700Boundary07520 screenA102700Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7488 screenA102700Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07520_07552 : List CellEndpoint := [
  ⟨3429375,3717928⟩,
  ⟨3429302,3717861⟩,
  ⟨3429230,3717794⟩,
  ⟨3429157,3717727⟩,
  ⟨3429084,3717660⟩,
  ⟨3429011,3717592⟩,
  ⟨3428938,3717525⟩,
  ⟨3428866,3717458⟩,
  ⟨3428793,3717391⟩,
  ⟨3428720,3717324⟩,
  ⟨3428647,3717257⟩,
  ⟨3428574,3717190⟩,
  ⟨3428502,3717122⟩,
  ⟨3428429,3717055⟩,
  ⟨3428356,3716988⟩,
  ⟨3428283,3716921⟩,
  ⟨3428211,3716854⟩,
  ⟨3428138,3716787⟩,
  ⟨3428065,3716720⟩,
  ⟨3427993,3716653⟩,
  ⟨3427920,3716586⟩,
  ⟨3427847,3716519⟩,
  ⟨3427774,3716452⟩,
  ⟨3427702,3716385⟩,
  ⟨3427629,3716318⟩,
  ⟨3427556,3716251⟩,
  ⟨3427484,3716184⟩,
  ⟨3427411,3716117⟩,
  ⟨3427339,3716050⟩,
  ⟨3427266,3715983⟩,
  ⟨3427193,3715916⟩,
  ⟨3427121,3715849⟩
]

theorem screenA102700Block07520_07552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07520 screenA102700Boundary07552 screenA102700Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7520 screenA102700Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07552_07584 : List CellEndpoint := [
  ⟨3427048,3715782⟩,
  ⟨3426976,3715715⟩,
  ⟨3426903,3715648⟩,
  ⟨3426830,3715581⟩,
  ⟨3426758,3715514⟩,
  ⟨3426685,3715447⟩,
  ⟨3426613,3715380⟩,
  ⟨3426540,3715313⟩,
  ⟨3426468,3715246⟩,
  ⟨3426395,3715179⟩,
  ⟨3426323,3715113⟩,
  ⟨3426250,3715046⟩,
  ⟨3426178,3714979⟩,
  ⟨3426105,3714912⟩,
  ⟨3426033,3714845⟩,
  ⟨3425960,3714778⟩,
  ⟨3425888,3714711⟩,
  ⟨3425815,3714645⟩,
  ⟨3425743,3714578⟩,
  ⟨3425670,3714511⟩,
  ⟨3425598,3714444⟩,
  ⟨3425525,3714377⟩,
  ⟨3425453,3714311⟩,
  ⟨3425381,3714244⟩,
  ⟨3425308,3714177⟩,
  ⟨3425236,3714110⟩,
  ⟨3425163,3714044⟩,
  ⟨3425091,3713977⟩,
  ⟨3425019,3713910⟩,
  ⟨3424946,3713843⟩,
  ⟨3424874,3713777⟩,
  ⟨3424802,3713710⟩
]

theorem screenA102700Block07552_07584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07552 screenA102700Boundary07584 screenA102700Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7552 screenA102700Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07584_07616 : List CellEndpoint := [
  ⟨3424729,3713643⟩,
  ⟨3424657,3713576⟩,
  ⟨3424585,3713510⟩,
  ⟨3424512,3713443⟩,
  ⟨3424440,3713376⟩,
  ⟨3424368,3713310⟩,
  ⟨3424295,3713243⟩,
  ⟨3424223,3713176⟩,
  ⟨3424151,3713110⟩,
  ⟨3424078,3713043⟩,
  ⟨3424006,3712977⟩,
  ⟨3423934,3712910⟩,
  ⟨3423862,3712843⟩,
  ⟨3423789,3712777⟩,
  ⟨3423717,3712710⟩,
  ⟨3423645,3712643⟩,
  ⟨3423573,3712577⟩,
  ⟨3423501,3712510⟩,
  ⟨3423428,3712444⟩,
  ⟨3423356,3712377⟩,
  ⟨3423284,3712311⟩,
  ⟨3423212,3712244⟩,
  ⟨3423140,3712178⟩,
  ⟨3423067,3712111⟩,
  ⟨3422995,3712044⟩,
  ⟨3422923,3711978⟩,
  ⟨3422851,3711911⟩,
  ⟨3422779,3711845⟩,
  ⟨3422707,3711778⟩,
  ⟨3422635,3711712⟩,
  ⟨3422562,3711645⟩,
  ⟨3422490,3711579⟩
]

theorem screenA102700Block07584_07616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07584 screenA102700Boundary07616 screenA102700Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7584 screenA102700Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07616_07648 : List CellEndpoint := [
  ⟨3422418,3711513⟩,
  ⟨3422346,3711446⟩,
  ⟨3422274,3711380⟩,
  ⟨3422202,3711313⟩,
  ⟨3422130,3711247⟩,
  ⟨3422058,3711180⟩,
  ⟨3421986,3711114⟩,
  ⟨3421914,3711048⟩,
  ⟨3421842,3710981⟩,
  ⟨3421770,3710915⟩,
  ⟨3421698,3710848⟩,
  ⟨3421626,3710782⟩,
  ⟨3421554,3710716⟩,
  ⟨3421482,3710649⟩,
  ⟨3421410,3710583⟩,
  ⟨3421338,3710517⟩,
  ⟨3421266,3710450⟩,
  ⟨3421194,3710384⟩,
  ⟨3421122,3710318⟩,
  ⟨3421050,3710251⟩,
  ⟨3420978,3710185⟩,
  ⟨3420906,3710119⟩,
  ⟨3420834,3710052⟩,
  ⟨3420762,3709986⟩,
  ⟨3420690,3709920⟩,
  ⟨3420618,3709853⟩,
  ⟨3420546,3709787⟩,
  ⟨3420474,3709721⟩,
  ⟨3420402,3709655⟩,
  ⟨3420331,3709588⟩,
  ⟨3420259,3709522⟩,
  ⟨3420187,3709456⟩
]

theorem screenA102700Block07616_07648 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07616 screenA102700Boundary07648 screenA102700Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7616 screenA102700Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07648_07680 : List CellEndpoint := [
  ⟨3420115,3709390⟩,
  ⟨3420043,3709324⟩,
  ⟨3419971,3709257⟩,
  ⟨3419900,3709191⟩,
  ⟨3419828,3709125⟩,
  ⟨3419756,3709059⟩,
  ⟨3419684,3708993⟩,
  ⟨3419612,3708926⟩,
  ⟨3419541,3708860⟩,
  ⟨3419469,3708794⟩,
  ⟨3419397,3708728⟩,
  ⟨3419325,3708662⟩,
  ⟨3419253,3708596⟩,
  ⟨3419182,3708530⟩,
  ⟨3419110,3708464⟩,
  ⟨3419038,3708397⟩,
  ⟨3418966,3708331⟩,
  ⟨3418895,3708265⟩,
  ⟨3418823,3708199⟩,
  ⟨3418751,3708133⟩,
  ⟨3418680,3708067⟩,
  ⟨3418608,3708001⟩,
  ⟨3418536,3707935⟩,
  ⟨3418465,3707869⟩,
  ⟨3418393,3707803⟩,
  ⟨3418321,3707737⟩,
  ⟨3418250,3707671⟩,
  ⟨3418178,3707605⟩,
  ⟨3418106,3707539⟩,
  ⟨3418035,3707473⟩,
  ⟨3417963,3707407⟩,
  ⟨3417891,3707341⟩
]

theorem screenA102700Block07648_07680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07648 screenA102700Boundary07680 screenA102700Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7648 screenA102700Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07168_07232 : List CellEndpoint := screenA102700Rows07168_07200++screenA102700Rows07200_07232
theorem screenA102700Block07168_07232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07168 screenA102700Boundary07232 screenA102700Rows07168_07232 :=
  screenA102700Block07168_07200.append screenA102700Block07200_07232

def screenA102700Rows07232_07296 : List CellEndpoint := screenA102700Rows07232_07264++screenA102700Rows07264_07296
theorem screenA102700Block07232_07296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07232 screenA102700Boundary07296 screenA102700Rows07232_07296 :=
  screenA102700Block07232_07264.append screenA102700Block07264_07296

def screenA102700Rows07168_07296 : List CellEndpoint := screenA102700Rows07168_07232++screenA102700Rows07232_07296
theorem screenA102700Block07168_07296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07168 screenA102700Boundary07296 screenA102700Rows07168_07296 :=
  screenA102700Block07168_07232.append screenA102700Block07232_07296

def screenA102700Rows07296_07360 : List CellEndpoint := screenA102700Rows07296_07328++screenA102700Rows07328_07360
theorem screenA102700Block07296_07360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07296 screenA102700Boundary07360 screenA102700Rows07296_07360 :=
  screenA102700Block07296_07328.append screenA102700Block07328_07360

def screenA102700Rows07360_07424 : List CellEndpoint := screenA102700Rows07360_07392++screenA102700Rows07392_07424
theorem screenA102700Block07360_07424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07360 screenA102700Boundary07424 screenA102700Rows07360_07424 :=
  screenA102700Block07360_07392.append screenA102700Block07392_07424

def screenA102700Rows07296_07424 : List CellEndpoint := screenA102700Rows07296_07360++screenA102700Rows07360_07424
theorem screenA102700Block07296_07424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07296 screenA102700Boundary07424 screenA102700Rows07296_07424 :=
  screenA102700Block07296_07360.append screenA102700Block07360_07424

def screenA102700Rows07168_07424 : List CellEndpoint := screenA102700Rows07168_07296++screenA102700Rows07296_07424
theorem screenA102700Block07168_07424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07168 screenA102700Boundary07424 screenA102700Rows07168_07424 :=
  screenA102700Block07168_07296.append screenA102700Block07296_07424

def screenA102700Rows07424_07488 : List CellEndpoint := screenA102700Rows07424_07456++screenA102700Rows07456_07488
theorem screenA102700Block07424_07488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07424 screenA102700Boundary07488 screenA102700Rows07424_07488 :=
  screenA102700Block07424_07456.append screenA102700Block07456_07488

def screenA102700Rows07488_07552 : List CellEndpoint := screenA102700Rows07488_07520++screenA102700Rows07520_07552
theorem screenA102700Block07488_07552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07488 screenA102700Boundary07552 screenA102700Rows07488_07552 :=
  screenA102700Block07488_07520.append screenA102700Block07520_07552

def screenA102700Rows07424_07552 : List CellEndpoint := screenA102700Rows07424_07488++screenA102700Rows07488_07552
theorem screenA102700Block07424_07552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07424 screenA102700Boundary07552 screenA102700Rows07424_07552 :=
  screenA102700Block07424_07488.append screenA102700Block07488_07552

def screenA102700Rows07552_07616 : List CellEndpoint := screenA102700Rows07552_07584++screenA102700Rows07584_07616
theorem screenA102700Block07552_07616 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07552 screenA102700Boundary07616 screenA102700Rows07552_07616 :=
  screenA102700Block07552_07584.append screenA102700Block07584_07616

def screenA102700Rows07616_07680 : List CellEndpoint := screenA102700Rows07616_07648++screenA102700Rows07648_07680
theorem screenA102700Block07616_07680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07616 screenA102700Boundary07680 screenA102700Rows07616_07680 :=
  screenA102700Block07616_07648.append screenA102700Block07648_07680

def screenA102700Rows07552_07680 : List CellEndpoint := screenA102700Rows07552_07616++screenA102700Rows07616_07680
theorem screenA102700Block07552_07680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07552 screenA102700Boundary07680 screenA102700Rows07552_07680 :=
  screenA102700Block07552_07616.append screenA102700Block07616_07680

def screenA102700Rows07424_07680 : List CellEndpoint := screenA102700Rows07424_07552++screenA102700Rows07552_07680
theorem screenA102700Block07424_07680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07424 screenA102700Boundary07680 screenA102700Rows07424_07680 :=
  screenA102700Block07424_07552.append screenA102700Block07552_07680

def screenA102700Rows07168_07680 : List CellEndpoint := screenA102700Rows07168_07424++screenA102700Rows07424_07680
theorem screenA102700Block07168_07680 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07168 screenA102700Boundary07680 screenA102700Rows07168_07680 :=
  screenA102700Block07168_07424.append screenA102700Block07424_07680

end V8.RealModel.ScreenGrid
