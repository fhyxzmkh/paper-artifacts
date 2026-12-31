import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows13824_13856 : List CellEndpoint := [
  ⟨3161419,3477686⟩,
  ⟨3161375,3477647⟩,
  ⟨3161330,3477609⟩,
  ⟨3161286,3477570⟩,
  ⟨3161242,3477531⟩,
  ⟨3161197,3477492⟩,
  ⟨3161153,3477454⟩,
  ⟨3161109,3477415⟩,
  ⟨3161064,3477376⟩,
  ⟨3161020,3477337⟩,
  ⟨3160976,3477298⟩,
  ⟨3160932,3477260⟩,
  ⟨3160887,3477221⟩,
  ⟨3160843,3477182⟩,
  ⟨3160799,3477143⟩,
  ⟨3160754,3477105⟩,
  ⟨3160710,3477066⟩,
  ⟨3160666,3477027⟩,
  ⟨3160622,3476988⟩,
  ⟨3160577,3476950⟩,
  ⟨3160533,3476911⟩,
  ⟨3160489,3476872⟩,
  ⟨3160444,3476834⟩,
  ⟨3160400,3476795⟩,
  ⟨3160356,3476756⟩,
  ⟨3160312,3476717⟩,
  ⟨3160267,3476679⟩,
  ⟨3160223,3476640⟩,
  ⟨3160179,3476601⟩,
  ⟨3160135,3476563⟩,
  ⟨3160090,3476524⟩,
  ⟨3160046,3476485⟩
]

theorem screenA135500Block13824_13856 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13824 screenA135500Boundary13856 screenA135500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13824 screenA135500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13856_13888 : List CellEndpoint := [
  ⟨3160002,3476446⟩,
  ⟨3159958,3476408⟩,
  ⟨3159913,3476369⟩,
  ⟨3159869,3476330⟩,
  ⟨3159825,3476292⟩,
  ⟨3159781,3476253⟩,
  ⟨3159736,3476214⟩,
  ⟨3159692,3476175⟩,
  ⟨3159648,3476137⟩,
  ⟨3159604,3476098⟩,
  ⟨3159560,3476059⟩,
  ⟨3159515,3476021⟩,
  ⟨3159471,3475982⟩,
  ⟨3159427,3475943⟩,
  ⟨3159383,3475905⟩,
  ⟨3159338,3475866⟩,
  ⟨3159294,3475827⟩,
  ⟨3159250,3475789⟩,
  ⟨3159206,3475750⟩,
  ⟨3159162,3475711⟩,
  ⟨3159117,3475673⟩,
  ⟨3159073,3475634⟩,
  ⟨3159029,3475595⟩,
  ⟨3158985,3475557⟩,
  ⟨3158941,3475518⟩,
  ⟨3158896,3475479⟩,
  ⟨3158852,3475441⟩,
  ⟨3158808,3475402⟩,
  ⟨3158764,3475364⟩,
  ⟨3158720,3475325⟩,
  ⟨3158676,3475286⟩,
  ⟨3158631,3475248⟩
]

theorem screenA135500Block13856_13888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13856 screenA135500Boundary13888 screenA135500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13856 screenA135500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13888_13920 : List CellEndpoint := [
  ⟨3158587,3475209⟩,
  ⟨3158543,3475170⟩,
  ⟨3158499,3475132⟩,
  ⟨3158455,3475093⟩,
  ⟨3158411,3475055⟩,
  ⟨3158366,3475016⟩,
  ⟨3158322,3474977⟩,
  ⟨3158278,3474939⟩,
  ⟨3158234,3474900⟩,
  ⟨3158190,3474861⟩,
  ⟨3158146,3474823⟩,
  ⟨3158102,3474784⟩,
  ⟨3158057,3474746⟩,
  ⟨3158013,3474707⟩,
  ⟨3157969,3474668⟩,
  ⟨3157925,3474630⟩,
  ⟨3157881,3474591⟩,
  ⟨3157837,3474553⟩,
  ⟨3157793,3474514⟩,
  ⟨3157749,3474475⟩,
  ⟨3157704,3474437⟩,
  ⟨3157660,3474398⟩,
  ⟨3157616,3474360⟩,
  ⟨3157572,3474321⟩,
  ⟨3157528,3474283⟩,
  ⟨3157484,3474244⟩,
  ⟨3157440,3474205⟩,
  ⟨3157396,3474167⟩,
  ⟨3157352,3474128⟩,
  ⟨3157307,3474090⟩,
  ⟨3157263,3474051⟩,
  ⟨3157219,3474013⟩
]

theorem screenA135500Block13888_13920 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13888 screenA135500Boundary13920 screenA135500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13888 screenA135500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13920_13952 : List CellEndpoint := [
  ⟨3157175,3473974⟩,
  ⟨3157131,3473936⟩,
  ⟨3157087,3473897⟩,
  ⟨3157043,3473858⟩,
  ⟨3156999,3473820⟩,
  ⟨3156955,3473781⟩,
  ⟨3156911,3473743⟩,
  ⟨3156867,3473704⟩,
  ⟨3156823,3473666⟩,
  ⟨3156778,3473627⟩,
  ⟨3156734,3473589⟩,
  ⟨3156690,3473550⟩,
  ⟨3156646,3473512⟩,
  ⟨3156602,3473473⟩,
  ⟨3156558,3473435⟩,
  ⟨3156514,3473396⟩,
  ⟨3156470,3473358⟩,
  ⟨3156426,3473319⟩,
  ⟨3156382,3473281⟩,
  ⟨3156338,3473242⟩,
  ⟨3156294,3473204⟩,
  ⟨3156250,3473165⟩,
  ⟨3156206,3473127⟩,
  ⟨3156162,3473088⟩,
  ⟨3156118,3473050⟩,
  ⟨3156074,3473011⟩,
  ⟨3156030,3472973⟩,
  ⟨3155986,3472934⟩,
  ⟨3155942,3472896⟩,
  ⟨3155898,3472857⟩,
  ⟨3155854,3472819⟩,
  ⟨3155809,3472780⟩
]

theorem screenA135500Block13920_13952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13920 screenA135500Boundary13952 screenA135500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13920 screenA135500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13952_13984 : List CellEndpoint := [
  ⟨3155765,3472742⟩,
  ⟨3155721,3472703⟩,
  ⟨3155677,3472665⟩,
  ⟨3155633,3472626⟩,
  ⟨3155589,3472588⟩,
  ⟨3155545,3472549⟩,
  ⟨3155501,3472511⟩,
  ⟨3155457,3472472⟩,
  ⟨3155413,3472434⟩,
  ⟨3155369,3472395⟩,
  ⟨3155325,3472357⟩,
  ⟨3155281,3472319⟩,
  ⟨3155237,3472280⟩,
  ⟨3155193,3472242⟩,
  ⟨3155149,3472203⟩,
  ⟨3155105,3472165⟩,
  ⟨3155061,3472126⟩,
  ⟨3155017,3472088⟩,
  ⟨3154973,3472049⟩,
  ⟨3154929,3472011⟩,
  ⟨3154886,3471973⟩,
  ⟨3154842,3471934⟩,
  ⟨3154798,3471896⟩,
  ⟨3154754,3471857⟩,
  ⟨3154710,3471819⟩,
  ⟨3154666,3471781⟩,
  ⟨3154622,3471742⟩,
  ⟨3154578,3471704⟩,
  ⟨3154534,3471665⟩,
  ⟨3154490,3471627⟩,
  ⟨3154446,3471588⟩,
  ⟨3154402,3471550⟩
]

theorem screenA135500Block13952_13984 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13952 screenA135500Boundary13984 screenA135500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13952 screenA135500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13984_14016 : List CellEndpoint := [
  ⟨3154358,3471512⟩,
  ⟨3154314,3471473⟩,
  ⟨3154270,3471435⟩,
  ⟨3154226,3471396⟩,
  ⟨3154182,3471358⟩,
  ⟨3154138,3471320⟩,
  ⟨3154094,3471281⟩,
  ⟨3154050,3471243⟩,
  ⟨3154006,3471205⟩,
  ⟨3153963,3471166⟩,
  ⟨3153919,3471128⟩,
  ⟨3153875,3471089⟩,
  ⟨3153831,3471051⟩,
  ⟨3153787,3471013⟩,
  ⟨3153743,3470974⟩,
  ⟨3153699,3470936⟩,
  ⟨3153655,3470898⟩,
  ⟨3153611,3470859⟩,
  ⟨3153567,3470821⟩,
  ⟨3153523,3470783⟩,
  ⟨3153480,3470744⟩,
  ⟨3153436,3470706⟩,
  ⟨3153392,3470667⟩,
  ⟨3153348,3470629⟩,
  ⟨3153304,3470591⟩,
  ⟨3153260,3470552⟩,
  ⟨3153216,3470514⟩,
  ⟨3153172,3470476⟩,
  ⟨3153128,3470437⟩,
  ⟨3153085,3470399⟩,
  ⟨3153041,3470361⟩,
  ⟨3152997,3470322⟩
]

theorem screenA135500Block13984_14016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13984 screenA135500Boundary14016 screenA135500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13984 screenA135500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14016_14048 : List CellEndpoint := [
  ⟨3152953,3470284⟩,
  ⟨3152909,3470246⟩,
  ⟨3152865,3470207⟩,
  ⟨3152821,3470169⟩,
  ⟨3152777,3470131⟩,
  ⟨3152734,3470093⟩,
  ⟨3152690,3470054⟩,
  ⟨3152646,3470016⟩,
  ⟨3152602,3469978⟩,
  ⟨3152558,3469939⟩,
  ⟨3152514,3469901⟩,
  ⟨3152470,3469863⟩,
  ⟨3152427,3469824⟩,
  ⟨3152383,3469786⟩,
  ⟨3152339,3469748⟩,
  ⟨3152295,3469710⟩,
  ⟨3152251,3469671⟩,
  ⟨3152207,3469633⟩,
  ⟨3152164,3469595⟩,
  ⟨3152120,3469556⟩,
  ⟨3152076,3469518⟩,
  ⟨3152032,3469480⟩,
  ⟨3151988,3469442⟩,
  ⟨3151944,3469403⟩,
  ⟨3151901,3469365⟩,
  ⟨3151857,3469327⟩,
  ⟨3151813,3469288⟩,
  ⟨3151769,3469250⟩,
  ⟨3151725,3469212⟩,
  ⟨3151682,3469174⟩,
  ⟨3151638,3469135⟩,
  ⟨3151594,3469097⟩
]

theorem screenA135500Block14016_14048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14016 screenA135500Boundary14048 screenA135500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14016 screenA135500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14048_14080 : List CellEndpoint := [
  ⟨3151550,3469059⟩,
  ⟨3151506,3469021⟩,
  ⟨3151463,3468982⟩,
  ⟨3151419,3468944⟩,
  ⟨3151375,3468906⟩,
  ⟨3151331,3468868⟩,
  ⟨3151287,3468829⟩,
  ⟨3151244,3468791⟩,
  ⟨3151200,3468753⟩,
  ⟨3151156,3468715⟩,
  ⟨3151112,3468677⟩,
  ⟨3151069,3468638⟩,
  ⟨3151025,3468600⟩,
  ⟨3150981,3468562⟩,
  ⟨3150937,3468524⟩,
  ⟨3150893,3468485⟩,
  ⟨3150850,3468447⟩,
  ⟨3150806,3468409⟩,
  ⟨3150762,3468371⟩,
  ⟨3150718,3468333⟩,
  ⟨3150675,3468294⟩,
  ⟨3150631,3468256⟩,
  ⟨3150587,3468218⟩,
  ⟨3150543,3468180⟩,
  ⟨3150500,3468142⟩,
  ⟨3150456,3468103⟩,
  ⟨3150412,3468065⟩,
  ⟨3150368,3468027⟩,
  ⟨3150325,3467989⟩,
  ⟨3150281,3467951⟩,
  ⟨3150237,3467913⟩,
  ⟨3150193,3467874⟩
]

theorem screenA135500Block14048_14080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14048 screenA135500Boundary14080 screenA135500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14048 screenA135500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14080_14112 : List CellEndpoint := [
  ⟨3150150,3467836⟩,
  ⟨3150106,3467798⟩,
  ⟨3150062,3467760⟩,
  ⟨3150019,3467722⟩,
  ⟨3149975,3467684⟩,
  ⟨3149931,3467645⟩,
  ⟨3149887,3467607⟩,
  ⟨3149844,3467569⟩,
  ⟨3149800,3467531⟩,
  ⟨3149756,3467493⟩,
  ⟨3149713,3467455⟩,
  ⟨3149669,3467416⟩,
  ⟨3149625,3467378⟩,
  ⟨3149581,3467340⟩,
  ⟨3149538,3467302⟩,
  ⟨3149494,3467264⟩,
  ⟨3149450,3467226⟩,
  ⟨3149407,3467188⟩,
  ⟨3149363,3467149⟩,
  ⟨3149319,3467111⟩,
  ⟨3149276,3467073⟩,
  ⟨3149232,3467035⟩,
  ⟨3149188,3466997⟩,
  ⟨3149145,3466959⟩,
  ⟨3149101,3466921⟩,
  ⟨3149057,3466883⟩,
  ⟨3149013,3466844⟩,
  ⟨3148970,3466806⟩,
  ⟨3148926,3466768⟩,
  ⟨3148882,3466730⟩,
  ⟨3148839,3466692⟩,
  ⟨3148795,3466654⟩
]

theorem screenA135500Block14080_14112 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14080 screenA135500Boundary14112 screenA135500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14080 screenA135500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14112_14144 : List CellEndpoint := [
  ⟨3148752,3466616⟩,
  ⟨3148708,3466578⟩,
  ⟨3148664,3466540⟩,
  ⟨3148621,3466502⟩,
  ⟨3148577,3466463⟩,
  ⟨3148533,3466425⟩,
  ⟨3148490,3466387⟩,
  ⟨3148446,3466349⟩,
  ⟨3148402,3466311⟩,
  ⟨3148359,3466273⟩,
  ⟨3148315,3466235⟩,
  ⟨3148271,3466197⟩,
  ⟨3148228,3466159⟩,
  ⟨3148184,3466121⟩,
  ⟨3148141,3466083⟩,
  ⟨3148097,3466045⟩,
  ⟨3148053,3466007⟩,
  ⟨3148010,3465969⟩,
  ⟨3147966,3465930⟩,
  ⟨3147922,3465892⟩,
  ⟨3147879,3465854⟩,
  ⟨3147835,3465816⟩,
  ⟨3147792,3465778⟩,
  ⟨3147748,3465740⟩,
  ⟨3147704,3465702⟩,
  ⟨3147661,3465664⟩,
  ⟨3147617,3465626⟩,
  ⟨3147574,3465588⟩,
  ⟨3147530,3465550⟩,
  ⟨3147486,3465512⟩,
  ⟨3147443,3465474⟩,
  ⟨3147399,3465436⟩
]

theorem screenA135500Block14112_14144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14112 screenA135500Boundary14144 screenA135500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14112 screenA135500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14144_14176 : List CellEndpoint := [
  ⟨3147356,3465398⟩,
  ⟨3147312,3465360⟩,
  ⟨3147269,3465322⟩,
  ⟨3147225,3465284⟩,
  ⟨3147181,3465246⟩,
  ⟨3147138,3465208⟩,
  ⟨3147094,3465170⟩,
  ⟨3147051,3465132⟩,
  ⟨3147007,3465094⟩,
  ⟨3146964,3465056⟩,
  ⟨3146920,3465018⟩,
  ⟨3146876,3464980⟩,
  ⟨3146833,3464942⟩,
  ⟨3146789,3464904⟩,
  ⟨3146746,3464866⟩,
  ⟨3146702,3464828⟩,
  ⟨3146659,3464790⟩,
  ⟨3146615,3464752⟩,
  ⟨3146572,3464714⟩,
  ⟨3146528,3464676⟩,
  ⟨3146485,3464638⟩,
  ⟨3146441,3464600⟩,
  ⟨3146398,3464562⟩,
  ⟨3146354,3464524⟩,
  ⟨3146310,3464486⟩,
  ⟨3146267,3464448⟩,
  ⟨3146223,3464410⟩,
  ⟨3146180,3464372⟩,
  ⟨3146136,3464334⟩,
  ⟨3146093,3464296⟩,
  ⟨3146049,3464258⟩,
  ⟨3146006,3464220⟩
]

theorem screenA135500Block14144_14176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14144 screenA135500Boundary14176 screenA135500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14144 screenA135500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14176_14208 : List CellEndpoint := [
  ⟨3145962,3464182⟩,
  ⟨3145919,3464144⟩,
  ⟨3145875,3464106⟩,
  ⟨3145832,3464068⟩,
  ⟨3145788,3464031⟩,
  ⟨3145745,3463993⟩,
  ⟨3145701,3463955⟩,
  ⟨3145658,3463917⟩,
  ⟨3145614,3463879⟩,
  ⟨3145571,3463841⟩,
  ⟨3145527,3463803⟩,
  ⟨3145484,3463765⟩,
  ⟨3145440,3463727⟩,
  ⟨3145397,3463689⟩,
  ⟨3145353,3463651⟩,
  ⟨3145310,3463613⟩,
  ⟨3145266,3463575⟩,
  ⟨3145223,3463537⟩,
  ⟨3145179,3463500⟩,
  ⟨3145136,3463462⟩,
  ⟨3145093,3463424⟩,
  ⟨3145049,3463386⟩,
  ⟨3145006,3463348⟩,
  ⟨3144962,3463310⟩,
  ⟨3144919,3463272⟩,
  ⟨3144875,3463234⟩,
  ⟨3144832,3463196⟩,
  ⟨3144788,3463158⟩,
  ⟨3144745,3463121⟩,
  ⟨3144701,3463083⟩,
  ⟨3144658,3463045⟩,
  ⟨3144614,3463007⟩
]

theorem screenA135500Block14176_14208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14176 screenA135500Boundary14208 screenA135500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14176 screenA135500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14208_14240 : List CellEndpoint := [
  ⟨3144571,3462969⟩,
  ⟨3144528,3462931⟩,
  ⟨3144484,3462893⟩,
  ⟨3144441,3462855⟩,
  ⟨3144397,3462818⟩,
  ⟨3144354,3462780⟩,
  ⟨3144310,3462742⟩,
  ⟨3144267,3462704⟩,
  ⟨3144224,3462666⟩,
  ⟨3144180,3462628⟩,
  ⟨3144137,3462590⟩,
  ⟨3144093,3462553⟩,
  ⟨3144050,3462515⟩,
  ⟨3144006,3462477⟩,
  ⟨3143963,3462439⟩,
  ⟨3143920,3462401⟩,
  ⟨3143876,3462363⟩,
  ⟨3143833,3462326⟩,
  ⟨3143789,3462288⟩,
  ⟨3143746,3462250⟩,
  ⟨3143703,3462212⟩,
  ⟨3143659,3462174⟩,
  ⟨3143616,3462136⟩,
  ⟨3143572,3462099⟩,
  ⟨3143529,3462061⟩,
  ⟨3143486,3462023⟩,
  ⟨3143442,3461985⟩,
  ⟨3143399,3461947⟩,
  ⟨3143355,3461909⟩,
  ⟨3143312,3461872⟩,
  ⟨3143269,3461834⟩,
  ⟨3143225,3461796⟩
]

theorem screenA135500Block14208_14240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14208 screenA135500Boundary14240 screenA135500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14208 screenA135500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14240_14272 : List CellEndpoint := [
  ⟨3143182,3461758⟩,
  ⟨3143139,3461720⟩,
  ⟨3143095,3461683⟩,
  ⟨3143052,3461645⟩,
  ⟨3143008,3461607⟩,
  ⟨3142965,3461569⟩,
  ⟨3142922,3461531⟩,
  ⟨3142878,3461494⟩,
  ⟨3142835,3461456⟩,
  ⟨3142792,3461418⟩,
  ⟨3142748,3461380⟩,
  ⟨3142705,3461343⟩,
  ⟨3142662,3461305⟩,
  ⟨3142618,3461267⟩,
  ⟨3142575,3461229⟩,
  ⟨3142532,3461191⟩,
  ⟨3142488,3461154⟩,
  ⟨3142445,3461116⟩,
  ⟨3142402,3461078⟩,
  ⟨3142358,3461040⟩,
  ⟨3142315,3461003⟩,
  ⟨3142272,3460965⟩,
  ⟨3142228,3460927⟩,
  ⟨3142185,3460889⟩,
  ⟨3142142,3460852⟩,
  ⟨3142098,3460814⟩,
  ⟨3142055,3460776⟩,
  ⟨3142012,3460738⟩,
  ⟨3141968,3460701⟩,
  ⟨3141925,3460663⟩,
  ⟨3141882,3460625⟩,
  ⟨3141838,3460587⟩
]

theorem screenA135500Block14240_14272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14240 screenA135500Boundary14272 screenA135500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14240 screenA135500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14272_14304 : List CellEndpoint := [
  ⟨3141795,3460550⟩,
  ⟨3141752,3460512⟩,
  ⟨3141709,3460474⟩,
  ⟨3141665,3460437⟩,
  ⟨3141622,3460399⟩,
  ⟨3141579,3460361⟩,
  ⟨3141535,3460323⟩,
  ⟨3141492,3460286⟩,
  ⟨3141449,3460248⟩,
  ⟨3141406,3460210⟩,
  ⟨3141362,3460173⟩,
  ⟨3141319,3460135⟩,
  ⟨3141276,3460097⟩,
  ⟨3141232,3460059⟩,
  ⟨3141189,3460022⟩,
  ⟨3141146,3459984⟩,
  ⟨3141103,3459946⟩,
  ⟨3141059,3459909⟩,
  ⟨3141016,3459871⟩,
  ⟨3140973,3459833⟩,
  ⟨3140930,3459796⟩,
  ⟨3140886,3459758⟩,
  ⟨3140843,3459720⟩,
  ⟨3140800,3459683⟩,
  ⟨3140757,3459645⟩,
  ⟨3140713,3459607⟩,
  ⟨3140670,3459570⟩,
  ⟨3140627,3459532⟩,
  ⟨3140584,3459494⟩,
  ⟨3140540,3459457⟩,
  ⟨3140497,3459419⟩,
  ⟨3140454,3459381⟩
]

theorem screenA135500Block14272_14304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14272 screenA135500Boundary14304 screenA135500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14272 screenA135500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14304_14336 : List CellEndpoint := [
  ⟨3140411,3459344⟩,
  ⟨3140367,3459306⟩,
  ⟨3140324,3459268⟩,
  ⟨3140281,3459231⟩,
  ⟨3140238,3459193⟩,
  ⟨3140195,3459155⟩,
  ⟨3140151,3459118⟩,
  ⟨3140108,3459080⟩,
  ⟨3140065,3459042⟩,
  ⟨3140022,3459005⟩,
  ⟨3139979,3458967⟩,
  ⟨3139935,3458929⟩,
  ⟨3139892,3458892⟩,
  ⟨3139849,3458854⟩,
  ⟨3139806,3458817⟩,
  ⟨3139763,3458779⟩,
  ⟨3139719,3458741⟩,
  ⟨3139676,3458704⟩,
  ⟨3139633,3458666⟩,
  ⟨3139590,3458628⟩,
  ⟨3139547,3458591⟩,
  ⟨3139503,3458553⟩,
  ⟨3139460,3458516⟩,
  ⟨3139417,3458478⟩,
  ⟨3139374,3458440⟩,
  ⟨3139331,3458403⟩,
  ⟨3139288,3458365⟩,
  ⟨3139244,3458328⟩,
  ⟨3139201,3458290⟩,
  ⟨3139158,3458252⟩,
  ⟨3139115,3458215⟩,
  ⟨3139072,3458177⟩
]

theorem screenA135500Block14304_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14304 screenA135500Boundary14336 screenA135500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14304 screenA135500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13824_13888 : List CellEndpoint := screenA135500Rows13824_13856++screenA135500Rows13856_13888
theorem screenA135500Block13824_13888 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13824 screenA135500Boundary13888 screenA135500Rows13824_13888 :=
  screenA135500Block13824_13856.append screenA135500Block13856_13888

def screenA135500Rows13888_13952 : List CellEndpoint := screenA135500Rows13888_13920++screenA135500Rows13920_13952
theorem screenA135500Block13888_13952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13888 screenA135500Boundary13952 screenA135500Rows13888_13952 :=
  screenA135500Block13888_13920.append screenA135500Block13920_13952

def screenA135500Rows13824_13952 : List CellEndpoint := screenA135500Rows13824_13888++screenA135500Rows13888_13952
theorem screenA135500Block13824_13952 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13824 screenA135500Boundary13952 screenA135500Rows13824_13952 :=
  screenA135500Block13824_13888.append screenA135500Block13888_13952

def screenA135500Rows13952_14016 : List CellEndpoint := screenA135500Rows13952_13984++screenA135500Rows13984_14016
theorem screenA135500Block13952_14016 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13952 screenA135500Boundary14016 screenA135500Rows13952_14016 :=
  screenA135500Block13952_13984.append screenA135500Block13984_14016

def screenA135500Rows14016_14080 : List CellEndpoint := screenA135500Rows14016_14048++screenA135500Rows14048_14080
theorem screenA135500Block14016_14080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14016 screenA135500Boundary14080 screenA135500Rows14016_14080 :=
  screenA135500Block14016_14048.append screenA135500Block14048_14080

def screenA135500Rows13952_14080 : List CellEndpoint := screenA135500Rows13952_14016++screenA135500Rows14016_14080
theorem screenA135500Block13952_14080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13952 screenA135500Boundary14080 screenA135500Rows13952_14080 :=
  screenA135500Block13952_14016.append screenA135500Block14016_14080

def screenA135500Rows13824_14080 : List CellEndpoint := screenA135500Rows13824_13952++screenA135500Rows13952_14080
theorem screenA135500Block13824_14080 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13824 screenA135500Boundary14080 screenA135500Rows13824_14080 :=
  screenA135500Block13824_13952.append screenA135500Block13952_14080

def screenA135500Rows14080_14144 : List CellEndpoint := screenA135500Rows14080_14112++screenA135500Rows14112_14144
theorem screenA135500Block14080_14144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14080 screenA135500Boundary14144 screenA135500Rows14080_14144 :=
  screenA135500Block14080_14112.append screenA135500Block14112_14144

def screenA135500Rows14144_14208 : List CellEndpoint := screenA135500Rows14144_14176++screenA135500Rows14176_14208
theorem screenA135500Block14144_14208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14144 screenA135500Boundary14208 screenA135500Rows14144_14208 :=
  screenA135500Block14144_14176.append screenA135500Block14176_14208

def screenA135500Rows14080_14208 : List CellEndpoint := screenA135500Rows14080_14144++screenA135500Rows14144_14208
theorem screenA135500Block14080_14208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14080 screenA135500Boundary14208 screenA135500Rows14080_14208 :=
  screenA135500Block14080_14144.append screenA135500Block14144_14208

def screenA135500Rows14208_14272 : List CellEndpoint := screenA135500Rows14208_14240++screenA135500Rows14240_14272
theorem screenA135500Block14208_14272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14208 screenA135500Boundary14272 screenA135500Rows14208_14272 :=
  screenA135500Block14208_14240.append screenA135500Block14240_14272

def screenA135500Rows14272_14336 : List CellEndpoint := screenA135500Rows14272_14304++screenA135500Rows14304_14336
theorem screenA135500Block14272_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14272 screenA135500Boundary14336 screenA135500Rows14272_14336 :=
  screenA135500Block14272_14304.append screenA135500Block14304_14336

def screenA135500Rows14208_14336 : List CellEndpoint := screenA135500Rows14208_14272++screenA135500Rows14272_14336
theorem screenA135500Block14208_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14208 screenA135500Boundary14336 screenA135500Rows14208_14336 :=
  screenA135500Block14208_14272.append screenA135500Block14272_14336

def screenA135500Rows14080_14336 : List CellEndpoint := screenA135500Rows14080_14208++screenA135500Rows14208_14336
theorem screenA135500Block14080_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14080 screenA135500Boundary14336 screenA135500Rows14080_14336 :=
  screenA135500Block14080_14208.append screenA135500Block14208_14336

def screenA135500Rows13824_14336 : List CellEndpoint := screenA135500Rows13824_14080++screenA135500Rows14080_14336
theorem screenA135500Block13824_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13824 screenA135500Boundary14336 screenA135500Rows13824_14336 :=
  screenA135500Block13824_14080.append screenA135500Block14080_14336

end V8.RealModel.ScreenGrid
