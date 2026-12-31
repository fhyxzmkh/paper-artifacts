import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows13312_13344 : List CellEndpoint := [
  ⟨3092309,3414996⟩,
  ⟨3092262,3414955⟩,
  ⟨3092215,3414915⟩,
  ⟨3092168,3414874⟩,
  ⟨3092121,3414833⟩,
  ⟨3092074,3414792⟩,
  ⟨3092027,3414751⟩,
  ⟨3091980,3414710⟩,
  ⟨3091933,3414669⟩,
  ⟨3091886,3414628⟩,
  ⟨3091839,3414587⟩,
  ⟨3091792,3414546⟩,
  ⟨3091744,3414505⟩,
  ⟨3091697,3414465⟩,
  ⟨3091650,3414424⟩,
  ⟨3091603,3414383⟩,
  ⟨3091556,3414342⟩,
  ⟨3091509,3414301⟩,
  ⟨3091462,3414260⟩,
  ⟨3091415,3414219⟩,
  ⟨3091368,3414178⟩,
  ⟨3091321,3414138⟩,
  ⟨3091274,3414097⟩,
  ⟨3091227,3414056⟩,
  ⟨3091180,3414015⟩,
  ⟨3091133,3413974⟩,
  ⟨3091086,3413933⟩,
  ⟨3091039,3413892⟩,
  ⟨3090992,3413852⟩,
  ⟨3090945,3413811⟩,
  ⟨3090898,3413770⟩,
  ⟨3090851,3413729⟩
]

theorem screenA101300Block13312_13344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13312 screenA101300Boundary13344 screenA101300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13312 screenA101300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13344_13376 : List CellEndpoint := [
  ⟨3090804,3413688⟩,
  ⟨3090757,3413647⟩,
  ⟨3090710,3413607⟩,
  ⟨3090663,3413566⟩,
  ⟨3090616,3413525⟩,
  ⟨3090569,3413484⟩,
  ⟨3090522,3413443⟩,
  ⟨3090475,3413402⟩,
  ⟨3090428,3413362⟩,
  ⟨3090381,3413321⟩,
  ⟨3090334,3413280⟩,
  ⟨3090287,3413239⟩,
  ⟨3090240,3413198⟩,
  ⟨3090193,3413158⟩,
  ⟨3090146,3413117⟩,
  ⟨3090100,3413076⟩,
  ⟨3090053,3413035⟩,
  ⟨3090006,3412994⟩,
  ⟨3089959,3412954⟩,
  ⟨3089912,3412913⟩,
  ⟨3089865,3412872⟩,
  ⟨3089818,3412831⟩,
  ⟨3089771,3412790⟩,
  ⟨3089724,3412750⟩,
  ⟨3089677,3412709⟩,
  ⟨3089630,3412668⟩,
  ⟨3089583,3412627⟩,
  ⟨3089536,3412587⟩,
  ⟨3089489,3412546⟩,
  ⟨3089442,3412505⟩,
  ⟨3089396,3412464⟩,
  ⟨3089349,3412423⟩
]

theorem screenA101300Block13344_13376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13344 screenA101300Boundary13376 screenA101300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13344 screenA101300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13376_13408 : List CellEndpoint := [
  ⟨3089302,3412383⟩,
  ⟨3089255,3412342⟩,
  ⟨3089208,3412301⟩,
  ⟨3089161,3412260⟩,
  ⟨3089114,3412220⟩,
  ⟨3089067,3412179⟩,
  ⟨3089020,3412138⟩,
  ⟨3088973,3412097⟩,
  ⟨3088927,3412057⟩,
  ⟨3088880,3412016⟩,
  ⟨3088833,3411975⟩,
  ⟨3088786,3411935⟩,
  ⟨3088739,3411894⟩,
  ⟨3088692,3411853⟩,
  ⟨3088645,3411812⟩,
  ⟨3088598,3411772⟩,
  ⟨3088551,3411731⟩,
  ⟨3088505,3411690⟩,
  ⟨3088458,3411650⟩,
  ⟨3088411,3411609⟩,
  ⟨3088364,3411568⟩,
  ⟨3088317,3411527⟩,
  ⟨3088270,3411487⟩,
  ⟨3088223,3411446⟩,
  ⟨3088177,3411405⟩,
  ⟨3088130,3411365⟩,
  ⟨3088083,3411324⟩,
  ⟨3088036,3411283⟩,
  ⟨3087989,3411243⟩,
  ⟨3087942,3411202⟩,
  ⟨3087895,3411161⟩,
  ⟨3087849,3411121⟩
]

theorem screenA101300Block13376_13408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13376 screenA101300Boundary13408 screenA101300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13376 screenA101300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13408_13440 : List CellEndpoint := [
  ⟨3087802,3411080⟩,
  ⟨3087755,3411039⟩,
  ⟨3087708,3410999⟩,
  ⟨3087661,3410958⟩,
  ⟨3087614,3410917⟩,
  ⟨3087568,3410877⟩,
  ⟨3087521,3410836⟩,
  ⟨3087474,3410795⟩,
  ⟨3087427,3410755⟩,
  ⟨3087380,3410714⟩,
  ⟨3087334,3410673⟩,
  ⟨3087287,3410633⟩,
  ⟨3087240,3410592⟩,
  ⟨3087193,3410551⟩,
  ⟨3087146,3410511⟩,
  ⟨3087100,3410470⟩,
  ⟨3087053,3410430⟩,
  ⟨3087006,3410389⟩,
  ⟨3086959,3410348⟩,
  ⟨3086912,3410308⟩,
  ⟨3086866,3410267⟩,
  ⟨3086819,3410226⟩,
  ⟨3086772,3410186⟩,
  ⟨3086725,3410145⟩,
  ⟨3086678,3410105⟩,
  ⟨3086632,3410064⟩,
  ⟨3086585,3410023⟩,
  ⟨3086538,3409983⟩,
  ⟨3086491,3409942⟩,
  ⟨3086445,3409902⟩,
  ⟨3086398,3409861⟩,
  ⟨3086351,3409820⟩
]

theorem screenA101300Block13408_13440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13408 screenA101300Boundary13440 screenA101300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13408 screenA101300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13440_13472 : List CellEndpoint := [
  ⟨3086304,3409780⟩,
  ⟨3086258,3409739⟩,
  ⟨3086211,3409699⟩,
  ⟨3086164,3409658⟩,
  ⟨3086117,3409617⟩,
  ⟨3086071,3409577⟩,
  ⟨3086024,3409536⟩,
  ⟨3085977,3409496⟩,
  ⟨3085930,3409455⟩,
  ⟨3085884,3409415⟩,
  ⟨3085837,3409374⟩,
  ⟨3085790,3409333⟩,
  ⟨3085743,3409293⟩,
  ⟨3085697,3409252⟩,
  ⟨3085650,3409212⟩,
  ⟨3085603,3409171⟩,
  ⟨3085557,3409131⟩,
  ⟨3085510,3409090⟩,
  ⟨3085463,3409050⟩,
  ⟨3085416,3409009⟩,
  ⟨3085370,3408969⟩,
  ⟨3085323,3408928⟩,
  ⟨3085276,3408887⟩,
  ⟨3085230,3408847⟩,
  ⟨3085183,3408806⟩,
  ⟨3085136,3408766⟩,
  ⟨3085090,3408725⟩,
  ⟨3085043,3408685⟩,
  ⟨3084996,3408644⟩,
  ⟨3084950,3408604⟩,
  ⟨3084903,3408563⟩,
  ⟨3084856,3408523⟩
]

theorem screenA101300Block13440_13472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13440 screenA101300Boundary13472 screenA101300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13440 screenA101300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13472_13504 : List CellEndpoint := [
  ⟨3084809,3408482⟩,
  ⟨3084763,3408442⟩,
  ⟨3084716,3408401⟩,
  ⟨3084669,3408361⟩,
  ⟨3084623,3408320⟩,
  ⟨3084576,3408280⟩,
  ⟨3084530,3408239⟩,
  ⟨3084483,3408199⟩,
  ⟨3084436,3408158⟩,
  ⟨3084390,3408118⟩,
  ⟨3084343,3408077⟩,
  ⟨3084296,3408037⟩,
  ⟨3084250,3407996⟩,
  ⟨3084203,3407956⟩,
  ⟨3084156,3407916⟩,
  ⟨3084110,3407875⟩,
  ⟨3084063,3407835⟩,
  ⟨3084016,3407794⟩,
  ⟨3083970,3407754⟩,
  ⟨3083923,3407713⟩,
  ⟨3083877,3407673⟩,
  ⟨3083830,3407632⟩,
  ⟨3083783,3407592⟩,
  ⟨3083737,3407551⟩,
  ⟨3083690,3407511⟩,
  ⟨3083643,3407471⟩,
  ⟨3083597,3407430⟩,
  ⟨3083550,3407390⟩,
  ⟨3083504,3407349⟩,
  ⟨3083457,3407309⟩,
  ⟨3083410,3407268⟩,
  ⟨3083364,3407228⟩
]

theorem screenA101300Block13472_13504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13472 screenA101300Boundary13504 screenA101300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13472 screenA101300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13504_13536 : List CellEndpoint := [
  ⟨3083317,3407188⟩,
  ⟨3083271,3407147⟩,
  ⟨3083224,3407107⟩,
  ⟨3083177,3407066⟩,
  ⟨3083131,3407026⟩,
  ⟨3083084,3406985⟩,
  ⟨3083038,3406945⟩,
  ⟨3082991,3406905⟩,
  ⟨3082945,3406864⟩,
  ⟨3082898,3406824⟩,
  ⟨3082851,3406783⟩,
  ⟨3082805,3406743⟩,
  ⟨3082758,3406703⟩,
  ⟨3082712,3406662⟩,
  ⟨3082665,3406622⟩,
  ⟨3082619,3406581⟩,
  ⟨3082572,3406541⟩,
  ⟨3082525,3406501⟩,
  ⟨3082479,3406460⟩,
  ⟨3082432,3406420⟩,
  ⟨3082386,3406380⟩,
  ⟨3082339,3406339⟩,
  ⟨3082293,3406299⟩,
  ⟨3082246,3406258⟩,
  ⟨3082200,3406218⟩,
  ⟨3082153,3406178⟩,
  ⟨3082107,3406137⟩,
  ⟨3082060,3406097⟩,
  ⟨3082014,3406057⟩,
  ⟨3081967,3406016⟩,
  ⟨3081921,3405976⟩,
  ⟨3081874,3405936⟩
]

theorem screenA101300Block13504_13536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13504 screenA101300Boundary13536 screenA101300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13504 screenA101300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13536_13568 : List CellEndpoint := [
  ⟨3081827,3405895⟩,
  ⟨3081781,3405855⟩,
  ⟨3081734,3405815⟩,
  ⟨3081688,3405774⟩,
  ⟨3081641,3405734⟩,
  ⟨3081595,3405694⟩,
  ⟨3081548,3405653⟩,
  ⟨3081502,3405613⟩,
  ⟨3081455,3405573⟩,
  ⟨3081409,3405532⟩,
  ⟨3081362,3405492⟩,
  ⟨3081316,3405452⟩,
  ⟨3081269,3405411⟩,
  ⟨3081223,3405371⟩,
  ⟨3081177,3405331⟩,
  ⟨3081130,3405291⟩,
  ⟨3081084,3405250⟩,
  ⟨3081037,3405210⟩,
  ⟨3080991,3405170⟩,
  ⟨3080944,3405129⟩,
  ⟨3080898,3405089⟩,
  ⟨3080851,3405049⟩,
  ⟨3080805,3405008⟩,
  ⟨3080758,3404968⟩,
  ⟨3080712,3404928⟩,
  ⟨3080665,3404888⟩,
  ⟨3080619,3404847⟩,
  ⟨3080573,3404807⟩,
  ⟨3080526,3404767⟩,
  ⟨3080480,3404727⟩,
  ⟨3080433,3404686⟩,
  ⟨3080387,3404646⟩
]

theorem screenA101300Block13536_13568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13536 screenA101300Boundary13568 screenA101300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13536 screenA101300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13568_13600 : List CellEndpoint := [
  ⟨3080340,3404606⟩,
  ⟨3080294,3404566⟩,
  ⟨3080247,3404525⟩,
  ⟨3080201,3404485⟩,
  ⟨3080155,3404445⟩,
  ⟨3080108,3404405⟩,
  ⟨3080062,3404364⟩,
  ⟨3080015,3404324⟩,
  ⟨3079969,3404284⟩,
  ⟨3079922,3404244⟩,
  ⟨3079876,3404203⟩,
  ⟨3079830,3404163⟩,
  ⟨3079783,3404123⟩,
  ⟨3079737,3404083⟩,
  ⟨3079690,3404042⟩,
  ⟨3079644,3404002⟩,
  ⟨3079598,3403962⟩,
  ⟨3079551,3403922⟩,
  ⟨3079505,3403882⟩,
  ⟨3079458,3403841⟩,
  ⟨3079412,3403801⟩,
  ⟨3079366,3403761⟩,
  ⟨3079319,3403721⟩,
  ⟨3079273,3403681⟩,
  ⟨3079226,3403640⟩,
  ⟨3079180,3403600⟩,
  ⟨3079134,3403560⟩,
  ⟨3079087,3403520⟩,
  ⟨3079041,3403480⟩,
  ⟨3078995,3403439⟩,
  ⟨3078948,3403399⟩,
  ⟨3078902,3403359⟩
]

theorem screenA101300Block13568_13600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13568 screenA101300Boundary13600 screenA101300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13568 screenA101300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13600_13632 : List CellEndpoint := [
  ⟨3078855,3403319⟩,
  ⟨3078809,3403279⟩,
  ⟨3078763,3403238⟩,
  ⟨3078716,3403198⟩,
  ⟨3078670,3403158⟩,
  ⟨3078624,3403118⟩,
  ⟨3078577,3403078⟩,
  ⟨3078531,3403038⟩,
  ⟨3078485,3402997⟩,
  ⟨3078438,3402957⟩,
  ⟨3078392,3402917⟩,
  ⟨3078346,3402877⟩,
  ⟨3078299,3402837⟩,
  ⟨3078253,3402797⟩,
  ⟨3078207,3402757⟩,
  ⟨3078160,3402716⟩,
  ⟨3078114,3402676⟩,
  ⟨3078068,3402636⟩,
  ⟨3078021,3402596⟩,
  ⟨3077975,3402556⟩,
  ⟨3077929,3402516⟩,
  ⟨3077882,3402476⟩,
  ⟨3077836,3402436⟩,
  ⟨3077790,3402395⟩,
  ⟨3077744,3402355⟩,
  ⟨3077697,3402315⟩,
  ⟨3077651,3402275⟩,
  ⟨3077605,3402235⟩,
  ⟨3077558,3402195⟩,
  ⟨3077512,3402155⟩,
  ⟨3077466,3402115⟩,
  ⟨3077419,3402075⟩
]

theorem screenA101300Block13600_13632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13600 screenA101300Boundary13632 screenA101300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13600 screenA101300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13632_13664 : List CellEndpoint := [
  ⟨3077373,3402034⟩,
  ⟨3077327,3401994⟩,
  ⟨3077281,3401954⟩,
  ⟨3077234,3401914⟩,
  ⟨3077188,3401874⟩,
  ⟨3077142,3401834⟩,
  ⟨3077096,3401794⟩,
  ⟨3077049,3401754⟩,
  ⟨3077003,3401714⟩,
  ⟨3076957,3401674⟩,
  ⟨3076910,3401634⟩,
  ⟨3076864,3401594⟩,
  ⟨3076818,3401553⟩,
  ⟨3076772,3401513⟩,
  ⟨3076725,3401473⟩,
  ⟨3076679,3401433⟩,
  ⟨3076633,3401393⟩,
  ⟨3076587,3401353⟩,
  ⟨3076540,3401313⟩,
  ⟨3076494,3401273⟩,
  ⟨3076448,3401233⟩,
  ⟨3076402,3401193⟩,
  ⟨3076356,3401153⟩,
  ⟨3076309,3401113⟩,
  ⟨3076263,3401073⟩,
  ⟨3076217,3401033⟩,
  ⟨3076171,3400993⟩,
  ⟨3076124,3400953⟩,
  ⟨3076078,3400913⟩,
  ⟨3076032,3400873⟩,
  ⟨3075986,3400833⟩,
  ⟨3075940,3400793⟩
]

theorem screenA101300Block13632_13664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13632 screenA101300Boundary13664 screenA101300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13632 screenA101300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13664_13696 : List CellEndpoint := [
  ⟨3075893,3400753⟩,
  ⟨3075847,3400713⟩,
  ⟨3075801,3400673⟩,
  ⟨3075755,3400633⟩,
  ⟨3075709,3400593⟩,
  ⟨3075662,3400553⟩,
  ⟨3075616,3400513⟩,
  ⟨3075570,3400473⟩,
  ⟨3075524,3400433⟩,
  ⟨3075478,3400393⟩,
  ⟨3075431,3400353⟩,
  ⟨3075385,3400313⟩,
  ⟨3075339,3400273⟩,
  ⟨3075293,3400233⟩,
  ⟨3075247,3400193⟩,
  ⟨3075201,3400153⟩,
  ⟨3075154,3400113⟩,
  ⟨3075108,3400073⟩,
  ⟨3075062,3400033⟩,
  ⟨3075016,3399993⟩,
  ⟨3074970,3399953⟩,
  ⟨3074924,3399913⟩,
  ⟨3074877,3399873⟩,
  ⟨3074831,3399833⟩,
  ⟨3074785,3399793⟩,
  ⟨3074739,3399753⟩,
  ⟨3074693,3399713⟩,
  ⟨3074647,3399673⟩,
  ⟨3074601,3399633⟩,
  ⟨3074554,3399593⟩,
  ⟨3074508,3399553⟩,
  ⟨3074462,3399513⟩
]

theorem screenA101300Block13664_13696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13664 screenA101300Boundary13696 screenA101300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13664 screenA101300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13696_13728 : List CellEndpoint := [
  ⟨3074416,3399474⟩,
  ⟨3074370,3399434⟩,
  ⟨3074324,3399394⟩,
  ⟨3074278,3399354⟩,
  ⟨3074232,3399314⟩,
  ⟨3074185,3399274⟩,
  ⟨3074139,3399234⟩,
  ⟨3074093,3399194⟩,
  ⟨3074047,3399154⟩,
  ⟨3074001,3399114⟩,
  ⟨3073955,3399074⟩,
  ⟨3073909,3399034⟩,
  ⟨3073863,3398994⟩,
  ⟨3073817,3398955⟩,
  ⟨3073771,3398915⟩,
  ⟨3073724,3398875⟩,
  ⟨3073678,3398835⟩,
  ⟨3073632,3398795⟩,
  ⟨3073586,3398755⟩,
  ⟨3073540,3398715⟩,
  ⟨3073494,3398675⟩,
  ⟨3073448,3398635⟩,
  ⟨3073402,3398596⟩,
  ⟨3073356,3398556⟩,
  ⟨3073310,3398516⟩,
  ⟨3073264,3398476⟩,
  ⟨3073218,3398436⟩,
  ⟨3073172,3398396⟩,
  ⟨3073126,3398356⟩,
  ⟨3073080,3398316⟩,
  ⟨3073033,3398277⟩,
  ⟨3072987,3398237⟩
]

theorem screenA101300Block13696_13728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13696 screenA101300Boundary13728 screenA101300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13696 screenA101300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13728_13760 : List CellEndpoint := [
  ⟨3072941,3398197⟩,
  ⟨3072895,3398157⟩,
  ⟨3072849,3398117⟩,
  ⟨3072803,3398077⟩,
  ⟨3072757,3398038⟩,
  ⟨3072711,3397998⟩,
  ⟨3072665,3397958⟩,
  ⟨3072619,3397918⟩,
  ⟨3072573,3397878⟩,
  ⟨3072527,3397838⟩,
  ⟨3072481,3397798⟩,
  ⟨3072435,3397759⟩,
  ⟨3072389,3397719⟩,
  ⟨3072343,3397679⟩,
  ⟨3072297,3397639⟩,
  ⟨3072251,3397599⟩,
  ⟨3072205,3397560⟩,
  ⟨3072159,3397520⟩,
  ⟨3072113,3397480⟩,
  ⟨3072067,3397440⟩,
  ⟨3072021,3397400⟩,
  ⟨3071975,3397361⟩,
  ⟨3071929,3397321⟩,
  ⟨3071883,3397281⟩,
  ⟨3071837,3397241⟩,
  ⟨3071791,3397201⟩,
  ⟨3071745,3397162⟩,
  ⟨3071699,3397122⟩,
  ⟨3071653,3397082⟩,
  ⟨3071607,3397042⟩,
  ⟨3071561,3397002⟩,
  ⟨3071515,3396963⟩
]

theorem screenA101300Block13728_13760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13728 screenA101300Boundary13760 screenA101300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13728 screenA101300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13760_13792 : List CellEndpoint := [
  ⟨3071469,3396923⟩,
  ⟨3071423,3396883⟩,
  ⟨3071377,3396843⟩,
  ⟨3071331,3396804⟩,
  ⟨3071285,3396764⟩,
  ⟨3071239,3396724⟩,
  ⟨3071193,3396684⟩,
  ⟨3071147,3396644⟩,
  ⟨3071101,3396605⟩,
  ⟨3071055,3396565⟩,
  ⟨3071009,3396525⟩,
  ⟨3070963,3396485⟩,
  ⟨3070917,3396446⟩,
  ⟨3070871,3396406⟩,
  ⟨3070825,3396366⟩,
  ⟨3070779,3396327⟩,
  ⟨3070733,3396287⟩,
  ⟨3070687,3396247⟩,
  ⟨3070642,3396207⟩,
  ⟨3070596,3396168⟩,
  ⟨3070550,3396128⟩,
  ⟨3070504,3396088⟩,
  ⟨3070458,3396048⟩,
  ⟨3070412,3396009⟩,
  ⟨3070366,3395969⟩,
  ⟨3070320,3395929⟩,
  ⟨3070274,3395890⟩,
  ⟨3070228,3395850⟩,
  ⟨3070182,3395810⟩,
  ⟨3070136,3395770⟩,
  ⟨3070090,3395731⟩,
  ⟨3070045,3395691⟩
]

theorem screenA101300Block13760_13792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13760 screenA101300Boundary13792 screenA101300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13760 screenA101300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13792_13824 : List CellEndpoint := [
  ⟨3069999,3395651⟩,
  ⟨3069953,3395612⟩,
  ⟨3069907,3395572⟩,
  ⟨3069861,3395532⟩,
  ⟨3069815,3395493⟩,
  ⟨3069769,3395453⟩,
  ⟨3069723,3395413⟩,
  ⟨3069677,3395374⟩,
  ⟨3069632,3395334⟩,
  ⟨3069586,3395294⟩,
  ⟨3069540,3395254⟩,
  ⟨3069494,3395215⟩,
  ⟨3069448,3395175⟩,
  ⟨3069402,3395135⟩,
  ⟨3069356,3395096⟩,
  ⟨3069310,3395056⟩,
  ⟨3069265,3395017⟩,
  ⟨3069219,3394977⟩,
  ⟨3069173,3394937⟩,
  ⟨3069127,3394898⟩,
  ⟨3069081,3394858⟩,
  ⟨3069035,3394818⟩,
  ⟨3068989,3394779⟩,
  ⟨3068944,3394739⟩,
  ⟨3068898,3394699⟩,
  ⟨3068852,3394660⟩,
  ⟨3068806,3394620⟩,
  ⟨3068760,3394580⟩,
  ⟨3068714,3394541⟩,
  ⟨3068669,3394501⟩,
  ⟨3068623,3394462⟩,
  ⟨3068577,3394422⟩
]

theorem screenA101300Block13792_13824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13792 screenA101300Boundary13824 screenA101300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13792 screenA101300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13312_13376 : List CellEndpoint := screenA101300Rows13312_13344++screenA101300Rows13344_13376
theorem screenA101300Block13312_13376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13312 screenA101300Boundary13376 screenA101300Rows13312_13376 :=
  screenA101300Block13312_13344.append screenA101300Block13344_13376

def screenA101300Rows13376_13440 : List CellEndpoint := screenA101300Rows13376_13408++screenA101300Rows13408_13440
theorem screenA101300Block13376_13440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13376 screenA101300Boundary13440 screenA101300Rows13376_13440 :=
  screenA101300Block13376_13408.append screenA101300Block13408_13440

def screenA101300Rows13312_13440 : List CellEndpoint := screenA101300Rows13312_13376++screenA101300Rows13376_13440
theorem screenA101300Block13312_13440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13312 screenA101300Boundary13440 screenA101300Rows13312_13440 :=
  screenA101300Block13312_13376.append screenA101300Block13376_13440

def screenA101300Rows13440_13504 : List CellEndpoint := screenA101300Rows13440_13472++screenA101300Rows13472_13504
theorem screenA101300Block13440_13504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13440 screenA101300Boundary13504 screenA101300Rows13440_13504 :=
  screenA101300Block13440_13472.append screenA101300Block13472_13504

def screenA101300Rows13504_13568 : List CellEndpoint := screenA101300Rows13504_13536++screenA101300Rows13536_13568
theorem screenA101300Block13504_13568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13504 screenA101300Boundary13568 screenA101300Rows13504_13568 :=
  screenA101300Block13504_13536.append screenA101300Block13536_13568

def screenA101300Rows13440_13568 : List CellEndpoint := screenA101300Rows13440_13504++screenA101300Rows13504_13568
theorem screenA101300Block13440_13568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13440 screenA101300Boundary13568 screenA101300Rows13440_13568 :=
  screenA101300Block13440_13504.append screenA101300Block13504_13568

def screenA101300Rows13312_13568 : List CellEndpoint := screenA101300Rows13312_13440++screenA101300Rows13440_13568
theorem screenA101300Block13312_13568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13312 screenA101300Boundary13568 screenA101300Rows13312_13568 :=
  screenA101300Block13312_13440.append screenA101300Block13440_13568

def screenA101300Rows13568_13632 : List CellEndpoint := screenA101300Rows13568_13600++screenA101300Rows13600_13632
theorem screenA101300Block13568_13632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13568 screenA101300Boundary13632 screenA101300Rows13568_13632 :=
  screenA101300Block13568_13600.append screenA101300Block13600_13632

def screenA101300Rows13632_13696 : List CellEndpoint := screenA101300Rows13632_13664++screenA101300Rows13664_13696
theorem screenA101300Block13632_13696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13632 screenA101300Boundary13696 screenA101300Rows13632_13696 :=
  screenA101300Block13632_13664.append screenA101300Block13664_13696

def screenA101300Rows13568_13696 : List CellEndpoint := screenA101300Rows13568_13632++screenA101300Rows13632_13696
theorem screenA101300Block13568_13696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13568 screenA101300Boundary13696 screenA101300Rows13568_13696 :=
  screenA101300Block13568_13632.append screenA101300Block13632_13696

def screenA101300Rows13696_13760 : List CellEndpoint := screenA101300Rows13696_13728++screenA101300Rows13728_13760
theorem screenA101300Block13696_13760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13696 screenA101300Boundary13760 screenA101300Rows13696_13760 :=
  screenA101300Block13696_13728.append screenA101300Block13728_13760

def screenA101300Rows13760_13824 : List CellEndpoint := screenA101300Rows13760_13792++screenA101300Rows13792_13824
theorem screenA101300Block13760_13824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13760 screenA101300Boundary13824 screenA101300Rows13760_13824 :=
  screenA101300Block13760_13792.append screenA101300Block13792_13824

def screenA101300Rows13696_13824 : List CellEndpoint := screenA101300Rows13696_13760++screenA101300Rows13760_13824
theorem screenA101300Block13696_13824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13696 screenA101300Boundary13824 screenA101300Rows13696_13824 :=
  screenA101300Block13696_13760.append screenA101300Block13760_13824

def screenA101300Rows13568_13824 : List CellEndpoint := screenA101300Rows13568_13696++screenA101300Rows13696_13824
theorem screenA101300Block13568_13824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13568 screenA101300Boundary13824 screenA101300Rows13568_13824 :=
  screenA101300Block13568_13696.append screenA101300Block13696_13824

def screenA101300Rows13312_13824 : List CellEndpoint := screenA101300Rows13312_13568++screenA101300Rows13568_13824
theorem screenA101300Block13312_13824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13312 screenA101300Boundary13824 screenA101300Rows13312_13824 :=
  screenA101300Block13312_13568.append screenA101300Block13568_13824

end V8.RealModel.ScreenGrid
