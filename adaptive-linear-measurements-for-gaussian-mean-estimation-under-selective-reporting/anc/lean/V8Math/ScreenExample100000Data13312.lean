import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows13312_13344 : List CellEndpoint := [
  ⟨3088099,3411338⟩,
  ⟨3088052,3411298⟩,
  ⟨3088005,3411257⟩,
  ⟨3087958,3411216⟩,
  ⟨3087911,3411175⟩,
  ⟨3087863,3411134⟩,
  ⟨3087816,3411093⟩,
  ⟨3087769,3411052⟩,
  ⟨3087722,3411011⟩,
  ⟨3087675,3410970⟩,
  ⟨3087628,3410929⟩,
  ⟨3087581,3410888⟩,
  ⟨3087533,3410847⟩,
  ⟨3087486,3410806⟩,
  ⟨3087439,3410765⟩,
  ⟨3087392,3410724⟩,
  ⟨3087345,3410683⟩,
  ⟨3087298,3410643⟩,
  ⟨3087251,3410602⟩,
  ⟨3087203,3410561⟩,
  ⟨3087156,3410520⟩,
  ⟨3087109,3410479⟩,
  ⟨3087062,3410438⟩,
  ⟨3087015,3410397⟩,
  ⟨3086968,3410356⟩,
  ⟨3086921,3410315⟩,
  ⟨3086874,3410274⟩,
  ⟨3086827,3410233⟩,
  ⟨3086780,3410193⟩,
  ⟨3086732,3410152⟩,
  ⟨3086685,3410111⟩,
  ⟨3086638,3410070⟩
]

theorem screenExample100000Block13312_13344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13312 screenExample100000Boundary13344 screenExample100000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13312 screenExample100000Rows13312_13344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13344_13376 : List CellEndpoint := [
  ⟨3086591,3410029⟩,
  ⟨3086544,3409988⟩,
  ⟨3086497,3409947⟩,
  ⟨3086450,3409906⟩,
  ⟨3086403,3409866⟩,
  ⟨3086356,3409825⟩,
  ⟨3086309,3409784⟩,
  ⟨3086262,3409743⟩,
  ⟨3086215,3409702⟩,
  ⟨3086167,3409661⟩,
  ⟨3086120,3409620⟩,
  ⟨3086073,3409580⟩,
  ⟨3086026,3409539⟩,
  ⟨3085979,3409498⟩,
  ⟨3085932,3409457⟩,
  ⟨3085885,3409416⟩,
  ⟨3085838,3409375⟩,
  ⟨3085791,3409335⟩,
  ⟨3085744,3409294⟩,
  ⟨3085697,3409253⟩,
  ⟨3085650,3409212⟩,
  ⟨3085603,3409171⟩,
  ⟨3085556,3409130⟩,
  ⟨3085509,3409090⟩,
  ⟨3085462,3409049⟩,
  ⟨3085415,3409008⟩,
  ⟨3085368,3408967⟩,
  ⟨3085321,3408926⟩,
  ⟨3085274,3408886⟩,
  ⟨3085227,3408845⟩,
  ⟨3085180,3408804⟩,
  ⟨3085133,3408763⟩
]

theorem screenExample100000Block13344_13376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13344 screenExample100000Boundary13376 screenExample100000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13344 screenExample100000Rows13344_13376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13376_13408 : List CellEndpoint := [
  ⟨3085086,3408722⟩,
  ⟨3085039,3408682⟩,
  ⟨3084992,3408641⟩,
  ⟨3084945,3408600⟩,
  ⟨3084898,3408559⟩,
  ⟨3084851,3408518⟩,
  ⟨3084804,3408478⟩,
  ⟨3084757,3408437⟩,
  ⟨3084710,3408396⟩,
  ⟨3084663,3408355⟩,
  ⟨3084616,3408315⟩,
  ⟨3084569,3408274⟩,
  ⟨3084522,3408233⟩,
  ⟨3084475,3408192⟩,
  ⟨3084428,3408152⟩,
  ⟨3084381,3408111⟩,
  ⟨3084334,3408070⟩,
  ⟨3084287,3408029⟩,
  ⟨3084240,3407989⟩,
  ⟨3084193,3407948⟩,
  ⟨3084146,3407907⟩,
  ⟨3084099,3407866⟩,
  ⟨3084052,3407826⟩,
  ⟨3084005,3407785⟩,
  ⟨3083958,3407744⟩,
  ⟨3083912,3407703⟩,
  ⟨3083865,3407663⟩,
  ⟨3083818,3407622⟩,
  ⟨3083771,3407581⟩,
  ⟨3083724,3407540⟩,
  ⟨3083677,3407500⟩,
  ⟨3083630,3407459⟩
]

theorem screenExample100000Block13376_13408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13376 screenExample100000Boundary13408 screenExample100000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13376 screenExample100000Rows13376_13408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13408_13440 : List CellEndpoint := [
  ⟨3083583,3407418⟩,
  ⟨3083536,3407378⟩,
  ⟨3083489,3407337⟩,
  ⟨3083442,3407296⟩,
  ⟨3083395,3407256⟩,
  ⟨3083348,3407215⟩,
  ⟨3083302,3407174⟩,
  ⟨3083255,3407133⟩,
  ⟨3083208,3407093⟩,
  ⟨3083161,3407052⟩,
  ⟨3083114,3407011⟩,
  ⟨3083067,3406971⟩,
  ⟨3083020,3406930⟩,
  ⟨3082973,3406889⟩,
  ⟨3082926,3406849⟩,
  ⟨3082879,3406808⟩,
  ⟨3082833,3406767⟩,
  ⟨3082786,3406727⟩,
  ⟨3082739,3406686⟩,
  ⟨3082692,3406645⟩,
  ⟨3082645,3406605⟩,
  ⟨3082598,3406564⟩,
  ⟨3082551,3406523⟩,
  ⟨3082504,3406483⟩,
  ⟨3082458,3406442⟩,
  ⟨3082411,3406401⟩,
  ⟨3082364,3406361⟩,
  ⟨3082317,3406320⟩,
  ⟨3082270,3406280⟩,
  ⟨3082223,3406239⟩,
  ⟨3082176,3406198⟩,
  ⟨3082130,3406158⟩
]

theorem screenExample100000Block13408_13440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13408 screenExample100000Boundary13440 screenExample100000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13408 screenExample100000Rows13408_13440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13440_13472 : List CellEndpoint := [
  ⟨3082083,3406117⟩,
  ⟨3082036,3406076⟩,
  ⟨3081989,3406036⟩,
  ⟨3081942,3405995⟩,
  ⟨3081895,3405954⟩,
  ⟨3081849,3405914⟩,
  ⟨3081802,3405873⟩,
  ⟨3081755,3405833⟩,
  ⟨3081708,3405792⟩,
  ⟨3081661,3405751⟩,
  ⟨3081614,3405711⟩,
  ⟨3081568,3405670⟩,
  ⟨3081521,3405630⟩,
  ⟨3081474,3405589⟩,
  ⟨3081427,3405548⟩,
  ⟨3081380,3405508⟩,
  ⟨3081334,3405467⟩,
  ⟨3081287,3405427⟩,
  ⟨3081240,3405386⟩,
  ⟨3081193,3405346⟩,
  ⟨3081146,3405305⟩,
  ⟨3081100,3405264⟩,
  ⟨3081053,3405224⟩,
  ⟨3081006,3405183⟩,
  ⟨3080959,3405143⟩,
  ⟨3080913,3405102⟩,
  ⟨3080866,3405062⟩,
  ⟨3080819,3405021⟩,
  ⟨3080772,3404980⟩,
  ⟨3080725,3404940⟩,
  ⟨3080679,3404899⟩,
  ⟨3080632,3404859⟩
]

theorem screenExample100000Block13440_13472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13440 screenExample100000Boundary13472 screenExample100000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13440 screenExample100000Rows13440_13472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13472_13504 : List CellEndpoint := [
  ⟨3080585,3404818⟩,
  ⟨3080538,3404778⟩,
  ⟨3080492,3404737⟩,
  ⟨3080445,3404697⟩,
  ⟨3080398,3404656⟩,
  ⟨3080351,3404616⟩,
  ⟨3080305,3404575⟩,
  ⟨3080258,3404535⟩,
  ⟨3080211,3404494⟩,
  ⟨3080164,3404454⟩,
  ⟨3080118,3404413⟩,
  ⟨3080071,3404372⟩,
  ⟨3080024,3404332⟩,
  ⟨3079977,3404291⟩,
  ⟨3079931,3404251⟩,
  ⟨3079884,3404210⟩,
  ⟨3079837,3404170⟩,
  ⟨3079790,3404129⟩,
  ⟨3079744,3404089⟩,
  ⟨3079697,3404048⟩,
  ⟨3079650,3404008⟩,
  ⟨3079604,3403967⟩,
  ⟨3079557,3403927⟩,
  ⟨3079510,3403886⟩,
  ⟨3079463,3403846⟩,
  ⟨3079417,3403806⟩,
  ⟨3079370,3403765⟩,
  ⟨3079323,3403725⟩,
  ⟨3079277,3403684⟩,
  ⟨3079230,3403644⟩,
  ⟨3079183,3403603⟩,
  ⟨3079137,3403563⟩
]

theorem screenExample100000Block13472_13504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13472 screenExample100000Boundary13504 screenExample100000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13472 screenExample100000Rows13472_13504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13504_13536 : List CellEndpoint := [
  ⟨3079090,3403522⟩,
  ⟨3079043,3403482⟩,
  ⟨3078997,3403441⟩,
  ⟨3078950,3403401⟩,
  ⟨3078903,3403360⟩,
  ⟨3078857,3403320⟩,
  ⟨3078810,3403280⟩,
  ⟨3078763,3403239⟩,
  ⟨3078717,3403199⟩,
  ⟨3078670,3403158⟩,
  ⟨3078623,3403118⟩,
  ⟨3078577,3403077⟩,
  ⟨3078530,3403037⟩,
  ⟨3078483,3402996⟩,
  ⟨3078437,3402956⟩,
  ⟨3078390,3402916⟩,
  ⟨3078343,3402875⟩,
  ⟨3078297,3402835⟩,
  ⟨3078250,3402794⟩,
  ⟨3078203,3402754⟩,
  ⟨3078157,3402714⟩,
  ⟨3078110,3402673⟩,
  ⟨3078063,3402633⟩,
  ⟨3078017,3402592⟩,
  ⟨3077970,3402552⟩,
  ⟨3077924,3402512⟩,
  ⟨3077877,3402471⟩,
  ⟨3077830,3402431⟩,
  ⟨3077784,3402390⟩,
  ⟨3077737,3402350⟩,
  ⟨3077690,3402310⟩,
  ⟨3077644,3402269⟩
]

theorem screenExample100000Block13504_13536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13504 screenExample100000Boundary13536 screenExample100000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13504 screenExample100000Rows13504_13536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13536_13568 : List CellEndpoint := [
  ⟨3077597,3402229⟩,
  ⟨3077551,3402188⟩,
  ⟨3077504,3402148⟩,
  ⟨3077457,3402108⟩,
  ⟨3077411,3402067⟩,
  ⟨3077364,3402027⟩,
  ⟨3077318,3401987⟩,
  ⟨3077271,3401946⟩,
  ⟨3077224,3401906⟩,
  ⟨3077178,3401866⟩,
  ⟨3077131,3401825⟩,
  ⟨3077085,3401785⟩,
  ⟨3077038,3401745⟩,
  ⟨3076992,3401704⟩,
  ⟨3076945,3401664⟩,
  ⟨3076898,3401623⟩,
  ⟨3076852,3401583⟩,
  ⟨3076805,3401543⟩,
  ⟨3076759,3401502⟩,
  ⟨3076712,3401462⟩,
  ⟨3076666,3401422⟩,
  ⟨3076619,3401381⟩,
  ⟨3076572,3401341⟩,
  ⟨3076526,3401301⟩,
  ⟨3076479,3401261⟩,
  ⟨3076433,3401220⟩,
  ⟨3076386,3401180⟩,
  ⟨3076340,3401140⟩,
  ⟨3076293,3401099⟩,
  ⟨3076247,3401059⟩,
  ⟨3076200,3401019⟩,
  ⟨3076154,3400978⟩
]

theorem screenExample100000Block13536_13568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13536 screenExample100000Boundary13568 screenExample100000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 13536 screenExample100000Rows13536_13568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows13312_13376 : List CellEndpoint := screenExample100000Rows13312_13344++screenExample100000Rows13344_13376
theorem screenExample100000Block13312_13376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13312 screenExample100000Boundary13376 screenExample100000Rows13312_13376 :=
  screenExample100000Block13312_13344.append screenExample100000Block13344_13376

def screenExample100000Rows13376_13440 : List CellEndpoint := screenExample100000Rows13376_13408++screenExample100000Rows13408_13440
theorem screenExample100000Block13376_13440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13376 screenExample100000Boundary13440 screenExample100000Rows13376_13440 :=
  screenExample100000Block13376_13408.append screenExample100000Block13408_13440

def screenExample100000Rows13312_13440 : List CellEndpoint := screenExample100000Rows13312_13376++screenExample100000Rows13376_13440
theorem screenExample100000Block13312_13440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13312 screenExample100000Boundary13440 screenExample100000Rows13312_13440 :=
  screenExample100000Block13312_13376.append screenExample100000Block13376_13440

def screenExample100000Rows13440_13504 : List CellEndpoint := screenExample100000Rows13440_13472++screenExample100000Rows13472_13504
theorem screenExample100000Block13440_13504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13440 screenExample100000Boundary13504 screenExample100000Rows13440_13504 :=
  screenExample100000Block13440_13472.append screenExample100000Block13472_13504

def screenExample100000Rows13504_13568 : List CellEndpoint := screenExample100000Rows13504_13536++screenExample100000Rows13536_13568
theorem screenExample100000Block13504_13568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13504 screenExample100000Boundary13568 screenExample100000Rows13504_13568 :=
  screenExample100000Block13504_13536.append screenExample100000Block13536_13568

def screenExample100000Rows13440_13568 : List CellEndpoint := screenExample100000Rows13440_13504++screenExample100000Rows13504_13568
theorem screenExample100000Block13440_13568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13440 screenExample100000Boundary13568 screenExample100000Rows13440_13568 :=
  screenExample100000Block13440_13504.append screenExample100000Block13504_13568

def screenExample100000Rows13312_13568 : List CellEndpoint := screenExample100000Rows13312_13440++screenExample100000Rows13440_13568
theorem screenExample100000Block13312_13568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary13312 screenExample100000Boundary13568 screenExample100000Rows13312_13568 :=
  screenExample100000Block13312_13440.append screenExample100000Block13440_13568

end V8.RealModel.ScreenGrid
