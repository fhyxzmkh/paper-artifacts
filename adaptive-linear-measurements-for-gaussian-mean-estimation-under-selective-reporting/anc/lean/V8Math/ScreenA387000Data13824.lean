import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows13824_13856 : List CellEndpoint := [
  ⟨3474722,3765206⟩,
  ⟨3474681,3765170⟩,
  ⟨3474641,3765134⟩,
  ⟨3474601,3765098⟩,
  ⟨3474560,3765061⟩,
  ⟨3474520,3765025⟩,
  ⟨3474479,3764989⟩,
  ⟨3474439,3764953⟩,
  ⟨3474399,3764917⟩,
  ⟨3474358,3764881⟩,
  ⟨3474318,3764845⟩,
  ⟨3474278,3764809⟩,
  ⟨3474237,3764772⟩,
  ⟨3474197,3764736⟩,
  ⟨3474157,3764700⟩,
  ⟨3474116,3764664⟩,
  ⟨3474076,3764628⟩,
  ⟨3474036,3764592⟩,
  ⟨3473995,3764556⟩,
  ⟨3473955,3764520⟩,
  ⟨3473915,3764483⟩,
  ⟨3473874,3764447⟩,
  ⟨3473834,3764411⟩,
  ⟨3473794,3764375⟩,
  ⟨3473753,3764339⟩,
  ⟨3473713,3764303⟩,
  ⟨3473673,3764267⟩,
  ⟨3473632,3764231⟩,
  ⟨3473592,3764195⟩,
  ⟨3473552,3764159⟩,
  ⟨3473511,3764123⟩,
  ⟨3473471,3764087⟩
]

theorem screenA387000Block13824_13856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13824 screenA387000Boundary13856 screenA387000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13824 screenA387000Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13856_13888 : List CellEndpoint := [
  ⟨3473431,3764050⟩,
  ⟨3473391,3764014⟩,
  ⟨3473350,3763978⟩,
  ⟨3473310,3763942⟩,
  ⟨3473270,3763906⟩,
  ⟨3473229,3763870⟩,
  ⟨3473189,3763834⟩,
  ⟨3473149,3763798⟩,
  ⟨3473109,3763762⟩,
  ⟨3473068,3763726⟩,
  ⟨3473028,3763690⟩,
  ⟨3472988,3763654⟩,
  ⟨3472947,3763618⟩,
  ⟨3472907,3763582⟩,
  ⟨3472867,3763546⟩,
  ⟨3472827,3763510⟩,
  ⟨3472786,3763474⟩,
  ⟨3472746,3763437⟩,
  ⟨3472706,3763401⟩,
  ⟨3472666,3763365⟩,
  ⟨3472625,3763329⟩,
  ⟨3472585,3763293⟩,
  ⟨3472545,3763257⟩,
  ⟨3472505,3763221⟩,
  ⟨3472464,3763185⟩,
  ⟨3472424,3763149⟩,
  ⟨3472384,3763113⟩,
  ⟨3472344,3763077⟩,
  ⟨3472303,3763041⟩,
  ⟨3472263,3763005⟩,
  ⟨3472223,3762969⟩,
  ⟨3472183,3762933⟩
]

theorem screenA387000Block13856_13888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13856 screenA387000Boundary13888 screenA387000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13856 screenA387000Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13888_13920 : List CellEndpoint := [
  ⟨3472142,3762897⟩,
  ⟨3472102,3762861⟩,
  ⟨3472062,3762825⟩,
  ⟨3472022,3762789⟩,
  ⟨3471981,3762753⟩,
  ⟨3471941,3762717⟩,
  ⟨3471901,3762681⟩,
  ⟨3471861,3762645⟩,
  ⟨3471821,3762609⟩,
  ⟨3471780,3762573⟩,
  ⟨3471740,3762537⟩,
  ⟨3471700,3762501⟩,
  ⟨3471660,3762465⟩,
  ⟨3471619,3762429⟩,
  ⟨3471579,3762393⟩,
  ⟨3471539,3762357⟩,
  ⟨3471499,3762321⟩,
  ⟨3471459,3762286⟩,
  ⟨3471418,3762250⟩,
  ⟨3471378,3762214⟩,
  ⟨3471338,3762178⟩,
  ⟨3471298,3762142⟩,
  ⟨3471258,3762106⟩,
  ⟨3471218,3762070⟩,
  ⟨3471177,3762034⟩,
  ⟨3471137,3761998⟩,
  ⟨3471097,3761962⟩,
  ⟨3471057,3761926⟩,
  ⟨3471017,3761890⟩,
  ⟨3470976,3761854⟩,
  ⟨3470936,3761818⟩,
  ⟨3470896,3761782⟩
]

theorem screenA387000Block13888_13920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13888 screenA387000Boundary13920 screenA387000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13888 screenA387000Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13920_13952 : List CellEndpoint := [
  ⟨3470856,3761746⟩,
  ⟨3470816,3761710⟩,
  ⟨3470776,3761674⟩,
  ⟨3470735,3761639⟩,
  ⟨3470695,3761603⟩,
  ⟨3470655,3761567⟩,
  ⟨3470615,3761531⟩,
  ⟨3470575,3761495⟩,
  ⟨3470535,3761459⟩,
  ⟨3470495,3761423⟩,
  ⟨3470454,3761387⟩,
  ⟨3470414,3761351⟩,
  ⟨3470374,3761315⟩,
  ⟨3470334,3761279⟩,
  ⟨3470294,3761244⟩,
  ⟨3470254,3761208⟩,
  ⟨3470214,3761172⟩,
  ⟨3470173,3761136⟩,
  ⟨3470133,3761100⟩,
  ⟨3470093,3761064⟩,
  ⟨3470053,3761028⟩,
  ⟨3470013,3760992⟩,
  ⟨3469973,3760956⟩,
  ⟨3469933,3760921⟩,
  ⟨3469893,3760885⟩,
  ⟨3469853,3760849⟩,
  ⟨3469812,3760813⟩,
  ⟨3469772,3760777⟩,
  ⟨3469732,3760741⟩,
  ⟨3469692,3760705⟩,
  ⟨3469652,3760670⟩,
  ⟨3469612,3760634⟩
]

theorem screenA387000Block13920_13952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13920 screenA387000Boundary13952 screenA387000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13920 screenA387000Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13952_13984 : List CellEndpoint := [
  ⟨3469572,3760598⟩,
  ⟨3469532,3760562⟩,
  ⟨3469492,3760526⟩,
  ⟨3469452,3760490⟩,
  ⟨3469412,3760454⟩,
  ⟨3469371,3760419⟩,
  ⟨3469331,3760383⟩,
  ⟨3469291,3760347⟩,
  ⟨3469251,3760311⟩,
  ⟨3469211,3760275⟩,
  ⟨3469171,3760239⟩,
  ⟨3469131,3760204⟩,
  ⟨3469091,3760168⟩,
  ⟨3469051,3760132⟩,
  ⟨3469011,3760096⟩,
  ⟨3468971,3760060⟩,
  ⟨3468931,3760024⟩,
  ⟨3468891,3759989⟩,
  ⟨3468851,3759953⟩,
  ⟨3468811,3759917⟩,
  ⟨3468770,3759881⟩,
  ⟨3468730,3759845⟩,
  ⟨3468690,3759810⟩,
  ⟨3468650,3759774⟩,
  ⟨3468610,3759738⟩,
  ⟨3468570,3759702⟩,
  ⟨3468530,3759666⟩,
  ⟨3468490,3759631⟩,
  ⟨3468450,3759595⟩,
  ⟨3468410,3759559⟩,
  ⟨3468370,3759523⟩,
  ⟨3468330,3759487⟩
]

theorem screenA387000Block13952_13984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13952 screenA387000Boundary13984 screenA387000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13952 screenA387000Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13984_14016 : List CellEndpoint := [
  ⟨3468290,3759452⟩,
  ⟨3468250,3759416⟩,
  ⟨3468210,3759380⟩,
  ⟨3468170,3759344⟩,
  ⟨3468130,3759308⟩,
  ⟨3468090,3759273⟩,
  ⟨3468050,3759237⟩,
  ⟨3468010,3759201⟩,
  ⟨3467970,3759165⟩,
  ⟨3467930,3759130⟩,
  ⟨3467890,3759094⟩,
  ⟨3467850,3759058⟩,
  ⟨3467810,3759022⟩,
  ⟨3467770,3758987⟩,
  ⟨3467730,3758951⟩,
  ⟨3467690,3758915⟩,
  ⟨3467650,3758879⟩,
  ⟨3467610,3758844⟩,
  ⟨3467570,3758808⟩,
  ⟨3467530,3758772⟩,
  ⟨3467490,3758736⟩,
  ⟨3467450,3758701⟩,
  ⟨3467410,3758665⟩,
  ⟨3467370,3758629⟩,
  ⟨3467330,3758593⟩,
  ⟨3467290,3758558⟩,
  ⟨3467250,3758522⟩,
  ⟨3467210,3758486⟩,
  ⟨3467171,3758451⟩,
  ⟨3467131,3758415⟩,
  ⟨3467091,3758379⟩,
  ⟨3467051,3758343⟩
]

theorem screenA387000Block13984_14016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13984 screenA387000Boundary14016 screenA387000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 13984 screenA387000Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14016_14048 : List CellEndpoint := [
  ⟨3467011,3758308⟩,
  ⟨3466971,3758272⟩,
  ⟨3466931,3758236⟩,
  ⟨3466891,3758201⟩,
  ⟨3466851,3758165⟩,
  ⟨3466811,3758129⟩,
  ⟨3466771,3758093⟩,
  ⟨3466731,3758058⟩,
  ⟨3466691,3758022⟩,
  ⟨3466651,3757986⟩,
  ⟨3466611,3757951⟩,
  ⟨3466571,3757915⟩,
  ⟨3466531,3757879⟩,
  ⟨3466492,3757844⟩,
  ⟨3466452,3757808⟩,
  ⟨3466412,3757772⟩,
  ⟨3466372,3757737⟩,
  ⟨3466332,3757701⟩,
  ⟨3466292,3757665⟩,
  ⟨3466252,3757630⟩,
  ⟨3466212,3757594⟩,
  ⟨3466172,3757558⟩,
  ⟨3466132,3757523⟩,
  ⟨3466092,3757487⟩,
  ⟨3466053,3757451⟩,
  ⟨3466013,3757416⟩,
  ⟨3465973,3757380⟩,
  ⟨3465933,3757344⟩,
  ⟨3465893,3757309⟩,
  ⟨3465853,3757273⟩,
  ⟨3465813,3757237⟩,
  ⟨3465773,3757202⟩
]

theorem screenA387000Block14016_14048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14016 screenA387000Boundary14048 screenA387000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14016 screenA387000Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14048_14080 : List CellEndpoint := [
  ⟨3465733,3757166⟩,
  ⟨3465694,3757130⟩,
  ⟨3465654,3757095⟩,
  ⟨3465614,3757059⟩,
  ⟨3465574,3757023⟩,
  ⟨3465534,3756988⟩,
  ⟨3465494,3756952⟩,
  ⟨3465454,3756917⟩,
  ⟨3465414,3756881⟩,
  ⟨3465375,3756845⟩,
  ⟨3465335,3756810⟩,
  ⟨3465295,3756774⟩,
  ⟨3465255,3756738⟩,
  ⟨3465215,3756703⟩,
  ⟨3465175,3756667⟩,
  ⟨3465135,3756632⟩,
  ⟨3465096,3756596⟩,
  ⟨3465056,3756560⟩,
  ⟨3465016,3756525⟩,
  ⟨3464976,3756489⟩,
  ⟨3464936,3756454⟩,
  ⟨3464896,3756418⟩,
  ⟨3464857,3756382⟩,
  ⟨3464817,3756347⟩,
  ⟨3464777,3756311⟩,
  ⟨3464737,3756276⟩,
  ⟨3464697,3756240⟩,
  ⟨3464657,3756205⟩,
  ⟨3464618,3756169⟩,
  ⟨3464578,3756133⟩,
  ⟨3464538,3756098⟩,
  ⟨3464498,3756062⟩
]

theorem screenA387000Block14048_14080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14048 screenA387000Boundary14080 screenA387000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14048 screenA387000Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14080_14112 : List CellEndpoint := [
  ⟨3464458,3756027⟩,
  ⟨3464419,3755991⟩,
  ⟨3464379,3755956⟩,
  ⟨3464339,3755920⟩,
  ⟨3464299,3755884⟩,
  ⟨3464259,3755849⟩,
  ⟨3464220,3755813⟩,
  ⟨3464180,3755778⟩,
  ⟨3464140,3755742⟩,
  ⟨3464100,3755707⟩,
  ⟨3464060,3755671⟩,
  ⟨3464021,3755636⟩,
  ⟨3463981,3755600⟩,
  ⟨3463941,3755564⟩,
  ⟨3463901,3755529⟩,
  ⟨3463861,3755493⟩,
  ⟨3463822,3755458⟩,
  ⟨3463782,3755422⟩,
  ⟨3463742,3755387⟩,
  ⟨3463702,3755351⟩,
  ⟨3463663,3755316⟩,
  ⟨3463623,3755280⟩,
  ⟨3463583,3755245⟩,
  ⟨3463543,3755209⟩,
  ⟨3463504,3755174⟩,
  ⟨3463464,3755138⟩,
  ⟨3463424,3755103⟩,
  ⟨3463384,3755067⟩,
  ⟨3463344,3755032⟩,
  ⟨3463305,3754996⟩,
  ⟨3463265,3754961⟩,
  ⟨3463225,3754925⟩
]

theorem screenA387000Block14080_14112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14080 screenA387000Boundary14112 screenA387000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14080 screenA387000Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14112_14144 : List CellEndpoint := [
  ⟨3463186,3754890⟩,
  ⟨3463146,3754854⟩,
  ⟨3463106,3754819⟩,
  ⟨3463066,3754783⟩,
  ⟨3463027,3754748⟩,
  ⟨3462987,3754712⟩,
  ⟨3462947,3754677⟩,
  ⟨3462907,3754641⟩,
  ⟨3462868,3754606⟩,
  ⟨3462828,3754570⟩,
  ⟨3462788,3754535⟩,
  ⟨3462749,3754499⟩,
  ⟨3462709,3754464⟩,
  ⟨3462669,3754428⟩,
  ⟨3462629,3754393⟩,
  ⟨3462590,3754357⟩,
  ⟨3462550,3754322⟩,
  ⟨3462510,3754286⟩,
  ⟨3462471,3754251⟩,
  ⟨3462431,3754216⟩,
  ⟨3462391,3754180⟩,
  ⟨3462352,3754145⟩,
  ⟨3462312,3754109⟩,
  ⟨3462272,3754074⟩,
  ⟨3462232,3754038⟩,
  ⟨3462193,3754003⟩,
  ⟨3462153,3753967⟩,
  ⟨3462113,3753932⟩,
  ⟨3462074,3753897⟩,
  ⟨3462034,3753861⟩,
  ⟨3461994,3753826⟩,
  ⟨3461955,3753790⟩
]

theorem screenA387000Block14112_14144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14112 screenA387000Boundary14144 screenA387000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14112 screenA387000Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14144_14176 : List CellEndpoint := [
  ⟨3461915,3753755⟩,
  ⟨3461875,3753719⟩,
  ⟨3461836,3753684⟩,
  ⟨3461796,3753649⟩,
  ⟨3461756,3753613⟩,
  ⟨3461717,3753578⟩,
  ⟨3461677,3753542⟩,
  ⟨3461637,3753507⟩,
  ⟨3461598,3753471⟩,
  ⟨3461558,3753436⟩,
  ⟨3461518,3753401⟩,
  ⟨3461479,3753365⟩,
  ⟨3461439,3753330⟩,
  ⟨3461400,3753294⟩,
  ⟨3461360,3753259⟩,
  ⟨3461320,3753224⟩,
  ⟨3461281,3753188⟩,
  ⟨3461241,3753153⟩,
  ⟨3461201,3753118⟩,
  ⟨3461162,3753082⟩,
  ⟨3461122,3753047⟩,
  ⟨3461082,3753011⟩,
  ⟨3461043,3752976⟩,
  ⟨3461003,3752941⟩,
  ⟨3460964,3752905⟩,
  ⟨3460924,3752870⟩,
  ⟨3460884,3752834⟩,
  ⟨3460845,3752799⟩,
  ⟨3460805,3752764⟩,
  ⟨3460766,3752728⟩,
  ⟨3460726,3752693⟩,
  ⟨3460686,3752658⟩
]

theorem screenA387000Block14144_14176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14144 screenA387000Boundary14176 screenA387000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14144 screenA387000Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14176_14208 : List CellEndpoint := [
  ⟨3460647,3752622⟩,
  ⟨3460607,3752587⟩,
  ⟨3460568,3752552⟩,
  ⟨3460528,3752516⟩,
  ⟨3460488,3752481⟩,
  ⟨3460449,3752446⟩,
  ⟨3460409,3752410⟩,
  ⟨3460370,3752375⟩,
  ⟨3460330,3752340⟩,
  ⟨3460290,3752304⟩,
  ⟨3460251,3752269⟩,
  ⟨3460211,3752234⟩,
  ⟨3460172,3752198⟩,
  ⟨3460132,3752163⟩,
  ⟨3460093,3752128⟩,
  ⟨3460053,3752092⟩,
  ⟨3460013,3752057⟩,
  ⟨3459974,3752022⟩,
  ⟨3459934,3751986⟩,
  ⟨3459895,3751951⟩,
  ⟨3459855,3751916⟩,
  ⟨3459816,3751880⟩,
  ⟨3459776,3751845⟩,
  ⟨3459737,3751810⟩,
  ⟨3459697,3751774⟩,
  ⟨3459657,3751739⟩,
  ⟨3459618,3751704⟩,
  ⟨3459578,3751668⟩,
  ⟨3459539,3751633⟩,
  ⟨3459499,3751598⟩,
  ⟨3459460,3751563⟩,
  ⟨3459420,3751527⟩
]

theorem screenA387000Block14176_14208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14176 screenA387000Boundary14208 screenA387000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14176 screenA387000Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14208_14240 : List CellEndpoint := [
  ⟨3459381,3751492⟩,
  ⟨3459341,3751457⟩,
  ⟨3459302,3751421⟩,
  ⟨3459262,3751386⟩,
  ⟨3459223,3751351⟩,
  ⟨3459183,3751316⟩,
  ⟨3459143,3751280⟩,
  ⟨3459104,3751245⟩,
  ⟨3459064,3751210⟩,
  ⟨3459025,3751175⟩,
  ⟨3458985,3751139⟩,
  ⟨3458946,3751104⟩,
  ⟨3458906,3751069⟩,
  ⟨3458867,3751034⟩,
  ⟨3458827,3750998⟩,
  ⟨3458788,3750963⟩,
  ⟨3458748,3750928⟩,
  ⟨3458709,3750892⟩,
  ⟨3458669,3750857⟩,
  ⟨3458630,3750822⟩,
  ⟨3458590,3750787⟩,
  ⟨3458551,3750752⟩,
  ⟨3458511,3750716⟩,
  ⟨3458472,3750681⟩,
  ⟨3458432,3750646⟩,
  ⟨3458393,3750611⟩,
  ⟨3458353,3750575⟩,
  ⟨3458314,3750540⟩,
  ⟨3458274,3750505⟩,
  ⟨3458235,3750470⟩,
  ⟨3458196,3750434⟩,
  ⟨3458156,3750399⟩
]

theorem screenA387000Block14208_14240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14208 screenA387000Boundary14240 screenA387000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14208 screenA387000Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14240_14272 : List CellEndpoint := [
  ⟨3458117,3750364⟩,
  ⟨3458077,3750329⟩,
  ⟨3458038,3750294⟩,
  ⟨3457998,3750258⟩,
  ⟨3457959,3750223⟩,
  ⟨3457919,3750188⟩,
  ⟨3457880,3750153⟩,
  ⟨3457840,3750118⟩,
  ⟨3457801,3750082⟩,
  ⟨3457761,3750047⟩,
  ⟨3457722,3750012⟩,
  ⟨3457683,3749977⟩,
  ⟨3457643,3749942⟩,
  ⟨3457604,3749906⟩,
  ⟨3457564,3749871⟩,
  ⟨3457525,3749836⟩,
  ⟨3457485,3749801⟩,
  ⟨3457446,3749766⟩,
  ⟨3457407,3749730⟩,
  ⟨3457367,3749695⟩,
  ⟨3457328,3749660⟩,
  ⟨3457288,3749625⟩,
  ⟨3457249,3749590⟩,
  ⟨3457209,3749555⟩,
  ⟨3457170,3749519⟩,
  ⟨3457131,3749484⟩,
  ⟨3457091,3749449⟩,
  ⟨3457052,3749414⟩,
  ⟨3457012,3749379⟩,
  ⟨3456973,3749344⟩,
  ⟨3456934,3749308⟩,
  ⟨3456894,3749273⟩
]

theorem screenA387000Block14240_14272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14240 screenA387000Boundary14272 screenA387000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14240 screenA387000Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14272_14304 : List CellEndpoint := [
  ⟨3456855,3749238⟩,
  ⟨3456815,3749203⟩,
  ⟨3456776,3749168⟩,
  ⟨3456737,3749133⟩,
  ⟨3456697,3749098⟩,
  ⟨3456658,3749062⟩,
  ⟨3456619,3749027⟩,
  ⟨3456579,3748992⟩,
  ⟨3456540,3748957⟩,
  ⟨3456500,3748922⟩,
  ⟨3456461,3748887⟩,
  ⟨3456422,3748852⟩,
  ⟨3456382,3748817⟩,
  ⟨3456343,3748781⟩,
  ⟨3456303,3748746⟩,
  ⟨3456264,3748711⟩,
  ⟨3456225,3748676⟩,
  ⟨3456185,3748641⟩,
  ⟨3456146,3748606⟩,
  ⟨3456107,3748571⟩,
  ⟨3456067,3748536⟩,
  ⟨3456028,3748501⟩,
  ⟨3455989,3748465⟩,
  ⟨3455949,3748430⟩,
  ⟨3455910,3748395⟩,
  ⟨3455871,3748360⟩,
  ⟨3455831,3748325⟩,
  ⟨3455792,3748290⟩,
  ⟨3455753,3748255⟩,
  ⟨3455713,3748220⟩,
  ⟨3455674,3748185⟩,
  ⟨3455635,3748150⟩
]

theorem screenA387000Block14272_14304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14272 screenA387000Boundary14304 screenA387000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14272 screenA387000Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14304_14336 : List CellEndpoint := [
  ⟨3455595,3748115⟩,
  ⟨3455556,3748080⟩,
  ⟨3455517,3748044⟩,
  ⟨3455477,3748009⟩,
  ⟨3455438,3747974⟩,
  ⟨3455399,3747939⟩,
  ⟨3455359,3747904⟩,
  ⟨3455320,3747869⟩,
  ⟨3455281,3747834⟩,
  ⟨3455241,3747799⟩,
  ⟨3455202,3747764⟩,
  ⟨3455163,3747729⟩,
  ⟨3455123,3747694⟩,
  ⟨3455084,3747659⟩,
  ⟨3455045,3747624⟩,
  ⟨3455005,3747589⟩,
  ⟨3454966,3747554⟩,
  ⟨3454927,3747519⟩,
  ⟨3454888,3747484⟩,
  ⟨3454848,3747449⟩,
  ⟨3454809,3747413⟩,
  ⟨3454770,3747378⟩,
  ⟨3454730,3747343⟩,
  ⟨3454691,3747308⟩,
  ⟨3454652,3747273⟩,
  ⟨3454613,3747238⟩,
  ⟨3454573,3747203⟩,
  ⟨3454534,3747168⟩,
  ⟨3454495,3747133⟩,
  ⟨3454456,3747098⟩,
  ⟨3454416,3747063⟩,
  ⟨3454377,3747028⟩
]

theorem screenA387000Block14304_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14304 screenA387000Boundary14336 screenA387000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14304 screenA387000Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows13824_13888 : List CellEndpoint := screenA387000Rows13824_13856++screenA387000Rows13856_13888
theorem screenA387000Block13824_13888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13824 screenA387000Boundary13888 screenA387000Rows13824_13888 :=
  screenA387000Block13824_13856.append screenA387000Block13856_13888

def screenA387000Rows13888_13952 : List CellEndpoint := screenA387000Rows13888_13920++screenA387000Rows13920_13952
theorem screenA387000Block13888_13952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13888 screenA387000Boundary13952 screenA387000Rows13888_13952 :=
  screenA387000Block13888_13920.append screenA387000Block13920_13952

def screenA387000Rows13824_13952 : List CellEndpoint := screenA387000Rows13824_13888++screenA387000Rows13888_13952
theorem screenA387000Block13824_13952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13824 screenA387000Boundary13952 screenA387000Rows13824_13952 :=
  screenA387000Block13824_13888.append screenA387000Block13888_13952

def screenA387000Rows13952_14016 : List CellEndpoint := screenA387000Rows13952_13984++screenA387000Rows13984_14016
theorem screenA387000Block13952_14016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13952 screenA387000Boundary14016 screenA387000Rows13952_14016 :=
  screenA387000Block13952_13984.append screenA387000Block13984_14016

def screenA387000Rows14016_14080 : List CellEndpoint := screenA387000Rows14016_14048++screenA387000Rows14048_14080
theorem screenA387000Block14016_14080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14016 screenA387000Boundary14080 screenA387000Rows14016_14080 :=
  screenA387000Block14016_14048.append screenA387000Block14048_14080

def screenA387000Rows13952_14080 : List CellEndpoint := screenA387000Rows13952_14016++screenA387000Rows14016_14080
theorem screenA387000Block13952_14080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13952 screenA387000Boundary14080 screenA387000Rows13952_14080 :=
  screenA387000Block13952_14016.append screenA387000Block14016_14080

def screenA387000Rows13824_14080 : List CellEndpoint := screenA387000Rows13824_13952++screenA387000Rows13952_14080
theorem screenA387000Block13824_14080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13824 screenA387000Boundary14080 screenA387000Rows13824_14080 :=
  screenA387000Block13824_13952.append screenA387000Block13952_14080

def screenA387000Rows14080_14144 : List CellEndpoint := screenA387000Rows14080_14112++screenA387000Rows14112_14144
theorem screenA387000Block14080_14144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14080 screenA387000Boundary14144 screenA387000Rows14080_14144 :=
  screenA387000Block14080_14112.append screenA387000Block14112_14144

def screenA387000Rows14144_14208 : List CellEndpoint := screenA387000Rows14144_14176++screenA387000Rows14176_14208
theorem screenA387000Block14144_14208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14144 screenA387000Boundary14208 screenA387000Rows14144_14208 :=
  screenA387000Block14144_14176.append screenA387000Block14176_14208

def screenA387000Rows14080_14208 : List CellEndpoint := screenA387000Rows14080_14144++screenA387000Rows14144_14208
theorem screenA387000Block14080_14208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14080 screenA387000Boundary14208 screenA387000Rows14080_14208 :=
  screenA387000Block14080_14144.append screenA387000Block14144_14208

def screenA387000Rows14208_14272 : List CellEndpoint := screenA387000Rows14208_14240++screenA387000Rows14240_14272
theorem screenA387000Block14208_14272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14208 screenA387000Boundary14272 screenA387000Rows14208_14272 :=
  screenA387000Block14208_14240.append screenA387000Block14240_14272

def screenA387000Rows14272_14336 : List CellEndpoint := screenA387000Rows14272_14304++screenA387000Rows14304_14336
theorem screenA387000Block14272_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14272 screenA387000Boundary14336 screenA387000Rows14272_14336 :=
  screenA387000Block14272_14304.append screenA387000Block14304_14336

def screenA387000Rows14208_14336 : List CellEndpoint := screenA387000Rows14208_14272++screenA387000Rows14272_14336
theorem screenA387000Block14208_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14208 screenA387000Boundary14336 screenA387000Rows14208_14336 :=
  screenA387000Block14208_14272.append screenA387000Block14272_14336

def screenA387000Rows14080_14336 : List CellEndpoint := screenA387000Rows14080_14208++screenA387000Rows14208_14336
theorem screenA387000Block14080_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14080 screenA387000Boundary14336 screenA387000Rows14080_14336 :=
  screenA387000Block14080_14208.append screenA387000Block14208_14336

def screenA387000Rows13824_14336 : List CellEndpoint := screenA387000Rows13824_14080++screenA387000Rows14080_14336
theorem screenA387000Block13824_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13824 screenA387000Boundary14336 screenA387000Rows13824_14336 :=
  screenA387000Block13824_14080.append screenA387000Block14080_14336

end V8.RealModel.ScreenGrid
