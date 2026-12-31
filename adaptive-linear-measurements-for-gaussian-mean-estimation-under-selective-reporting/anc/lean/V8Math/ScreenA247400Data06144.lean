import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows06144_06176 : List CellEndpoint := [
  ⟨3777347,4042880⟩,
  ⟨3777266,4042803⟩,
  ⟨3777185,4042727⟩,
  ⟨3777104,4042651⟩,
  ⟨3777022,4042575⟩,
  ⟨3776941,4042498⟩,
  ⟨3776860,4042422⟩,
  ⟨3776779,4042346⟩,
  ⟨3776698,4042270⟩,
  ⟨3776617,4042193⟩,
  ⟨3776536,4042117⟩,
  ⟨3776455,4042041⟩,
  ⟨3776374,4041965⟩,
  ⟨3776293,4041889⟩,
  ⟨3776212,4041813⟩,
  ⟨3776130,4041736⟩,
  ⟨3776049,4041660⟩,
  ⟨3775968,4041584⟩,
  ⟨3775887,4041508⟩,
  ⟨3775806,4041432⟩,
  ⟨3775725,4041356⟩,
  ⟨3775645,4041280⟩,
  ⟨3775564,4041204⟩,
  ⟨3775483,4041128⟩,
  ⟨3775402,4041052⟩,
  ⟨3775321,4040976⟩,
  ⟨3775240,4040900⟩,
  ⟨3775159,4040824⟩,
  ⟨3775078,4040748⟩,
  ⟨3774997,4040672⟩,
  ⟨3774916,4040596⟩,
  ⟨3774835,4040520⟩
]

theorem screenA247400Block06144_06176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary06176 screenA247400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6144 screenA247400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06176_06208 : List CellEndpoint := [
  ⟨3774755,4040444⟩,
  ⟨3774674,4040368⟩,
  ⟨3774593,4040292⟩,
  ⟨3774512,4040216⟩,
  ⟨3774431,4040140⟩,
  ⟨3774351,4040064⟩,
  ⟨3774270,4039988⟩,
  ⟨3774189,4039913⟩,
  ⟨3774108,4039837⟩,
  ⟨3774028,4039761⟩,
  ⟨3773947,4039685⟩,
  ⟨3773866,4039609⟩,
  ⟨3773785,4039533⟩,
  ⟨3773705,4039458⟩,
  ⟨3773624,4039382⟩,
  ⟨3773543,4039306⟩,
  ⟨3773463,4039230⟩,
  ⟨3773382,4039154⟩,
  ⟨3773301,4039079⟩,
  ⟨3773221,4039003⟩,
  ⟨3773140,4038927⟩,
  ⟨3773060,4038851⟩,
  ⟨3772979,4038776⟩,
  ⟨3772898,4038700⟩,
  ⟨3772818,4038624⟩,
  ⟨3772737,4038549⟩,
  ⟨3772657,4038473⟩,
  ⟨3772576,4038397⟩,
  ⟨3772496,4038322⟩,
  ⟨3772415,4038246⟩,
  ⟨3772335,4038171⟩,
  ⟨3772254,4038095⟩
]

theorem screenA247400Block06176_06208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06176 screenA247400Boundary06208 screenA247400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6176 screenA247400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06208_06240 : List CellEndpoint := [
  ⟨3772174,4038019⟩,
  ⟨3772093,4037944⟩,
  ⟨3772013,4037868⟩,
  ⟨3771932,4037793⟩,
  ⟨3771852,4037717⟩,
  ⟨3771772,4037641⟩,
  ⟨3771691,4037566⟩,
  ⟨3771611,4037490⟩,
  ⟨3771530,4037415⟩,
  ⟨3771450,4037339⟩,
  ⟨3771370,4037264⟩,
  ⟨3771289,4037188⟩,
  ⟨3771209,4037113⟩,
  ⟨3771129,4037038⟩,
  ⟨3771048,4036962⟩,
  ⟨3770968,4036887⟩,
  ⟨3770888,4036811⟩,
  ⟨3770807,4036736⟩,
  ⟨3770727,4036660⟩,
  ⟨3770647,4036585⟩,
  ⟨3770567,4036510⟩,
  ⟨3770486,4036434⟩,
  ⟨3770406,4036359⟩,
  ⟨3770326,4036284⟩,
  ⟨3770246,4036208⟩,
  ⟨3770165,4036133⟩,
  ⟨3770085,4036058⟩,
  ⟨3770005,4035982⟩,
  ⟨3769925,4035907⟩,
  ⟨3769845,4035832⟩,
  ⟨3769765,4035756⟩,
  ⟨3769684,4035681⟩
]

theorem screenA247400Block06208_06240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06208 screenA247400Boundary06240 screenA247400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6208 screenA247400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06240_06272 : List CellEndpoint := [
  ⟨3769604,4035606⟩,
  ⟨3769524,4035531⟩,
  ⟨3769444,4035455⟩,
  ⟨3769364,4035380⟩,
  ⟨3769284,4035305⟩,
  ⟨3769204,4035230⟩,
  ⟨3769124,4035155⟩,
  ⟨3769044,4035079⟩,
  ⟨3768964,4035004⟩,
  ⟨3768884,4034929⟩,
  ⟨3768804,4034854⟩,
  ⟨3768724,4034779⟩,
  ⟨3768644,4034704⟩,
  ⟨3768564,4034629⟩,
  ⟨3768484,4034554⟩,
  ⟨3768404,4034478⟩,
  ⟨3768324,4034403⟩,
  ⟨3768244,4034328⟩,
  ⟨3768164,4034253⟩,
  ⟨3768084,4034178⟩,
  ⟨3768004,4034103⟩,
  ⟨3767925,4034028⟩,
  ⟨3767845,4033953⟩,
  ⟨3767765,4033878⟩,
  ⟨3767685,4033803⟩,
  ⟨3767605,4033728⟩,
  ⟨3767525,4033653⟩,
  ⟨3767445,4033578⟩,
  ⟨3767366,4033503⟩,
  ⟨3767286,4033428⟩,
  ⟨3767206,4033353⟩,
  ⟨3767126,4033278⟩
]

theorem screenA247400Block06240_06272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06240 screenA247400Boundary06272 screenA247400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6240 screenA247400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06272_06304 : List CellEndpoint := [
  ⟨3767047,4033204⟩,
  ⟨3766967,4033129⟩,
  ⟨3766887,4033054⟩,
  ⟨3766807,4032979⟩,
  ⟨3766728,4032904⟩,
  ⟨3766648,4032829⟩,
  ⟨3766568,4032754⟩,
  ⟨3766489,4032680⟩,
  ⟨3766409,4032605⟩,
  ⟨3766329,4032530⟩,
  ⟨3766250,4032455⟩,
  ⟨3766170,4032380⟩,
  ⟨3766090,4032305⟩,
  ⟨3766011,4032231⟩,
  ⟨3765931,4032156⟩,
  ⟨3765851,4032081⟩,
  ⟨3765772,4032006⟩,
  ⟨3765692,4031932⟩,
  ⟨3765613,4031857⟩,
  ⟨3765533,4031782⟩,
  ⟨3765454,4031708⟩,
  ⟨3765374,4031633⟩,
  ⟨3765295,4031558⟩,
  ⟨3765215,4031484⟩,
  ⟨3765136,4031409⟩,
  ⟨3765056,4031334⟩,
  ⟨3764977,4031260⟩,
  ⟨3764897,4031185⟩,
  ⟨3764818,4031110⟩,
  ⟨3764738,4031036⟩,
  ⟨3764659,4030961⟩,
  ⟨3764579,4030887⟩
]

theorem screenA247400Block06272_06304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06272 screenA247400Boundary06304 screenA247400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6272 screenA247400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06304_06336 : List CellEndpoint := [
  ⟨3764500,4030812⟩,
  ⟨3764421,4030738⟩,
  ⟨3764341,4030663⟩,
  ⟨3764262,4030589⟩,
  ⟨3764182,4030514⟩,
  ⟨3764103,4030439⟩,
  ⟨3764024,4030365⟩,
  ⟨3763944,4030290⟩,
  ⟨3763865,4030216⟩,
  ⟨3763786,4030142⟩,
  ⟨3763706,4030067⟩,
  ⟨3763627,4029993⟩,
  ⟨3763548,4029918⟩,
  ⟨3763469,4029844⟩,
  ⟨3763389,4029769⟩,
  ⟨3763310,4029695⟩,
  ⟨3763231,4029621⟩,
  ⟨3763152,4029546⟩,
  ⟨3763072,4029472⟩,
  ⟨3762993,4029397⟩,
  ⟨3762914,4029323⟩,
  ⟨3762835,4029249⟩,
  ⟨3762756,4029174⟩,
  ⟨3762677,4029100⟩,
  ⟨3762597,4029026⟩,
  ⟨3762518,4028951⟩,
  ⟨3762439,4028877⟩,
  ⟨3762360,4028803⟩,
  ⟨3762281,4028729⟩,
  ⟨3762202,4028654⟩,
  ⟨3762123,4028580⟩,
  ⟨3762044,4028506⟩
]

theorem screenA247400Block06304_06336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06304 screenA247400Boundary06336 screenA247400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6304 screenA247400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06336_06368 : List CellEndpoint := [
  ⟨3761965,4028432⟩,
  ⟨3761886,4028357⟩,
  ⟨3761807,4028283⟩,
  ⟨3761727,4028209⟩,
  ⟨3761648,4028135⟩,
  ⟨3761569,4028061⟩,
  ⟨3761490,4027986⟩,
  ⟨3761411,4027912⟩,
  ⟨3761333,4027838⟩,
  ⟨3761254,4027764⟩,
  ⟨3761175,4027690⟩,
  ⟨3761096,4027616⟩,
  ⟨3761017,4027542⟩,
  ⟨3760938,4027468⟩,
  ⟨3760859,4027393⟩,
  ⟨3760780,4027319⟩,
  ⟨3760701,4027245⟩,
  ⟨3760622,4027171⟩,
  ⟨3760543,4027097⟩,
  ⟨3760465,4027023⟩,
  ⟨3760386,4026949⟩,
  ⟨3760307,4026875⟩,
  ⟨3760228,4026801⟩,
  ⟨3760149,4026727⟩,
  ⟨3760070,4026653⟩,
  ⟨3759992,4026579⟩,
  ⟨3759913,4026505⟩,
  ⟨3759834,4026431⟩,
  ⟨3759755,4026357⟩,
  ⟨3759677,4026283⟩,
  ⟨3759598,4026210⟩,
  ⟨3759519,4026136⟩
]

theorem screenA247400Block06336_06368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06336 screenA247400Boundary06368 screenA247400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6336 screenA247400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06368_06400 : List CellEndpoint := [
  ⟨3759440,4026062⟩,
  ⟨3759362,4025988⟩,
  ⟨3759283,4025914⟩,
  ⟨3759204,4025840⟩,
  ⟨3759126,4025766⟩,
  ⟨3759047,4025692⟩,
  ⟨3758968,4025619⟩,
  ⟨3758890,4025545⟩,
  ⟨3758811,4025471⟩,
  ⟨3758732,4025397⟩,
  ⟨3758654,4025323⟩,
  ⟨3758575,4025250⟩,
  ⟨3758497,4025176⟩,
  ⟨3758418,4025102⟩,
  ⟨3758340,4025028⟩,
  ⟨3758261,4024955⟩,
  ⟨3758182,4024881⟩,
  ⟨3758104,4024807⟩,
  ⟨3758025,4024733⟩,
  ⟨3757947,4024660⟩,
  ⟨3757868,4024586⟩,
  ⟨3757790,4024512⟩,
  ⟨3757711,4024439⟩,
  ⟨3757633,4024365⟩,
  ⟨3757554,4024291⟩,
  ⟨3757476,4024218⟩,
  ⟨3757398,4024144⟩,
  ⟨3757319,4024070⟩,
  ⟨3757241,4023997⟩,
  ⟨3757162,4023923⟩,
  ⟨3757084,4023850⟩,
  ⟨3757005,4023776⟩
]

theorem screenA247400Block06368_06400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06368 screenA247400Boundary06400 screenA247400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6368 screenA247400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06400_06432 : List CellEndpoint := [
  ⟨3756927,4023703⟩,
  ⟨3756849,4023629⟩,
  ⟨3756770,4023555⟩,
  ⟨3756692,4023482⟩,
  ⟨3756614,4023408⟩,
  ⟨3756535,4023335⟩,
  ⟨3756457,4023261⟩,
  ⟨3756379,4023188⟩,
  ⟨3756300,4023114⟩,
  ⟨3756222,4023041⟩,
  ⟨3756144,4022967⟩,
  ⟨3756066,4022894⟩,
  ⟨3755987,4022821⟩,
  ⟨3755909,4022747⟩,
  ⟨3755831,4022674⟩,
  ⟨3755753,4022600⟩,
  ⟨3755675,4022527⟩,
  ⟨3755596,4022453⟩,
  ⟨3755518,4022380⟩,
  ⟨3755440,4022307⟩,
  ⟨3755362,4022233⟩,
  ⟨3755284,4022160⟩,
  ⟨3755206,4022087⟩,
  ⟨3755127,4022013⟩,
  ⟨3755049,4021940⟩,
  ⟨3754971,4021867⟩,
  ⟨3754893,4021793⟩,
  ⟨3754815,4021720⟩,
  ⟨3754737,4021647⟩,
  ⟨3754659,4021574⟩,
  ⟨3754581,4021500⟩,
  ⟨3754503,4021427⟩
]

theorem screenA247400Block06400_06432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06400 screenA247400Boundary06432 screenA247400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6400 screenA247400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06432_06464 : List CellEndpoint := [
  ⟨3754425,4021354⟩,
  ⟨3754347,4021281⟩,
  ⟨3754269,4021207⟩,
  ⟨3754191,4021134⟩,
  ⟨3754113,4021061⟩,
  ⟨3754035,4020988⟩,
  ⟨3753957,4020915⟩,
  ⟨3753879,4020841⟩,
  ⟨3753801,4020768⟩,
  ⟨3753723,4020695⟩,
  ⟨3753645,4020622⟩,
  ⟨3753567,4020549⟩,
  ⟨3753489,4020476⟩,
  ⟨3753411,4020403⟩,
  ⟨3753333,4020330⟩,
  ⟨3753256,4020256⟩,
  ⟨3753178,4020183⟩,
  ⟨3753100,4020110⟩,
  ⟨3753022,4020037⟩,
  ⟨3752944,4019964⟩,
  ⟨3752866,4019891⟩,
  ⟨3752789,4019818⟩,
  ⟨3752711,4019745⟩,
  ⟨3752633,4019672⟩,
  ⟨3752555,4019599⟩,
  ⟨3752477,4019526⟩,
  ⟨3752400,4019453⟩,
  ⟨3752322,4019380⟩,
  ⟨3752244,4019307⟩,
  ⟨3752166,4019234⟩,
  ⟨3752089,4019161⟩,
  ⟨3752011,4019088⟩
]

theorem screenA247400Block06432_06464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06432 screenA247400Boundary06464 screenA247400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6432 screenA247400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06464_06496 : List CellEndpoint := [
  ⟨3751933,4019016⟩,
  ⟨3751856,4018943⟩,
  ⟨3751778,4018870⟩,
  ⟨3751700,4018797⟩,
  ⟨3751623,4018724⟩,
  ⟨3751545,4018651⟩,
  ⟨3751467,4018578⟩,
  ⟨3751390,4018505⟩,
  ⟨3751312,4018433⟩,
  ⟨3751234,4018360⟩,
  ⟨3751157,4018287⟩,
  ⟨3751079,4018214⟩,
  ⟨3751002,4018141⟩,
  ⟨3750924,4018069⟩,
  ⟨3750847,4017996⟩,
  ⟨3750769,4017923⟩,
  ⟨3750692,4017850⟩,
  ⟨3750614,4017778⟩,
  ⟨3750536,4017705⟩,
  ⟨3750459,4017632⟩,
  ⟨3750381,4017559⟩,
  ⟨3750304,4017487⟩,
  ⟨3750227,4017414⟩,
  ⟨3750149,4017341⟩,
  ⟨3750072,4017269⟩,
  ⟨3749994,4017196⟩,
  ⟨3749917,4017123⟩,
  ⟨3749839,4017051⟩,
  ⟨3749762,4016978⟩,
  ⟨3749684,4016905⟩,
  ⟨3749607,4016833⟩,
  ⟨3749530,4016760⟩
]

theorem screenA247400Block06464_06496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06464 screenA247400Boundary06496 screenA247400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6464 screenA247400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06496_06528 : List CellEndpoint := [
  ⟨3749452,4016688⟩,
  ⟨3749375,4016615⟩,
  ⟨3749298,4016542⟩,
  ⟨3749220,4016470⟩,
  ⟨3749143,4016397⟩,
  ⟨3749066,4016325⟩,
  ⟨3748988,4016252⟩,
  ⟨3748911,4016180⟩,
  ⟨3748834,4016107⟩,
  ⟨3748756,4016035⟩,
  ⟨3748679,4015962⟩,
  ⟨3748602,4015890⟩,
  ⟨3748525,4015817⟩,
  ⟨3748447,4015745⟩,
  ⟨3748370,4015672⟩,
  ⟨3748293,4015600⟩,
  ⟨3748216,4015528⟩,
  ⟨3748139,4015455⟩,
  ⟨3748061,4015383⟩,
  ⟨3747984,4015310⟩,
  ⟨3747907,4015238⟩,
  ⟨3747830,4015165⟩,
  ⟨3747753,4015093⟩,
  ⟨3747676,4015021⟩,
  ⟨3747599,4014948⟩,
  ⟨3747521,4014876⟩,
  ⟨3747444,4014804⟩,
  ⟨3747367,4014731⟩,
  ⟨3747290,4014659⟩,
  ⟨3747213,4014587⟩,
  ⟨3747136,4014514⟩,
  ⟨3747059,4014442⟩
]

theorem screenA247400Block06496_06528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06496 screenA247400Boundary06528 screenA247400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6496 screenA247400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06528_06560 : List CellEndpoint := [
  ⟨3746982,4014370⟩,
  ⟨3746905,4014298⟩,
  ⟨3746828,4014225⟩,
  ⟨3746751,4014153⟩,
  ⟨3746674,4014081⟩,
  ⟨3746597,4014009⟩,
  ⟨3746520,4013936⟩,
  ⟨3746443,4013864⟩,
  ⟨3746366,4013792⟩,
  ⟨3746289,4013720⟩,
  ⟨3746212,4013648⟩,
  ⟨3746135,4013576⟩,
  ⟨3746058,4013503⟩,
  ⟨3745981,4013431⟩,
  ⟨3745904,4013359⟩,
  ⟨3745828,4013287⟩,
  ⟨3745751,4013215⟩,
  ⟨3745674,4013143⟩,
  ⟨3745597,4013071⟩,
  ⟨3745520,4012999⟩,
  ⟨3745443,4012927⟩,
  ⟨3745366,4012854⟩,
  ⟨3745290,4012782⟩,
  ⟨3745213,4012710⟩,
  ⟨3745136,4012638⟩,
  ⟨3745059,4012566⟩,
  ⟨3744983,4012494⟩,
  ⟨3744906,4012422⟩,
  ⟨3744829,4012350⟩,
  ⟨3744752,4012278⟩,
  ⟨3744676,4012206⟩,
  ⟨3744599,4012134⟩
]

theorem screenA247400Block06528_06560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06528 screenA247400Boundary06560 screenA247400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6528 screenA247400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06560_06592 : List CellEndpoint := [
  ⟨3744522,4012062⟩,
  ⟨3744445,4011990⟩,
  ⟨3744369,4011918⟩,
  ⟨3744292,4011847⟩,
  ⟨3744215,4011775⟩,
  ⟨3744139,4011703⟩,
  ⟨3744062,4011631⟩,
  ⟨3743985,4011559⟩,
  ⟨3743909,4011487⟩,
  ⟨3743832,4011415⟩,
  ⟨3743756,4011343⟩,
  ⟨3743679,4011271⟩,
  ⟨3743602,4011200⟩,
  ⟨3743526,4011128⟩,
  ⟨3743449,4011056⟩,
  ⟨3743373,4010984⟩,
  ⟨3743296,4010912⟩,
  ⟨3743220,4010841⟩,
  ⟨3743143,4010769⟩,
  ⟨3743067,4010697⟩,
  ⟨3742990,4010625⟩,
  ⟨3742914,4010553⟩,
  ⟨3742837,4010482⟩,
  ⟨3742761,4010410⟩,
  ⟨3742684,4010338⟩,
  ⟨3742608,4010267⟩,
  ⟨3742531,4010195⟩,
  ⟨3742455,4010123⟩,
  ⟨3742378,4010051⟩,
  ⟨3742302,4009980⟩,
  ⟨3742225,4009908⟩,
  ⟨3742149,4009836⟩
]

theorem screenA247400Block06560_06592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06560 screenA247400Boundary06592 screenA247400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6560 screenA247400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06592_06624 : List CellEndpoint := [
  ⟨3742073,4009765⟩,
  ⟨3741996,4009693⟩,
  ⟨3741920,4009622⟩,
  ⟨3741844,4009550⟩,
  ⟨3741767,4009478⟩,
  ⟨3741691,4009407⟩,
  ⟨3741615,4009335⟩,
  ⟨3741538,4009264⟩,
  ⟨3741462,4009192⟩,
  ⟨3741386,4009120⟩,
  ⟨3741309,4009049⟩,
  ⟨3741233,4008977⟩,
  ⟨3741157,4008906⟩,
  ⟨3741080,4008834⟩,
  ⟨3741004,4008763⟩,
  ⟨3740928,4008691⟩,
  ⟨3740852,4008620⟩,
  ⟨3740775,4008548⟩,
  ⟨3740699,4008477⟩,
  ⟨3740623,4008405⟩,
  ⟨3740547,4008334⟩,
  ⟨3740471,4008262⟩,
  ⟨3740395,4008191⟩,
  ⟨3740318,4008120⟩,
  ⟨3740242,4008048⟩,
  ⟨3740166,4007977⟩,
  ⟨3740090,4007905⟩,
  ⟨3740014,4007834⟩,
  ⟨3739938,4007763⟩,
  ⟨3739862,4007691⟩,
  ⟨3739785,4007620⟩,
  ⟨3739709,4007549⟩
]

theorem screenA247400Block06592_06624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06592 screenA247400Boundary06624 screenA247400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6592 screenA247400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06624_06656 : List CellEndpoint := [
  ⟨3739633,4007477⟩,
  ⟨3739557,4007406⟩,
  ⟨3739481,4007335⟩,
  ⟨3739405,4007263⟩,
  ⟨3739329,4007192⟩,
  ⟨3739253,4007121⟩,
  ⟨3739177,4007049⟩,
  ⟨3739101,4006978⟩,
  ⟨3739025,4006907⟩,
  ⟨3738949,4006836⟩,
  ⟨3738873,4006764⟩,
  ⟨3738797,4006693⟩,
  ⟨3738721,4006622⟩,
  ⟨3738645,4006551⟩,
  ⟨3738569,4006480⟩,
  ⟨3738493,4006408⟩,
  ⟨3738418,4006337⟩,
  ⟨3738342,4006266⟩,
  ⟨3738266,4006195⟩,
  ⟨3738190,4006124⟩,
  ⟨3738114,4006052⟩,
  ⟨3738038,4005981⟩,
  ⟨3737962,4005910⟩,
  ⟨3737886,4005839⟩,
  ⟨3737811,4005768⟩,
  ⟨3737735,4005697⟩,
  ⟨3737659,4005626⟩,
  ⟨3737583,4005555⟩,
  ⟨3737507,4005484⟩,
  ⟨3737432,4005413⟩,
  ⟨3737356,4005342⟩,
  ⟨3737280,4005271⟩
]

theorem screenA247400Block06624_06656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06624 screenA247400Boundary06656 screenA247400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6624 screenA247400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06144_06208 : List CellEndpoint := screenA247400Rows06144_06176++screenA247400Rows06176_06208
theorem screenA247400Block06144_06208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary06208 screenA247400Rows06144_06208 :=
  screenA247400Block06144_06176.append screenA247400Block06176_06208

def screenA247400Rows06208_06272 : List CellEndpoint := screenA247400Rows06208_06240++screenA247400Rows06240_06272
theorem screenA247400Block06208_06272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06208 screenA247400Boundary06272 screenA247400Rows06208_06272 :=
  screenA247400Block06208_06240.append screenA247400Block06240_06272

def screenA247400Rows06144_06272 : List CellEndpoint := screenA247400Rows06144_06208++screenA247400Rows06208_06272
theorem screenA247400Block06144_06272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary06272 screenA247400Rows06144_06272 :=
  screenA247400Block06144_06208.append screenA247400Block06208_06272

def screenA247400Rows06272_06336 : List CellEndpoint := screenA247400Rows06272_06304++screenA247400Rows06304_06336
theorem screenA247400Block06272_06336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06272 screenA247400Boundary06336 screenA247400Rows06272_06336 :=
  screenA247400Block06272_06304.append screenA247400Block06304_06336

def screenA247400Rows06336_06400 : List CellEndpoint := screenA247400Rows06336_06368++screenA247400Rows06368_06400
theorem screenA247400Block06336_06400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06336 screenA247400Boundary06400 screenA247400Rows06336_06400 :=
  screenA247400Block06336_06368.append screenA247400Block06368_06400

def screenA247400Rows06272_06400 : List CellEndpoint := screenA247400Rows06272_06336++screenA247400Rows06336_06400
theorem screenA247400Block06272_06400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06272 screenA247400Boundary06400 screenA247400Rows06272_06400 :=
  screenA247400Block06272_06336.append screenA247400Block06336_06400

def screenA247400Rows06144_06400 : List CellEndpoint := screenA247400Rows06144_06272++screenA247400Rows06272_06400
theorem screenA247400Block06144_06400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary06400 screenA247400Rows06144_06400 :=
  screenA247400Block06144_06272.append screenA247400Block06272_06400

def screenA247400Rows06400_06464 : List CellEndpoint := screenA247400Rows06400_06432++screenA247400Rows06432_06464
theorem screenA247400Block06400_06464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06400 screenA247400Boundary06464 screenA247400Rows06400_06464 :=
  screenA247400Block06400_06432.append screenA247400Block06432_06464

def screenA247400Rows06464_06528 : List CellEndpoint := screenA247400Rows06464_06496++screenA247400Rows06496_06528
theorem screenA247400Block06464_06528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06464 screenA247400Boundary06528 screenA247400Rows06464_06528 :=
  screenA247400Block06464_06496.append screenA247400Block06496_06528

def screenA247400Rows06400_06528 : List CellEndpoint := screenA247400Rows06400_06464++screenA247400Rows06464_06528
theorem screenA247400Block06400_06528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06400 screenA247400Boundary06528 screenA247400Rows06400_06528 :=
  screenA247400Block06400_06464.append screenA247400Block06464_06528

def screenA247400Rows06528_06592 : List CellEndpoint := screenA247400Rows06528_06560++screenA247400Rows06560_06592
theorem screenA247400Block06528_06592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06528 screenA247400Boundary06592 screenA247400Rows06528_06592 :=
  screenA247400Block06528_06560.append screenA247400Block06560_06592

def screenA247400Rows06592_06656 : List CellEndpoint := screenA247400Rows06592_06624++screenA247400Rows06624_06656
theorem screenA247400Block06592_06656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06592 screenA247400Boundary06656 screenA247400Rows06592_06656 :=
  screenA247400Block06592_06624.append screenA247400Block06624_06656

def screenA247400Rows06528_06656 : List CellEndpoint := screenA247400Rows06528_06592++screenA247400Rows06592_06656
theorem screenA247400Block06528_06656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06528 screenA247400Boundary06656 screenA247400Rows06528_06656 :=
  screenA247400Block06528_06592.append screenA247400Block06592_06656

def screenA247400Rows06400_06656 : List CellEndpoint := screenA247400Rows06400_06528++screenA247400Rows06528_06656
theorem screenA247400Block06400_06656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06400 screenA247400Boundary06656 screenA247400Rows06400_06656 :=
  screenA247400Block06400_06528.append screenA247400Block06528_06656

def screenA247400Rows06144_06656 : List CellEndpoint := screenA247400Rows06144_06400++screenA247400Rows06400_06656
theorem screenA247400Block06144_06656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary06656 screenA247400Rows06144_06656 :=
  screenA247400Block06144_06400.append screenA247400Block06400_06656

end V8.RealModel.ScreenGrid
