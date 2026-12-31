import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows05632_05664 : List CellEndpoint := [
  ⟨3762821,4029211⟩,
  ⟨3762732,4029127⟩,
  ⟨3762643,4029044⟩,
  ⟨3762554,4028960⟩,
  ⟨3762465,4028877⟩,
  ⟨3762377,4028793⟩,
  ⟨3762288,4028710⟩,
  ⟨3762199,4028627⟩,
  ⟨3762110,4028543⟩,
  ⟨3762022,4028460⟩,
  ⟨3761933,4028377⟩,
  ⟨3761844,4028293⟩,
  ⟨3761755,4028210⟩,
  ⟨3761667,4028126⟩,
  ⟨3761578,4028043⟩,
  ⟨3761489,4027960⟩,
  ⟨3761401,4027877⟩,
  ⟨3761312,4027793⟩,
  ⟨3761223,4027710⟩,
  ⟨3761135,4027627⟩,
  ⟨3761046,4027544⟩,
  ⟨3760958,4027460⟩,
  ⟨3760869,4027377⟩,
  ⟨3760781,4027294⟩,
  ⟨3760692,4027211⟩,
  ⟨3760604,4027128⟩,
  ⟨3760515,4027045⟩,
  ⟨3760427,4026961⟩,
  ⟨3760338,4026878⟩,
  ⟨3760250,4026795⟩,
  ⟨3760161,4026712⟩,
  ⟨3760073,4026629⟩
]

theorem screenA198400Block05632_05664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05632 screenA198400Boundary05664 screenA198400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5632 screenA198400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05664_05696 : List CellEndpoint := [
  ⟨3759984,4026546⟩,
  ⟨3759896,4026463⟩,
  ⟨3759807,4026380⟩,
  ⟨3759719,4026297⟩,
  ⟨3759631,4026214⟩,
  ⟨3759542,4026131⟩,
  ⟨3759454,4026048⟩,
  ⟨3759366,4025965⟩,
  ⟨3759277,4025882⟩,
  ⟨3759189,4025799⟩,
  ⟨3759101,4025716⟩,
  ⟨3759012,4025633⟩,
  ⟨3758924,4025550⟩,
  ⟨3758836,4025467⟩,
  ⟨3758748,4025384⟩,
  ⟨3758659,4025301⟩,
  ⟨3758571,4025218⟩,
  ⟨3758483,4025136⟩,
  ⟨3758395,4025053⟩,
  ⟨3758307,4024970⟩,
  ⟨3758218,4024887⟩,
  ⟨3758130,4024804⟩,
  ⟨3758042,4024722⟩,
  ⟨3757954,4024639⟩,
  ⟨3757866,4024556⟩,
  ⟨3757778,4024473⟩,
  ⟨3757690,4024391⟩,
  ⟨3757602,4024308⟩,
  ⟨3757514,4024225⟩,
  ⟨3757426,4024142⟩,
  ⟨3757338,4024060⟩,
  ⟨3757250,4023977⟩
]

theorem screenA198400Block05664_05696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05664 screenA198400Boundary05696 screenA198400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5664 screenA198400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05696_05728 : List CellEndpoint := [
  ⟨3757162,4023894⟩,
  ⟨3757074,4023812⟩,
  ⟨3756986,4023729⟩,
  ⟨3756898,4023647⟩,
  ⟨3756810,4023564⟩,
  ⟨3756722,4023481⟩,
  ⟨3756634,4023399⟩,
  ⟨3756546,4023316⟩,
  ⟨3756458,4023234⟩,
  ⟨3756370,4023151⟩,
  ⟨3756282,4023069⟩,
  ⟨3756194,4022986⟩,
  ⟨3756107,4022904⟩,
  ⟨3756019,4022821⟩,
  ⟨3755931,4022739⟩,
  ⟨3755843,4022656⟩,
  ⟨3755755,4022574⟩,
  ⟨3755668,4022491⟩,
  ⟨3755580,4022409⟩,
  ⟨3755492,4022326⟩,
  ⟨3755404,4022244⟩,
  ⟨3755317,4022162⟩,
  ⟨3755229,4022079⟩,
  ⟨3755141,4021997⟩,
  ⟨3755054,4021915⟩,
  ⟨3754966,4021832⟩,
  ⟨3754878,4021750⟩,
  ⟨3754791,4021668⟩,
  ⟨3754703,4021585⟩,
  ⟨3754615,4021503⟩,
  ⟨3754528,4021421⟩,
  ⟨3754440,4021339⟩
]

theorem screenA198400Block05696_05728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05696 screenA198400Boundary05728 screenA198400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5696 screenA198400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05728_05760 : List CellEndpoint := [
  ⟨3754353,4021256⟩,
  ⟨3754265,4021174⟩,
  ⟨3754178,4021092⟩,
  ⟨3754090,4021010⟩,
  ⟨3754003,4020927⟩,
  ⟨3753915,4020845⟩,
  ⟨3753828,4020763⟩,
  ⟨3753740,4020681⟩,
  ⟨3753653,4020599⟩,
  ⟨3753565,4020517⟩,
  ⟨3753478,4020435⟩,
  ⟨3753390,4020352⟩,
  ⟨3753303,4020270⟩,
  ⟨3753216,4020188⟩,
  ⟨3753128,4020106⟩,
  ⟨3753041,4020024⟩,
  ⟨3752953,4019942⟩,
  ⟨3752866,4019860⟩,
  ⟨3752779,4019778⟩,
  ⟨3752691,4019696⟩,
  ⟨3752604,4019614⟩,
  ⟨3752517,4019532⟩,
  ⟨3752430,4019450⟩,
  ⟨3752342,4019368⟩,
  ⟨3752255,4019286⟩,
  ⟨3752168,4019204⟩,
  ⟨3752081,4019123⟩,
  ⟨3751993,4019041⟩,
  ⟨3751906,4018959⟩,
  ⟨3751819,4018877⟩,
  ⟨3751732,4018795⟩,
  ⟨3751645,4018713⟩
]

theorem screenA198400Block05728_05760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05728 screenA198400Boundary05760 screenA198400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5728 screenA198400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05760_05792 : List CellEndpoint := [
  ⟨3751558,4018631⟩,
  ⟨3751470,4018549⟩,
  ⟨3751383,4018468⟩,
  ⟨3751296,4018386⟩,
  ⟨3751209,4018304⟩,
  ⟨3751122,4018222⟩,
  ⟨3751035,4018141⟩,
  ⟨3750948,4018059⟩,
  ⟨3750861,4017977⟩,
  ⟨3750774,4017895⟩,
  ⟨3750687,4017814⟩,
  ⟨3750600,4017732⟩,
  ⟨3750513,4017650⟩,
  ⟨3750426,4017569⟩,
  ⟨3750339,4017487⟩,
  ⟨3750252,4017405⟩,
  ⟨3750165,4017324⟩,
  ⟨3750078,4017242⟩,
  ⟨3749991,4017160⟩,
  ⟨3749904,4017079⟩,
  ⟨3749817,4016997⟩,
  ⟨3749731,4016916⟩,
  ⟨3749644,4016834⟩,
  ⟨3749557,4016753⟩,
  ⟨3749470,4016671⟩,
  ⟨3749383,4016590⟩,
  ⟨3749296,4016508⟩,
  ⟨3749210,4016427⟩,
  ⟨3749123,4016345⟩,
  ⟨3749036,4016264⟩,
  ⟨3748949,4016182⟩,
  ⟨3748863,4016101⟩
]

theorem screenA198400Block05760_05792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05760 screenA198400Boundary05792 screenA198400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5760 screenA198400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05792_05824 : List CellEndpoint := [
  ⟨3748776,4016019⟩,
  ⟨3748689,4015938⟩,
  ⟨3748602,4015857⟩,
  ⟨3748516,4015775⟩,
  ⟨3748429,4015694⟩,
  ⟨3748342,4015612⟩,
  ⟨3748256,4015531⟩,
  ⟨3748169,4015450⟩,
  ⟨3748083,4015368⟩,
  ⟨3747996,4015287⟩,
  ⟨3747909,4015206⟩,
  ⟨3747823,4015124⟩,
  ⟨3747736,4015043⟩,
  ⟨3747650,4014962⟩,
  ⟨3747563,4014881⟩,
  ⟨3747477,4014799⟩,
  ⟨3747390,4014718⟩,
  ⟨3747304,4014637⟩,
  ⟨3747217,4014556⟩,
  ⟨3747131,4014475⟩,
  ⟨3747044,4014393⟩,
  ⟨3746958,4014312⟩,
  ⟨3746871,4014231⟩,
  ⟨3746785,4014150⟩,
  ⟨3746698,4014069⟩,
  ⟨3746612,4013988⟩,
  ⟨3746526,4013907⟩,
  ⟨3746439,4013825⟩,
  ⟨3746353,4013744⟩,
  ⟨3746267,4013663⟩,
  ⟨3746180,4013582⟩,
  ⟨3746094,4013501⟩
]

theorem screenA198400Block05792_05824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05792 screenA198400Boundary05824 screenA198400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5792 screenA198400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05824_05856 : List CellEndpoint := [
  ⟨3746008,4013420⟩,
  ⟨3745921,4013339⟩,
  ⟨3745835,4013258⟩,
  ⟨3745749,4013177⟩,
  ⟨3745662,4013096⟩,
  ⟨3745576,4013015⟩,
  ⟨3745490,4012934⟩,
  ⟨3745404,4012853⟩,
  ⟨3745318,4012772⟩,
  ⟨3745231,4012692⟩,
  ⟨3745145,4012611⟩,
  ⟨3745059,4012530⟩,
  ⟨3744973,4012449⟩,
  ⟨3744887,4012368⟩,
  ⟨3744801,4012287⟩,
  ⟨3744714,4012206⟩,
  ⟨3744628,4012125⟩,
  ⟨3744542,4012045⟩,
  ⟨3744456,4011964⟩,
  ⟨3744370,4011883⟩,
  ⟨3744284,4011802⟩,
  ⟨3744198,4011721⟩,
  ⟨3744112,4011641⟩,
  ⟨3744026,4011560⟩,
  ⟨3743940,4011479⟩,
  ⟨3743854,4011399⟩,
  ⟨3743768,4011318⟩,
  ⟨3743682,4011237⟩,
  ⟨3743596,4011156⟩,
  ⟨3743510,4011076⟩,
  ⟨3743424,4010995⟩,
  ⟨3743338,4010914⟩
]

theorem screenA198400Block05824_05856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05824 screenA198400Boundary05856 screenA198400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5824 screenA198400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05856_05888 : List CellEndpoint := [
  ⟨3743252,4010834⟩,
  ⟨3743167,4010753⟩,
  ⟨3743081,4010673⟩,
  ⟨3742995,4010592⟩,
  ⟨3742909,4010511⟩,
  ⟨3742823,4010431⟩,
  ⟨3742737,4010350⟩,
  ⟨3742652,4010270⟩,
  ⟨3742566,4010189⟩,
  ⟨3742480,4010109⟩,
  ⟨3742394,4010028⟩,
  ⟨3742308,4009948⟩,
  ⟨3742223,4009867⟩,
  ⟨3742137,4009787⟩,
  ⟨3742051,4009706⟩,
  ⟨3741966,4009626⟩,
  ⟨3741880,4009545⟩,
  ⟨3741794,4009465⟩,
  ⟨3741708,4009385⟩,
  ⟨3741623,4009304⟩,
  ⟨3741537,4009224⟩,
  ⟨3741452,4009143⟩,
  ⟨3741366,4009063⟩,
  ⟨3741280,4008983⟩,
  ⟨3741195,4008902⟩,
  ⟨3741109,4008822⟩,
  ⟨3741024,4008742⟩,
  ⟨3740938,4008661⟩,
  ⟨3740853,4008581⟩,
  ⟨3740767,4008501⟩,
  ⟨3740681,4008421⟩,
  ⟨3740596,4008340⟩
]

theorem screenA198400Block05856_05888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05856 screenA198400Boundary05888 screenA198400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5856 screenA198400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05888_05920 : List CellEndpoint := [
  ⟨3740510,4008260⟩,
  ⟨3740425,4008180⟩,
  ⟨3740340,4008100⟩,
  ⟨3740254,4008019⟩,
  ⟨3740169,4007939⟩,
  ⟨3740083,4007859⟩,
  ⟨3739998,4007779⟩,
  ⟨3739912,4007699⟩,
  ⟨3739827,4007619⟩,
  ⟨3739742,4007538⟩,
  ⟨3739656,4007458⟩,
  ⟨3739571,4007378⟩,
  ⟨3739486,4007298⟩,
  ⟨3739400,4007218⟩,
  ⟨3739315,4007138⟩,
  ⟨3739230,4007058⟩,
  ⟨3739144,4006978⟩,
  ⟨3739059,4006898⟩,
  ⟨3738974,4006818⟩,
  ⟨3738888,4006738⟩,
  ⟨3738803,4006658⟩,
  ⟨3738718,4006578⟩,
  ⟨3738633,4006498⟩,
  ⟨3738548,4006418⟩,
  ⟨3738462,4006338⟩,
  ⟨3738377,4006258⟩,
  ⟨3738292,4006178⟩,
  ⟨3738207,4006098⟩,
  ⟨3738122,4006018⟩,
  ⟨3738037,4005938⟩,
  ⟨3737951,4005858⟩,
  ⟨3737866,4005779⟩
]

theorem screenA198400Block05888_05920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05888 screenA198400Boundary05920 screenA198400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5888 screenA198400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05920_05952 : List CellEndpoint := [
  ⟨3737781,4005699⟩,
  ⟨3737696,4005619⟩,
  ⟨3737611,4005539⟩,
  ⟨3737526,4005459⟩,
  ⟨3737441,4005379⟩,
  ⟨3737356,4005300⟩,
  ⟨3737271,4005220⟩,
  ⟨3737186,4005140⟩,
  ⟨3737101,4005060⟩,
  ⟨3737016,4004981⟩,
  ⟨3736931,4004901⟩,
  ⟨3736846,4004821⟩,
  ⟨3736761,4004741⟩,
  ⟨3736676,4004662⟩,
  ⟨3736591,4004582⟩,
  ⟨3736506,4004502⟩,
  ⟨3736422,4004423⟩,
  ⟨3736337,4004343⟩,
  ⟨3736252,4004263⟩,
  ⟨3736167,4004184⟩,
  ⟨3736082,4004104⟩,
  ⟨3735997,4004025⟩,
  ⟨3735913,4003945⟩,
  ⟨3735828,4003865⟩,
  ⟨3735743,4003786⟩,
  ⟨3735658,4003706⟩,
  ⟨3735573,4003627⟩,
  ⟨3735489,4003547⟩,
  ⟨3735404,4003468⟩,
  ⟨3735319,4003388⟩,
  ⟨3735234,4003309⟩,
  ⟨3735150,4003229⟩
]

theorem screenA198400Block05920_05952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05920 screenA198400Boundary05952 screenA198400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5920 screenA198400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05952_05984 : List CellEndpoint := [
  ⟨3735065,4003150⟩,
  ⟨3734980,4003070⟩,
  ⟨3734896,4002991⟩,
  ⟨3734811,4002911⟩,
  ⟨3734726,4002832⟩,
  ⟨3734642,4002753⟩,
  ⟨3734557,4002673⟩,
  ⟨3734473,4002594⟩,
  ⟨3734388,4002514⟩,
  ⟨3734303,4002435⟩,
  ⟨3734219,4002356⟩,
  ⟨3734134,4002276⟩,
  ⟨3734050,4002197⟩,
  ⟨3733965,4002118⟩,
  ⟨3733881,4002038⟩,
  ⟨3733796,4001959⟩,
  ⟨3733712,4001880⟩,
  ⟨3733627,4001801⟩,
  ⟨3733543,4001721⟩,
  ⟨3733458,4001642⟩,
  ⟨3733374,4001563⟩,
  ⟨3733289,4001484⟩,
  ⟨3733205,4001404⟩,
  ⟨3733121,4001325⟩,
  ⟨3733036,4001246⟩,
  ⟨3732952,4001167⟩,
  ⟨3732867,4001088⟩,
  ⟨3732783,4001009⟩,
  ⟨3732699,4000929⟩,
  ⟨3732614,4000850⟩,
  ⟨3732530,4000771⟩,
  ⟨3732446,4000692⟩
]

theorem screenA198400Block05952_05984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05952 screenA198400Boundary05984 screenA198400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5952 screenA198400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05984_06016 : List CellEndpoint := [
  ⟨3732361,4000613⟩,
  ⟨3732277,4000534⟩,
  ⟨3732193,4000455⟩,
  ⟨3732109,4000376⟩,
  ⟨3732024,4000297⟩,
  ⟨3731940,4000218⟩,
  ⟨3731856,4000139⟩,
  ⟨3731772,4000060⟩,
  ⟨3731688,3999981⟩,
  ⟨3731603,3999902⟩,
  ⟨3731519,3999823⟩,
  ⟨3731435,3999744⟩,
  ⟨3731351,3999665⟩,
  ⟨3731267,3999586⟩,
  ⟨3731183,3999507⟩,
  ⟨3731098,3999428⟩,
  ⟨3731014,3999349⟩,
  ⟨3730930,3999270⟩,
  ⟨3730846,3999191⟩,
  ⟨3730762,3999113⟩,
  ⟨3730678,3999034⟩,
  ⟨3730594,3998955⟩,
  ⟨3730510,3998876⟩,
  ⟨3730426,3998797⟩,
  ⟨3730342,3998718⟩,
  ⟨3730258,3998640⟩,
  ⟨3730174,3998561⟩,
  ⟨3730090,3998482⟩,
  ⟨3730006,3998403⟩,
  ⟨3729922,3998325⟩,
  ⟨3729838,3998246⟩,
  ⟨3729754,3998167⟩
]

theorem screenA198400Block05984_06016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05984 screenA198400Boundary06016 screenA198400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 5984 screenA198400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06016_06048 : List CellEndpoint := [
  ⟨3729670,3998088⟩,
  ⟨3729586,3998010⟩,
  ⟨3729503,3997931⟩,
  ⟨3729419,3997852⟩,
  ⟨3729335,3997774⟩,
  ⟨3729251,3997695⟩,
  ⟨3729167,3997616⟩,
  ⟨3729083,3997538⟩,
  ⟨3728999,3997459⟩,
  ⟨3728916,3997380⟩,
  ⟨3728832,3997302⟩,
  ⟨3728748,3997223⟩,
  ⟨3728664,3997145⟩,
  ⟨3728581,3997066⟩,
  ⟨3728497,3996988⟩,
  ⟨3728413,3996909⟩,
  ⟨3728329,3996831⟩,
  ⟨3728246,3996752⟩,
  ⟨3728162,3996673⟩,
  ⟨3728078,3996595⟩,
  ⟨3727995,3996517⟩,
  ⟨3727911,3996438⟩,
  ⟨3727827,3996360⟩,
  ⟨3727744,3996281⟩,
  ⟨3727660,3996203⟩,
  ⟨3727577,3996124⟩,
  ⟨3727493,3996046⟩,
  ⟨3727409,3995967⟩,
  ⟨3727326,3995889⟩,
  ⟨3727242,3995811⟩,
  ⟨3727159,3995732⟩,
  ⟨3727075,3995654⟩
]

theorem screenA198400Block06016_06048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06016 screenA198400Boundary06048 screenA198400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6016 screenA198400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06048_06080 : List CellEndpoint := [
  ⟨3726992,3995576⟩,
  ⟨3726908,3995497⟩,
  ⟨3726825,3995419⟩,
  ⟨3726741,3995341⟩,
  ⟨3726658,3995262⟩,
  ⟨3726574,3995184⟩,
  ⟨3726491,3995106⟩,
  ⟨3726407,3995028⟩,
  ⟨3726324,3994949⟩,
  ⟨3726240,3994871⟩,
  ⟨3726157,3994793⟩,
  ⟨3726074,3994715⟩,
  ⟨3725990,3994636⟩,
  ⟨3725907,3994558⟩,
  ⟨3725824,3994480⟩,
  ⟨3725740,3994402⟩,
  ⟨3725657,3994324⟩,
  ⟨3725574,3994246⟩,
  ⟨3725490,3994167⟩,
  ⟨3725407,3994089⟩,
  ⟨3725324,3994011⟩,
  ⟨3725240,3993933⟩,
  ⟨3725157,3993855⟩,
  ⟨3725074,3993777⟩,
  ⟨3724991,3993699⟩,
  ⟨3724907,3993621⟩,
  ⟨3724824,3993543⟩,
  ⟨3724741,3993465⟩,
  ⟨3724658,3993387⟩,
  ⟨3724575,3993309⟩,
  ⟨3724492,3993231⟩,
  ⟨3724408,3993153⟩
]

theorem screenA198400Block06048_06080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06048 screenA198400Boundary06080 screenA198400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6048 screenA198400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06080_06112 : List CellEndpoint := [
  ⟨3724325,3993075⟩,
  ⟨3724242,3992997⟩,
  ⟨3724159,3992919⟩,
  ⟨3724076,3992841⟩,
  ⟨3723993,3992763⟩,
  ⟨3723910,3992685⟩,
  ⟨3723827,3992607⟩,
  ⟨3723744,3992529⟩,
  ⟨3723660,3992451⟩,
  ⟨3723577,3992374⟩,
  ⟨3723494,3992296⟩,
  ⟨3723411,3992218⟩,
  ⟨3723328,3992140⟩,
  ⟨3723245,3992062⟩,
  ⟨3723162,3991984⟩,
  ⟨3723079,3991907⟩,
  ⟨3722997,3991829⟩,
  ⟨3722914,3991751⟩,
  ⟨3722831,3991673⟩,
  ⟨3722748,3991595⟩,
  ⟨3722665,3991518⟩,
  ⟨3722582,3991440⟩,
  ⟨3722499,3991362⟩,
  ⟨3722416,3991285⟩,
  ⟨3722333,3991207⟩,
  ⟨3722251,3991129⟩,
  ⟨3722168,3991051⟩,
  ⟨3722085,3990974⟩,
  ⟨3722002,3990896⟩,
  ⟨3721919,3990819⟩,
  ⟨3721836,3990741⟩,
  ⟨3721754,3990663⟩
]

theorem screenA198400Block06080_06112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06080 screenA198400Boundary06112 screenA198400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6080 screenA198400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06112_06144 : List CellEndpoint := [
  ⟨3721671,3990586⟩,
  ⟨3721588,3990508⟩,
  ⟨3721505,3990430⟩,
  ⟨3721423,3990353⟩,
  ⟨3721340,3990275⟩,
  ⟨3721257,3990198⟩,
  ⟨3721175,3990120⟩,
  ⟨3721092,3990043⟩,
  ⟨3721009,3989965⟩,
  ⟨3720927,3989888⟩,
  ⟨3720844,3989810⟩,
  ⟨3720761,3989733⟩,
  ⟨3720679,3989655⟩,
  ⟨3720596,3989578⟩,
  ⟨3720513,3989500⟩,
  ⟨3720431,3989423⟩,
  ⟨3720348,3989345⟩,
  ⟨3720266,3989268⟩,
  ⟨3720183,3989191⟩,
  ⟨3720101,3989113⟩,
  ⟨3720018,3989036⟩,
  ⟨3719936,3988958⟩,
  ⟨3719853,3988881⟩,
  ⟨3719771,3988804⟩,
  ⟨3719688,3988726⟩,
  ⟨3719606,3988649⟩,
  ⟨3719523,3988572⟩,
  ⟨3719441,3988494⟩,
  ⟨3719358,3988417⟩,
  ⟨3719276,3988340⟩,
  ⟨3719193,3988263⟩,
  ⟨3719111,3988185⟩
]

theorem screenA198400Block06112_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06112 screenA198400Boundary06144 screenA198400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6112 screenA198400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows05632_05696 : List CellEndpoint := screenA198400Rows05632_05664++screenA198400Rows05664_05696
theorem screenA198400Block05632_05696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05632 screenA198400Boundary05696 screenA198400Rows05632_05696 :=
  screenA198400Block05632_05664.append screenA198400Block05664_05696

def screenA198400Rows05696_05760 : List CellEndpoint := screenA198400Rows05696_05728++screenA198400Rows05728_05760
theorem screenA198400Block05696_05760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05696 screenA198400Boundary05760 screenA198400Rows05696_05760 :=
  screenA198400Block05696_05728.append screenA198400Block05728_05760

def screenA198400Rows05632_05760 : List CellEndpoint := screenA198400Rows05632_05696++screenA198400Rows05696_05760
theorem screenA198400Block05632_05760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05632 screenA198400Boundary05760 screenA198400Rows05632_05760 :=
  screenA198400Block05632_05696.append screenA198400Block05696_05760

def screenA198400Rows05760_05824 : List CellEndpoint := screenA198400Rows05760_05792++screenA198400Rows05792_05824
theorem screenA198400Block05760_05824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05760 screenA198400Boundary05824 screenA198400Rows05760_05824 :=
  screenA198400Block05760_05792.append screenA198400Block05792_05824

def screenA198400Rows05824_05888 : List CellEndpoint := screenA198400Rows05824_05856++screenA198400Rows05856_05888
theorem screenA198400Block05824_05888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05824 screenA198400Boundary05888 screenA198400Rows05824_05888 :=
  screenA198400Block05824_05856.append screenA198400Block05856_05888

def screenA198400Rows05760_05888 : List CellEndpoint := screenA198400Rows05760_05824++screenA198400Rows05824_05888
theorem screenA198400Block05760_05888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05760 screenA198400Boundary05888 screenA198400Rows05760_05888 :=
  screenA198400Block05760_05824.append screenA198400Block05824_05888

def screenA198400Rows05632_05888 : List CellEndpoint := screenA198400Rows05632_05760++screenA198400Rows05760_05888
theorem screenA198400Block05632_05888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05632 screenA198400Boundary05888 screenA198400Rows05632_05888 :=
  screenA198400Block05632_05760.append screenA198400Block05760_05888

def screenA198400Rows05888_05952 : List CellEndpoint := screenA198400Rows05888_05920++screenA198400Rows05920_05952
theorem screenA198400Block05888_05952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05888 screenA198400Boundary05952 screenA198400Rows05888_05952 :=
  screenA198400Block05888_05920.append screenA198400Block05920_05952

def screenA198400Rows05952_06016 : List CellEndpoint := screenA198400Rows05952_05984++screenA198400Rows05984_06016
theorem screenA198400Block05952_06016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05952 screenA198400Boundary06016 screenA198400Rows05952_06016 :=
  screenA198400Block05952_05984.append screenA198400Block05984_06016

def screenA198400Rows05888_06016 : List CellEndpoint := screenA198400Rows05888_05952++screenA198400Rows05952_06016
theorem screenA198400Block05888_06016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05888 screenA198400Boundary06016 screenA198400Rows05888_06016 :=
  screenA198400Block05888_05952.append screenA198400Block05952_06016

def screenA198400Rows06016_06080 : List CellEndpoint := screenA198400Rows06016_06048++screenA198400Rows06048_06080
theorem screenA198400Block06016_06080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06016 screenA198400Boundary06080 screenA198400Rows06016_06080 :=
  screenA198400Block06016_06048.append screenA198400Block06048_06080

def screenA198400Rows06080_06144 : List CellEndpoint := screenA198400Rows06080_06112++screenA198400Rows06112_06144
theorem screenA198400Block06080_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06080 screenA198400Boundary06144 screenA198400Rows06080_06144 :=
  screenA198400Block06080_06112.append screenA198400Block06112_06144

def screenA198400Rows06016_06144 : List CellEndpoint := screenA198400Rows06016_06080++screenA198400Rows06080_06144
theorem screenA198400Block06016_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06016 screenA198400Boundary06144 screenA198400Rows06016_06144 :=
  screenA198400Block06016_06080.append screenA198400Block06080_06144

def screenA198400Rows05888_06144 : List CellEndpoint := screenA198400Rows05888_06016++screenA198400Rows06016_06144
theorem screenA198400Block05888_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05888 screenA198400Boundary06144 screenA198400Rows05888_06144 :=
  screenA198400Block05888_06016.append screenA198400Block06016_06144

def screenA198400Rows05632_06144 : List CellEndpoint := screenA198400Rows05632_05888++screenA198400Rows05888_06144
theorem screenA198400Block05632_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05632 screenA198400Boundary06144 screenA198400Rows05632_06144 :=
  screenA198400Block05632_05888.append screenA198400Block05888_06144

end V8.RealModel.ScreenGrid
