import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows05120_05152 : List CellEndpoint := [
  ⟨3957137,4212346⟩,
  ⟨3957044,4212258⟩,
  ⟨3956951,4212170⟩,
  ⟨3956857,4212082⟩,
  ⟨3956764,4211993⟩,
  ⟨3956671,4211905⟩,
  ⟨3956578,4211817⟩,
  ⟨3956484,4211729⟩,
  ⟨3956391,4211641⟩,
  ⟨3956298,4211553⟩,
  ⟨3956205,4211465⟩,
  ⟨3956112,4211377⟩,
  ⟨3956018,4211289⟩,
  ⟨3955925,4211201⟩,
  ⟨3955832,4211113⟩,
  ⟨3955739,4211025⟩,
  ⟨3955646,4210937⟩,
  ⟨3955553,4210849⟩,
  ⟨3955460,4210761⟩,
  ⟨3955367,4210673⟩,
  ⟨3955274,4210585⟩,
  ⟨3955181,4210497⟩,
  ⟨3955088,4210409⟩,
  ⟨3954995,4210321⟩,
  ⟨3954902,4210234⟩,
  ⟨3954809,4210146⟩,
  ⟨3954716,4210058⟩,
  ⟨3954623,4209970⟩,
  ⟨3954530,4209882⟩,
  ⟨3954437,4209795⟩,
  ⟨3954344,4209707⟩,
  ⟨3954251,4209619⟩
]

theorem screenA353500Block05120_05152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary05152 screenA353500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5120 screenA353500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05152_05184 : List CellEndpoint := [
  ⟨3954159,4209531⟩,
  ⟨3954066,4209444⟩,
  ⟨3953973,4209356⟩,
  ⟨3953880,4209268⟩,
  ⟨3953787,4209181⟩,
  ⟨3953695,4209093⟩,
  ⟨3953602,4209005⟩,
  ⟨3953509,4208918⟩,
  ⟨3953417,4208830⟩,
  ⟨3953324,4208743⟩,
  ⟨3953231,4208655⟩,
  ⟨3953139,4208567⟩,
  ⟨3953046,4208480⟩,
  ⟨3952953,4208392⟩,
  ⟨3952861,4208305⟩,
  ⟨3952768,4208217⟩,
  ⟨3952675,4208130⟩,
  ⟨3952583,4208042⟩,
  ⟨3952490,4207955⟩,
  ⟨3952398,4207868⟩,
  ⟨3952305,4207780⟩,
  ⟨3952213,4207693⟩,
  ⟨3952120,4207605⟩,
  ⟨3952028,4207518⟩,
  ⟨3951935,4207431⟩,
  ⟨3951843,4207343⟩,
  ⟨3951751,4207256⟩,
  ⟨3951658,4207169⟩,
  ⟨3951566,4207081⟩,
  ⟨3951473,4206994⟩,
  ⟨3951381,4206907⟩,
  ⟨3951289,4206820⟩
]

theorem screenA353500Block05152_05184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05152 screenA353500Boundary05184 screenA353500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5152 screenA353500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05184_05216 : List CellEndpoint := [
  ⟨3951196,4206732⟩,
  ⟨3951104,4206645⟩,
  ⟨3951012,4206558⟩,
  ⟨3950919,4206471⟩,
  ⟨3950827,4206384⟩,
  ⟨3950735,4206296⟩,
  ⟨3950643,4206209⟩,
  ⟨3950551,4206122⟩,
  ⟨3950458,4206035⟩,
  ⟨3950366,4205948⟩,
  ⟨3950274,4205861⟩,
  ⟨3950182,4205774⟩,
  ⟨3950090,4205687⟩,
  ⟨3949998,4205600⟩,
  ⟨3949905,4205513⟩,
  ⟨3949813,4205426⟩,
  ⟨3949721,4205339⟩,
  ⟨3949629,4205252⟩,
  ⟨3949537,4205165⟩,
  ⟨3949445,4205078⟩,
  ⟨3949353,4204991⟩,
  ⟨3949261,4204904⟩,
  ⟨3949169,4204817⟩,
  ⟨3949077,4204730⟩,
  ⟨3948985,4204643⟩,
  ⟨3948893,4204556⟩,
  ⟨3948801,4204470⟩,
  ⟨3948710,4204383⟩,
  ⟨3948618,4204296⟩,
  ⟨3948526,4204209⟩,
  ⟨3948434,4204122⟩,
  ⟨3948342,4204036⟩
]

theorem screenA353500Block05184_05216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05184 screenA353500Boundary05216 screenA353500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5184 screenA353500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05216_05248 : List CellEndpoint := [
  ⟨3948250,4203949⟩,
  ⟨3948158,4203862⟩,
  ⟨3948067,4203775⟩,
  ⟨3947975,4203689⟩,
  ⟨3947883,4203602⟩,
  ⟨3947791,4203515⟩,
  ⟨3947700,4203429⟩,
  ⟨3947608,4203342⟩,
  ⟨3947516,4203255⟩,
  ⟨3947425,4203169⟩,
  ⟨3947333,4203082⟩,
  ⟨3947241,4202996⟩,
  ⟨3947150,4202909⟩,
  ⟨3947058,4202823⟩,
  ⟨3946966,4202736⟩,
  ⟨3946875,4202649⟩,
  ⟨3946783,4202563⟩,
  ⟨3946692,4202476⟩,
  ⟨3946600,4202390⟩,
  ⟨3946509,4202303⟩,
  ⟨3946417,4202217⟩,
  ⟨3946326,4202131⟩,
  ⟨3946234,4202044⟩,
  ⟨3946143,4201958⟩,
  ⟨3946051,4201871⟩,
  ⟨3945960,4201785⟩,
  ⟨3945868,4201699⟩,
  ⟨3945777,4201612⟩,
  ⟨3945686,4201526⟩,
  ⟨3945594,4201440⟩,
  ⟨3945503,4201353⟩,
  ⟨3945412,4201267⟩
]

theorem screenA353500Block05216_05248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05216 screenA353500Boundary05248 screenA353500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5216 screenA353500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05248_05280 : List CellEndpoint := [
  ⟨3945320,4201181⟩,
  ⟨3945229,4201095⟩,
  ⟨3945138,4201008⟩,
  ⟨3945046,4200922⟩,
  ⟨3944955,4200836⟩,
  ⟨3944864,4200750⟩,
  ⟨3944773,4200663⟩,
  ⟨3944681,4200577⟩,
  ⟨3944590,4200491⟩,
  ⟨3944499,4200405⟩,
  ⟨3944408,4200319⟩,
  ⟨3944317,4200233⟩,
  ⟨3944226,4200147⟩,
  ⟨3944134,4200061⟩,
  ⟨3944043,4199975⟩,
  ⟨3943952,4199888⟩,
  ⟨3943861,4199802⟩,
  ⟨3943770,4199716⟩,
  ⟨3943679,4199630⟩,
  ⟨3943588,4199544⟩,
  ⟨3943497,4199458⟩,
  ⟨3943406,4199372⟩,
  ⟨3943315,4199287⟩,
  ⟨3943224,4199201⟩,
  ⟨3943133,4199115⟩,
  ⟨3943042,4199029⟩,
  ⟨3942951,4198943⟩,
  ⟨3942860,4198857⟩,
  ⟨3942769,4198771⟩,
  ⟨3942679,4198685⟩,
  ⟨3942588,4198599⟩,
  ⟨3942497,4198514⟩
]

theorem screenA353500Block05248_05280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05248 screenA353500Boundary05280 screenA353500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5248 screenA353500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05280_05312 : List CellEndpoint := [
  ⟨3942406,4198428⟩,
  ⟨3942315,4198342⟩,
  ⟨3942224,4198256⟩,
  ⟨3942134,4198171⟩,
  ⟨3942043,4198085⟩,
  ⟨3941952,4197999⟩,
  ⟨3941861,4197913⟩,
  ⟨3941771,4197828⟩,
  ⟨3941680,4197742⟩,
  ⟨3941589,4197656⟩,
  ⟨3941499,4197571⟩,
  ⟨3941408,4197485⟩,
  ⟨3941317,4197399⟩,
  ⟨3941227,4197314⟩,
  ⟨3941136,4197228⟩,
  ⟨3941045,4197143⟩,
  ⟨3940955,4197057⟩,
  ⟨3940864,4196971⟩,
  ⟨3940774,4196886⟩,
  ⟨3940683,4196800⟩,
  ⟨3940593,4196715⟩,
  ⟨3940502,4196629⟩,
  ⟨3940412,4196544⟩,
  ⟨3940321,4196458⟩,
  ⟨3940231,4196373⟩,
  ⟨3940140,4196288⟩,
  ⟨3940050,4196202⟩,
  ⟨3939959,4196117⟩,
  ⟨3939869,4196031⟩,
  ⟨3939779,4195946⟩,
  ⟨3939688,4195861⟩,
  ⟨3939598,4195775⟩
]

theorem screenA353500Block05280_05312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05280 screenA353500Boundary05312 screenA353500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5280 screenA353500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05312_05344 : List CellEndpoint := [
  ⟨3939507,4195690⟩,
  ⟨3939417,4195605⟩,
  ⟨3939327,4195519⟩,
  ⟨3939236,4195434⟩,
  ⟨3939146,4195349⟩,
  ⟨3939056,4195263⟩,
  ⟨3938966,4195178⟩,
  ⟨3938875,4195093⟩,
  ⟨3938785,4195008⟩,
  ⟨3938695,4194923⟩,
  ⟨3938605,4194837⟩,
  ⟨3938515,4194752⟩,
  ⟨3938424,4194667⟩,
  ⟨3938334,4194582⟩,
  ⟨3938244,4194497⟩,
  ⟨3938154,4194412⟩,
  ⟨3938064,4194327⟩,
  ⟨3937974,4194241⟩,
  ⟨3937884,4194156⟩,
  ⟨3937794,4194071⟩,
  ⟨3937704,4193986⟩,
  ⟨3937614,4193901⟩,
  ⟨3937524,4193816⟩,
  ⟨3937434,4193731⟩,
  ⟨3937344,4193646⟩,
  ⟨3937254,4193561⟩,
  ⟨3937164,4193476⟩,
  ⟨3937074,4193391⟩,
  ⟨3936984,4193306⟩,
  ⟨3936894,4193222⟩,
  ⟨3936804,4193137⟩,
  ⟨3936714,4193052⟩
]

theorem screenA353500Block05312_05344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05312 screenA353500Boundary05344 screenA353500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5312 screenA353500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05344_05376 : List CellEndpoint := [
  ⟨3936624,4192967⟩,
  ⟨3936534,4192882⟩,
  ⟨3936445,4192797⟩,
  ⟨3936355,4192712⟩,
  ⟨3936265,4192628⟩,
  ⟨3936175,4192543⟩,
  ⟨3936085,4192458⟩,
  ⟨3935996,4192373⟩,
  ⟨3935906,4192288⟩,
  ⟨3935816,4192204⟩,
  ⟨3935726,4192119⟩,
  ⟨3935637,4192034⟩,
  ⟨3935547,4191949⟩,
  ⟨3935457,4191865⟩,
  ⟨3935368,4191780⟩,
  ⟨3935278,4191695⟩,
  ⟨3935189,4191611⟩,
  ⟨3935099,4191526⟩,
  ⟨3935009,4191442⟩,
  ⟨3934920,4191357⟩,
  ⟨3934830,4191272⟩,
  ⟨3934741,4191188⟩,
  ⟨3934651,4191103⟩,
  ⟨3934562,4191019⟩,
  ⟨3934472,4190934⟩,
  ⟨3934383,4190850⟩,
  ⟨3934293,4190765⟩,
  ⟨3934204,4190681⟩,
  ⟨3934114,4190596⟩,
  ⟨3934025,4190512⟩,
  ⟨3933935,4190427⟩,
  ⟨3933846,4190343⟩
]

theorem screenA353500Block05344_05376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05344 screenA353500Boundary05376 screenA353500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5344 screenA353500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05376_05408 : List CellEndpoint := [
  ⟨3933757,4190258⟩,
  ⟨3933667,4190174⟩,
  ⟨3933578,4190090⟩,
  ⟨3933488,4190005⟩,
  ⟨3933399,4189921⟩,
  ⟨3933310,4189837⟩,
  ⟨3933220,4189752⟩,
  ⟨3933131,4189668⟩,
  ⟨3933042,4189584⟩,
  ⟨3932953,4189499⟩,
  ⟨3932863,4189415⟩,
  ⟨3932774,4189331⟩,
  ⟨3932685,4189247⟩,
  ⟨3932596,4189162⟩,
  ⟨3932507,4189078⟩,
  ⟨3932417,4188994⟩,
  ⟨3932328,4188910⟩,
  ⟨3932239,4188825⟩,
  ⟨3932150,4188741⟩,
  ⟨3932061,4188657⟩,
  ⟨3931972,4188573⟩,
  ⟨3931883,4188489⟩,
  ⟨3931794,4188405⟩,
  ⟨3931705,4188321⟩,
  ⟨3931616,4188237⟩,
  ⟨3931527,4188153⟩,
  ⟨3931438,4188069⟩,
  ⟨3931349,4187984⟩,
  ⟨3931260,4187900⟩,
  ⟨3931171,4187816⟩,
  ⟨3931082,4187732⟩,
  ⟨3930993,4187648⟩
]

theorem screenA353500Block05376_05408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05376 screenA353500Boundary05408 screenA353500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5376 screenA353500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05408_05440 : List CellEndpoint := [
  ⟨3930904,4187565⟩,
  ⟨3930815,4187481⟩,
  ⟨3930726,4187397⟩,
  ⟨3930637,4187313⟩,
  ⟨3930548,4187229⟩,
  ⟨3930459,4187145⟩,
  ⟨3930371,4187061⟩,
  ⟨3930282,4186977⟩,
  ⟨3930193,4186893⟩,
  ⟨3930104,4186809⟩,
  ⟨3930015,4186726⟩,
  ⟨3929927,4186642⟩,
  ⟨3929838,4186558⟩,
  ⟨3929749,4186474⟩,
  ⟨3929660,4186390⟩,
  ⟨3929572,4186307⟩,
  ⟨3929483,4186223⟩,
  ⟨3929394,4186139⟩,
  ⟨3929306,4186055⟩,
  ⟨3929217,4185972⟩,
  ⟨3929128,4185888⟩,
  ⟨3929040,4185804⟩,
  ⟨3928951,4185721⟩,
  ⟨3928863,4185637⟩,
  ⟨3928774,4185553⟩,
  ⟨3928686,4185470⟩,
  ⟨3928597,4185386⟩,
  ⟨3928508,4185303⟩,
  ⟨3928420,4185219⟩,
  ⟨3928331,4185136⟩,
  ⟨3928243,4185052⟩,
  ⟨3928155,4184968⟩
]

theorem screenA353500Block05408_05440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05408 screenA353500Boundary05440 screenA353500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5408 screenA353500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05440_05472 : List CellEndpoint := [
  ⟨3928066,4184885⟩,
  ⟨3927978,4184801⟩,
  ⟨3927889,4184718⟩,
  ⟨3927801,4184634⟩,
  ⟨3927712,4184551⟩,
  ⟨3927624,4184468⟩,
  ⟨3927536,4184384⟩,
  ⟨3927447,4184301⟩,
  ⟨3927359,4184217⟩,
  ⟨3927271,4184134⟩,
  ⟨3927182,4184050⟩,
  ⟨3927094,4183967⟩,
  ⟨3927006,4183884⟩,
  ⟨3926917,4183800⟩,
  ⟨3926829,4183717⟩,
  ⟨3926741,4183634⟩,
  ⟨3926653,4183550⟩,
  ⟨3926565,4183467⟩,
  ⟨3926476,4183384⟩,
  ⟨3926388,4183301⟩,
  ⟨3926300,4183217⟩,
  ⟨3926212,4183134⟩,
  ⟨3926124,4183051⟩,
  ⟨3926036,4182968⟩,
  ⟨3925947,4182885⟩,
  ⟨3925859,4182801⟩,
  ⟨3925771,4182718⟩,
  ⟨3925683,4182635⟩,
  ⟨3925595,4182552⟩,
  ⟨3925507,4182469⟩,
  ⟨3925419,4182386⟩,
  ⟨3925331,4182303⟩
]

theorem screenA353500Block05440_05472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05440 screenA353500Boundary05472 screenA353500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5440 screenA353500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05472_05504 : List CellEndpoint := [
  ⟨3925243,4182219⟩,
  ⟨3925155,4182136⟩,
  ⟨3925067,4182053⟩,
  ⟨3924979,4181970⟩,
  ⟨3924891,4181887⟩,
  ⟨3924803,4181804⟩,
  ⟨3924715,4181721⟩,
  ⟨3924627,4181638⟩,
  ⟨3924540,4181555⟩,
  ⟨3924452,4181472⟩,
  ⟨3924364,4181389⟩,
  ⟨3924276,4181306⟩,
  ⟨3924188,4181224⟩,
  ⟨3924100,4181141⟩,
  ⟨3924013,4181058⟩,
  ⟨3923925,4180975⟩,
  ⟨3923837,4180892⟩,
  ⟨3923749,4180809⟩,
  ⟨3923662,4180726⟩,
  ⟨3923574,4180644⟩,
  ⟨3923486,4180561⟩,
  ⟨3923398,4180478⟩,
  ⟨3923311,4180395⟩,
  ⟨3923223,4180312⟩,
  ⟨3923135,4180230⟩,
  ⟨3923048,4180147⟩,
  ⟨3922960,4180064⟩,
  ⟨3922873,4179981⟩,
  ⟨3922785,4179899⟩,
  ⟨3922697,4179816⟩,
  ⟨3922610,4179733⟩,
  ⟨3922522,4179651⟩
]

theorem screenA353500Block05472_05504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05472 screenA353500Boundary05504 screenA353500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5472 screenA353500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05504_05536 : List CellEndpoint := [
  ⟨3922435,4179568⟩,
  ⟨3922347,4179485⟩,
  ⟨3922260,4179403⟩,
  ⟨3922172,4179320⟩,
  ⟨3922085,4179238⟩,
  ⟨3921997,4179155⟩,
  ⟨3921910,4179072⟩,
  ⟨3921822,4178990⟩,
  ⟨3921735,4178907⟩,
  ⟨3921647,4178825⟩,
  ⟨3921560,4178742⟩,
  ⟨3921473,4178660⟩,
  ⟨3921385,4178577⟩,
  ⟨3921298,4178495⟩,
  ⟨3921211,4178412⟩,
  ⟨3921123,4178330⟩,
  ⟨3921036,4178248⟩,
  ⟨3920949,4178165⟩,
  ⟨3920861,4178083⟩,
  ⟨3920774,4178000⟩,
  ⟨3920687,4177918⟩,
  ⟨3920600,4177836⟩,
  ⟨3920512,4177753⟩,
  ⟨3920425,4177671⟩,
  ⟨3920338,4177589⟩,
  ⟨3920251,4177506⟩,
  ⟨3920164,4177424⟩,
  ⟨3920076,4177342⟩,
  ⟨3919989,4177259⟩,
  ⟨3919902,4177177⟩,
  ⟨3919815,4177095⟩,
  ⟨3919728,4177013⟩
]

theorem screenA353500Block05504_05536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05504 screenA353500Boundary05536 screenA353500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5504 screenA353500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05536_05568 : List CellEndpoint := [
  ⟨3919641,4176930⟩,
  ⟨3919554,4176848⟩,
  ⟨3919467,4176766⟩,
  ⟨3919380,4176684⟩,
  ⟨3919293,4176602⟩,
  ⟨3919205,4176520⟩,
  ⟨3919118,4176437⟩,
  ⟨3919031,4176355⟩,
  ⟨3918945,4176273⟩,
  ⟨3918858,4176191⟩,
  ⟨3918771,4176109⟩,
  ⟨3918684,4176027⟩,
  ⟨3918597,4175945⟩,
  ⟨3918510,4175863⟩,
  ⟨3918423,4175781⟩,
  ⟨3918336,4175699⟩,
  ⟨3918249,4175617⟩,
  ⟨3918162,4175535⟩,
  ⟨3918075,4175453⟩,
  ⟨3917989,4175371⟩,
  ⟨3917902,4175289⟩,
  ⟨3917815,4175207⟩,
  ⟨3917728,4175125⟩,
  ⟨3917641,4175043⟩,
  ⟨3917555,4174961⟩,
  ⟨3917468,4174879⟩,
  ⟨3917381,4174798⟩,
  ⟨3917294,4174716⟩,
  ⟨3917208,4174634⟩,
  ⟨3917121,4174552⟩,
  ⟨3917034,4174470⟩,
  ⟨3916948,4174388⟩
]

theorem screenA353500Block05536_05568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05536 screenA353500Boundary05568 screenA353500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5536 screenA353500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05568_05600 : List CellEndpoint := [
  ⟨3916861,4174307⟩,
  ⟨3916774,4174225⟩,
  ⟨3916688,4174143⟩,
  ⟨3916601,4174061⟩,
  ⟨3916515,4173980⟩,
  ⟨3916428,4173898⟩,
  ⟨3916341,4173816⟩,
  ⟨3916255,4173734⟩,
  ⟨3916168,4173653⟩,
  ⟨3916082,4173571⟩,
  ⟨3915995,4173489⟩,
  ⟨3915909,4173408⟩,
  ⟨3915822,4173326⟩,
  ⟨3915736,4173245⟩,
  ⟨3915649,4173163⟩,
  ⟨3915563,4173081⟩,
  ⟨3915477,4173000⟩,
  ⟨3915390,4172918⟩,
  ⟨3915304,4172837⟩,
  ⟨3915217,4172755⟩,
  ⟨3915131,4172674⟩,
  ⟨3915045,4172592⟩,
  ⟨3914958,4172511⟩,
  ⟨3914872,4172429⟩,
  ⟨3914786,4172348⟩,
  ⟨3914699,4172266⟩,
  ⟨3914613,4172185⟩,
  ⟨3914527,4172103⟩,
  ⟨3914440,4172022⟩,
  ⟨3914354,4171940⟩,
  ⟨3914268,4171859⟩,
  ⟨3914182,4171778⟩
]

theorem screenA353500Block05568_05600 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05568 screenA353500Boundary05600 screenA353500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5568 screenA353500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05600_05632 : List CellEndpoint := [
  ⟨3914096,4171696⟩,
  ⟨3914009,4171615⟩,
  ⟨3913923,4171534⟩,
  ⟨3913837,4171452⟩,
  ⟨3913751,4171371⟩,
  ⟨3913665,4171290⟩,
  ⟨3913579,4171208⟩,
  ⟨3913492,4171127⟩,
  ⟨3913406,4171046⟩,
  ⟨3913320,4170965⟩,
  ⟨3913234,4170883⟩,
  ⟨3913148,4170802⟩,
  ⟨3913062,4170721⟩,
  ⟨3912976,4170640⟩,
  ⟨3912890,4170559⟩,
  ⟨3912804,4170477⟩,
  ⟨3912718,4170396⟩,
  ⟨3912632,4170315⟩,
  ⟨3912546,4170234⟩,
  ⟨3912460,4170153⟩,
  ⟨3912374,4170072⟩,
  ⟨3912288,4169991⟩,
  ⟨3912202,4169910⟩,
  ⟨3912116,4169828⟩,
  ⟨3912031,4169747⟩,
  ⟨3911945,4169666⟩,
  ⟨3911859,4169585⟩,
  ⟨3911773,4169504⟩,
  ⟨3911687,4169423⟩,
  ⟨3911601,4169342⟩,
  ⟨3911516,4169261⟩,
  ⟨3911430,4169180⟩
]

theorem screenA353500Block05600_05632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05600 screenA353500Boundary05632 screenA353500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5600 screenA353500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05120_05184 : List CellEndpoint := screenA353500Rows05120_05152++screenA353500Rows05152_05184
theorem screenA353500Block05120_05184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary05184 screenA353500Rows05120_05184 :=
  screenA353500Block05120_05152.append screenA353500Block05152_05184

def screenA353500Rows05184_05248 : List CellEndpoint := screenA353500Rows05184_05216++screenA353500Rows05216_05248
theorem screenA353500Block05184_05248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05184 screenA353500Boundary05248 screenA353500Rows05184_05248 :=
  screenA353500Block05184_05216.append screenA353500Block05216_05248

def screenA353500Rows05120_05248 : List CellEndpoint := screenA353500Rows05120_05184++screenA353500Rows05184_05248
theorem screenA353500Block05120_05248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary05248 screenA353500Rows05120_05248 :=
  screenA353500Block05120_05184.append screenA353500Block05184_05248

def screenA353500Rows05248_05312 : List CellEndpoint := screenA353500Rows05248_05280++screenA353500Rows05280_05312
theorem screenA353500Block05248_05312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05248 screenA353500Boundary05312 screenA353500Rows05248_05312 :=
  screenA353500Block05248_05280.append screenA353500Block05280_05312

def screenA353500Rows05312_05376 : List CellEndpoint := screenA353500Rows05312_05344++screenA353500Rows05344_05376
theorem screenA353500Block05312_05376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05312 screenA353500Boundary05376 screenA353500Rows05312_05376 :=
  screenA353500Block05312_05344.append screenA353500Block05344_05376

def screenA353500Rows05248_05376 : List CellEndpoint := screenA353500Rows05248_05312++screenA353500Rows05312_05376
theorem screenA353500Block05248_05376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05248 screenA353500Boundary05376 screenA353500Rows05248_05376 :=
  screenA353500Block05248_05312.append screenA353500Block05312_05376

def screenA353500Rows05120_05376 : List CellEndpoint := screenA353500Rows05120_05248++screenA353500Rows05248_05376
theorem screenA353500Block05120_05376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary05376 screenA353500Rows05120_05376 :=
  screenA353500Block05120_05248.append screenA353500Block05248_05376

def screenA353500Rows05376_05440 : List CellEndpoint := screenA353500Rows05376_05408++screenA353500Rows05408_05440
theorem screenA353500Block05376_05440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05376 screenA353500Boundary05440 screenA353500Rows05376_05440 :=
  screenA353500Block05376_05408.append screenA353500Block05408_05440

def screenA353500Rows05440_05504 : List CellEndpoint := screenA353500Rows05440_05472++screenA353500Rows05472_05504
theorem screenA353500Block05440_05504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05440 screenA353500Boundary05504 screenA353500Rows05440_05504 :=
  screenA353500Block05440_05472.append screenA353500Block05472_05504

def screenA353500Rows05376_05504 : List CellEndpoint := screenA353500Rows05376_05440++screenA353500Rows05440_05504
theorem screenA353500Block05376_05504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05376 screenA353500Boundary05504 screenA353500Rows05376_05504 :=
  screenA353500Block05376_05440.append screenA353500Block05440_05504

def screenA353500Rows05504_05568 : List CellEndpoint := screenA353500Rows05504_05536++screenA353500Rows05536_05568
theorem screenA353500Block05504_05568 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05504 screenA353500Boundary05568 screenA353500Rows05504_05568 :=
  screenA353500Block05504_05536.append screenA353500Block05536_05568

def screenA353500Rows05568_05632 : List CellEndpoint := screenA353500Rows05568_05600++screenA353500Rows05600_05632
theorem screenA353500Block05568_05632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05568 screenA353500Boundary05632 screenA353500Rows05568_05632 :=
  screenA353500Block05568_05600.append screenA353500Block05600_05632

def screenA353500Rows05504_05632 : List CellEndpoint := screenA353500Rows05504_05568++screenA353500Rows05568_05632
theorem screenA353500Block05504_05632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05504 screenA353500Boundary05632 screenA353500Rows05504_05632 :=
  screenA353500Block05504_05568.append screenA353500Block05568_05632

def screenA353500Rows05376_05632 : List CellEndpoint := screenA353500Rows05376_05504++screenA353500Rows05504_05632
theorem screenA353500Block05376_05632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05376 screenA353500Boundary05632 screenA353500Rows05376_05632 :=
  screenA353500Block05376_05504.append screenA353500Block05504_05632

def screenA353500Rows05120_05632 : List CellEndpoint := screenA353500Rows05120_05376++screenA353500Rows05376_05632
theorem screenA353500Block05120_05632 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary05632 screenA353500Rows05120_05632 :=
  screenA353500Block05120_05376.append screenA353500Block05376_05632

end V8.RealModel.ScreenGrid
