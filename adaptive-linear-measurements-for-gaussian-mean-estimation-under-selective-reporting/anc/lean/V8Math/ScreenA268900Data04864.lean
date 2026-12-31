import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows04864_04896 : List CellEndpoint := [
  ⟨3912678,4170359⟩,
  ⟨3912578,4170265⟩,
  ⟨3912479,4170171⟩,
  ⟨3912380,4170078⟩,
  ⟨3912281,4169984⟩,
  ⟨3912182,4169890⟩,
  ⟨3912082,4169797⟩,
  ⟨3911983,4169703⟩,
  ⟨3911884,4169610⟩,
  ⟨3911785,4169516⟩,
  ⟨3911686,4169422⟩,
  ⟨3911587,4169329⟩,
  ⟨3911488,4169235⟩,
  ⟨3911389,4169142⟩,
  ⟨3911290,4169048⟩,
  ⟨3911191,4168955⟩,
  ⟨3911092,4168862⟩,
  ⟨3910993,4168768⟩,
  ⟨3910894,4168675⟩,
  ⟨3910795,4168581⟩,
  ⟨3910696,4168488⟩,
  ⟨3910597,4168395⟩,
  ⟨3910498,4168301⟩,
  ⟨3910400,4168208⟩,
  ⟨3910301,4168115⟩,
  ⟨3910202,4168021⟩,
  ⟨3910103,4167928⟩,
  ⟨3910004,4167835⟩,
  ⟨3909906,4167742⟩,
  ⟨3909807,4167649⟩,
  ⟨3909708,4167555⟩,
  ⟨3909609,4167462⟩
]

theorem screenA268900Block04864_04896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04864 screenA268900Boundary04896 screenA268900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4864 screenA268900Rows04864_04896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04896_04928 : List CellEndpoint := [
  ⟨3909511,4167369⟩,
  ⟨3909412,4167276⟩,
  ⟨3909313,4167183⟩,
  ⟨3909215,4167090⟩,
  ⟨3909116,4166997⟩,
  ⟨3909018,4166903⟩,
  ⟨3908919,4166810⟩,
  ⟨3908820,4166717⟩,
  ⟨3908722,4166624⟩,
  ⟨3908623,4166531⟩,
  ⟨3908525,4166438⟩,
  ⟨3908426,4166345⟩,
  ⟨3908328,4166252⟩,
  ⟨3908229,4166160⟩,
  ⟨3908131,4166067⟩,
  ⟨3908032,4165974⟩,
  ⟨3907934,4165881⟩,
  ⟨3907836,4165788⟩,
  ⟨3907737,4165695⟩,
  ⟨3907639,4165602⟩,
  ⟨3907541,4165509⟩,
  ⟨3907442,4165417⟩,
  ⟨3907344,4165324⟩,
  ⟨3907246,4165231⟩,
  ⟨3907147,4165138⟩,
  ⟨3907049,4165046⟩,
  ⟨3906951,4164953⟩,
  ⟨3906853,4164860⟩,
  ⟨3906755,4164768⟩,
  ⟨3906656,4164675⟩,
  ⟨3906558,4164582⟩,
  ⟨3906460,4164490⟩
]

theorem screenA268900Block04896_04928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04896 screenA268900Boundary04928 screenA268900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4896 screenA268900Rows04896_04928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04928_04960 : List CellEndpoint := [
  ⟨3906362,4164397⟩,
  ⟨3906264,4164304⟩,
  ⟨3906166,4164212⟩,
  ⟨3906068,4164119⟩,
  ⟨3905970,4164027⟩,
  ⟨3905872,4163934⟩,
  ⟨3905774,4163842⟩,
  ⟨3905676,4163749⟩,
  ⟨3905578,4163657⟩,
  ⟨3905480,4163564⟩,
  ⟨3905382,4163472⟩,
  ⟨3905284,4163379⟩,
  ⟨3905186,4163287⟩,
  ⟨3905088,4163195⟩,
  ⟨3904990,4163102⟩,
  ⟨3904892,4163010⟩,
  ⟨3904794,4162917⟩,
  ⟨3904697,4162825⟩,
  ⟨3904599,4162733⟩,
  ⟨3904501,4162641⟩,
  ⟨3904403,4162548⟩,
  ⟨3904306,4162456⟩,
  ⟨3904208,4162364⟩,
  ⟨3904110,4162272⟩,
  ⟨3904012,4162179⟩,
  ⟨3903915,4162087⟩,
  ⟨3903817,4161995⟩,
  ⟨3903719,4161903⟩,
  ⟨3903622,4161811⟩,
  ⟨3903524,4161719⟩,
  ⟨3903427,4161626⟩,
  ⟨3903329,4161534⟩
]

theorem screenA268900Block04928_04960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04928 screenA268900Boundary04960 screenA268900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4928 screenA268900Rows04928_04960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04960_04992 : List CellEndpoint := [
  ⟨3903231,4161442⟩,
  ⟨3903134,4161350⟩,
  ⟨3903036,4161258⟩,
  ⟨3902939,4161166⟩,
  ⟨3902841,4161074⟩,
  ⟨3902744,4160982⟩,
  ⟨3902646,4160890⟩,
  ⟨3902549,4160798⟩,
  ⟨3902452,4160706⟩,
  ⟨3902354,4160614⟩,
  ⟨3902257,4160522⟩,
  ⟨3902159,4160431⟩,
  ⟨3902062,4160339⟩,
  ⟨3901965,4160247⟩,
  ⟨3901867,4160155⟩,
  ⟨3901770,4160063⟩,
  ⟨3901673,4159971⟩,
  ⟨3901576,4159880⟩,
  ⟨3901478,4159788⟩,
  ⟨3901381,4159696⟩,
  ⟨3901284,4159604⟩,
  ⟨3901187,4159513⟩,
  ⟨3901090,4159421⟩,
  ⟨3900992,4159329⟩,
  ⟨3900895,4159237⟩,
  ⟨3900798,4159146⟩,
  ⟨3900701,4159054⟩,
  ⟨3900604,4158963⟩,
  ⟨3900507,4158871⟩,
  ⟨3900410,4158779⟩,
  ⟨3900313,4158688⟩,
  ⟨3900216,4158596⟩
]

theorem screenA268900Block04960_04992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04960 screenA268900Boundary04992 screenA268900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4960 screenA268900Rows04960_04992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04992_05024 : List CellEndpoint := [
  ⟨3900119,4158505⟩,
  ⟨3900022,4158413⟩,
  ⟨3899925,4158322⟩,
  ⟨3899828,4158230⟩,
  ⟨3899731,4158139⟩,
  ⟨3899634,4158047⟩,
  ⟨3899537,4157956⟩,
  ⟨3899440,4157864⟩,
  ⟨3899343,4157773⟩,
  ⟨3899246,4157682⟩,
  ⟨3899150,4157590⟩,
  ⟨3899053,4157499⟩,
  ⟨3898956,4157407⟩,
  ⟨3898859,4157316⟩,
  ⟨3898762,4157225⟩,
  ⟨3898666,4157133⟩,
  ⟨3898569,4157042⟩,
  ⟨3898472,4156951⟩,
  ⟨3898376,4156860⟩,
  ⟨3898279,4156768⟩,
  ⟨3898182,4156677⟩,
  ⟨3898086,4156586⟩,
  ⟨3897989,4156495⟩,
  ⟨3897892,4156404⟩,
  ⟨3897796,4156313⟩,
  ⟨3897699,4156221⟩,
  ⟨3897603,4156130⟩,
  ⟨3897506,4156039⟩,
  ⟨3897410,4155948⟩,
  ⟨3897313,4155857⟩,
  ⟨3897217,4155766⟩,
  ⟨3897120,4155675⟩
]

theorem screenA268900Block04992_05024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04992 screenA268900Boundary05024 screenA268900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4992 screenA268900Rows04992_05024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05024_05056 : List CellEndpoint := [
  ⟨3897024,4155584⟩,
  ⟨3896927,4155493⟩,
  ⟨3896831,4155402⟩,
  ⟨3896734,4155311⟩,
  ⟨3896638,4155220⟩,
  ⟨3896542,4155129⟩,
  ⟨3896445,4155038⟩,
  ⟨3896349,4154947⟩,
  ⟨3896253,4154856⟩,
  ⟨3896156,4154766⟩,
  ⟨3896060,4154675⟩,
  ⟨3895964,4154584⟩,
  ⟨3895867,4154493⟩,
  ⟨3895771,4154402⟩,
  ⟨3895675,4154311⟩,
  ⟨3895579,4154221⟩,
  ⟨3895483,4154130⟩,
  ⟨3895386,4154039⟩,
  ⟨3895290,4153948⟩,
  ⟨3895194,4153858⟩,
  ⟨3895098,4153767⟩,
  ⟨3895002,4153676⟩,
  ⟨3894906,4153586⟩,
  ⟨3894810,4153495⟩,
  ⟨3894714,4153404⟩,
  ⟨3894618,4153314⟩,
  ⟨3894522,4153223⟩,
  ⟨3894426,4153133⟩,
  ⟨3894330,4153042⟩,
  ⟨3894234,4152952⟩,
  ⟨3894138,4152861⟩,
  ⟨3894042,4152770⟩
]

theorem screenA268900Block05024_05056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05024 screenA268900Boundary05056 screenA268900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5024 screenA268900Rows05024_05056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05056_05088 : List CellEndpoint := [
  ⟨3893946,4152680⟩,
  ⟨3893850,4152589⟩,
  ⟨3893754,4152499⟩,
  ⟨3893658,4152409⟩,
  ⟨3893562,4152318⟩,
  ⟨3893467,4152228⟩,
  ⟨3893371,4152137⟩,
  ⟨3893275,4152047⟩,
  ⟨3893179,4151957⟩,
  ⟨3893083,4151866⟩,
  ⟨3892988,4151776⟩,
  ⟨3892892,4151686⟩,
  ⟨3892796,4151595⟩,
  ⟨3892701,4151505⟩,
  ⟨3892605,4151415⟩,
  ⟨3892509,4151324⟩,
  ⟨3892414,4151234⟩,
  ⟨3892318,4151144⟩,
  ⟨3892222,4151054⟩,
  ⟨3892127,4150964⟩,
  ⟨3892031,4150873⟩,
  ⟨3891936,4150783⟩,
  ⟨3891840,4150693⟩,
  ⟨3891745,4150603⟩,
  ⟨3891649,4150513⟩,
  ⟨3891554,4150423⟩,
  ⟨3891458,4150333⟩,
  ⟨3891363,4150243⟩,
  ⟨3891267,4150153⟩,
  ⟨3891172,4150062⟩,
  ⟨3891076,4149972⟩,
  ⟨3890981,4149882⟩
]

theorem screenA268900Block05056_05088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05056 screenA268900Boundary05088 screenA268900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5056 screenA268900Rows05056_05088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows05088_05120 : List CellEndpoint := [
  ⟨3890886,4149792⟩,
  ⟨3890790,4149702⟩,
  ⟨3890695,4149613⟩,
  ⟨3890599,4149523⟩,
  ⟨3890504,4149433⟩,
  ⟨3890409,4149343⟩,
  ⟨3890314,4149253⟩,
  ⟨3890218,4149163⟩,
  ⟨3890123,4149073⟩,
  ⟨3890028,4148983⟩,
  ⟨3889933,4148893⟩,
  ⟨3889837,4148804⟩,
  ⟨3889742,4148714⟩,
  ⟨3889647,4148624⟩,
  ⟨3889552,4148534⟩,
  ⟨3889457,4148445⟩,
  ⟨3889362,4148355⟩,
  ⟨3889267,4148265⟩,
  ⟨3889171,4148175⟩,
  ⟨3889076,4148086⟩,
  ⟨3888981,4147996⟩,
  ⟨3888886,4147906⟩,
  ⟨3888791,4147817⟩,
  ⟨3888696,4147727⟩,
  ⟨3888601,4147638⟩,
  ⟨3888506,4147548⟩,
  ⟨3888411,4147458⟩,
  ⟨3888316,4147369⟩,
  ⟨3888222,4147279⟩,
  ⟨3888127,4147190⟩,
  ⟨3888032,4147100⟩,
  ⟨3887937,4147011⟩
]

theorem screenA268900Block05088_05120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05088 screenA268900Boundary05120 screenA268900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 5088 screenA268900Rows05088_05120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04864_04928 : List CellEndpoint := screenA268900Rows04864_04896++screenA268900Rows04896_04928
theorem screenA268900Block04864_04928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04864 screenA268900Boundary04928 screenA268900Rows04864_04928 :=
  screenA268900Block04864_04896.append screenA268900Block04896_04928

def screenA268900Rows04928_04992 : List CellEndpoint := screenA268900Rows04928_04960++screenA268900Rows04960_04992
theorem screenA268900Block04928_04992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04928 screenA268900Boundary04992 screenA268900Rows04928_04992 :=
  screenA268900Block04928_04960.append screenA268900Block04960_04992

def screenA268900Rows04864_04992 : List CellEndpoint := screenA268900Rows04864_04928++screenA268900Rows04928_04992
theorem screenA268900Block04864_04992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04864 screenA268900Boundary04992 screenA268900Rows04864_04992 :=
  screenA268900Block04864_04928.append screenA268900Block04928_04992

def screenA268900Rows04992_05056 : List CellEndpoint := screenA268900Rows04992_05024++screenA268900Rows05024_05056
theorem screenA268900Block04992_05056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04992 screenA268900Boundary05056 screenA268900Rows04992_05056 :=
  screenA268900Block04992_05024.append screenA268900Block05024_05056

def screenA268900Rows05056_05120 : List CellEndpoint := screenA268900Rows05056_05088++screenA268900Rows05088_05120
theorem screenA268900Block05056_05120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary05056 screenA268900Boundary05120 screenA268900Rows05056_05120 :=
  screenA268900Block05056_05088.append screenA268900Block05088_05120

def screenA268900Rows04992_05120 : List CellEndpoint := screenA268900Rows04992_05056++screenA268900Rows05056_05120
theorem screenA268900Block04992_05120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04992 screenA268900Boundary05120 screenA268900Rows04992_05120 :=
  screenA268900Block04992_05056.append screenA268900Block05056_05120

def screenA268900Rows04864_05120 : List CellEndpoint := screenA268900Rows04864_04992++screenA268900Rows04992_05120
theorem screenA268900Block04864_05120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04864 screenA268900Boundary05120 screenA268900Rows04864_05120 :=
  screenA268900Block04864_04992.append screenA268900Block04992_05120

end V8.RealModel.ScreenGrid
