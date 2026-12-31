import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows03840_03872 : List CellEndpoint := [
  ⟨3772735,4038514⟩,
  ⟨3772605,4038392⟩,
  ⟨3772476,4038270⟩,
  ⟨3772346,4038147⟩,
  ⟨3772216,4038025⟩,
  ⟨3772086,4037903⟩,
  ⟨3771956,4037781⟩,
  ⟨3771827,4037659⟩,
  ⟨3771697,4037537⟩,
  ⟨3771567,4037415⟩,
  ⟨3771438,4037293⟩,
  ⟨3771308,4037171⟩,
  ⟨3771179,4037050⟩,
  ⟨3771049,4036928⟩,
  ⟨3770920,4036806⟩,
  ⟨3770790,4036684⟩,
  ⟨3770661,4036562⟩,
  ⟨3770531,4036441⟩,
  ⟨3770402,4036319⟩,
  ⟨3770273,4036197⟩,
  ⟨3770143,4036076⟩,
  ⟨3770014,4035954⟩,
  ⟨3769885,4035832⟩,
  ⟨3769756,4035711⟩,
  ⟨3769626,4035589⟩,
  ⟨3769497,4035468⟩,
  ⟨3769368,4035346⟩,
  ⟨3769239,4035225⟩,
  ⟨3769110,4035104⟩,
  ⟨3768981,4034982⟩,
  ⟨3768852,4034861⟩,
  ⟨3768723,4034739⟩
]

theorem screenExample100000Block03840_03872 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03840 screenExample100000Boundary03872 screenExample100000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3840 screenExample100000Rows03840_03872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03872_03904 : List CellEndpoint := [
  ⟨3768594,4034618⟩,
  ⟨3768465,4034497⟩,
  ⟨3768336,4034376⟩,
  ⟨3768207,4034254⟩,
  ⟨3768078,4034133⟩,
  ⟨3767950,4034012⟩,
  ⟨3767821,4033891⟩,
  ⟨3767692,4033770⟩,
  ⟨3767563,4033649⟩,
  ⟨3767435,4033528⟩,
  ⟨3767306,4033407⟩,
  ⟨3767177,4033286⟩,
  ⟨3767049,4033165⟩,
  ⟨3766920,4033044⟩,
  ⟨3766791,4032923⟩,
  ⟨3766663,4032802⟩,
  ⟨3766534,4032681⟩,
  ⟨3766406,4032560⟩,
  ⟨3766278,4032439⟩,
  ⟨3766149,4032319⟩,
  ⟨3766021,4032198⟩,
  ⟨3765892,4032077⟩,
  ⟨3765764,4031956⟩,
  ⟨3765636,4031836⟩,
  ⟨3765508,4031715⟩,
  ⟨3765379,4031595⟩,
  ⟨3765251,4031474⟩,
  ⟨3765123,4031353⟩,
  ⟨3764995,4031233⟩,
  ⟨3764867,4031112⟩,
  ⟨3764739,4030992⟩,
  ⟨3764611,4030872⟩
]

theorem screenExample100000Block03872_03904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03872 screenExample100000Boundary03904 screenExample100000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3872 screenExample100000Rows03872_03904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03904_03936 : List CellEndpoint := [
  ⟨3764482,4030751⟩,
  ⟨3764354,4030631⟩,
  ⟨3764227,4030510⟩,
  ⟨3764099,4030390⟩,
  ⟨3763971,4030270⟩,
  ⟨3763843,4030149⟩,
  ⟨3763715,4030029⟩,
  ⟨3763587,4029909⟩,
  ⟨3763459,4029789⟩,
  ⟨3763332,4029669⟩,
  ⟨3763204,4029548⟩,
  ⟨3763076,4029428⟩,
  ⟨3762948,4029308⟩,
  ⟨3762821,4029188⟩,
  ⟨3762693,4029068⟩,
  ⟨3762565,4028948⟩,
  ⟨3762438,4028828⟩,
  ⟨3762310,4028708⟩,
  ⟨3762183,4028588⟩,
  ⟨3762055,4028468⟩,
  ⟨3761928,4028349⟩,
  ⟨3761800,4028229⟩,
  ⟨3761673,4028109⟩,
  ⟨3761546,4027989⟩,
  ⟨3761418,4027869⟩,
  ⟨3761291,4027750⟩,
  ⟨3761164,4027630⟩,
  ⟨3761036,4027510⟩,
  ⟨3760909,4027391⟩,
  ⟨3760782,4027271⟩,
  ⟨3760655,4027151⟩,
  ⟨3760528,4027032⟩
]

theorem screenExample100000Block03904_03936 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03904 screenExample100000Boundary03936 screenExample100000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3904 screenExample100000Rows03904_03936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03936_03968 : List CellEndpoint := [
  ⟨3760401,4026912⟩,
  ⟨3760274,4026793⟩,
  ⟨3760146,4026673⟩,
  ⟨3760019,4026554⟩,
  ⟨3759892,4026434⟩,
  ⟨3759765,4026315⟩,
  ⟨3759638,4026196⟩,
  ⟨3759512,4026076⟩,
  ⟨3759385,4025957⟩,
  ⟨3759258,4025838⟩,
  ⟨3759131,4025718⟩,
  ⟨3759004,4025599⟩,
  ⟨3758877,4025480⟩,
  ⟨3758751,4025361⟩,
  ⟨3758624,4025242⟩,
  ⟨3758497,4025123⟩,
  ⟨3758371,4025003⟩,
  ⟨3758244,4024884⟩,
  ⟨3758117,4024765⟩,
  ⟨3757991,4024646⟩,
  ⟨3757864,4024527⟩,
  ⟨3757738,4024408⟩,
  ⟨3757611,4024289⟩,
  ⟨3757485,4024170⟩,
  ⟨3757358,4024052⟩,
  ⟨3757232,4023933⟩,
  ⟨3757106,4023814⟩,
  ⟨3756979,4023695⟩,
  ⟨3756853,4023576⟩,
  ⟨3756727,4023458⟩,
  ⟨3756600,4023339⟩,
  ⟨3756474,4023220⟩
]

theorem screenExample100000Block03936_03968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03936 screenExample100000Boundary03968 screenExample100000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3936 screenExample100000Rows03936_03968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03968_04000 : List CellEndpoint := [
  ⟨3756348,4023101⟩,
  ⟨3756222,4022983⟩,
  ⟨3756095,4022864⟩,
  ⟨3755969,4022746⟩,
  ⟨3755843,4022627⟩,
  ⟨3755717,4022508⟩,
  ⟨3755591,4022390⟩,
  ⟨3755465,4022271⟩,
  ⟨3755339,4022153⟩,
  ⟨3755213,4022035⟩,
  ⟨3755087,4021916⟩,
  ⟨3754961,4021798⟩,
  ⟨3754835,4021679⟩,
  ⟨3754710,4021561⟩,
  ⟨3754584,4021443⟩,
  ⟨3754458,4021324⟩,
  ⟨3754332,4021206⟩,
  ⟨3754206,4021088⟩,
  ⟨3754081,4020970⟩,
  ⟨3753955,4020852⟩,
  ⟨3753829,4020733⟩,
  ⟨3753704,4020615⟩,
  ⟨3753578,4020497⟩,
  ⟨3753453,4020379⟩,
  ⟨3753327,4020261⟩,
  ⟨3753202,4020143⟩,
  ⟨3753076,4020025⟩,
  ⟨3752951,4019907⟩,
  ⟨3752825,4019789⟩,
  ⟨3752700,4019671⟩,
  ⟨3752574,4019554⟩,
  ⟨3752449,4019436⟩
]

theorem screenExample100000Block03968_04000 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03968 screenExample100000Boundary04000 screenExample100000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3968 screenExample100000Rows03968_04000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04000_04032 : List CellEndpoint := [
  ⟨3752324,4019318⟩,
  ⟨3752198,4019200⟩,
  ⟨3752073,4019082⟩,
  ⟨3751948,4018965⟩,
  ⟨3751823,4018847⟩,
  ⟨3751697,4018729⟩,
  ⟨3751572,4018611⟩,
  ⟨3751447,4018494⟩,
  ⟨3751322,4018376⟩,
  ⟨3751197,4018259⟩,
  ⟨3751072,4018141⟩,
  ⟨3750947,4018023⟩,
  ⟨3750822,4017906⟩,
  ⟨3750697,4017788⟩,
  ⟨3750572,4017671⟩,
  ⟨3750447,4017554⟩,
  ⟨3750322,4017436⟩,
  ⟨3750197,4017319⟩,
  ⟨3750072,4017201⟩,
  ⟨3749948,4017084⟩,
  ⟨3749823,4016967⟩,
  ⟨3749698,4016850⟩,
  ⟨3749573,4016732⟩,
  ⟨3749449,4016615⟩,
  ⟨3749324,4016498⟩,
  ⟨3749199,4016381⟩,
  ⟨3749075,4016264⟩,
  ⟨3748950,4016146⟩,
  ⟨3748826,4016029⟩,
  ⟨3748701,4015912⟩,
  ⟨3748577,4015795⟩,
  ⟨3748452,4015678⟩
]

theorem screenExample100000Block04000_04032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04000 screenExample100000Boundary04032 screenExample100000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4000 screenExample100000Rows04000_04032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04032_04064 : List CellEndpoint := [
  ⟨3748328,4015561⟩,
  ⟨3748203,4015444⟩,
  ⟨3748079,4015327⟩,
  ⟨3747954,4015210⟩,
  ⟨3747830,4015094⟩,
  ⟨3747706,4014977⟩,
  ⟨3747581,4014860⟩,
  ⟨3747457,4014743⟩,
  ⟨3747333,4014626⟩,
  ⟨3747209,4014510⟩,
  ⟨3747085,4014393⟩,
  ⟨3746960,4014276⟩,
  ⟨3746836,4014159⟩,
  ⟨3746712,4014043⟩,
  ⟨3746588,4013926⟩,
  ⟨3746464,4013810⟩,
  ⟨3746340,4013693⟩,
  ⟨3746216,4013576⟩,
  ⟨3746092,4013460⟩,
  ⟨3745968,4013343⟩,
  ⟨3745844,4013227⟩,
  ⟨3745720,4013110⟩,
  ⟨3745597,4012994⟩,
  ⟨3745473,4012878⟩,
  ⟨3745349,4012761⟩,
  ⟨3745225,4012645⟩,
  ⟨3745101,4012529⟩,
  ⟨3744978,4012412⟩,
  ⟨3744854,4012296⟩,
  ⟨3744730,4012180⟩,
  ⟨3744607,4012064⟩,
  ⟨3744483,4011947⟩
]

theorem screenExample100000Block04032_04064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04032 screenExample100000Boundary04064 screenExample100000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4032 screenExample100000Rows04032_04064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04064_04096 : List CellEndpoint := [
  ⟨3744359,4011831⟩,
  ⟨3744236,4011715⟩,
  ⟨3744112,4011599⟩,
  ⟨3743989,4011483⟩,
  ⟨3743865,4011367⟩,
  ⟨3743742,4011251⟩,
  ⟨3743618,4011135⟩,
  ⟨3743495,4011019⟩,
  ⟨3743372,4010903⟩,
  ⟨3743248,4010787⟩,
  ⟨3743125,4010671⟩,
  ⟨3743002,4010555⟩,
  ⟨3742878,4010439⟩,
  ⟨3742755,4010323⟩,
  ⟨3742632,4010208⟩,
  ⟨3742509,4010092⟩,
  ⟨3742386,4009976⟩,
  ⟨3742262,4009860⟩,
  ⟨3742139,4009745⟩,
  ⟨3742016,4009629⟩,
  ⟨3741893,4009513⟩,
  ⟨3741770,4009398⟩,
  ⟨3741647,4009282⟩,
  ⟨3741524,4009166⟩,
  ⟨3741401,4009051⟩,
  ⟨3741278,4008935⟩,
  ⟨3741155,4008820⟩,
  ⟨3741033,4008704⟩,
  ⟨3740910,4008589⟩,
  ⟨3740787,4008473⟩,
  ⟨3740664,4008358⟩,
  ⟨3740541,4008243⟩
]

theorem screenExample100000Block04064_04096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04064 screenExample100000Boundary04096 screenExample100000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4064 screenExample100000Rows04064_04096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03840_03904 : List CellEndpoint := screenExample100000Rows03840_03872++screenExample100000Rows03872_03904
theorem screenExample100000Block03840_03904 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03840 screenExample100000Boundary03904 screenExample100000Rows03840_03904 :=
  screenExample100000Block03840_03872.append screenExample100000Block03872_03904

def screenExample100000Rows03904_03968 : List CellEndpoint := screenExample100000Rows03904_03936++screenExample100000Rows03936_03968
theorem screenExample100000Block03904_03968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03904 screenExample100000Boundary03968 screenExample100000Rows03904_03968 :=
  screenExample100000Block03904_03936.append screenExample100000Block03936_03968

def screenExample100000Rows03840_03968 : List CellEndpoint := screenExample100000Rows03840_03904++screenExample100000Rows03904_03968
theorem screenExample100000Block03840_03968 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03840 screenExample100000Boundary03968 screenExample100000Rows03840_03968 :=
  screenExample100000Block03840_03904.append screenExample100000Block03904_03968

def screenExample100000Rows03968_04032 : List CellEndpoint := screenExample100000Rows03968_04000++screenExample100000Rows04000_04032
theorem screenExample100000Block03968_04032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03968 screenExample100000Boundary04032 screenExample100000Rows03968_04032 :=
  screenExample100000Block03968_04000.append screenExample100000Block04000_04032

def screenExample100000Rows04032_04096 : List CellEndpoint := screenExample100000Rows04032_04064++screenExample100000Rows04064_04096
theorem screenExample100000Block04032_04096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04032 screenExample100000Boundary04096 screenExample100000Rows04032_04096 :=
  screenExample100000Block04032_04064.append screenExample100000Block04064_04096

def screenExample100000Rows03968_04096 : List CellEndpoint := screenExample100000Rows03968_04032++screenExample100000Rows04032_04096
theorem screenExample100000Block03968_04096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03968 screenExample100000Boundary04096 screenExample100000Rows03968_04096 :=
  screenExample100000Block03968_04032.append screenExample100000Block04032_04096

def screenExample100000Rows03840_04096 : List CellEndpoint := screenExample100000Rows03840_03968++screenExample100000Rows03968_04096
theorem screenExample100000Block03840_04096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03840 screenExample100000Boundary04096 screenExample100000Rows03840_04096 :=
  screenExample100000Block03840_03968.append screenExample100000Block03968_04096

end V8.RealModel.ScreenGrid
