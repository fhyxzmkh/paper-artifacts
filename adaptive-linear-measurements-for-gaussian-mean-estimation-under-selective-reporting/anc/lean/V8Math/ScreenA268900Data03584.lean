import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows03584_03616 : List CellEndpoint := [
  ⟨4057673,4307489⟩,
  ⟨4057543,4307366⟩,
  ⟨4057413,4307242⟩,
  ⟨4057283,4307119⟩,
  ⟨4057152,4306996⟩,
  ⟨4057022,4306872⟩,
  ⟨4056892,4306749⟩,
  ⟨4056762,4306626⟩,
  ⟨4056632,4306502⟩,
  ⟨4056502,4306379⟩,
  ⟨4056372,4306256⟩,
  ⟨4056242,4306133⟩,
  ⟨4056112,4306010⟩,
  ⟨4055982,4305887⟩,
  ⟨4055852,4305764⟩,
  ⟨4055722,4305641⟩,
  ⟨4055592,4305518⟩,
  ⟨4055462,4305395⟩,
  ⟨4055333,4305272⟩,
  ⟨4055203,4305149⟩,
  ⟨4055073,4305026⟩,
  ⟨4054944,4304903⟩,
  ⟨4054814,4304780⟩,
  ⟨4054684,4304658⟩,
  ⟨4054555,4304535⟩,
  ⟨4054425,4304412⟩,
  ⟨4054296,4304289⟩,
  ⟨4054166,4304167⟩,
  ⟨4054037,4304044⟩,
  ⟨4053907,4303922⟩,
  ⟨4053778,4303799⟩,
  ⟨4053649,4303677⟩
]

theorem screenA268900Block03584_03616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03584 screenA268900Boundary03616 screenA268900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3584 screenA268900Rows03584_03616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03616_03648 : List CellEndpoint := [
  ⟨4053519,4303554⟩,
  ⟨4053390,4303432⟩,
  ⟨4053261,4303309⟩,
  ⟨4053132,4303187⟩,
  ⟨4053002,4303064⟩,
  ⟨4052873,4302942⟩,
  ⟨4052744,4302820⟩,
  ⟨4052615,4302697⟩,
  ⟨4052486,4302575⟩,
  ⟨4052357,4302453⟩,
  ⟨4052228,4302331⟩,
  ⟨4052099,4302209⟩,
  ⟨4051970,4302086⟩,
  ⟨4051841,4301964⟩,
  ⟨4051712,4301842⟩,
  ⟨4051584,4301720⟩,
  ⟨4051455,4301598⟩,
  ⟨4051326,4301476⟩,
  ⟨4051197,4301354⟩,
  ⟨4051069,4301232⟩,
  ⟨4050940,4301111⟩,
  ⟨4050811,4300989⟩,
  ⟨4050683,4300867⟩,
  ⟨4050554,4300745⟩,
  ⟨4050426,4300623⟩,
  ⟨4050297,4300502⟩,
  ⟨4050169,4300380⟩,
  ⟨4050040,4300258⟩,
  ⟨4049912,4300137⟩,
  ⟨4049783,4300015⟩,
  ⟨4049655,4299893⟩,
  ⟨4049527,4299772⟩
]

theorem screenA268900Block03616_03648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03616 screenA268900Boundary03648 screenA268900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3616 screenA268900Rows03616_03648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03648_03680 : List CellEndpoint := [
  ⟨4049398,4299650⟩,
  ⟨4049270,4299529⟩,
  ⟨4049142,4299407⟩,
  ⟨4049014,4299286⟩,
  ⟨4048885,4299164⟩,
  ⟨4048757,4299043⟩,
  ⟨4048629,4298922⟩,
  ⟨4048501,4298800⟩,
  ⟨4048373,4298679⟩,
  ⟨4048245,4298558⟩,
  ⟨4048117,4298437⟩,
  ⟨4047989,4298315⟩,
  ⟨4047861,4298194⟩,
  ⟨4047733,4298073⟩,
  ⟨4047605,4297952⟩,
  ⟨4047478,4297831⟩,
  ⟨4047350,4297710⟩,
  ⟨4047222,4297589⟩,
  ⟨4047094,4297468⟩,
  ⟨4046967,4297347⟩,
  ⟨4046839,4297226⟩,
  ⟨4046711,4297105⟩,
  ⟨4046584,4296984⟩,
  ⟨4046456,4296864⟩,
  ⟨4046329,4296743⟩,
  ⟨4046201,4296622⟩,
  ⟨4046074,4296501⟩,
  ⟨4045946,4296380⟩,
  ⟨4045819,4296260⟩,
  ⟨4045691,4296139⟩,
  ⟨4045564,4296019⟩,
  ⟨4045437,4295898⟩
]

theorem screenA268900Block03648_03680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03648 screenA268900Boundary03680 screenA268900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3648 screenA268900Rows03648_03680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03680_03712 : List CellEndpoint := [
  ⟨4045309,4295777⟩,
  ⟨4045182,4295657⟩,
  ⟨4045055,4295536⟩,
  ⟨4044928,4295416⟩,
  ⟨4044801,4295295⟩,
  ⟨4044673,4295175⟩,
  ⟨4044546,4295055⟩,
  ⟨4044419,4294934⟩,
  ⟨4044292,4294814⟩,
  ⟨4044165,4294694⟩,
  ⟨4044038,4294573⟩,
  ⟨4043911,4294453⟩,
  ⟨4043784,4294333⟩,
  ⟨4043657,4294213⟩,
  ⟨4043530,4294093⟩,
  ⟨4043404,4293972⟩,
  ⟨4043277,4293852⟩,
  ⟨4043150,4293732⟩,
  ⟨4043023,4293612⟩,
  ⟨4042897,4293492⟩,
  ⟨4042770,4293372⟩,
  ⟨4042643,4293252⟩,
  ⟨4042517,4293132⟩,
  ⟨4042390,4293013⟩,
  ⟨4042264,4292893⟩,
  ⟨4042137,4292773⟩,
  ⟨4042011,4292653⟩,
  ⟨4041884,4292533⟩,
  ⟨4041758,4292414⟩,
  ⟨4041631,4292294⟩,
  ⟨4041505,4292174⟩,
  ⟨4041378,4292054⟩
]

theorem screenA268900Block03680_03712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03680 screenA268900Boundary03712 screenA268900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3680 screenA268900Rows03680_03712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03712_03744 : List CellEndpoint := [
  ⟨4041252,4291935⟩,
  ⟨4041126,4291815⟩,
  ⟨4041000,4291696⟩,
  ⟨4040873,4291576⟩,
  ⟨4040747,4291457⟩,
  ⟨4040621,4291337⟩,
  ⟨4040495,4291218⟩,
  ⟨4040369,4291098⟩,
  ⟨4040243,4290979⟩,
  ⟨4040117,4290860⟩,
  ⟨4039991,4290740⟩,
  ⟨4039865,4290621⟩,
  ⟨4039739,4290502⟩,
  ⟨4039613,4290382⟩,
  ⟨4039487,4290263⟩,
  ⟨4039361,4290144⟩,
  ⟨4039235,4290025⟩,
  ⟨4039110,4289906⟩,
  ⟨4038984,4289787⟩,
  ⟨4038858,4289668⟩,
  ⟨4038732,4289549⟩,
  ⟨4038607,4289429⟩,
  ⟨4038481,4289311⟩,
  ⟨4038355,4289192⟩,
  ⟨4038230,4289073⟩,
  ⟨4038104,4288954⟩,
  ⟨4037979,4288835⟩,
  ⟨4037853,4288716⟩,
  ⟨4037728,4288597⟩,
  ⟨4037602,4288478⟩,
  ⟨4037477,4288360⟩,
  ⟨4037351,4288241⟩
]

theorem screenA268900Block03712_03744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03712 screenA268900Boundary03744 screenA268900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3712 screenA268900Rows03712_03744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03744_03776 : List CellEndpoint := [
  ⟨4037226,4288122⟩,
  ⟨4037101,4288004⟩,
  ⟨4036976,4287885⟩,
  ⟨4036850,4287766⟩,
  ⟨4036725,4287648⟩,
  ⟨4036600,4287529⟩,
  ⟨4036475,4287411⟩,
  ⟨4036350,4287292⟩,
  ⟨4036224,4287174⟩,
  ⟨4036099,4287055⟩,
  ⟨4035974,4286937⟩,
  ⟨4035849,4286818⟩,
  ⟨4035724,4286700⟩,
  ⟨4035599,4286582⟩,
  ⟨4035474,4286464⟩,
  ⟨4035350,4286345⟩,
  ⟨4035225,4286227⟩,
  ⟨4035100,4286109⟩,
  ⟨4034975,4285991⟩,
  ⟨4034850,4285872⟩,
  ⟨4034725,4285754⟩,
  ⟨4034601,4285636⟩,
  ⟨4034476,4285518⟩,
  ⟨4034351,4285400⟩,
  ⟨4034227,4285282⟩,
  ⟨4034102,4285164⟩,
  ⟨4033978,4285046⟩,
  ⟨4033853,4284928⟩,
  ⟨4033729,4284810⟩,
  ⟨4033604,4284692⟩,
  ⟨4033480,4284575⟩,
  ⟨4033355,4284457⟩
]

theorem screenA268900Block03744_03776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03744 screenA268900Boundary03776 screenA268900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3744 screenA268900Rows03744_03776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03776_03808 : List CellEndpoint := [
  ⟨4033231,4284339⟩,
  ⟨4033106,4284221⟩,
  ⟨4032982,4284104⟩,
  ⟨4032858,4283986⟩,
  ⟨4032733,4283868⟩,
  ⟨4032609,4283751⟩,
  ⟨4032485,4283633⟩,
  ⟨4032361,4283515⟩,
  ⟨4032237,4283398⟩,
  ⟨4032113,4283280⟩,
  ⟨4031988,4283163⟩,
  ⟨4031864,4283045⟩,
  ⟨4031740,4282928⟩,
  ⟨4031616,4282810⟩,
  ⟨4031492,4282693⟩,
  ⟨4031368,4282576⟩,
  ⟨4031244,4282458⟩,
  ⟨4031121,4282341⟩,
  ⟨4030997,4282224⟩,
  ⟨4030873,4282106⟩,
  ⟨4030749,4281989⟩,
  ⟨4030625,4281872⟩,
  ⟨4030502,4281755⟩,
  ⟨4030378,4281638⟩,
  ⟨4030254,4281521⟩,
  ⟨4030130,4281404⟩,
  ⟨4030007,4281286⟩,
  ⟨4029883,4281169⟩,
  ⟨4029760,4281052⟩,
  ⟨4029636,4280935⟩,
  ⟨4029513,4280819⟩,
  ⟨4029389,4280702⟩
]

theorem screenA268900Block03776_03808 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03776 screenA268900Boundary03808 screenA268900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3776 screenA268900Rows03776_03808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03808_03840 : List CellEndpoint := [
  ⟨4029266,4280585⟩,
  ⟨4029142,4280468⟩,
  ⟨4029019,4280351⟩,
  ⟨4028895,4280234⟩,
  ⟨4028772,4280117⟩,
  ⟨4028649,4280001⟩,
  ⟨4028525,4279884⟩,
  ⟨4028402,4279767⟩,
  ⟨4028279,4279651⟩,
  ⟨4028156,4279534⟩,
  ⟨4028033,4279417⟩,
  ⟨4027909,4279301⟩,
  ⟨4027786,4279184⟩,
  ⟨4027663,4279068⟩,
  ⟨4027540,4278951⟩,
  ⟨4027417,4278835⟩,
  ⟨4027294,4278718⟩,
  ⟨4027171,4278602⟩,
  ⟨4027048,4278485⟩,
  ⟨4026925,4278369⟩,
  ⟨4026802,4278253⟩,
  ⟨4026680,4278136⟩,
  ⟨4026557,4278020⟩,
  ⟨4026434,4277904⟩,
  ⟨4026311,4277788⟩,
  ⟨4026188,4277671⟩,
  ⟨4026066,4277555⟩,
  ⟨4025943,4277439⟩,
  ⟨4025820,4277323⟩,
  ⟨4025698,4277207⟩,
  ⟨4025575,4277091⟩,
  ⟨4025453,4276975⟩
]

theorem screenA268900Block03808_03840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03808 screenA268900Boundary03840 screenA268900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3808 screenA268900Rows03808_03840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03584_03648 : List CellEndpoint := screenA268900Rows03584_03616++screenA268900Rows03616_03648
theorem screenA268900Block03584_03648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03584 screenA268900Boundary03648 screenA268900Rows03584_03648 :=
  screenA268900Block03584_03616.append screenA268900Block03616_03648

def screenA268900Rows03648_03712 : List CellEndpoint := screenA268900Rows03648_03680++screenA268900Rows03680_03712
theorem screenA268900Block03648_03712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03648 screenA268900Boundary03712 screenA268900Rows03648_03712 :=
  screenA268900Block03648_03680.append screenA268900Block03680_03712

def screenA268900Rows03584_03712 : List CellEndpoint := screenA268900Rows03584_03648++screenA268900Rows03648_03712
theorem screenA268900Block03584_03712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03584 screenA268900Boundary03712 screenA268900Rows03584_03712 :=
  screenA268900Block03584_03648.append screenA268900Block03648_03712

def screenA268900Rows03712_03776 : List CellEndpoint := screenA268900Rows03712_03744++screenA268900Rows03744_03776
theorem screenA268900Block03712_03776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03712 screenA268900Boundary03776 screenA268900Rows03712_03776 :=
  screenA268900Block03712_03744.append screenA268900Block03744_03776

def screenA268900Rows03776_03840 : List CellEndpoint := screenA268900Rows03776_03808++screenA268900Rows03808_03840
theorem screenA268900Block03776_03840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03776 screenA268900Boundary03840 screenA268900Rows03776_03840 :=
  screenA268900Block03776_03808.append screenA268900Block03808_03840

def screenA268900Rows03712_03840 : List CellEndpoint := screenA268900Rows03712_03776++screenA268900Rows03776_03840
theorem screenA268900Block03712_03840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03712 screenA268900Boundary03840 screenA268900Rows03712_03840 :=
  screenA268900Block03712_03776.append screenA268900Block03776_03840

def screenA268900Rows03584_03840 : List CellEndpoint := screenA268900Rows03584_03712++screenA268900Rows03712_03840
theorem screenA268900Block03584_03840 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03584 screenA268900Boundary03840 screenA268900Rows03584_03840 :=
  screenA268900Block03584_03712.append screenA268900Block03712_03840

end V8.RealModel.ScreenGrid
