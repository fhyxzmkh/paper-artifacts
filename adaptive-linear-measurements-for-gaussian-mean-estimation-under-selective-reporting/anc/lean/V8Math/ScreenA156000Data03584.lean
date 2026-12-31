import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows03584_03616 : List CellEndpoint := [
  ⟨3922960,4180097⟩,
  ⟨3922825,4179970⟩,
  ⟨3922691,4179843⟩,
  ⟨3922557,4179716⟩,
  ⟨3922423,4179589⟩,
  ⟨3922288,4179463⟩,
  ⟨3922154,4179336⟩,
  ⟨3922020,4179209⟩,
  ⟨3921886,4179083⟩,
  ⟨3921752,4178956⟩,
  ⟨3921618,4178829⟩,
  ⟨3921484,4178703⟩,
  ⟨3921350,4178576⟩,
  ⟨3921216,4178450⟩,
  ⟨3921082,4178323⟩,
  ⟨3920948,4178197⟩,
  ⟨3920814,4178071⟩,
  ⟨3920680,4177944⟩,
  ⟨3920546,4177818⟩,
  ⟨3920413,4177692⟩,
  ⟨3920279,4177565⟩,
  ⟨3920145,4177439⟩,
  ⟨3920012,4177313⟩,
  ⟨3919878,4177187⟩,
  ⟨3919744,4177060⟩,
  ⟨3919611,4176934⟩,
  ⟨3919477,4176808⟩,
  ⟨3919344,4176682⟩,
  ⟨3919210,4176556⟩,
  ⟨3919077,4176430⟩,
  ⟨3918944,4176304⟩,
  ⟨3918810,4176178⟩
]

theorem screenA156000Block03584_03616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03584 screenA156000Boundary03616 screenA156000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3584 screenA156000Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03616_03648 : List CellEndpoint := [
  ⟨3918677,4176052⟩,
  ⟨3918544,4175927⟩,
  ⟨3918410,4175801⟩,
  ⟨3918277,4175675⟩,
  ⟨3918144,4175549⟩,
  ⟨3918011,4175423⟩,
  ⟨3917878,4175298⟩,
  ⟨3917745,4175172⟩,
  ⟨3917611,4175046⟩,
  ⟨3917478,4174921⟩,
  ⟨3917345,4174795⟩,
  ⟨3917212,4174670⟩,
  ⟨3917080,4174544⟩,
  ⟨3916947,4174419⟩,
  ⟨3916814,4174293⟩,
  ⟨3916681,4174168⟩,
  ⟨3916548,4174042⟩,
  ⟨3916415,4173917⟩,
  ⟨3916283,4173792⟩,
  ⟨3916150,4173666⟩,
  ⟨3916017,4173541⟩,
  ⟨3915885,4173416⟩,
  ⟨3915752,4173290⟩,
  ⟨3915619,4173165⟩,
  ⟨3915487,4173040⟩,
  ⟨3915354,4172915⟩,
  ⟨3915222,4172790⟩,
  ⟨3915089,4172665⟩,
  ⟨3914957,4172540⟩,
  ⟨3914825,4172415⟩,
  ⟨3914692,4172290⟩,
  ⟨3914560,4172165⟩
]

theorem screenA156000Block03616_03648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03616 screenA156000Boundary03648 screenA156000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3616 screenA156000Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03648_03680 : List CellEndpoint := [
  ⟨3914428,4172040⟩,
  ⟨3914295,4171915⟩,
  ⟨3914163,4171790⟩,
  ⟨3914031,4171666⟩,
  ⟨3913899,4171541⟩,
  ⟨3913767,4171416⟩,
  ⟨3913635,4171291⟩,
  ⟨3913502,4171167⟩,
  ⟨3913370,4171042⟩,
  ⟨3913238,4170917⟩,
  ⟨3913106,4170793⟩,
  ⟨3912975,4170668⟩,
  ⟨3912843,4170544⟩,
  ⟨3912711,4170419⟩,
  ⟨3912579,4170295⟩,
  ⟨3912447,4170170⟩,
  ⟨3912315,4170046⟩,
  ⟨3912184,4169921⟩,
  ⟨3912052,4169797⟩,
  ⟨3911920,4169673⟩,
  ⟨3911789,4169548⟩,
  ⟨3911657,4169424⟩,
  ⟨3911525,4169300⟩,
  ⟨3911394,4169176⟩,
  ⟨3911262,4169052⟩,
  ⟨3911131,4168927⟩,
  ⟨3910999,4168803⟩,
  ⟨3910868,4168679⟩,
  ⟨3910737,4168555⟩,
  ⟨3910605,4168431⟩,
  ⟨3910474,4168307⟩,
  ⟨3910343,4168183⟩
]

theorem screenA156000Block03648_03680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03648 screenA156000Boundary03680 screenA156000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3648 screenA156000Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03680_03712 : List CellEndpoint := [
  ⟨3910211,4168059⟩,
  ⟨3910080,4167935⟩,
  ⟨3909949,4167812⟩,
  ⟨3909818,4167688⟩,
  ⟨3909687,4167564⟩,
  ⟨3909555,4167440⟩,
  ⟨3909424,4167316⟩,
  ⟨3909293,4167193⟩,
  ⟨3909162,4167069⟩,
  ⟨3909031,4166945⟩,
  ⟨3908900,4166822⟩,
  ⟨3908769,4166698⟩,
  ⟨3908639,4166575⟩,
  ⟨3908508,4166451⟩,
  ⟨3908377,4166328⟩,
  ⟨3908246,4166204⟩,
  ⟨3908115,4166081⟩,
  ⟨3907985,4165957⟩,
  ⟨3907854,4165834⟩,
  ⟨3907723,4165710⟩,
  ⟨3907593,4165587⟩,
  ⟨3907462,4165464⟩,
  ⟨3907331,4165341⟩,
  ⟨3907201,4165217⟩,
  ⟨3907070,4165094⟩,
  ⟨3906940,4164971⟩,
  ⟨3906809,4164848⟩,
  ⟨3906679,4164725⟩,
  ⟨3906549,4164602⟩,
  ⟨3906418,4164479⟩,
  ⟨3906288,4164356⟩,
  ⟨3906158,4164233⟩
]

theorem screenA156000Block03680_03712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03680 screenA156000Boundary03712 screenA156000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3680 screenA156000Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03712_03744 : List CellEndpoint := [
  ⟨3906027,4164110⟩,
  ⟨3905897,4163987⟩,
  ⟨3905767,4163864⟩,
  ⟨3905637,4163741⟩,
  ⟨3905507,4163618⟩,
  ⟨3905377,4163495⟩,
  ⟨3905246,4163372⟩,
  ⟨3905116,4163250⟩,
  ⟨3904986,4163127⟩,
  ⟨3904856,4163004⟩,
  ⟨3904726,4162882⟩,
  ⟨3904597,4162759⟩,
  ⟨3904467,4162636⟩,
  ⟨3904337,4162514⟩,
  ⟨3904207,4162391⟩,
  ⟨3904077,4162269⟩,
  ⟨3903947,4162146⟩,
  ⟨3903818,4162024⟩,
  ⟨3903688,4161901⟩,
  ⟨3903558,4161779⟩,
  ⟨3903429,4161657⟩,
  ⟨3903299,4161534⟩,
  ⟨3903169,4161412⟩,
  ⟨3903040,4161290⟩,
  ⟨3902910,4161167⟩,
  ⟨3902781,4161045⟩,
  ⟨3902651,4160923⟩,
  ⟨3902522,4160801⟩,
  ⟨3902393,4160679⟩,
  ⟨3902263,4160557⟩,
  ⟨3902134,4160435⟩,
  ⟨3902005,4160313⟩
]

theorem screenA156000Block03712_03744 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03712 screenA156000Boundary03744 screenA156000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3712 screenA156000Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03744_03776 : List CellEndpoint := [
  ⟨3901875,4160190⟩,
  ⟨3901746,4160069⟩,
  ⟨3901617,4159947⟩,
  ⟨3901488,4159825⟩,
  ⟨3901359,4159703⟩,
  ⟨3901229,4159581⟩,
  ⟨3901100,4159459⟩,
  ⟨3900971,4159337⟩,
  ⟨3900842,4159215⟩,
  ⟨3900713,4159094⟩,
  ⟨3900584,4158972⟩,
  ⟨3900455,4158850⟩,
  ⟨3900326,4158729⟩,
  ⟨3900198,4158607⟩,
  ⟨3900069,4158485⟩,
  ⟨3899940,4158364⟩,
  ⟨3899811,4158242⟩,
  ⟨3899682,4158121⟩,
  ⟨3899554,4157999⟩,
  ⟨3899425,4157878⟩,
  ⟨3899296,4157756⟩,
  ⟨3899168,4157635⟩,
  ⟨3899039,4157514⟩,
  ⟨3898910,4157392⟩,
  ⟨3898782,4157271⟩,
  ⟨3898653,4157150⟩,
  ⟨3898525,4157028⟩,
  ⟨3898396,4156907⟩,
  ⟨3898268,4156786⟩,
  ⟨3898140,4156665⟩,
  ⟨3898011,4156544⟩,
  ⟨3897883,4156422⟩
]

theorem screenA156000Block03744_03776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03744 screenA156000Boundary03776 screenA156000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3744 screenA156000Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03776_03808 : List CellEndpoint := [
  ⟨3897755,4156301⟩,
  ⟨3897626,4156180⟩,
  ⟨3897498,4156059⟩,
  ⟨3897370,4155938⟩,
  ⟨3897242,4155817⟩,
  ⟨3897114,4155696⟩,
  ⟨3896986,4155575⟩,
  ⟨3896857,4155455⟩,
  ⟨3896729,4155334⟩,
  ⟨3896601,4155213⟩,
  ⟨3896473,4155092⟩,
  ⟨3896345,4154971⟩,
  ⟨3896217,4154851⟩,
  ⟨3896090,4154730⟩,
  ⟨3895962,4154609⟩,
  ⟨3895834,4154489⟩,
  ⟨3895706,4154368⟩,
  ⟨3895578,4154247⟩,
  ⟨3895450,4154127⟩,
  ⟨3895323,4154006⟩,
  ⟨3895195,4153886⟩,
  ⟨3895067,4153765⟩,
  ⟨3894940,4153645⟩,
  ⟨3894812,4153524⟩,
  ⟨3894684,4153404⟩,
  ⟨3894557,4153284⟩,
  ⟨3894429,4153163⟩,
  ⟨3894302,4153043⟩,
  ⟨3894174,4152923⟩,
  ⟨3894047,4152802⟩,
  ⟨3893920,4152682⟩,
  ⟨3893792,4152562⟩
]

theorem screenA156000Block03776_03808 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03776 screenA156000Boundary03808 screenA156000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3776 screenA156000Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03808_03840 : List CellEndpoint := [
  ⟨3893665,4152442⟩,
  ⟨3893538,4152322⟩,
  ⟨3893410,4152202⟩,
  ⟨3893283,4152082⟩,
  ⟨3893156,4151961⟩,
  ⟨3893029,4151841⟩,
  ⟨3892901,4151721⟩,
  ⟨3892774,4151601⟩,
  ⟨3892647,4151482⟩,
  ⟨3892520,4151362⟩,
  ⟨3892393,4151242⟩,
  ⟨3892266,4151122⟩,
  ⟨3892139,4151002⟩,
  ⟨3892012,4150882⟩,
  ⟨3891885,4150762⟩,
  ⟨3891758,4150643⟩,
  ⟨3891631,4150523⟩,
  ⟨3891505,4150403⟩,
  ⟨3891378,4150284⟩,
  ⟨3891251,4150164⟩,
  ⟨3891124,4150044⟩,
  ⟨3890998,4149925⟩,
  ⟨3890871,4149805⟩,
  ⟨3890744,4149686⟩,
  ⟨3890618,4149566⟩,
  ⟨3890491,4149447⟩,
  ⟨3890364,4149327⟩,
  ⟨3890238,4149208⟩,
  ⟨3890111,4149089⟩,
  ⟨3889985,4148969⟩,
  ⟨3889858,4148850⟩,
  ⟨3889732,4148731⟩
]

theorem screenA156000Block03808_03840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03808 screenA156000Boundary03840 screenA156000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3808 screenA156000Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03840_03872 : List CellEndpoint := [
  ⟨3889606,4148611⟩,
  ⟨3889479,4148492⟩,
  ⟨3889353,4148373⟩,
  ⟨3889226,4148254⟩,
  ⟨3889100,4148135⟩,
  ⟨3888974,4148015⟩,
  ⟨3888848,4147896⟩,
  ⟨3888722,4147777⟩,
  ⟨3888595,4147658⟩,
  ⟨3888469,4147539⟩,
  ⟨3888343,4147420⟩,
  ⟨3888217,4147301⟩,
  ⟨3888091,4147182⟩,
  ⟨3887965,4147063⟩,
  ⟨3887839,4146945⟩,
  ⟨3887713,4146826⟩,
  ⟨3887587,4146707⟩,
  ⟨3887461,4146588⟩,
  ⟨3887335,4146469⟩,
  ⟨3887209,4146351⟩,
  ⟨3887084,4146232⟩,
  ⟨3886958,4146113⟩,
  ⟨3886832,4145995⟩,
  ⟨3886706,4145876⟩,
  ⟨3886581,4145757⟩,
  ⟨3886455,4145639⟩,
  ⟨3886329,4145520⟩,
  ⟨3886204,4145402⟩,
  ⟨3886078,4145283⟩,
  ⟨3885952,4145165⟩,
  ⟨3885827,4145046⟩,
  ⟨3885701,4144928⟩
]

theorem screenA156000Block03840_03872 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03840 screenA156000Boundary03872 screenA156000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3840 screenA156000Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03872_03904 : List CellEndpoint := [
  ⟨3885576,4144810⟩,
  ⟨3885451,4144691⟩,
  ⟨3885325,4144573⟩,
  ⟨3885200,4144455⟩,
  ⟨3885074,4144336⟩,
  ⟨3884949,4144218⟩,
  ⟨3884824,4144100⟩,
  ⟨3884698,4143982⟩,
  ⟨3884573,4143863⟩,
  ⟨3884448,4143745⟩,
  ⟨3884323,4143627⟩,
  ⟨3884198,4143509⟩,
  ⟨3884072,4143391⟩,
  ⟨3883947,4143273⟩,
  ⟨3883822,4143155⟩,
  ⟨3883697,4143037⟩,
  ⟨3883572,4142919⟩,
  ⟨3883447,4142801⟩,
  ⟨3883322,4142683⟩,
  ⟨3883197,4142566⟩,
  ⟨3883072,4142448⟩,
  ⟨3882948,4142330⟩,
  ⟨3882823,4142212⟩,
  ⟨3882698,4142094⟩,
  ⟨3882573,4141977⟩,
  ⟨3882448,4141859⟩,
  ⟨3882324,4141741⟩,
  ⟨3882199,4141624⟩,
  ⟨3882074,4141506⟩,
  ⟨3881950,4141388⟩,
  ⟨3881825,4141271⟩,
  ⟨3881700,4141153⟩
]

theorem screenA156000Block03872_03904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03872 screenA156000Boundary03904 screenA156000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3872 screenA156000Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03904_03936 : List CellEndpoint := [
  ⟨3881576,4141036⟩,
  ⟨3881451,4140918⟩,
  ⟨3881327,4140801⟩,
  ⟨3881202,4140683⟩,
  ⟨3881078,4140566⟩,
  ⟨3880953,4140449⟩,
  ⟨3880829,4140331⟩,
  ⟨3880705,4140214⟩,
  ⟨3880580,4140097⟩,
  ⟨3880456,4139979⟩,
  ⟨3880332,4139862⟩,
  ⟨3880207,4139745⟩,
  ⟨3880083,4139628⟩,
  ⟨3879959,4139511⟩,
  ⟨3879835,4139394⟩,
  ⟨3879711,4139276⟩,
  ⟨3879587,4139159⟩,
  ⟨3879463,4139042⟩,
  ⟨3879339,4138925⟩,
  ⟨3879214,4138808⟩,
  ⟨3879090,4138691⟩,
  ⟨3878967,4138574⟩,
  ⟨3878843,4138457⟩,
  ⟨3878719,4138341⟩,
  ⟨3878595,4138224⟩,
  ⟨3878471,4138107⟩,
  ⟨3878347,4137990⟩,
  ⟨3878223,4137873⟩,
  ⟨3878100,4137757⟩,
  ⟨3877976,4137640⟩,
  ⟨3877852,4137523⟩,
  ⟨3877728,4137406⟩
]

theorem screenA156000Block03904_03936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03904 screenA156000Boundary03936 screenA156000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3904 screenA156000Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03936_03968 : List CellEndpoint := [
  ⟨3877605,4137290⟩,
  ⟨3877481,4137173⟩,
  ⟨3877357,4137057⟩,
  ⟨3877234,4136940⟩,
  ⟨3877110,4136824⟩,
  ⟨3876987,4136707⟩,
  ⟨3876863,4136591⟩,
  ⟨3876740,4136474⟩,
  ⟨3876616,4136358⟩,
  ⟨3876493,4136241⟩,
  ⟨3876370,4136125⟩,
  ⟨3876246,4136008⟩,
  ⟨3876123,4135892⟩,
  ⟨3876000,4135776⟩,
  ⟨3875876,4135660⟩,
  ⟨3875753,4135543⟩,
  ⟨3875630,4135427⟩,
  ⟨3875507,4135311⟩,
  ⟨3875383,4135195⟩,
  ⟨3875260,4135079⟩,
  ⟨3875137,4134962⟩,
  ⟨3875014,4134846⟩,
  ⟨3874891,4134730⟩,
  ⟨3874768,4134614⟩,
  ⟨3874645,4134498⟩,
  ⟨3874522,4134382⟩,
  ⟨3874399,4134266⟩,
  ⟨3874276,4134150⟩,
  ⟨3874153,4134035⟩,
  ⟨3874030,4133919⟩,
  ⟨3873908,4133803⟩,
  ⟨3873785,4133687⟩
]

theorem screenA156000Block03936_03968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03936 screenA156000Boundary03968 screenA156000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3936 screenA156000Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03968_04000 : List CellEndpoint := [
  ⟨3873662,4133571⟩,
  ⟨3873539,4133455⟩,
  ⟨3873417,4133340⟩,
  ⟨3873294,4133224⟩,
  ⟨3873171,4133108⟩,
  ⟨3873048,4132993⟩,
  ⟨3872926,4132877⟩,
  ⟨3872803,4132761⟩,
  ⟨3872681,4132646⟩,
  ⟨3872558,4132530⟩,
  ⟨3872436,4132415⟩,
  ⟨3872313,4132299⟩,
  ⟨3872191,4132184⟩,
  ⟨3872068,4132068⟩,
  ⟨3871946,4131953⟩,
  ⟨3871824,4131837⟩,
  ⟨3871701,4131722⟩,
  ⟨3871579,4131607⟩,
  ⟨3871457,4131491⟩,
  ⟨3871334,4131376⟩,
  ⟨3871212,4131261⟩,
  ⟨3871090,4131145⟩,
  ⟨3870968,4131030⟩,
  ⟨3870846,4130915⟩,
  ⟨3870723,4130800⟩,
  ⟨3870601,4130685⟩,
  ⟨3870479,4130570⟩,
  ⟨3870357,4130454⟩,
  ⟨3870235,4130339⟩,
  ⟨3870113,4130224⟩,
  ⟨3869991,4130109⟩,
  ⟨3869869,4129994⟩
]

theorem screenA156000Block03968_04000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03968 screenA156000Boundary04000 screenA156000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3968 screenA156000Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04000_04032 : List CellEndpoint := [
  ⟨3869747,4129879⟩,
  ⟨3869625,4129764⟩,
  ⟨3869504,4129649⟩,
  ⟨3869382,4129535⟩,
  ⟨3869260,4129420⟩,
  ⟨3869138,4129305⟩,
  ⟨3869016,4129190⟩,
  ⟨3868895,4129075⟩,
  ⟨3868773,4128961⟩,
  ⟨3868651,4128846⟩,
  ⟨3868530,4128731⟩,
  ⟨3868408,4128616⟩,
  ⟨3868287,4128502⟩,
  ⟨3868165,4128387⟩,
  ⟨3868043,4128272⟩,
  ⟨3867922,4128158⟩,
  ⟨3867800,4128043⟩,
  ⟨3867679,4127929⟩,
  ⟨3867558,4127814⟩,
  ⟨3867436,4127700⟩,
  ⟨3867315,4127585⟩,
  ⟨3867193,4127471⟩,
  ⟨3867072,4127357⟩,
  ⟨3866951,4127242⟩,
  ⟨3866830,4127128⟩,
  ⟨3866708,4127014⟩,
  ⟨3866587,4126899⟩,
  ⟨3866466,4126785⟩,
  ⟨3866345,4126671⟩,
  ⟨3866224,4126556⟩,
  ⟨3866103,4126442⟩,
  ⟨3865981,4126328⟩
]

theorem screenA156000Block04000_04032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04000 screenA156000Boundary04032 screenA156000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4000 screenA156000Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04032_04064 : List CellEndpoint := [
  ⟨3865860,4126214⟩,
  ⟨3865739,4126100⟩,
  ⟨3865618,4125986⟩,
  ⟨3865497,4125872⟩,
  ⟨3865376,4125758⟩,
  ⟨3865255,4125644⟩,
  ⟨3865135,4125530⟩,
  ⟨3865014,4125416⟩,
  ⟨3864893,4125302⟩,
  ⟨3864772,4125188⟩,
  ⟨3864651,4125074⟩,
  ⟨3864531,4124960⟩,
  ⟨3864410,4124846⟩,
  ⟨3864289,4124732⟩,
  ⟨3864168,4124619⟩,
  ⟨3864048,4124505⟩,
  ⟨3863927,4124391⟩,
  ⟨3863806,4124277⟩,
  ⟨3863686,4124164⟩,
  ⟨3863565,4124050⟩,
  ⟨3863445,4123936⟩,
  ⟨3863324,4123823⟩,
  ⟨3863204,4123709⟩,
  ⟨3863083,4123596⟩,
  ⟨3862963,4123482⟩,
  ⟨3862843,4123369⟩,
  ⟨3862722,4123255⟩,
  ⟨3862602,4123142⟩,
  ⟨3862482,4123028⟩,
  ⟨3862361,4122915⟩,
  ⟨3862241,4122801⟩,
  ⟨3862121,4122688⟩
]

theorem screenA156000Block04032_04064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04032 screenA156000Boundary04064 screenA156000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4032 screenA156000Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows04064_04096 : List CellEndpoint := [
  ⟨3862001,4122575⟩,
  ⟨3861880,4122461⟩,
  ⟨3861760,4122348⟩,
  ⟨3861640,4122235⟩,
  ⟨3861520,4122122⟩,
  ⟨3861400,4122008⟩,
  ⟨3861280,4121895⟩,
  ⟨3861160,4121782⟩,
  ⟨3861040,4121669⟩,
  ⟨3860920,4121556⟩,
  ⟨3860800,4121443⟩,
  ⟨3860680,4121330⟩,
  ⟨3860560,4121217⟩,
  ⟨3860440,4121104⟩,
  ⟨3860320,4120991⟩,
  ⟨3860201,4120878⟩,
  ⟨3860081,4120765⟩,
  ⟨3859961,4120652⟩,
  ⟨3859841,4120539⟩,
  ⟨3859722,4120426⟩,
  ⟨3859602,4120313⟩,
  ⟨3859482,4120200⟩,
  ⟨3859363,4120088⟩,
  ⟨3859243,4119975⟩,
  ⟨3859123,4119862⟩,
  ⟨3859004,4119749⟩,
  ⟨3858884,4119637⟩,
  ⟨3858765,4119524⟩,
  ⟨3858645,4119411⟩,
  ⟨3858526,4119299⟩,
  ⟨3858406,4119186⟩,
  ⟨3858287,4119074⟩
]

theorem screenA156000Block04064_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04064 screenA156000Boundary04096 screenA156000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 4064 screenA156000Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03584_03648 : List CellEndpoint := screenA156000Rows03584_03616++screenA156000Rows03616_03648
theorem screenA156000Block03584_03648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03584 screenA156000Boundary03648 screenA156000Rows03584_03648 :=
  screenA156000Block03584_03616.append screenA156000Block03616_03648

def screenA156000Rows03648_03712 : List CellEndpoint := screenA156000Rows03648_03680++screenA156000Rows03680_03712
theorem screenA156000Block03648_03712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03648 screenA156000Boundary03712 screenA156000Rows03648_03712 :=
  screenA156000Block03648_03680.append screenA156000Block03680_03712

def screenA156000Rows03584_03712 : List CellEndpoint := screenA156000Rows03584_03648++screenA156000Rows03648_03712
theorem screenA156000Block03584_03712 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03584 screenA156000Boundary03712 screenA156000Rows03584_03712 :=
  screenA156000Block03584_03648.append screenA156000Block03648_03712

def screenA156000Rows03712_03776 : List CellEndpoint := screenA156000Rows03712_03744++screenA156000Rows03744_03776
theorem screenA156000Block03712_03776 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03712 screenA156000Boundary03776 screenA156000Rows03712_03776 :=
  screenA156000Block03712_03744.append screenA156000Block03744_03776

def screenA156000Rows03776_03840 : List CellEndpoint := screenA156000Rows03776_03808++screenA156000Rows03808_03840
theorem screenA156000Block03776_03840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03776 screenA156000Boundary03840 screenA156000Rows03776_03840 :=
  screenA156000Block03776_03808.append screenA156000Block03808_03840

def screenA156000Rows03712_03840 : List CellEndpoint := screenA156000Rows03712_03776++screenA156000Rows03776_03840
theorem screenA156000Block03712_03840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03712 screenA156000Boundary03840 screenA156000Rows03712_03840 :=
  screenA156000Block03712_03776.append screenA156000Block03776_03840

def screenA156000Rows03584_03840 : List CellEndpoint := screenA156000Rows03584_03712++screenA156000Rows03712_03840
theorem screenA156000Block03584_03840 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03584 screenA156000Boundary03840 screenA156000Rows03584_03840 :=
  screenA156000Block03584_03712.append screenA156000Block03712_03840

def screenA156000Rows03840_03904 : List CellEndpoint := screenA156000Rows03840_03872++screenA156000Rows03872_03904
theorem screenA156000Block03840_03904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03840 screenA156000Boundary03904 screenA156000Rows03840_03904 :=
  screenA156000Block03840_03872.append screenA156000Block03872_03904

def screenA156000Rows03904_03968 : List CellEndpoint := screenA156000Rows03904_03936++screenA156000Rows03936_03968
theorem screenA156000Block03904_03968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03904 screenA156000Boundary03968 screenA156000Rows03904_03968 :=
  screenA156000Block03904_03936.append screenA156000Block03936_03968

def screenA156000Rows03840_03968 : List CellEndpoint := screenA156000Rows03840_03904++screenA156000Rows03904_03968
theorem screenA156000Block03840_03968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03840 screenA156000Boundary03968 screenA156000Rows03840_03968 :=
  screenA156000Block03840_03904.append screenA156000Block03904_03968

def screenA156000Rows03968_04032 : List CellEndpoint := screenA156000Rows03968_04000++screenA156000Rows04000_04032
theorem screenA156000Block03968_04032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03968 screenA156000Boundary04032 screenA156000Rows03968_04032 :=
  screenA156000Block03968_04000.append screenA156000Block04000_04032

def screenA156000Rows04032_04096 : List CellEndpoint := screenA156000Rows04032_04064++screenA156000Rows04064_04096
theorem screenA156000Block04032_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04032 screenA156000Boundary04096 screenA156000Rows04032_04096 :=
  screenA156000Block04032_04064.append screenA156000Block04064_04096

def screenA156000Rows03968_04096 : List CellEndpoint := screenA156000Rows03968_04032++screenA156000Rows04032_04096
theorem screenA156000Block03968_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03968 screenA156000Boundary04096 screenA156000Rows03968_04096 :=
  screenA156000Block03968_04032.append screenA156000Block04032_04096

def screenA156000Rows03840_04096 : List CellEndpoint := screenA156000Rows03840_03968++screenA156000Rows03968_04096
theorem screenA156000Block03840_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03840 screenA156000Boundary04096 screenA156000Rows03840_04096 :=
  screenA156000Block03840_03968.append screenA156000Block03968_04096

def screenA156000Rows03584_04096 : List CellEndpoint := screenA156000Rows03584_03840++screenA156000Rows03840_04096
theorem screenA156000Block03584_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03584 screenA156000Boundary04096 screenA156000Rows03584_04096 :=
  screenA156000Block03584_03840.append screenA156000Block03840_04096

end V8.RealModel.ScreenGrid
