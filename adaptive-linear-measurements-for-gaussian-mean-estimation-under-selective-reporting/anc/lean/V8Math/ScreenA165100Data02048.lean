import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows02048_02080 : List CellEndpoint := [
  ⟨4197524,4440236⟩,
  ⟨4197303,4440026⟩,
  ⟨4197082,4439816⟩,
  ⟨4196861,4439606⟩,
  ⟨4196641,4439396⟩,
  ⟨4196420,4439187⟩,
  ⟨4196199,4438977⟩,
  ⟨4195979,4438767⟩,
  ⟨4195758,4438558⟩,
  ⟨4195538,4438349⟩,
  ⟨4195318,4438139⟩,
  ⟨4195098,4437930⟩,
  ⟨4194878,4437721⟩,
  ⟨4194658,4437512⟩,
  ⟨4194438,4437303⟩,
  ⟨4194218,4437094⟩,
  ⟨4193999,4436886⟩,
  ⟨4193779,4436677⟩,
  ⟨4193560,4436468⟩,
  ⟨4193340,4436260⟩,
  ⟨4193121,4436052⟩,
  ⟨4192902,4435843⟩,
  ⟨4192683,4435635⟩,
  ⟨4192464,4435427⟩,
  ⟨4192245,4435219⟩,
  ⟨4192026,4435011⟩,
  ⟨4191808,4434804⟩,
  ⟨4191589,4434596⟩,
  ⟨4191371,4434388⟩,
  ⟨4191152,4434181⟩,
  ⟨4190934,4433973⟩,
  ⟨4190716,4433766⟩
]

theorem screenA165100Block02048_02080 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary02080 screenA165100Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2048 screenA165100Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02080_02112 : List CellEndpoint := [
  ⟨4190498,4433559⟩,
  ⟨4190280,4433352⟩,
  ⟨4190062,4433144⟩,
  ⟨4189844,4432937⟩,
  ⟨4189626,4432731⟩,
  ⟨4189409,4432524⟩,
  ⟨4189191,4432317⟩,
  ⟨4188974,4432110⟩,
  ⟨4188756,4431904⟩,
  ⟨4188539,4431697⟩,
  ⟨4188322,4431491⟩,
  ⟨4188105,4431285⟩,
  ⟨4187888,4431079⟩,
  ⟨4187671,4430873⟩,
  ⟨4187454,4430667⟩,
  ⟨4187237,4430461⟩,
  ⟨4187021,4430255⟩,
  ⟨4186804,4430049⟩,
  ⟨4186588,4429844⟩,
  ⟨4186372,4429638⟩,
  ⟨4186155,4429433⟩,
  ⟨4185939,4429227⟩,
  ⟨4185723,4429022⟩,
  ⟨4185507,4428817⟩,
  ⟨4185291,4428612⟩,
  ⟨4185076,4428407⟩,
  ⟨4184860,4428202⟩,
  ⟨4184644,4427997⟩,
  ⟨4184429,4427792⟩,
  ⟨4184213,4427588⟩,
  ⟨4183998,4427383⟩,
  ⟨4183783,4427178⟩
]

theorem screenA165100Block02080_02112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02080 screenA165100Boundary02112 screenA165100Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2080 screenA165100Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02112_02144 : List CellEndpoint := [
  ⟨4183568,4426974⟩,
  ⟨4183353,4426770⟩,
  ⟨4183138,4426566⟩,
  ⟨4182923,4426361⟩,
  ⟨4182708,4426157⟩,
  ⟨4182494,4425953⟩,
  ⟨4182279,4425750⟩,
  ⟨4182065,4425546⟩,
  ⟨4181850,4425342⟩,
  ⟨4181636,4425139⟩,
  ⟨4181422,4424935⟩,
  ⟨4181208,4424732⟩,
  ⟨4180994,4424528⟩,
  ⟨4180780,4424325⟩,
  ⟨4180566,4424122⟩,
  ⟨4180352,4423919⟩,
  ⟨4180138,4423716⟩,
  ⟨4179925,4423513⟩,
  ⟨4179711,4423310⟩,
  ⟨4179498,4423107⟩,
  ⟨4179285,4422905⟩,
  ⟨4179071,4422702⟩,
  ⟨4178858,4422500⟩,
  ⟨4178645,4422297⟩,
  ⟨4178432,4422095⟩,
  ⟨4178219,4421893⟩,
  ⟨4178007,4421691⟩,
  ⟨4177794,4421489⟩,
  ⟨4177581,4421287⟩,
  ⟨4177369,4421085⟩,
  ⟨4177157,4420883⟩,
  ⟨4176944,4420681⟩
]

theorem screenA165100Block02112_02144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02112 screenA165100Boundary02144 screenA165100Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2112 screenA165100Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02144_02176 : List CellEndpoint := [
  ⟨4176732,4420480⟩,
  ⟨4176520,4420278⟩,
  ⟨4176308,4420077⟩,
  ⟨4176096,4419875⟩,
  ⟨4175884,4419674⟩,
  ⟨4175672,4419473⟩,
  ⟨4175460,4419272⟩,
  ⟨4175249,4419071⟩,
  ⟨4175037,4418870⟩,
  ⟨4174826,4418669⟩,
  ⟨4174615,4418468⟩,
  ⟨4174403,4418268⟩,
  ⟨4174192,4418067⟩,
  ⟨4173981,4417867⟩,
  ⟨4173770,4417666⟩,
  ⟨4173559,4417466⟩,
  ⟨4173348,4417266⟩,
  ⟨4173138,4417065⟩,
  ⟨4172927,4416865⟩,
  ⟨4172717,4416665⟩,
  ⟨4172506,4416465⟩,
  ⟨4172296,4416266⟩,
  ⟨4172085,4416066⟩,
  ⟨4171875,4415866⟩,
  ⟨4171665,4415667⟩,
  ⟨4171455,4415467⟩,
  ⟨4171245,4415268⟩,
  ⟨4171035,4415068⟩,
  ⟨4170826,4414869⟩,
  ⟨4170616,4414670⟩,
  ⟨4170406,4414471⟩,
  ⟨4170197,4414272⟩
]

theorem screenA165100Block02144_02176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02144 screenA165100Boundary02176 screenA165100Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2144 screenA165100Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02176_02208 : List CellEndpoint := [
  ⟨4169987,4414073⟩,
  ⟨4169778,4413874⟩,
  ⟨4169569,4413675⟩,
  ⟨4169360,4413477⟩,
  ⟨4169151,4413278⟩,
  ⟨4168942,4413080⟩,
  ⟨4168733,4412881⟩,
  ⟨4168524,4412683⟩,
  ⟨4168315,4412485⟩,
  ⟨4168107,4412287⟩,
  ⟨4167898,4412088⟩,
  ⟨4167690,4411890⟩,
  ⟨4167481,4411693⟩,
  ⟨4167273,4411495⟩,
  ⟨4167065,4411297⟩,
  ⟨4166857,4411099⟩,
  ⟨4166648,4410902⟩,
  ⟨4166441,4410704⟩,
  ⟨4166233,4410507⟩,
  ⟨4166025,4410309⟩,
  ⟨4165817,4410112⟩,
  ⟨4165610,4409915⟩,
  ⟨4165402,4409718⟩,
  ⟨4165195,4409521⟩,
  ⟨4164987,4409324⟩,
  ⟨4164780,4409127⟩,
  ⟨4164573,4408930⟩,
  ⟨4164366,4408734⟩,
  ⟨4164159,4408537⟩,
  ⟨4163952,4408341⟩,
  ⟨4163745,4408144⟩,
  ⟨4163538,4407948⟩
]

theorem screenA165100Block02176_02208 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02176 screenA165100Boundary02208 screenA165100Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2176 screenA165100Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02208_02240 : List CellEndpoint := [
  ⟨4163331,4407751⟩,
  ⟨4163125,4407555⟩,
  ⟨4162918,4407359⟩,
  ⟨4162712,4407163⟩,
  ⟨4162506,4406967⟩,
  ⟨4162299,4406771⟩,
  ⟨4162093,4406575⟩,
  ⟨4161887,4406380⟩,
  ⟨4161681,4406184⟩,
  ⟨4161475,4405989⟩,
  ⟨4161269,4405793⟩,
  ⟨4161064,4405598⟩,
  ⟨4160858,4405402⟩,
  ⟨4160652,4405207⟩,
  ⟨4160447,4405012⟩,
  ⟨4160241,4404817⟩,
  ⟨4160036,4404622⟩,
  ⟨4159831,4404427⟩,
  ⟨4159626,4404232⟩,
  ⟨4159420,4404037⟩,
  ⟨4159215,4403843⟩,
  ⟨4159011,4403648⟩,
  ⟨4158806,4403454⟩,
  ⟨4158601,4403259⟩,
  ⟨4158396,4403065⟩,
  ⟨4158192,4402870⟩,
  ⟨4157987,4402676⟩,
  ⟨4157783,4402482⟩,
  ⟨4157578,4402288⟩,
  ⟨4157374,4402094⟩,
  ⟨4157170,4401900⟩,
  ⟨4156966,4401706⟩
]

theorem screenA165100Block02208_02240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02208 screenA165100Boundary02240 screenA165100Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2208 screenA165100Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02240_02272 : List CellEndpoint := [
  ⟨4156762,4401513⟩,
  ⟨4156558,4401319⟩,
  ⟨4156354,4401125⟩,
  ⟨4156150,4400932⟩,
  ⟨4155947,4400739⟩,
  ⟨4155743,4400545⟩,
  ⟨4155539,4400352⟩,
  ⟨4155336,4400159⟩,
  ⟨4155133,4399966⟩,
  ⟨4154929,4399773⟩,
  ⟨4154726,4399580⟩,
  ⟨4154523,4399387⟩,
  ⟨4154320,4399194⟩,
  ⟨4154117,4399001⟩,
  ⟨4153914,4398809⟩,
  ⟨4153711,4398616⟩,
  ⟨4153509,4398424⟩,
  ⟨4153306,4398231⟩,
  ⟨4153103,4398039⟩,
  ⟨4152901,4397847⟩,
  ⟨4152699,4397655⟩,
  ⟨4152496,4397462⟩,
  ⟨4152294,4397270⟩,
  ⟨4152092,4397078⟩,
  ⟨4151890,4396887⟩,
  ⟨4151688,4396695⟩,
  ⟨4151486,4396503⟩,
  ⟨4151284,4396312⟩,
  ⟨4151082,4396120⟩,
  ⟨4150881,4395928⟩,
  ⟨4150679,4395737⟩,
  ⟨4150478,4395546⟩
]

theorem screenA165100Block02240_02272 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02240 screenA165100Boundary02272 screenA165100Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2240 screenA165100Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02272_02304 : List CellEndpoint := [
  ⟨4150276,4395355⟩,
  ⟨4150075,4395163⟩,
  ⟨4149873,4394972⟩,
  ⟨4149672,4394781⟩,
  ⟨4149471,4394590⟩,
  ⟨4149270,4394399⟩,
  ⟨4149069,4394209⟩,
  ⟨4148868,4394018⟩,
  ⟨4148667,4393827⟩,
  ⟨4148467,4393637⟩,
  ⟨4148266,4393446⟩,
  ⟨4148066,4393256⟩,
  ⟨4147865,4393066⟩,
  ⟨4147665,4392875⟩,
  ⟨4147464,4392685⟩,
  ⟨4147264,4392495⟩,
  ⟨4147064,4392305⟩,
  ⟨4146864,4392115⟩,
  ⟨4146664,4391925⟩,
  ⟨4146464,4391735⟩,
  ⟨4146264,4391546⟩,
  ⟨4146064,4391356⟩,
  ⟨4145865,4391166⟩,
  ⟨4145665,4390977⟩,
  ⟨4145465,4390787⟩,
  ⟨4145266,4390598⟩,
  ⟨4145067,4390409⟩,
  ⟨4144867,4390220⟩,
  ⟨4144668,4390030⟩,
  ⟨4144469,4389841⟩,
  ⟨4144270,4389652⟩,
  ⟨4144071,4389464⟩
]

theorem screenA165100Block02272_02304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02272 screenA165100Boundary02304 screenA165100Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2272 screenA165100Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02304_02336 : List CellEndpoint := [
  ⟨4143872,4389275⟩,
  ⟨4143673,4389086⟩,
  ⟨4143474,4388897⟩,
  ⟨4143276,4388709⟩,
  ⟨4143077,4388520⟩,
  ⟨4142879,4388332⟩,
  ⟨4142680,4388143⟩,
  ⟨4142482,4387955⟩,
  ⟨4142283,4387767⟩,
  ⟨4142085,4387579⟩,
  ⟨4141887,4387391⟩,
  ⟨4141689,4387203⟩,
  ⟨4141491,4387015⟩,
  ⟨4141293,4386827⟩,
  ⟨4141095,4386639⟩,
  ⟨4140898,4386451⟩,
  ⟨4140700,4386264⟩,
  ⟨4140502,4386076⟩,
  ⟨4140305,4385889⟩,
  ⟨4140107,4385701⟩,
  ⟨4139910,4385514⟩,
  ⟨4139713,4385326⟩,
  ⟨4139515,4385139⟩,
  ⟨4139318,4384952⟩,
  ⟨4139121,4384765⟩,
  ⟨4138924,4384578⟩,
  ⟨4138727,4384391⟩,
  ⟨4138530,4384204⟩,
  ⟨4138334,4384018⟩,
  ⟨4138137,4383831⟩,
  ⟨4137940,4383644⟩,
  ⟨4137744,4383458⟩
]

theorem screenA165100Block02304_02336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02304 screenA165100Boundary02336 screenA165100Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2304 screenA165100Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02336_02368 : List CellEndpoint := [
  ⟨4137547,4383271⟩,
  ⟨4137351,4383085⟩,
  ⟨4137155,4382899⟩,
  ⟨4136958,4382712⟩,
  ⟨4136762,4382526⟩,
  ⟨4136566,4382340⟩,
  ⟨4136370,4382154⟩,
  ⟨4136174,4381968⟩,
  ⟨4135978,4381782⟩,
  ⟨4135783,4381596⟩,
  ⟨4135587,4381410⟩,
  ⟨4135391,4381225⟩,
  ⟨4135196,4381039⟩,
  ⟨4135000,4380854⟩,
  ⟨4134805,4380668⟩,
  ⟨4134609,4380483⟩,
  ⟨4134414,4380297⟩,
  ⟨4134219,4380112⟩,
  ⟨4134024,4379927⟩,
  ⟨4133829,4379742⟩,
  ⟨4133634,4379557⟩,
  ⟨4133439,4379372⟩,
  ⟨4133244,4379187⟩,
  ⟨4133050,4379002⟩,
  ⟨4132855,4378817⟩,
  ⟨4132660,4378633⟩,
  ⟨4132466,4378448⟩,
  ⟨4132271,4378264⟩,
  ⟨4132077,4378079⟩,
  ⟨4131883,4377895⟩,
  ⟨4131688,4377710⟩,
  ⟨4131494,4377526⟩
]

theorem screenA165100Block02336_02368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02336 screenA165100Boundary02368 screenA165100Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2336 screenA165100Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02368_02400 : List CellEndpoint := [
  ⟨4131300,4377342⟩,
  ⟨4131106,4377158⟩,
  ⟨4130912,4376974⟩,
  ⟨4130718,4376790⟩,
  ⟨4130525,4376606⟩,
  ⟨4130331,4376422⟩,
  ⟨4130137,4376238⟩,
  ⟨4129944,4376055⟩,
  ⟨4129750,4375871⟩,
  ⟨4129557,4375688⟩,
  ⟨4129363,4375504⟩,
  ⟨4129170,4375321⟩,
  ⟨4128977,4375137⟩,
  ⟨4128784,4374954⟩,
  ⟨4128591,4374771⟩,
  ⟨4128398,4374588⟩,
  ⟨4128205,4374405⟩,
  ⟨4128012,4374222⟩,
  ⟨4127819,4374039⟩,
  ⟨4127627,4373856⟩,
  ⟨4127434,4373673⟩,
  ⟨4127242,4373490⟩,
  ⟨4127049,4373308⟩,
  ⟨4126857,4373125⟩,
  ⟨4126664,4372943⟩,
  ⟨4126472,4372760⟩,
  ⟨4126280,4372578⟩,
  ⟨4126088,4372396⟩,
  ⟨4125896,4372213⟩,
  ⟨4125704,4372031⟩,
  ⟨4125512,4371849⟩,
  ⟨4125320,4371667⟩
]

theorem screenA165100Block02368_02400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02368 screenA165100Boundary02400 screenA165100Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2368 screenA165100Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02400_02432 : List CellEndpoint := [
  ⟨4125128,4371485⟩,
  ⟨4124937,4371303⟩,
  ⟨4124745,4371122⟩,
  ⟨4124554,4370940⟩,
  ⟨4124362,4370758⟩,
  ⟨4124171,4370576⟩,
  ⟨4123979,4370395⟩,
  ⟨4123788,4370213⟩,
  ⟨4123597,4370032⟩,
  ⟨4123406,4369851⟩,
  ⟨4123215,4369669⟩,
  ⟨4123024,4369488⟩,
  ⟨4122833,4369307⟩,
  ⟨4122642,4369126⟩,
  ⟨4122451,4368945⟩,
  ⟨4122261,4368764⟩,
  ⟨4122070,4368583⟩,
  ⟨4121880,4368403⟩,
  ⟨4121689,4368222⟩,
  ⟨4121499,4368041⟩,
  ⟨4121308,4367861⟩,
  ⟨4121118,4367680⟩,
  ⟨4120928,4367500⟩,
  ⟨4120738,4367319⟩,
  ⟨4120548,4367139⟩,
  ⟨4120358,4366959⟩,
  ⟨4120168,4366779⟩,
  ⟨4119978,4366598⟩,
  ⟨4119788,4366418⟩,
  ⟨4119599,4366238⟩,
  ⟨4119409,4366059⟩,
  ⟨4119220,4365879⟩
]

theorem screenA165100Block02400_02432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02400 screenA165100Boundary02432 screenA165100Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2400 screenA165100Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02432_02464 : List CellEndpoint := [
  ⟨4119030,4365699⟩,
  ⟨4118841,4365519⟩,
  ⟨4118651,4365340⟩,
  ⟨4118462,4365160⟩,
  ⟨4118273,4364980⟩,
  ⟨4118084,4364801⟩,
  ⟨4117895,4364622⟩,
  ⟨4117706,4364442⟩,
  ⟨4117517,4364263⟩,
  ⟨4117328,4364084⟩,
  ⟨4117139,4363905⟩,
  ⟨4116950,4363726⟩,
  ⟨4116762,4363547⟩,
  ⟨4116573,4363368⟩,
  ⟨4116385,4363189⟩,
  ⟨4116196,4363010⟩,
  ⟨4116008,4362832⟩,
  ⟨4115820,4362653⟩,
  ⟨4115631,4362474⟩,
  ⟨4115443,4362296⟩,
  ⟨4115255,4362117⟩,
  ⟨4115067,4361939⟩,
  ⟨4114879,4361761⟩,
  ⟨4114691,4361583⟩,
  ⟨4114503,4361404⟩,
  ⟨4114316,4361226⟩,
  ⟨4114128,4361048⟩,
  ⟨4113940,4360870⟩,
  ⟨4113753,4360692⟩,
  ⟨4113565,4360514⟩,
  ⟨4113378,4360337⟩,
  ⟨4113191,4360159⟩
]

theorem screenA165100Block02432_02464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02432 screenA165100Boundary02464 screenA165100Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2432 screenA165100Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02464_02496 : List CellEndpoint := [
  ⟨4113003,4359981⟩,
  ⟨4112816,4359804⟩,
  ⟨4112629,4359626⟩,
  ⟨4112442,4359449⟩,
  ⟨4112255,4359271⟩,
  ⟨4112068,4359094⟩,
  ⟨4111881,4358917⟩,
  ⟨4111694,4358740⟩,
  ⟨4111508,4358563⟩,
  ⟨4111321,4358385⟩,
  ⟨4111135,4358208⟩,
  ⟨4110948,4358032⟩,
  ⟨4110762,4357855⟩,
  ⟨4110575,4357678⟩,
  ⟨4110389,4357501⟩,
  ⟨4110203,4357324⟩,
  ⟨4110016,4357148⟩,
  ⟨4109830,4356971⟩,
  ⟨4109644,4356795⟩,
  ⟨4109458,4356618⟩,
  ⟨4109272,4356442⟩,
  ⟨4109087,4356266⟩,
  ⟨4108901,4356090⟩,
  ⟨4108715,4355913⟩,
  ⟨4108529,4355737⟩,
  ⟨4108344,4355561⟩,
  ⟨4108158,4355385⟩,
  ⟨4107973,4355209⟩,
  ⟨4107787,4355034⟩,
  ⟨4107602,4354858⟩,
  ⟨4107417,4354682⟩,
  ⟨4107232,4354506⟩
]

theorem screenA165100Block02464_02496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02464 screenA165100Boundary02496 screenA165100Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2464 screenA165100Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02496_02528 : List CellEndpoint := [
  ⟨4107047,4354331⟩,
  ⟨4106862,4354155⟩,
  ⟨4106677,4353980⟩,
  ⟨4106492,4353804⟩,
  ⟨4106307,4353629⟩,
  ⟨4106122,4353454⟩,
  ⟨4105937,4353279⟩,
  ⟨4105753,4353104⟩,
  ⟨4105568,4352928⟩,
  ⟨4105384,4352753⟩,
  ⟨4105199,4352579⟩,
  ⟨4105015,4352404⟩,
  ⟨4104831,4352229⟩,
  ⟨4104646,4352054⟩,
  ⟨4104462,4351879⟩,
  ⟨4104278,4351705⟩,
  ⟨4104094,4351530⟩,
  ⟨4103910,4351356⟩,
  ⟨4103726,4351181⟩,
  ⟨4103542,4351007⟩,
  ⟨4103358,4350833⟩,
  ⟨4103175,4350658⟩,
  ⟨4102991,4350484⟩,
  ⟨4102807,4350310⟩,
  ⟨4102624,4350136⟩,
  ⟨4102440,4349962⟩,
  ⟨4102257,4349788⟩,
  ⟨4102074,4349614⟩,
  ⟨4101890,4349440⟩,
  ⟨4101707,4349267⟩,
  ⟨4101524,4349093⟩,
  ⟨4101341,4348919⟩
]

theorem screenA165100Block02496_02528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02496 screenA165100Boundary02528 screenA165100Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2496 screenA165100Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02528_02560 : List CellEndpoint := [
  ⟨4101158,4348746⟩,
  ⟨4100975,4348572⟩,
  ⟨4100792,4348399⟩,
  ⟨4100609,4348225⟩,
  ⟨4100427,4348052⟩,
  ⟨4100244,4347879⟩,
  ⟨4100061,4347706⟩,
  ⟨4099879,4347533⟩,
  ⟨4099696,4347359⟩,
  ⟨4099514,4347186⟩,
  ⟨4099332,4347014⟩,
  ⟨4099149,4346841⟩,
  ⟨4098967,4346668⟩,
  ⟨4098785,4346495⟩,
  ⟨4098603,4346322⟩,
  ⟨4098421,4346150⟩,
  ⟨4098239,4345977⟩,
  ⟨4098057,4345805⟩,
  ⟨4097875,4345632⟩,
  ⟨4097693,4345460⟩,
  ⟨4097511,4345288⟩,
  ⟨4097330,4345115⟩,
  ⟨4097148,4344943⟩,
  ⟨4096967,4344771⟩,
  ⟨4096785,4344599⟩,
  ⟨4096604,4344427⟩,
  ⟨4096423,4344255⟩,
  ⟨4096241,4344083⟩,
  ⟨4096060,4343911⟩,
  ⟨4095879,4343739⟩,
  ⟨4095698,4343568⟩,
  ⟨4095517,4343396⟩
]

theorem screenA165100Block02528_02560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02528 screenA165100Boundary02560 screenA165100Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2528 screenA165100Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02048_02112 : List CellEndpoint := screenA165100Rows02048_02080++screenA165100Rows02080_02112
theorem screenA165100Block02048_02112 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary02112 screenA165100Rows02048_02112 :=
  screenA165100Block02048_02080.append screenA165100Block02080_02112

def screenA165100Rows02112_02176 : List CellEndpoint := screenA165100Rows02112_02144++screenA165100Rows02144_02176
theorem screenA165100Block02112_02176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02112 screenA165100Boundary02176 screenA165100Rows02112_02176 :=
  screenA165100Block02112_02144.append screenA165100Block02144_02176

def screenA165100Rows02048_02176 : List CellEndpoint := screenA165100Rows02048_02112++screenA165100Rows02112_02176
theorem screenA165100Block02048_02176 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary02176 screenA165100Rows02048_02176 :=
  screenA165100Block02048_02112.append screenA165100Block02112_02176

def screenA165100Rows02176_02240 : List CellEndpoint := screenA165100Rows02176_02208++screenA165100Rows02208_02240
theorem screenA165100Block02176_02240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02176 screenA165100Boundary02240 screenA165100Rows02176_02240 :=
  screenA165100Block02176_02208.append screenA165100Block02208_02240

def screenA165100Rows02240_02304 : List CellEndpoint := screenA165100Rows02240_02272++screenA165100Rows02272_02304
theorem screenA165100Block02240_02304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02240 screenA165100Boundary02304 screenA165100Rows02240_02304 :=
  screenA165100Block02240_02272.append screenA165100Block02272_02304

def screenA165100Rows02176_02304 : List CellEndpoint := screenA165100Rows02176_02240++screenA165100Rows02240_02304
theorem screenA165100Block02176_02304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02176 screenA165100Boundary02304 screenA165100Rows02176_02304 :=
  screenA165100Block02176_02240.append screenA165100Block02240_02304

def screenA165100Rows02048_02304 : List CellEndpoint := screenA165100Rows02048_02176++screenA165100Rows02176_02304
theorem screenA165100Block02048_02304 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary02304 screenA165100Rows02048_02304 :=
  screenA165100Block02048_02176.append screenA165100Block02176_02304

def screenA165100Rows02304_02368 : List CellEndpoint := screenA165100Rows02304_02336++screenA165100Rows02336_02368
theorem screenA165100Block02304_02368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02304 screenA165100Boundary02368 screenA165100Rows02304_02368 :=
  screenA165100Block02304_02336.append screenA165100Block02336_02368

def screenA165100Rows02368_02432 : List CellEndpoint := screenA165100Rows02368_02400++screenA165100Rows02400_02432
theorem screenA165100Block02368_02432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02368 screenA165100Boundary02432 screenA165100Rows02368_02432 :=
  screenA165100Block02368_02400.append screenA165100Block02400_02432

def screenA165100Rows02304_02432 : List CellEndpoint := screenA165100Rows02304_02368++screenA165100Rows02368_02432
theorem screenA165100Block02304_02432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02304 screenA165100Boundary02432 screenA165100Rows02304_02432 :=
  screenA165100Block02304_02368.append screenA165100Block02368_02432

def screenA165100Rows02432_02496 : List CellEndpoint := screenA165100Rows02432_02464++screenA165100Rows02464_02496
theorem screenA165100Block02432_02496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02432 screenA165100Boundary02496 screenA165100Rows02432_02496 :=
  screenA165100Block02432_02464.append screenA165100Block02464_02496

def screenA165100Rows02496_02560 : List CellEndpoint := screenA165100Rows02496_02528++screenA165100Rows02528_02560
theorem screenA165100Block02496_02560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02496 screenA165100Boundary02560 screenA165100Rows02496_02560 :=
  screenA165100Block02496_02528.append screenA165100Block02528_02560

def screenA165100Rows02432_02560 : List CellEndpoint := screenA165100Rows02432_02496++screenA165100Rows02496_02560
theorem screenA165100Block02432_02560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02432 screenA165100Boundary02560 screenA165100Rows02432_02560 :=
  screenA165100Block02432_02496.append screenA165100Block02496_02560

def screenA165100Rows02304_02560 : List CellEndpoint := screenA165100Rows02304_02432++screenA165100Rows02432_02560
theorem screenA165100Block02304_02560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02304 screenA165100Boundary02560 screenA165100Rows02304_02560 :=
  screenA165100Block02304_02432.append screenA165100Block02432_02560

def screenA165100Rows02048_02560 : List CellEndpoint := screenA165100Rows02048_02304++screenA165100Rows02304_02560
theorem screenA165100Block02048_02560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary02560 screenA165100Rows02048_02560 :=
  screenA165100Block02048_02304.append screenA165100Block02304_02560

end V8.RealModel.ScreenGrid
