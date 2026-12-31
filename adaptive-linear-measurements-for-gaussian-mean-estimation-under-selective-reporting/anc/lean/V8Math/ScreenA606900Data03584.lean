import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows03584_03616 : List CellEndpoint := [
  ⟨4254598,4494394⟩,
  ⟨4254473,4494276⟩,
  ⟨4254348,4494157⟩,
  ⟨4254223,4494038⟩,
  ⟨4254098,4493920⟩,
  ⟨4253974,4493801⟩,
  ⟨4253849,4493682⟩,
  ⟨4253724,4493564⟩,
  ⟨4253600,4493445⟩,
  ⟨4253475,4493327⟩,
  ⟨4253351,4493208⟩,
  ⟨4253226,4493090⟩,
  ⟨4253102,4492971⟩,
  ⟨4252977,4492853⟩,
  ⟨4252853,4492735⟩,
  ⟨4252729,4492616⟩,
  ⟨4252604,4492498⟩,
  ⟨4252480,4492380⟩,
  ⟨4252356,4492262⟩,
  ⟨4252231,4492143⟩,
  ⟨4252107,4492025⟩,
  ⟨4251983,4491907⟩,
  ⟨4251859,4491789⟩,
  ⟨4251735,4491671⟩,
  ⟨4251611,4491553⟩,
  ⟨4251486,4491435⟩,
  ⟨4251362,4491317⟩,
  ⟨4251238,4491199⟩,
  ⟨4251114,4491081⟩,
  ⟨4250990,4490963⟩,
  ⟨4250867,4490845⟩,
  ⟨4250743,4490727⟩
]

theorem screenA606900Block03584_03616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03584 screenA606900Boundary03616 screenA606900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3584 screenA606900Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03616_03648 : List CellEndpoint := [
  ⟨4250619,4490610⟩,
  ⟨4250495,4490492⟩,
  ⟨4250371,4490374⟩,
  ⟨4250247,4490256⟩,
  ⟨4250124,4490139⟩,
  ⟨4250000,4490021⟩,
  ⟨4249876,4489903⟩,
  ⟨4249753,4489786⟩,
  ⟨4249629,4489668⟩,
  ⟨4249506,4489551⟩,
  ⟨4249382,4489433⟩,
  ⟨4249258,4489316⟩,
  ⟨4249135,4489198⟩,
  ⟨4249012,4489081⟩,
  ⟨4248888,4488963⟩,
  ⟨4248765,4488846⟩,
  ⟨4248641,4488729⟩,
  ⟨4248518,4488611⟩,
  ⟨4248395,4488494⟩,
  ⟨4248271,4488377⟩,
  ⟨4248148,4488260⟩,
  ⟨4248025,4488142⟩,
  ⟨4247902,4488025⟩,
  ⟨4247779,4487908⟩,
  ⟨4247656,4487791⟩,
  ⟨4247533,4487674⟩,
  ⟨4247409,4487557⟩,
  ⟨4247286,4487440⟩,
  ⟨4247163,4487323⟩,
  ⟨4247040,4487206⟩,
  ⟨4246918,4487089⟩,
  ⟨4246795,4486972⟩
]

theorem screenA606900Block03616_03648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03616 screenA606900Boundary03648 screenA606900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3616 screenA606900Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03648_03680 : List CellEndpoint := [
  ⟨4246672,4486855⟩,
  ⟨4246549,4486738⟩,
  ⟨4246426,4486621⟩,
  ⟨4246303,4486505⟩,
  ⟨4246181,4486388⟩,
  ⟨4246058,4486271⟩,
  ⟨4245935,4486155⟩,
  ⟨4245813,4486038⟩,
  ⟨4245690,4485921⟩,
  ⟨4245567,4485805⟩,
  ⟨4245445,4485688⟩,
  ⟨4245322,4485572⟩,
  ⟨4245200,4485455⟩,
  ⟨4245077,4485339⟩,
  ⟨4244955,4485222⟩,
  ⟨4244832,4485106⟩,
  ⟨4244710,4484989⟩,
  ⟨4244588,4484873⟩,
  ⟨4244465,4484756⟩,
  ⟨4244343,4484640⟩,
  ⟨4244221,4484524⟩,
  ⟨4244098,4484408⟩,
  ⟨4243976,4484291⟩,
  ⟨4243854,4484175⟩,
  ⟨4243732,4484059⟩,
  ⟨4243610,4483943⟩,
  ⟨4243488,4483827⟩,
  ⟨4243366,4483711⟩,
  ⟨4243244,4483595⟩,
  ⟨4243122,4483479⟩,
  ⟨4243000,4483363⟩,
  ⟨4242878,4483247⟩
]

theorem screenA606900Block03648_03680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03648 screenA606900Boundary03680 screenA606900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3648 screenA606900Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03680_03712 : List CellEndpoint := [
  ⟨4242756,4483131⟩,
  ⟨4242634,4483015⟩,
  ⟨4242512,4482899⟩,
  ⟨4242390,4482783⟩,
  ⟨4242269,4482667⟩,
  ⟨4242147,4482551⟩,
  ⟨4242025,4482436⟩,
  ⟨4241903,4482320⟩,
  ⟨4241782,4482204⟩,
  ⟨4241660,4482089⟩,
  ⟨4241538,4481973⟩,
  ⟨4241417,4481857⟩,
  ⟨4241295,4481742⟩,
  ⟨4241174,4481626⟩,
  ⟨4241052,4481511⟩,
  ⟨4240931,4481395⟩,
  ⟨4240809,4481280⟩,
  ⟨4240688,4481164⟩,
  ⟨4240567,4481049⟩,
  ⟨4240445,4480933⟩,
  ⟨4240324,4480818⟩,
  ⟨4240203,4480703⟩,
  ⟨4240081,4480587⟩,
  ⟨4239960,4480472⟩,
  ⟨4239839,4480357⟩,
  ⟨4239718,4480241⟩,
  ⟨4239597,4480126⟩,
  ⟨4239476,4480011⟩,
  ⟨4239355,4479896⟩,
  ⟨4239234,4479781⟩,
  ⟨4239113,4479666⟩,
  ⟨4238992,4479551⟩
]

theorem screenA606900Block03680_03712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03680 screenA606900Boundary03712 screenA606900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3680 screenA606900Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03712_03744 : List CellEndpoint := [
  ⟨4238871,4479436⟩,
  ⟨4238750,4479321⟩,
  ⟨4238629,4479206⟩,
  ⟨4238508,4479091⟩,
  ⟨4238387,4478976⟩,
  ⟨4238266,4478861⟩,
  ⟨4238145,4478746⟩,
  ⟨4238025,4478631⟩,
  ⟨4237904,4478516⟩,
  ⟨4237783,4478402⟩,
  ⟨4237663,4478287⟩,
  ⟨4237542,4478172⟩,
  ⟨4237421,4478058⟩,
  ⟨4237301,4477943⟩,
  ⟨4237180,4477828⟩,
  ⟨4237060,4477714⟩,
  ⟨4236939,4477599⟩,
  ⟨4236819,4477484⟩,
  ⟨4236698,4477370⟩,
  ⟨4236578,4477255⟩,
  ⟨4236458,4477141⟩,
  ⟨4236337,4477027⟩,
  ⟨4236217,4476912⟩,
  ⟨4236097,4476798⟩,
  ⟨4235976,4476683⟩,
  ⟨4235856,4476569⟩,
  ⟨4235736,4476455⟩,
  ⟨4235616,4476341⟩,
  ⟨4235496,4476226⟩,
  ⟨4235376,4476112⟩,
  ⟨4235256,4475998⟩,
  ⟨4235136,4475884⟩
]

theorem screenA606900Block03712_03744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03712 screenA606900Boundary03744 screenA606900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3712 screenA606900Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03744_03776 : List CellEndpoint := [
  ⟨4235015,4475770⟩,
  ⟨4234895,4475655⟩,
  ⟨4234776,4475541⟩,
  ⟨4234656,4475427⟩,
  ⟨4234536,4475313⟩,
  ⟨4234416,4475199⟩,
  ⟨4234296,4475085⟩,
  ⟨4234176,4474971⟩,
  ⟨4234056,4474858⟩,
  ⟨4233937,4474744⟩,
  ⟨4233817,4474630⟩,
  ⟨4233697,4474516⟩,
  ⟨4233577,4474402⟩,
  ⟨4233458,4474288⟩,
  ⟨4233338,4474175⟩,
  ⟨4233219,4474061⟩,
  ⟨4233099,4473947⟩,
  ⟨4232980,4473834⟩,
  ⟨4232860,4473720⟩,
  ⟨4232741,4473606⟩,
  ⟨4232621,4473493⟩,
  ⟨4232502,4473379⟩,
  ⟨4232382,4473266⟩,
  ⟨4232263,4473152⟩,
  ⟨4232144,4473039⟩,
  ⟨4232024,4472925⟩,
  ⟨4231905,4472812⟩,
  ⟨4231786,4472698⟩,
  ⟨4231667,4472585⟩,
  ⟨4231547,4472472⟩,
  ⟨4231428,4472358⟩,
  ⟨4231309,4472245⟩
]

theorem screenA606900Block03744_03776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03744 screenA606900Boundary03776 screenA606900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3744 screenA606900Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03776_03808 : List CellEndpoint := [
  ⟨4231190,4472132⟩,
  ⟨4231071,4472019⟩,
  ⟨4230952,4471906⟩,
  ⟨4230833,4471792⟩,
  ⟨4230714,4471679⟩,
  ⟨4230595,4471566⟩,
  ⟨4230476,4471453⟩,
  ⟨4230357,4471340⟩,
  ⟨4230238,4471227⟩,
  ⟨4230119,4471114⟩,
  ⟨4230001,4471001⟩,
  ⟨4229882,4470888⟩,
  ⟨4229763,4470775⟩,
  ⟨4229644,4470662⟩,
  ⟨4229526,4470549⟩,
  ⟨4229407,4470437⟩,
  ⟨4229288,4470324⟩,
  ⟨4229170,4470211⟩,
  ⟨4229051,4470098⟩,
  ⟨4228932,4469985⟩,
  ⟨4228814,4469873⟩,
  ⟨4228695,4469760⟩,
  ⟨4228577,4469647⟩,
  ⟨4228458,4469535⟩,
  ⟨4228340,4469422⟩,
  ⟨4228222,4469310⟩,
  ⟨4228103,4469197⟩,
  ⟨4227985,4469085⟩,
  ⟨4227867,4468972⟩,
  ⟨4227748,4468860⟩,
  ⟨4227630,4468747⟩,
  ⟨4227512,4468635⟩
]

theorem screenA606900Block03776_03808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03776 screenA606900Boundary03808 screenA606900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3776 screenA606900Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03808_03840 : List CellEndpoint := [
  ⟨4227394,4468522⟩,
  ⟨4227275,4468410⟩,
  ⟨4227157,4468298⟩,
  ⟨4227039,4468185⟩,
  ⟨4226921,4468073⟩,
  ⟨4226803,4467961⟩,
  ⟨4226685,4467849⟩,
  ⟨4226567,4467736⟩,
  ⟨4226449,4467624⟩,
  ⟨4226331,4467512⟩,
  ⟨4226213,4467400⟩,
  ⟨4226095,4467288⟩,
  ⟨4225977,4467176⟩,
  ⟨4225860,4467064⟩,
  ⟨4225742,4466952⟩,
  ⟨4225624,4466840⟩,
  ⟨4225506,4466728⟩,
  ⟨4225389,4466616⟩,
  ⟨4225271,4466504⟩,
  ⟨4225153,4466392⟩,
  ⟨4225036,4466280⟩,
  ⟨4224918,4466169⟩,
  ⟨4224800,4466057⟩,
  ⟨4224683,4465945⟩,
  ⟨4224565,4465833⟩,
  ⟨4224448,4465722⟩,
  ⟨4224330,4465610⟩,
  ⟨4224213,4465498⟩,
  ⟨4224095,4465387⟩,
  ⟨4223978,4465275⟩,
  ⟨4223861,4465163⟩,
  ⟨4223743,4465052⟩
]

theorem screenA606900Block03808_03840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03808 screenA606900Boundary03840 screenA606900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3808 screenA606900Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03840_03872 : List CellEndpoint := [
  ⟨4223626,4464940⟩,
  ⟨4223509,4464829⟩,
  ⟨4223391,4464717⟩,
  ⟨4223274,4464606⟩,
  ⟨4223157,4464495⟩,
  ⟨4223040,4464383⟩,
  ⟨4222923,4464272⟩,
  ⟨4222806,4464160⟩,
  ⟨4222689,4464049⟩,
  ⟨4222571,4463938⟩,
  ⟨4222454,4463827⟩,
  ⟨4222337,4463715⟩,
  ⟨4222220,4463604⟩,
  ⟨4222104,4463493⟩,
  ⟨4221987,4463382⟩,
  ⟨4221870,4463271⟩,
  ⟨4221753,4463160⟩,
  ⟨4221636,4463048⟩,
  ⟨4221519,4462937⟩,
  ⟨4221402,4462826⟩,
  ⟨4221286,4462715⟩,
  ⟨4221169,4462604⟩,
  ⟨4221052,4462493⟩,
  ⟨4220936,4462383⟩,
  ⟨4220819,4462272⟩,
  ⟨4220702,4462161⟩,
  ⟨4220586,4462050⟩,
  ⟨4220469,4461939⟩,
  ⟨4220353,4461828⟩,
  ⟨4220236,4461718⟩,
  ⟨4220120,4461607⟩,
  ⟨4220003,4461496⟩
]

theorem screenA606900Block03840_03872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03840 screenA606900Boundary03872 screenA606900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3840 screenA606900Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03872_03904 : List CellEndpoint := [
  ⟨4219887,4461385⟩,
  ⟨4219770,4461275⟩,
  ⟨4219654,4461164⟩,
  ⟨4219537,4461054⟩,
  ⟨4219421,4460943⟩,
  ⟨4219305,4460832⟩,
  ⟨4219189,4460722⟩,
  ⟨4219072,4460611⟩,
  ⟨4218956,4460501⟩,
  ⟨4218840,4460390⟩,
  ⟨4218724,4460280⟩,
  ⟨4218608,4460170⟩,
  ⟨4218492,4460059⟩,
  ⟨4218375,4459949⟩,
  ⟨4218259,4459839⟩,
  ⟨4218143,4459728⟩,
  ⟨4218027,4459618⟩,
  ⟨4217911,4459508⟩,
  ⟨4217795,4459398⟩,
  ⟨4217680,4459287⟩,
  ⟨4217564,4459177⟩,
  ⟨4217448,4459067⟩,
  ⟨4217332,4458957⟩,
  ⟨4217216,4458847⟩,
  ⟨4217100,4458737⟩,
  ⟨4216985,4458627⟩,
  ⟨4216869,4458517⟩,
  ⟨4216753,4458407⟩,
  ⟨4216637,4458297⟩,
  ⟨4216522,4458187⟩,
  ⟨4216406,4458077⟩,
  ⟨4216291,4457967⟩
]

theorem screenA606900Block03872_03904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03872 screenA606900Boundary03904 screenA606900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3872 screenA606900Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03904_03936 : List CellEndpoint := [
  ⟨4216175,4457857⟩,
  ⟨4216059,4457747⟩,
  ⟨4215944,4457638⟩,
  ⟨4215828,4457528⟩,
  ⟨4215713,4457418⟩,
  ⟨4215598,4457308⟩,
  ⟨4215482,4457199⟩,
  ⟨4215367,4457089⟩,
  ⟨4215251,4456979⟩,
  ⟨4215136,4456870⟩,
  ⟨4215021,4456760⟩,
  ⟨4214905,4456650⟩,
  ⟨4214790,4456541⟩,
  ⟨4214675,4456431⟩,
  ⟨4214560,4456322⟩,
  ⟨4214445,4456212⟩,
  ⟨4214329,4456103⟩,
  ⟨4214214,4455994⟩,
  ⟨4214099,4455884⟩,
  ⟨4213984,4455775⟩,
  ⟨4213869,4455665⟩,
  ⟨4213754,4455556⟩,
  ⟨4213639,4455447⟩,
  ⟨4213524,4455338⟩,
  ⟨4213409,4455228⟩,
  ⟨4213294,4455119⟩,
  ⟨4213179,4455010⟩,
  ⟨4213065,4454901⟩,
  ⟨4212950,4454792⟩,
  ⟨4212835,4454682⟩,
  ⟨4212720,4454573⟩,
  ⟨4212605,4454464⟩
]

theorem screenA606900Block03904_03936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03904 screenA606900Boundary03936 screenA606900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3904 screenA606900Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03936_03968 : List CellEndpoint := [
  ⟨4212491,4454355⟩,
  ⟨4212376,4454246⟩,
  ⟨4212261,4454137⟩,
  ⟨4212147,4454028⟩,
  ⟨4212032,4453919⟩,
  ⟨4211918,4453810⟩,
  ⟨4211803,4453702⟩,
  ⟨4211688,4453593⟩,
  ⟨4211574,4453484⟩,
  ⟨4211459,4453375⟩,
  ⟨4211345,4453266⟩,
  ⟨4211231,4453157⟩,
  ⟨4211116,4453049⟩,
  ⟨4211002,4452940⟩,
  ⟨4210887,4452831⟩,
  ⟨4210773,4452723⟩,
  ⟨4210659,4452614⟩,
  ⟨4210544,4452505⟩,
  ⟨4210430,4452397⟩,
  ⟨4210316,4452288⟩,
  ⟨4210202,4452180⟩,
  ⟨4210088,4452071⟩,
  ⟨4209973,4451963⟩,
  ⟨4209859,4451854⟩,
  ⟨4209745,4451746⟩,
  ⟨4209631,4451637⟩,
  ⟨4209517,4451529⟩,
  ⟨4209403,4451421⟩,
  ⟨4209289,4451312⟩,
  ⟨4209175,4451204⟩,
  ⟨4209061,4451096⟩,
  ⟨4208947,4450987⟩
]

theorem screenA606900Block03936_03968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03936 screenA606900Boundary03968 screenA606900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3936 screenA606900Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03968_04000 : List CellEndpoint := [
  ⟨4208833,4450879⟩,
  ⟨4208720,4450771⟩,
  ⟨4208606,4450663⟩,
  ⟨4208492,4450555⟩,
  ⟨4208378,4450446⟩,
  ⟨4208264,4450338⟩,
  ⟨4208151,4450230⟩,
  ⟨4208037,4450122⟩,
  ⟨4207923,4450014⟩,
  ⟨4207810,4449906⟩,
  ⟨4207696,4449798⟩,
  ⟨4207582,4449690⟩,
  ⟨4207469,4449582⟩,
  ⟨4207355,4449474⟩,
  ⟨4207242,4449366⟩,
  ⟨4207128,4449259⟩,
  ⟨4207015,4449151⟩,
  ⟨4206901,4449043⟩,
  ⟨4206788,4448935⟩,
  ⟨4206674,4448827⟩,
  ⟨4206561,4448720⟩,
  ⟨4206448,4448612⟩,
  ⟨4206334,4448504⟩,
  ⟨4206221,4448396⟩,
  ⟨4206108,4448289⟩,
  ⟨4205995,4448181⟩,
  ⟨4205881,4448074⟩,
  ⟨4205768,4447966⟩,
  ⟨4205655,4447858⟩,
  ⟨4205542,4447751⟩,
  ⟨4205429,4447643⟩,
  ⟨4205316,4447536⟩
]

theorem screenA606900Block03968_04000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03968 screenA606900Boundary04000 screenA606900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3968 screenA606900Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04000_04032 : List CellEndpoint := [
  ⟨4205203,4447429⟩,
  ⟨4205090,4447321⟩,
  ⟨4204977,4447214⟩,
  ⟨4204864,4447106⟩,
  ⟨4204751,4446999⟩,
  ⟨4204638,4446892⟩,
  ⟨4204525,4446784⟩,
  ⟨4204412,4446677⟩,
  ⟨4204299,4446570⟩,
  ⟨4204186,4446463⟩,
  ⟨4204073,4446355⟩,
  ⟨4203961,4446248⟩,
  ⟨4203848,4446141⟩,
  ⟨4203735,4446034⟩,
  ⟨4203622,4445927⟩,
  ⟨4203510,4445820⟩,
  ⟨4203397,4445713⟩,
  ⟨4203284,4445606⟩,
  ⟨4203172,4445499⟩,
  ⟨4203059,4445392⟩,
  ⟨4202947,4445285⟩,
  ⟨4202834,4445178⟩,
  ⟨4202722,4445071⟩,
  ⟨4202609,4444964⟩,
  ⟨4202497,4444857⟩,
  ⟨4202384,4444750⟩,
  ⟨4202272,4444643⟩,
  ⟨4202159,4444537⟩,
  ⟨4202047,4444430⟩,
  ⟨4201935,4444323⟩,
  ⟨4201822,4444216⟩,
  ⟨4201710,4444110⟩
]

theorem screenA606900Block04000_04032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04000 screenA606900Boundary04032 screenA606900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4000 screenA606900Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04032_04064 : List CellEndpoint := [
  ⟨4201598,4444003⟩,
  ⟨4201486,4443896⟩,
  ⟨4201373,4443790⟩,
  ⟨4201261,4443683⟩,
  ⟨4201149,4443576⟩,
  ⟨4201037,4443470⟩,
  ⟨4200925,4443363⟩,
  ⟨4200813,4443257⟩,
  ⟨4200701,4443150⟩,
  ⟨4200589,4443044⟩,
  ⟨4200477,4442938⟩,
  ⟨4200365,4442831⟩,
  ⟨4200253,4442725⟩,
  ⟨4200141,4442618⟩,
  ⟨4200029,4442512⟩,
  ⟨4199917,4442406⟩,
  ⟨4199805,4442299⟩,
  ⟨4199693,4442193⟩,
  ⟨4199581,4442087⟩,
  ⟨4199470,4441981⟩,
  ⟨4199358,4441875⟩,
  ⟨4199246,4441768⟩,
  ⟨4199135,4441662⟩,
  ⟨4199023,4441556⟩,
  ⟨4198911,4441450⟩,
  ⟨4198800,4441344⟩,
  ⟨4198688,4441238⟩,
  ⟨4198576,4441132⟩,
  ⟨4198465,4441026⟩,
  ⟨4198353,4440920⟩,
  ⟨4198242,4440814⟩,
  ⟨4198130,4440708⟩
]

theorem screenA606900Block04032_04064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04032 screenA606900Boundary04064 screenA606900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4032 screenA606900Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04064_04096 : List CellEndpoint := [
  ⟨4198019,4440602⟩,
  ⟨4197907,4440496⟩,
  ⟨4197796,4440390⟩,
  ⟨4197685,4440284⟩,
  ⟨4197573,4440179⟩,
  ⟨4197462,4440073⟩,
  ⟨4197351,4439967⟩,
  ⟨4197239,4439861⟩,
  ⟨4197128,4439756⟩,
  ⟨4197017,4439650⟩,
  ⟨4196906,4439544⟩,
  ⟨4196794,4439439⟩,
  ⟨4196683,4439333⟩,
  ⟨4196572,4439227⟩,
  ⟨4196461,4439122⟩,
  ⟨4196350,4439016⟩,
  ⟨4196239,4438911⟩,
  ⟨4196128,4438805⟩,
  ⟨4196017,4438700⟩,
  ⟨4195906,4438594⟩,
  ⟨4195795,4438489⟩,
  ⟨4195684,4438383⟩,
  ⟨4195573,4438278⟩,
  ⟨4195462,4438173⟩,
  ⟨4195351,4438067⟩,
  ⟨4195240,4437962⟩,
  ⟨4195129,4437857⟩,
  ⟨4195019,4437751⟩,
  ⟨4194908,4437646⟩,
  ⟨4194797,4437541⟩,
  ⟨4194686,4437436⟩,
  ⟨4194576,4437331⟩
]

theorem screenA606900Block04064_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04064 screenA606900Boundary04096 screenA606900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4064 screenA606900Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03584_03648 : List CellEndpoint := screenA606900Rows03584_03616++screenA606900Rows03616_03648
theorem screenA606900Block03584_03648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03584 screenA606900Boundary03648 screenA606900Rows03584_03648 :=
  screenA606900Block03584_03616.append screenA606900Block03616_03648

def screenA606900Rows03648_03712 : List CellEndpoint := screenA606900Rows03648_03680++screenA606900Rows03680_03712
theorem screenA606900Block03648_03712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03648 screenA606900Boundary03712 screenA606900Rows03648_03712 :=
  screenA606900Block03648_03680.append screenA606900Block03680_03712

def screenA606900Rows03584_03712 : List CellEndpoint := screenA606900Rows03584_03648++screenA606900Rows03648_03712
theorem screenA606900Block03584_03712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03584 screenA606900Boundary03712 screenA606900Rows03584_03712 :=
  screenA606900Block03584_03648.append screenA606900Block03648_03712

def screenA606900Rows03712_03776 : List CellEndpoint := screenA606900Rows03712_03744++screenA606900Rows03744_03776
theorem screenA606900Block03712_03776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03712 screenA606900Boundary03776 screenA606900Rows03712_03776 :=
  screenA606900Block03712_03744.append screenA606900Block03744_03776

def screenA606900Rows03776_03840 : List CellEndpoint := screenA606900Rows03776_03808++screenA606900Rows03808_03840
theorem screenA606900Block03776_03840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03776 screenA606900Boundary03840 screenA606900Rows03776_03840 :=
  screenA606900Block03776_03808.append screenA606900Block03808_03840

def screenA606900Rows03712_03840 : List CellEndpoint := screenA606900Rows03712_03776++screenA606900Rows03776_03840
theorem screenA606900Block03712_03840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03712 screenA606900Boundary03840 screenA606900Rows03712_03840 :=
  screenA606900Block03712_03776.append screenA606900Block03776_03840

def screenA606900Rows03584_03840 : List CellEndpoint := screenA606900Rows03584_03712++screenA606900Rows03712_03840
theorem screenA606900Block03584_03840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03584 screenA606900Boundary03840 screenA606900Rows03584_03840 :=
  screenA606900Block03584_03712.append screenA606900Block03712_03840

def screenA606900Rows03840_03904 : List CellEndpoint := screenA606900Rows03840_03872++screenA606900Rows03872_03904
theorem screenA606900Block03840_03904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03840 screenA606900Boundary03904 screenA606900Rows03840_03904 :=
  screenA606900Block03840_03872.append screenA606900Block03872_03904

def screenA606900Rows03904_03968 : List CellEndpoint := screenA606900Rows03904_03936++screenA606900Rows03936_03968
theorem screenA606900Block03904_03968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03904 screenA606900Boundary03968 screenA606900Rows03904_03968 :=
  screenA606900Block03904_03936.append screenA606900Block03936_03968

def screenA606900Rows03840_03968 : List CellEndpoint := screenA606900Rows03840_03904++screenA606900Rows03904_03968
theorem screenA606900Block03840_03968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03840 screenA606900Boundary03968 screenA606900Rows03840_03968 :=
  screenA606900Block03840_03904.append screenA606900Block03904_03968

def screenA606900Rows03968_04032 : List CellEndpoint := screenA606900Rows03968_04000++screenA606900Rows04000_04032
theorem screenA606900Block03968_04032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03968 screenA606900Boundary04032 screenA606900Rows03968_04032 :=
  screenA606900Block03968_04000.append screenA606900Block04000_04032

def screenA606900Rows04032_04096 : List CellEndpoint := screenA606900Rows04032_04064++screenA606900Rows04064_04096
theorem screenA606900Block04032_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04032 screenA606900Boundary04096 screenA606900Rows04032_04096 :=
  screenA606900Block04032_04064.append screenA606900Block04064_04096

def screenA606900Rows03968_04096 : List CellEndpoint := screenA606900Rows03968_04032++screenA606900Rows04032_04096
theorem screenA606900Block03968_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03968 screenA606900Boundary04096 screenA606900Rows03968_04096 :=
  screenA606900Block03968_04032.append screenA606900Block04032_04096

def screenA606900Rows03840_04096 : List CellEndpoint := screenA606900Rows03840_03968++screenA606900Rows03968_04096
theorem screenA606900Block03840_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03840 screenA606900Boundary04096 screenA606900Rows03840_04096 :=
  screenA606900Block03840_03968.append screenA606900Block03968_04096

def screenA606900Rows03584_04096 : List CellEndpoint := screenA606900Rows03584_03840++screenA606900Rows03840_04096
theorem screenA606900Block03584_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03584 screenA606900Boundary04096 screenA606900Rows03584_04096 :=
  screenA606900Block03584_03840.append screenA606900Block03840_04096

end V8.RealModel.ScreenGrid
