import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows03072_03104 : List CellEndpoint := [
  ⟨4245089,4485372⟩,
  ⟨4244943,4485233⟩,
  ⟨4244797,4485095⟩,
  ⟨4244652,4484956⟩,
  ⟨4244506,4484817⟩,
  ⟨4244360,4484679⟩,
  ⟨4244214,4484540⟩,
  ⟨4244069,4484402⟩,
  ⟨4243923,4484263⟩,
  ⟨4243778,4484125⟩,
  ⟨4243632,4483986⟩,
  ⟨4243487,4483848⟩,
  ⟨4243341,4483710⟩,
  ⟨4243196,4483571⟩,
  ⟨4243050,4483433⟩,
  ⟨4242905,4483295⟩,
  ⟨4242760,4483157⟩,
  ⟨4242615,4483018⟩,
  ⟨4242469,4482880⟩,
  ⟨4242324,4482742⟩,
  ⟨4242179,4482604⟩,
  ⟨4242034,4482466⟩,
  ⟨4241889,4482328⟩,
  ⟨4241744,4482191⟩,
  ⟨4241599,4482053⟩,
  ⟨4241454,4481915⟩,
  ⟨4241309,4481777⟩,
  ⟨4241165,4481639⟩,
  ⟨4241020,4481502⟩,
  ⟨4240875,4481364⟩,
  ⟨4240730,4481226⟩,
  ⟨4240586,4481089⟩
]

theorem screenA433200Block03072_03104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary03104 screenA433200Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3072 screenA433200Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03104_03136 : List CellEndpoint := [
  ⟨4240441,4480951⟩,
  ⟨4240297,4480814⟩,
  ⟨4240152,4480676⟩,
  ⟨4240008,4480539⟩,
  ⟨4239863,4480402⟩,
  ⟨4239719,4480264⟩,
  ⟨4239575,4480127⟩,
  ⟨4239430,4479990⟩,
  ⟨4239286,4479853⟩,
  ⟨4239142,4479715⟩,
  ⟨4238998,4479578⟩,
  ⟨4238853,4479441⟩,
  ⟨4238709,4479304⟩,
  ⟨4238565,4479167⟩,
  ⟨4238421,4479030⟩,
  ⟨4238277,4478893⟩,
  ⟨4238133,4478757⟩,
  ⟨4237990,4478620⟩,
  ⟨4237846,4478483⟩,
  ⟨4237702,4478346⟩,
  ⟨4237558,4478209⟩,
  ⟨4237414,4478073⟩,
  ⟨4237271,4477936⟩,
  ⟨4237127,4477799⟩,
  ⟨4236983,4477663⟩,
  ⟨4236840,4477526⟩,
  ⟨4236696,4477390⟩,
  ⟨4236553,4477254⟩,
  ⟨4236410,4477117⟩,
  ⟨4236266,4476981⟩,
  ⟨4236123,4476844⟩,
  ⟨4235980,4476708⟩
]

theorem screenA433200Block03104_03136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03104 screenA433200Boundary03136 screenA433200Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3104 screenA433200Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03136_03168 : List CellEndpoint := [
  ⟨4235836,4476572⟩,
  ⟨4235693,4476436⟩,
  ⟨4235550,4476300⟩,
  ⟨4235407,4476163⟩,
  ⟨4235264,4476027⟩,
  ⟨4235121,4475891⟩,
  ⟨4234978,4475755⟩,
  ⟨4234835,4475619⟩,
  ⟨4234692,4475483⟩,
  ⟨4234549,4475348⟩,
  ⟨4234406,4475212⟩,
  ⟨4234263,4475076⟩,
  ⟨4234120,4474940⟩,
  ⟨4233978,4474804⟩,
  ⟨4233835,4474669⟩,
  ⟨4233692,4474533⟩,
  ⟨4233550,4474397⟩,
  ⟨4233407,4474262⟩,
  ⟨4233265,4474126⟩,
  ⟨4233122,4473991⟩,
  ⟨4232980,4473855⟩,
  ⟨4232837,4473720⟩,
  ⟨4232695,4473585⟩,
  ⟨4232553,4473449⟩,
  ⟨4232410,4473314⟩,
  ⟨4232268,4473179⟩,
  ⟨4232126,4473044⟩,
  ⟨4231984,4472908⟩,
  ⟨4231842,4472773⟩,
  ⟨4231700,4472638⟩,
  ⟨4231557,4472503⟩,
  ⟨4231415,4472368⟩
]

theorem screenA433200Block03136_03168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03136 screenA433200Boundary03168 screenA433200Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3136 screenA433200Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03168_03200 : List CellEndpoint := [
  ⟨4231274,4472233⟩,
  ⟨4231132,4472098⟩,
  ⟨4230990,4471963⟩,
  ⟨4230848,4471828⟩,
  ⟨4230706,4471693⟩,
  ⟨4230564,4471559⟩,
  ⟨4230423,4471424⟩,
  ⟨4230281,4471289⟩,
  ⟨4230139,4471155⟩,
  ⟨4229998,4471020⟩,
  ⟨4229856,4470885⟩,
  ⟨4229715,4470751⟩,
  ⟨4229573,4470616⟩,
  ⟨4229432,4470482⟩,
  ⟨4229290,4470347⟩,
  ⟨4229149,4470213⟩,
  ⟨4229008,4470079⟩,
  ⟨4228866,4469944⟩,
  ⟨4228725,4469810⟩,
  ⟨4228584,4469676⟩,
  ⟨4228443,4469541⟩,
  ⟨4228302,4469407⟩,
  ⟨4228161,4469273⟩,
  ⟨4228020,4469139⟩,
  ⟨4227879,4469005⟩,
  ⟨4227738,4468871⟩,
  ⟨4227597,4468737⟩,
  ⟨4227456,4468603⟩,
  ⟨4227315,4468469⟩,
  ⟨4227174,4468335⟩,
  ⟨4227034,4468201⟩,
  ⟨4226893,4468068⟩
]

theorem screenA433200Block03168_03200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03168 screenA433200Boundary03200 screenA433200Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3168 screenA433200Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03200_03232 : List CellEndpoint := [
  ⟨4226752,4467934⟩,
  ⟨4226612,4467800⟩,
  ⟨4226471,4467667⟩,
  ⟨4226330,4467533⟩,
  ⟨4226190,4467399⟩,
  ⟨4226049,4467266⟩,
  ⟨4225909,4467132⟩,
  ⟨4225769,4466999⟩,
  ⟨4225628,4466865⟩,
  ⟨4225488,4466732⟩,
  ⟨4225348,4466599⟩,
  ⟨4225207,4466465⟩,
  ⟨4225067,4466332⟩,
  ⟨4224927,4466199⟩,
  ⟨4224787,4466065⟩,
  ⟨4224647,4465932⟩,
  ⟨4224507,4465799⟩,
  ⟨4224367,4465666⟩,
  ⟨4224227,4465533⟩,
  ⟨4224087,4465400⟩,
  ⟨4223947,4465267⟩,
  ⟨4223807,4465134⟩,
  ⟨4223667,4465001⟩,
  ⟨4223528,4464868⟩,
  ⟨4223388,4464735⟩,
  ⟨4223248,4464602⟩,
  ⟨4223109,4464470⟩,
  ⟨4222969,4464337⟩,
  ⟨4222829,4464204⟩,
  ⟨4222690,4464072⟩,
  ⟨4222550,4463939⟩,
  ⟨4222411,4463806⟩
]

theorem screenA433200Block03200_03232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03200 screenA433200Boundary03232 screenA433200Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3200 screenA433200Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03232_03264 : List CellEndpoint := [
  ⟨4222272,4463674⟩,
  ⟨4222132,4463541⟩,
  ⟨4221993,4463409⟩,
  ⟨4221854,4463276⟩,
  ⟨4221714,4463144⟩,
  ⟨4221575,4463012⟩,
  ⟨4221436,4462879⟩,
  ⟨4221297,4462747⟩,
  ⟨4221158,4462615⟩,
  ⟨4221019,4462483⟩,
  ⟨4220880,4462351⟩,
  ⟨4220741,4462218⟩,
  ⟨4220602,4462086⟩,
  ⟨4220463,4461954⟩,
  ⟨4220324,4461822⟩,
  ⟨4220185,4461690⟩,
  ⟨4220046,4461558⟩,
  ⟨4219907,4461426⟩,
  ⟨4219769,4461294⟩,
  ⟨4219630,4461163⟩,
  ⟨4219491,4461031⟩,
  ⟨4219353,4460899⟩,
  ⟨4219214,4460767⟩,
  ⟨4219076,4460636⟩,
  ⟨4218937,4460504⟩,
  ⟨4218799,4460372⟩,
  ⟨4218660,4460241⟩,
  ⟨4218522,4460109⟩,
  ⟨4218384,4459978⟩,
  ⟨4218245,4459846⟩,
  ⟨4218107,4459715⟩,
  ⟨4217969,4459583⟩
]

theorem screenA433200Block03232_03264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03232 screenA433200Boundary03264 screenA433200Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3232 screenA433200Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03264_03296 : List CellEndpoint := [
  ⟨4217831,4459452⟩,
  ⟨4217693,4459321⟩,
  ⟨4217555,4459190⟩,
  ⟨4217416,4459058⟩,
  ⟨4217278,4458927⟩,
  ⟨4217140,4458796⟩,
  ⟨4217002,4458665⟩,
  ⟨4216865,4458534⟩,
  ⟨4216727,4458403⟩,
  ⟨4216589,4458272⟩,
  ⟨4216451,4458141⟩,
  ⟨4216313,4458010⟩,
  ⟨4216176,4457879⟩,
  ⟨4216038,4457748⟩,
  ⟨4215900,4457617⟩,
  ⟨4215763,4457486⟩,
  ⟨4215625,4457355⟩,
  ⟨4215488,4457225⟩,
  ⟨4215350,4457094⟩,
  ⟨4215213,4456963⟩,
  ⟨4215075,4456833⟩,
  ⟨4214938,4456702⟩,
  ⟨4214800,4456571⟩,
  ⟨4214663,4456441⟩,
  ⟨4214526,4456310⟩,
  ⟨4214389,4456180⟩,
  ⟨4214251,4456050⟩,
  ⟨4214114,4455919⟩,
  ⟨4213977,4455789⟩,
  ⟨4213840,4455659⟩,
  ⟨4213703,4455528⟩,
  ⟨4213566,4455398⟩
]

theorem screenA433200Block03264_03296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03264 screenA433200Boundary03296 screenA433200Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3264 screenA433200Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03296_03328 : List CellEndpoint := [
  ⟨4213429,4455268⟩,
  ⟨4213292,4455138⟩,
  ⟨4213155,4455008⟩,
  ⟨4213018,4454878⟩,
  ⟨4212882,4454748⟩,
  ⟨4212745,4454617⟩,
  ⟨4212608,4454488⟩,
  ⟨4212471,4454358⟩,
  ⟨4212335,4454228⟩,
  ⟨4212198,4454098⟩,
  ⟨4212061,4453968⟩,
  ⟨4211925,4453838⟩,
  ⟨4211788,4453708⟩,
  ⟨4211652,4453579⟩,
  ⟨4211515,4453449⟩,
  ⟨4211379,4453319⟩,
  ⟨4211243,4453190⟩,
  ⟨4211106,4453060⟩,
  ⟨4210970,4452931⟩,
  ⟨4210834,4452801⟩,
  ⟨4210698,4452672⟩,
  ⟨4210561,4452542⟩,
  ⟨4210425,4452413⟩,
  ⟨4210289,4452283⟩,
  ⟨4210153,4452154⟩,
  ⟨4210017,4452025⟩,
  ⟨4209881,4451895⟩,
  ⟨4209745,4451766⟩,
  ⟨4209609,4451637⟩,
  ⟨4209473,4451508⟩,
  ⟨4209337,4451379⟩,
  ⟨4209202,4451250⟩
]

theorem screenA433200Block03296_03328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03296 screenA433200Boundary03328 screenA433200Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3296 screenA433200Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03328_03360 : List CellEndpoint := [
  ⟨4209066,4451121⟩,
  ⟨4208930,4450992⟩,
  ⟨4208794,4450863⟩,
  ⟨4208659,4450734⟩,
  ⟨4208523,4450605⟩,
  ⟨4208387,4450476⟩,
  ⟨4208252,4450347⟩,
  ⟨4208116,4450218⟩,
  ⟨4207981,4450089⟩,
  ⟨4207845,4449961⟩,
  ⟨4207710,4449832⟩,
  ⟨4207575,4449703⟩,
  ⟨4207439,4449575⟩,
  ⟨4207304,4449446⟩,
  ⟨4207169,4449318⟩,
  ⟨4207033,4449189⟩,
  ⟨4206898,4449061⟩,
  ⟨4206763,4448932⟩,
  ⟨4206628,4448804⟩,
  ⟨4206493,4448675⟩,
  ⟨4206358,4448547⟩,
  ⟨4206223,4448419⟩,
  ⟨4206088,4448290⟩,
  ⟨4205953,4448162⟩,
  ⟨4205818,4448034⟩,
  ⟨4205683,4447906⟩,
  ⟨4205548,4447778⟩,
  ⟨4205414,4447649⟩,
  ⟨4205279,4447521⟩,
  ⟨4205144,4447393⟩,
  ⟨4205009,4447265⟩,
  ⟨4204875,4447137⟩
]

theorem screenA433200Block03328_03360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03328 screenA433200Boundary03360 screenA433200Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3328 screenA433200Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03360_03392 : List CellEndpoint := [
  ⟨4204740,4447009⟩,
  ⟨4204606,4446882⟩,
  ⟨4204471,4446754⟩,
  ⟨4204337,4446626⟩,
  ⟨4204202,4446498⟩,
  ⟨4204068,4446370⟩,
  ⟨4203933,4446243⟩,
  ⟨4203799,4446115⟩,
  ⟨4203665,4445987⟩,
  ⟨4203530,4445860⟩,
  ⟨4203396,4445732⟩,
  ⟨4203262,4445604⟩,
  ⟨4203128,4445477⟩,
  ⟨4202993,4445349⟩,
  ⟨4202859,4445222⟩,
  ⟨4202725,4445095⟩,
  ⟨4202591,4444967⟩,
  ⟨4202457,4444840⟩,
  ⟨4202323,4444713⟩,
  ⟨4202189,4444585⟩,
  ⟨4202055,4444458⟩,
  ⟨4201922,4444331⟩,
  ⟨4201788,4444204⟩,
  ⟨4201654,4444077⟩,
  ⟨4201520,4443949⟩,
  ⟨4201387,4443822⟩,
  ⟨4201253,4443695⟩,
  ⟨4201119,4443568⟩,
  ⟨4200986,4443441⟩,
  ⟨4200852,4443314⟩,
  ⟨4200718,4443188⟩,
  ⟨4200585,4443061⟩
]

theorem screenA433200Block03360_03392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03360 screenA433200Boundary03392 screenA433200Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3360 screenA433200Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03392_03424 : List CellEndpoint := [
  ⟨4200452,4442934⟩,
  ⟨4200318,4442807⟩,
  ⟨4200185,4442680⟩,
  ⟨4200051,4442554⟩,
  ⟨4199918,4442427⟩,
  ⟨4199785,4442300⟩,
  ⟨4199651,4442174⟩,
  ⟨4199518,4442047⟩,
  ⟨4199385,4441920⟩,
  ⟨4199252,4441794⟩,
  ⟨4199119,4441667⟩,
  ⟨4198986,4441541⟩,
  ⟨4198853,4441415⟩,
  ⟨4198720,4441288⟩,
  ⟨4198587,4441162⟩,
  ⟨4198454,4441035⟩,
  ⟨4198321,4440909⟩,
  ⟨4198188,4440783⟩,
  ⟨4198055,4440657⟩,
  ⟨4197922,4440531⟩,
  ⟨4197790,4440404⟩,
  ⟨4197657,4440278⟩,
  ⟨4197524,4440152⟩,
  ⟨4197392,4440026⟩,
  ⟨4197259,4439900⟩,
  ⟨4197126,4439774⟩,
  ⟨4196994,4439648⟩,
  ⟨4196861,4439522⟩,
  ⟨4196729,4439396⟩,
  ⟨4196596,4439270⟩,
  ⟨4196464,4439145⟩,
  ⟨4196332,4439019⟩
]

theorem screenA433200Block03392_03424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03392 screenA433200Boundary03424 screenA433200Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3392 screenA433200Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03424_03456 : List CellEndpoint := [
  ⟨4196199,4438893⟩,
  ⟨4196067,4438767⟩,
  ⟨4195935,4438642⟩,
  ⟨4195802,4438516⟩,
  ⟨4195670,4438390⟩,
  ⟨4195538,4438265⟩,
  ⟨4195406,4438139⟩,
  ⟨4195274,4438014⟩,
  ⟨4195142,4437888⟩,
  ⟨4195010,4437763⟩,
  ⟨4194878,4437637⟩,
  ⟨4194746,4437512⟩,
  ⟨4194614,4437387⟩,
  ⟨4194482,4437261⟩,
  ⟨4194350,4437136⟩,
  ⟨4194218,4437011⟩,
  ⟨4194086,4436886⟩,
  ⟨4193955,4436760⟩,
  ⟨4193823,4436635⟩,
  ⟨4193691,4436510⟩,
  ⟨4193560,4436385⟩,
  ⟨4193428,4436260⟩,
  ⟨4193296,4436135⟩,
  ⟨4193165,4436010⟩,
  ⟨4193033,4435885⟩,
  ⟨4192902,4435760⟩,
  ⟨4192770,4435635⟩,
  ⟨4192639,4435510⟩,
  ⟨4192508,4435386⟩,
  ⟨4192376,4435261⟩,
  ⟨4192245,4435136⟩,
  ⟨4192114,4435011⟩
]

theorem screenA433200Block03424_03456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03424 screenA433200Boundary03456 screenA433200Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3424 screenA433200Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03456_03488 : List CellEndpoint := [
  ⟨4191983,4434887⟩,
  ⟨4191851,4434762⟩,
  ⟨4191720,4434637⟩,
  ⟨4191589,4434513⟩,
  ⟨4191458,4434388⟩,
  ⟨4191327,4434264⟩,
  ⟨4191196,4434139⟩,
  ⟨4191065,4434015⟩,
  ⟨4190934,4433890⟩,
  ⟨4190803,4433766⟩,
  ⟨4190672,4433642⟩,
  ⟨4190541,4433517⟩,
  ⟨4190410,4433393⟩,
  ⟨4190280,4433269⟩,
  ⟨4190149,4433144⟩,
  ⟨4190018,4433020⟩,
  ⟨4189887,4432896⟩,
  ⟨4189757,4432772⟩,
  ⟨4189626,4432648⟩,
  ⟨4189496,4432524⟩,
  ⟨4189365,4432400⟩,
  ⟨4189234,4432276⟩,
  ⟨4189104,4432152⟩,
  ⟨4188974,4432028⟩,
  ⟨4188843,4431904⟩,
  ⟨4188713,4431780⟩,
  ⟨4188582,4431656⟩,
  ⟨4188452,4431532⟩,
  ⟨4188322,4431409⟩,
  ⟨4188192,4431285⟩,
  ⟨4188061,4431161⟩,
  ⟨4187931,4431037⟩
]

theorem screenA433200Block03456_03488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03456 screenA433200Boundary03488 screenA433200Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3456 screenA433200Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03488_03520 : List CellEndpoint := [
  ⟨4187801,4430914⟩,
  ⟨4187671,4430790⟩,
  ⟨4187541,4430667⟩,
  ⟨4187411,4430543⟩,
  ⟨4187281,4430420⟩,
  ⟨4187151,4430296⟩,
  ⟨4187021,4430173⟩,
  ⟨4186891,4430049⟩,
  ⟨4186761,4429926⟩,
  ⟨4186631,4429802⟩,
  ⟨4186501,4429679⟩,
  ⟨4186372,4429556⟩,
  ⟨4186242,4429433⟩,
  ⟨4186112,4429309⟩,
  ⟨4185982,4429186⟩,
  ⟨4185853,4429063⟩,
  ⟨4185723,4428940⟩,
  ⟨4185594,4428817⟩,
  ⟨4185464,4428694⟩,
  ⟨4185334,4428571⟩,
  ⟨4185205,4428448⟩,
  ⟨4185076,4428325⟩,
  ⟨4184946,4428202⟩,
  ⟨4184817,4428079⟩,
  ⟨4184687,4427956⟩,
  ⟨4184558,4427833⟩,
  ⟨4184429,4427710⟩,
  ⟨4184300,4427588⟩,
  ⟨4184170,4427465⟩,
  ⟨4184041,4427342⟩,
  ⟨4183912,4427219⟩,
  ⟨4183783,4427097⟩
]

theorem screenA433200Block03488_03520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03488 screenA433200Boundary03520 screenA433200Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3488 screenA433200Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03520_03552 : List CellEndpoint := [
  ⟨4183654,4426974⟩,
  ⟨4183525,4426851⟩,
  ⟨4183396,4426729⟩,
  ⟨4183267,4426606⟩,
  ⟨4183138,4426484⟩,
  ⟨4183009,4426361⟩,
  ⟨4182880,4426239⟩,
  ⟨4182751,4426117⟩,
  ⟨4182622,4425994⟩,
  ⟨4182494,4425872⟩,
  ⟨4182365,4425750⟩,
  ⟨4182236,4425627⟩,
  ⟨4182107,4425505⟩,
  ⟨4181979,4425383⟩,
  ⟨4181850,4425261⟩,
  ⟨4181722,4425139⟩,
  ⟨4181593,4425016⟩,
  ⟨4181464,4424894⟩,
  ⟨4181336,4424772⟩,
  ⟨4181207,4424650⟩,
  ⟨4181079,4424528⟩,
  ⟨4180951,4424406⟩,
  ⟨4180822,4424284⟩,
  ⟨4180694,4424162⟩,
  ⟨4180566,4424041⟩,
  ⟨4180437,4423919⟩,
  ⟨4180309,4423797⟩,
  ⟨4180181,4423675⟩,
  ⟨4180053,4423553⟩,
  ⟨4179925,4423432⟩,
  ⟨4179797,4423310⟩,
  ⟨4179669,4423188⟩
]

theorem screenA433200Block03520_03552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03520 screenA433200Boundary03552 screenA433200Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3520 screenA433200Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03552_03584 : List CellEndpoint := [
  ⟨4179540,4423067⟩,
  ⟨4179412,4422945⟩,
  ⟨4179285,4422824⟩,
  ⟨4179157,4422702⟩,
  ⟨4179029,4422581⟩,
  ⟨4178901,4422459⟩,
  ⟨4178773,4422338⟩,
  ⟨4178645,4422216⟩,
  ⟨4178517,4422095⟩,
  ⟨4178390,4421974⟩,
  ⟨4178262,4421852⟩,
  ⟨4178134,4421731⟩,
  ⟨4178007,4421610⟩,
  ⟨4177879,4421489⟩,
  ⟨4177751,4421367⟩,
  ⟨4177624,4421246⟩,
  ⟨4177496,4421125⟩,
  ⟨4177369,4421004⟩,
  ⟨4177241,4420883⟩,
  ⟨4177114,4420762⟩,
  ⟨4176987,4420641⟩,
  ⟨4176859,4420520⟩,
  ⟨4176732,4420399⟩,
  ⟨4176605,4420278⟩,
  ⟨4176477,4420157⟩,
  ⟨4176350,4420036⟩,
  ⟨4176223,4419916⟩,
  ⟨4176096,4419795⟩,
  ⟨4175969,4419674⟩,
  ⟨4175842,4419553⟩,
  ⟨4175714,4419433⟩,
  ⟨4175587,4419312⟩
]

theorem screenA433200Block03552_03584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03552 screenA433200Boundary03584 screenA433200Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3552 screenA433200Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03072_03136 : List CellEndpoint := screenA433200Rows03072_03104++screenA433200Rows03104_03136
theorem screenA433200Block03072_03136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary03136 screenA433200Rows03072_03136 :=
  screenA433200Block03072_03104.append screenA433200Block03104_03136

def screenA433200Rows03136_03200 : List CellEndpoint := screenA433200Rows03136_03168++screenA433200Rows03168_03200
theorem screenA433200Block03136_03200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03136 screenA433200Boundary03200 screenA433200Rows03136_03200 :=
  screenA433200Block03136_03168.append screenA433200Block03168_03200

def screenA433200Rows03072_03200 : List CellEndpoint := screenA433200Rows03072_03136++screenA433200Rows03136_03200
theorem screenA433200Block03072_03200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary03200 screenA433200Rows03072_03200 :=
  screenA433200Block03072_03136.append screenA433200Block03136_03200

def screenA433200Rows03200_03264 : List CellEndpoint := screenA433200Rows03200_03232++screenA433200Rows03232_03264
theorem screenA433200Block03200_03264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03200 screenA433200Boundary03264 screenA433200Rows03200_03264 :=
  screenA433200Block03200_03232.append screenA433200Block03232_03264

def screenA433200Rows03264_03328 : List CellEndpoint := screenA433200Rows03264_03296++screenA433200Rows03296_03328
theorem screenA433200Block03264_03328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03264 screenA433200Boundary03328 screenA433200Rows03264_03328 :=
  screenA433200Block03264_03296.append screenA433200Block03296_03328

def screenA433200Rows03200_03328 : List CellEndpoint := screenA433200Rows03200_03264++screenA433200Rows03264_03328
theorem screenA433200Block03200_03328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03200 screenA433200Boundary03328 screenA433200Rows03200_03328 :=
  screenA433200Block03200_03264.append screenA433200Block03264_03328

def screenA433200Rows03072_03328 : List CellEndpoint := screenA433200Rows03072_03200++screenA433200Rows03200_03328
theorem screenA433200Block03072_03328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary03328 screenA433200Rows03072_03328 :=
  screenA433200Block03072_03200.append screenA433200Block03200_03328

def screenA433200Rows03328_03392 : List CellEndpoint := screenA433200Rows03328_03360++screenA433200Rows03360_03392
theorem screenA433200Block03328_03392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03328 screenA433200Boundary03392 screenA433200Rows03328_03392 :=
  screenA433200Block03328_03360.append screenA433200Block03360_03392

def screenA433200Rows03392_03456 : List CellEndpoint := screenA433200Rows03392_03424++screenA433200Rows03424_03456
theorem screenA433200Block03392_03456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03392 screenA433200Boundary03456 screenA433200Rows03392_03456 :=
  screenA433200Block03392_03424.append screenA433200Block03424_03456

def screenA433200Rows03328_03456 : List CellEndpoint := screenA433200Rows03328_03392++screenA433200Rows03392_03456
theorem screenA433200Block03328_03456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03328 screenA433200Boundary03456 screenA433200Rows03328_03456 :=
  screenA433200Block03328_03392.append screenA433200Block03392_03456

def screenA433200Rows03456_03520 : List CellEndpoint := screenA433200Rows03456_03488++screenA433200Rows03488_03520
theorem screenA433200Block03456_03520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03456 screenA433200Boundary03520 screenA433200Rows03456_03520 :=
  screenA433200Block03456_03488.append screenA433200Block03488_03520

def screenA433200Rows03520_03584 : List CellEndpoint := screenA433200Rows03520_03552++screenA433200Rows03552_03584
theorem screenA433200Block03520_03584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03520 screenA433200Boundary03584 screenA433200Rows03520_03584 :=
  screenA433200Block03520_03552.append screenA433200Block03552_03584

def screenA433200Rows03456_03584 : List CellEndpoint := screenA433200Rows03456_03520++screenA433200Rows03520_03584
theorem screenA433200Block03456_03584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03456 screenA433200Boundary03584 screenA433200Rows03456_03584 :=
  screenA433200Block03456_03520.append screenA433200Block03520_03584

def screenA433200Rows03328_03584 : List CellEndpoint := screenA433200Rows03328_03456++screenA433200Rows03456_03584
theorem screenA433200Block03328_03584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03328 screenA433200Boundary03584 screenA433200Rows03328_03584 :=
  screenA433200Block03328_03456.append screenA433200Block03456_03584

def screenA433200Rows03072_03584 : List CellEndpoint := screenA433200Rows03072_03328++screenA433200Rows03328_03584
theorem screenA433200Block03072_03584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary03584 screenA433200Rows03072_03584 :=
  screenA433200Block03072_03328.append screenA433200Block03328_03584

end V8.RealModel.ScreenGrid
