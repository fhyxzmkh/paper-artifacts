import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows08192_08224 : List CellEndpoint := [
  ⟨3781891,4047537⟩,
  ⟨3781830,4047479⟩,
  ⟨3781769,4047422⟩,
  ⟨3781708,4047365⟩,
  ⟨3781647,4047308⟩,
  ⟨3781585,4047251⟩,
  ⟨3781524,4047194⟩,
  ⟨3781463,4047137⟩,
  ⟨3781402,4047079⟩,
  ⟨3781341,4047022⟩,
  ⟨3781280,4046965⟩,
  ⟨3781219,4046908⟩,
  ⟨3781158,4046851⟩,
  ⟨3781097,4046794⟩,
  ⟨3781035,4046737⟩,
  ⟨3780974,4046680⟩,
  ⟨3780913,4046623⟩,
  ⟨3780852,4046566⟩,
  ⟨3780791,4046509⟩,
  ⟨3780730,4046452⟩,
  ⟨3780669,4046395⟩,
  ⟨3780608,4046337⟩,
  ⟨3780547,4046280⟩,
  ⟨3780486,4046223⟩,
  ⟨3780425,4046166⟩,
  ⟨3780364,4046109⟩,
  ⟨3780303,4046052⟩,
  ⟨3780242,4045995⟩,
  ⟨3780181,4045938⟩,
  ⟨3780120,4045881⟩,
  ⟨3780059,4045824⟩,
  ⟨3779998,4045767⟩
]

theorem screenA433200Block08192_08224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary08224 screenA433200Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8192 screenA433200Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08224_08256 : List CellEndpoint := [
  ⟨3779937,4045711⟩,
  ⟨3779876,4045654⟩,
  ⟨3779815,4045597⟩,
  ⟨3779754,4045540⟩,
  ⟨3779693,4045483⟩,
  ⟨3779632,4045426⟩,
  ⟨3779571,4045369⟩,
  ⟨3779510,4045312⟩,
  ⟨3779449,4045255⟩,
  ⟨3779388,4045198⟩,
  ⟨3779327,4045141⟩,
  ⟨3779266,4045084⟩,
  ⟨3779205,4045027⟩,
  ⟨3779145,4044971⟩,
  ⟨3779084,4044914⟩,
  ⟨3779023,4044857⟩,
  ⟨3778962,4044800⟩,
  ⟨3778901,4044743⟩,
  ⟨3778840,4044686⟩,
  ⟨3778779,4044629⟩,
  ⟨3778718,4044572⟩,
  ⟨3778658,4044516⟩,
  ⟨3778597,4044459⟩,
  ⟨3778536,4044402⟩,
  ⟨3778475,4044345⟩,
  ⟨3778414,4044288⟩,
  ⟨3778353,4044232⟩,
  ⟨3778293,4044175⟩,
  ⟨3778232,4044118⟩,
  ⟨3778171,4044061⟩,
  ⟨3778110,4044004⟩,
  ⟨3778049,4043948⟩
]

theorem screenA433200Block08224_08256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08224 screenA433200Boundary08256 screenA433200Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8224 screenA433200Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08256_08288 : List CellEndpoint := [
  ⟨3777989,4043891⟩,
  ⟨3777928,4043834⟩,
  ⟨3777867,4043777⟩,
  ⟨3777806,4043721⟩,
  ⟨3777746,4043664⟩,
  ⟨3777685,4043607⟩,
  ⟨3777624,4043550⟩,
  ⟨3777563,4043494⟩,
  ⟨3777503,4043437⟩,
  ⟨3777442,4043380⟩,
  ⟨3777381,4043323⟩,
  ⟨3777321,4043267⟩,
  ⟨3777260,4043210⟩,
  ⟨3777199,4043153⟩,
  ⟨3777139,4043097⟩,
  ⟨3777078,4043040⟩,
  ⟨3777017,4042983⟩,
  ⟨3776956,4042927⟩,
  ⟨3776896,4042870⟩,
  ⟨3776835,4042813⟩,
  ⟨3776775,4042757⟩,
  ⟨3776714,4042700⟩,
  ⟨3776653,4042643⟩,
  ⟨3776593,4042587⟩,
  ⟨3776532,4042530⟩,
  ⟨3776471,4042474⟩,
  ⟨3776411,4042417⟩,
  ⟨3776350,4042360⟩,
  ⟨3776290,4042304⟩,
  ⟨3776229,4042247⟩,
  ⟨3776168,4042191⟩,
  ⟨3776108,4042134⟩
]

theorem screenA433200Block08256_08288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08256 screenA433200Boundary08288 screenA433200Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8256 screenA433200Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08288_08320 : List CellEndpoint := [
  ⟨3776047,4042077⟩,
  ⟨3775987,4042021⟩,
  ⟨3775926,4041964⟩,
  ⟨3775866,4041908⟩,
  ⟨3775805,4041851⟩,
  ⟨3775744,4041795⟩,
  ⟨3775684,4041738⟩,
  ⟨3775623,4041682⟩,
  ⟨3775563,4041625⟩,
  ⟨3775502,4041569⟩,
  ⟨3775442,4041512⟩,
  ⟨3775381,4041456⟩,
  ⟨3775321,4041399⟩,
  ⟨3775260,4041343⟩,
  ⟨3775200,4041286⟩,
  ⟨3775139,4041230⟩,
  ⟨3775079,4041173⟩,
  ⟨3775018,4041117⟩,
  ⟨3774958,4041060⟩,
  ⟨3774897,4041004⟩,
  ⟨3774837,4040947⟩,
  ⟨3774777,4040891⟩,
  ⟨3774716,4040834⟩,
  ⟨3774656,4040778⟩,
  ⟨3774595,4040722⟩,
  ⟨3774535,4040665⟩,
  ⟨3774474,4040609⟩,
  ⟨3774414,4040552⟩,
  ⟨3774354,4040496⟩,
  ⟨3774293,4040439⟩,
  ⟨3774233,4040383⟩,
  ⟨3774172,4040327⟩
]

theorem screenA433200Block08288_08320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08288 screenA433200Boundary08320 screenA433200Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8288 screenA433200Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08320_08352 : List CellEndpoint := [
  ⟨3774112,4040270⟩,
  ⟨3774052,4040214⟩,
  ⟨3773991,4040158⟩,
  ⟨3773931,4040101⟩,
  ⟨3773871,4040045⟩,
  ⟨3773810,4039989⟩,
  ⟨3773750,4039932⟩,
  ⟨3773689,4039876⟩,
  ⟨3773629,4039820⟩,
  ⟨3773569,4039763⟩,
  ⟨3773508,4039707⟩,
  ⟨3773448,4039651⟩,
  ⟨3773388,4039594⟩,
  ⟨3773328,4039538⟩,
  ⟨3773267,4039482⟩,
  ⟨3773207,4039425⟩,
  ⟨3773147,4039369⟩,
  ⟨3773086,4039313⟩,
  ⟨3773026,4039257⟩,
  ⟨3772966,4039200⟩,
  ⟨3772906,4039144⟩,
  ⟨3772845,4039088⟩,
  ⟨3772785,4039032⟩,
  ⟨3772725,4038975⟩,
  ⟨3772665,4038919⟩,
  ⟨3772604,4038863⟩,
  ⟨3772544,4038807⟩,
  ⟨3772484,4038750⟩,
  ⟨3772424,4038694⟩,
  ⟨3772363,4038638⟩,
  ⟨3772303,4038582⟩,
  ⟨3772243,4038526⟩
]

theorem screenA433200Block08320_08352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08320 screenA433200Boundary08352 screenA433200Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8320 screenA433200Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08352_08384 : List CellEndpoint := [
  ⟨3772183,4038469⟩,
  ⟨3772123,4038413⟩,
  ⟨3772063,4038357⟩,
  ⟨3772002,4038301⟩,
  ⟨3771942,4038245⟩,
  ⟨3771882,4038189⟩,
  ⟨3771822,4038132⟩,
  ⟨3771762,4038076⟩,
  ⟨3771702,4038020⟩,
  ⟨3771641,4037964⟩,
  ⟨3771581,4037908⟩,
  ⟨3771521,4037852⟩,
  ⟨3771461,4037796⟩,
  ⟨3771401,4037740⟩,
  ⟨3771341,4037683⟩,
  ⟨3771281,4037627⟩,
  ⟨3771221,4037571⟩,
  ⟨3771161,4037515⟩,
  ⟨3771100,4037459⟩,
  ⟨3771040,4037403⟩,
  ⟨3770980,4037347⟩,
  ⟨3770920,4037291⟩,
  ⟨3770860,4037235⟩,
  ⟨3770800,4037179⟩,
  ⟨3770740,4037123⟩,
  ⟨3770680,4037067⟩,
  ⟨3770620,4037011⟩,
  ⟨3770560,4036955⟩,
  ⟨3770500,4036899⟩,
  ⟨3770440,4036843⟩,
  ⟨3770380,4036787⟩,
  ⟨3770320,4036731⟩
]

theorem screenA433200Block08352_08384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08352 screenA433200Boundary08384 screenA433200Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8352 screenA433200Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08384_08416 : List CellEndpoint := [
  ⟨3770260,4036675⟩,
  ⟨3770200,4036619⟩,
  ⟨3770140,4036563⟩,
  ⟨3770080,4036507⟩,
  ⟨3770020,4036451⟩,
  ⟨3769960,4036395⟩,
  ⟨3769900,4036339⟩,
  ⟨3769840,4036283⟩,
  ⟨3769780,4036227⟩,
  ⟨3769720,4036171⟩,
  ⟨3769660,4036115⟩,
  ⟨3769600,4036059⟩,
  ⟨3769541,4036003⟩,
  ⟨3769481,4035947⟩,
  ⟨3769421,4035891⟩,
  ⟨3769361,4035836⟩,
  ⟨3769301,4035780⟩,
  ⟨3769241,4035724⟩,
  ⟨3769181,4035668⟩,
  ⟨3769121,4035612⟩,
  ⟨3769061,4035556⟩,
  ⟨3769002,4035500⟩,
  ⟨3768942,4035444⟩,
  ⟨3768882,4035388⟩,
  ⟨3768822,4035333⟩,
  ⟨3768762,4035277⟩,
  ⟨3768702,4035221⟩,
  ⟨3768642,4035165⟩,
  ⟨3768583,4035109⟩,
  ⟨3768523,4035053⟩,
  ⟨3768463,4034998⟩,
  ⟨3768403,4034942⟩
]

theorem screenA433200Block08384_08416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08384 screenA433200Boundary08416 screenA433200Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8384 screenA433200Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08416_08448 : List CellEndpoint := [
  ⟨3768343,4034886⟩,
  ⟨3768284,4034830⟩,
  ⟨3768224,4034774⟩,
  ⟨3768164,4034719⟩,
  ⟨3768104,4034663⟩,
  ⟨3768044,4034607⟩,
  ⟨3767985,4034551⟩,
  ⟨3767925,4034496⟩,
  ⟨3767865,4034440⟩,
  ⟨3767805,4034384⟩,
  ⟨3767746,4034328⟩,
  ⟨3767686,4034273⟩,
  ⟨3767626,4034217⟩,
  ⟨3767566,4034161⟩,
  ⟨3767507,4034105⟩,
  ⟨3767447,4034050⟩,
  ⟨3767387,4033994⟩,
  ⟨3767328,4033938⟩,
  ⟨3767268,4033883⟩,
  ⟨3767208,4033827⟩,
  ⟨3767148,4033771⟩,
  ⟨3767089,4033716⟩,
  ⟨3767029,4033660⟩,
  ⟨3766969,4033604⟩,
  ⟨3766910,4033549⟩,
  ⟨3766850,4033493⟩,
  ⟨3766791,4033437⟩,
  ⟨3766731,4033382⟩,
  ⟨3766671,4033326⟩,
  ⟨3766612,4033270⟩,
  ⟨3766552,4033215⟩,
  ⟨3766492,4033159⟩
]

theorem screenA433200Block08416_08448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08416 screenA433200Boundary08448 screenA433200Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8416 screenA433200Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08448_08480 : List CellEndpoint := [
  ⟨3766433,4033104⟩,
  ⟨3766373,4033048⟩,
  ⟨3766314,4032992⟩,
  ⟨3766254,4032937⟩,
  ⟨3766194,4032881⟩,
  ⟨3766135,4032826⟩,
  ⟨3766075,4032770⟩,
  ⟨3766016,4032714⟩,
  ⟨3765956,4032659⟩,
  ⟨3765896,4032603⟩,
  ⟨3765837,4032548⟩,
  ⟨3765777,4032492⟩,
  ⟨3765718,4032437⟩,
  ⟨3765658,4032381⟩,
  ⟨3765599,4032326⟩,
  ⟨3765539,4032270⟩,
  ⟨3765480,4032214⟩,
  ⟨3765420,4032159⟩,
  ⟨3765361,4032103⟩,
  ⟨3765301,4032048⟩,
  ⟨3765242,4031992⟩,
  ⟨3765182,4031937⟩,
  ⟨3765123,4031882⟩,
  ⟨3765063,4031826⟩,
  ⟨3765004,4031771⟩,
  ⟨3764944,4031715⟩,
  ⟨3764885,4031660⟩,
  ⟨3764825,4031604⟩,
  ⟨3764766,4031549⟩,
  ⟨3764707,4031493⟩,
  ⟨3764647,4031438⟩,
  ⟨3764588,4031382⟩
]

theorem screenA433200Block08448_08480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08448 screenA433200Boundary08480 screenA433200Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8448 screenA433200Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08480_08512 : List CellEndpoint := [
  ⟨3764528,4031327⟩,
  ⟨3764469,4031272⟩,
  ⟨3764409,4031216⟩,
  ⟨3764350,4031161⟩,
  ⟨3764291,4031105⟩,
  ⟨3764231,4031050⟩,
  ⟨3764172,4030995⟩,
  ⟨3764112,4030939⟩,
  ⟨3764053,4030884⟩,
  ⟨3763994,4030828⟩,
  ⟨3763934,4030773⟩,
  ⟨3763875,4030718⟩,
  ⟨3763816,4030662⟩,
  ⟨3763756,4030607⟩,
  ⟨3763697,4030552⟩,
  ⟨3763638,4030496⟩,
  ⟨3763578,4030441⟩,
  ⟨3763519,4030386⟩,
  ⟨3763460,4030330⟩,
  ⟨3763400,4030275⟩,
  ⟨3763341,4030220⟩,
  ⟨3763282,4030164⟩,
  ⟨3763222,4030109⟩,
  ⟨3763163,4030054⟩,
  ⟨3763104,4029999⟩,
  ⟨3763044,4029943⟩,
  ⟨3762985,4029888⟩,
  ⟨3762926,4029833⟩,
  ⟨3762867,4029777⟩,
  ⟨3762807,4029722⟩,
  ⟨3762748,4029667⟩,
  ⟨3762689,4029612⟩
]

theorem screenA433200Block08480_08512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08480 screenA433200Boundary08512 screenA433200Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8480 screenA433200Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08512_08544 : List CellEndpoint := [
  ⟨3762630,4029556⟩,
  ⟨3762570,4029501⟩,
  ⟨3762511,4029446⟩,
  ⟨3762452,4029391⟩,
  ⟨3762393,4029336⟩,
  ⟨3762334,4029280⟩,
  ⟨3762274,4029225⟩,
  ⟨3762215,4029170⟩,
  ⟨3762156,4029115⟩,
  ⟨3762097,4029060⟩,
  ⟨3762038,4029004⟩,
  ⟨3761978,4028949⟩,
  ⟨3761919,4028894⟩,
  ⟨3761860,4028839⟩,
  ⟨3761801,4028784⟩,
  ⟨3761742,4028729⟩,
  ⟨3761683,4028673⟩,
  ⟨3761624,4028618⟩,
  ⟨3761564,4028563⟩,
  ⟨3761505,4028508⟩,
  ⟨3761446,4028453⟩,
  ⟨3761387,4028398⟩,
  ⟨3761328,4028343⟩,
  ⟨3761269,4028288⟩,
  ⟨3761210,4028232⟩,
  ⟨3761151,4028177⟩,
  ⟨3761092,4028122⟩,
  ⟨3761032,4028067⟩,
  ⟨3760973,4028012⟩,
  ⟨3760914,4027957⟩,
  ⟨3760855,4027902⟩,
  ⟨3760796,4027847⟩
]

theorem screenA433200Block08512_08544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08512 screenA433200Boundary08544 screenA433200Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8512 screenA433200Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08544_08576 : List CellEndpoint := [
  ⟨3760737,4027792⟩,
  ⟨3760678,4027737⟩,
  ⟨3760619,4027682⟩,
  ⟨3760560,4027627⟩,
  ⟨3760501,4027572⟩,
  ⟨3760442,4027517⟩,
  ⟨3760383,4027462⟩,
  ⟨3760324,4027407⟩,
  ⟨3760265,4027352⟩,
  ⟨3760206,4027297⟩,
  ⟨3760147,4027242⟩,
  ⟨3760088,4027187⟩,
  ⟨3760029,4027132⟩,
  ⟨3759970,4027077⟩,
  ⟨3759911,4027022⟩,
  ⟨3759852,4026967⟩,
  ⟨3759793,4026912⟩,
  ⟨3759734,4026857⟩,
  ⟨3759675,4026802⟩,
  ⟨3759616,4026747⟩,
  ⟨3759557,4026692⟩,
  ⟨3759498,4026637⟩,
  ⟨3759439,4026582⟩,
  ⟨3759380,4026527⟩,
  ⟨3759322,4026472⟩,
  ⟨3759263,4026417⟩,
  ⟨3759204,4026362⟩,
  ⟨3759145,4026308⟩,
  ⟨3759086,4026253⟩,
  ⟨3759027,4026198⟩,
  ⟨3758968,4026143⟩,
  ⟨3758909,4026088⟩
]

theorem screenA433200Block08544_08576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08544 screenA433200Boundary08576 screenA433200Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8544 screenA433200Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08576_08608 : List CellEndpoint := [
  ⟨3758851,4026033⟩,
  ⟨3758792,4025978⟩,
  ⟨3758733,4025923⟩,
  ⟨3758674,4025869⟩,
  ⟨3758615,4025814⟩,
  ⟨3758556,4025759⟩,
  ⟨3758497,4025704⟩,
  ⟨3758439,4025649⟩,
  ⟨3758380,4025594⟩,
  ⟨3758321,4025540⟩,
  ⟨3758262,4025485⟩,
  ⟨3758203,4025430⟩,
  ⟨3758145,4025375⟩,
  ⟨3758086,4025320⟩,
  ⟨3758027,4025266⟩,
  ⟨3757968,4025211⟩,
  ⟨3757909,4025156⟩,
  ⟨3757851,4025101⟩,
  ⟨3757792,4025047⟩,
  ⟨3757733,4024992⟩,
  ⟨3757674,4024937⟩,
  ⟨3757616,4024882⟩,
  ⟨3757557,4024827⟩,
  ⟨3757498,4024773⟩,
  ⟨3757439,4024718⟩,
  ⟨3757381,4024663⟩,
  ⟨3757322,4024609⟩,
  ⟨3757263,4024554⟩,
  ⟨3757205,4024499⟩,
  ⟨3757146,4024444⟩,
  ⟨3757087,4024390⟩,
  ⟨3757028,4024335⟩
]

theorem screenA433200Block08576_08608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08576 screenA433200Boundary08608 screenA433200Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8576 screenA433200Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08608_08640 : List CellEndpoint := [
  ⟨3756970,4024280⟩,
  ⟨3756911,4024226⟩,
  ⟨3756852,4024171⟩,
  ⟨3756794,4024116⟩,
  ⟨3756735,4024062⟩,
  ⟨3756676,4024007⟩,
  ⟨3756618,4023952⟩,
  ⟨3756559,4023898⟩,
  ⟨3756500,4023843⟩,
  ⟨3756442,4023788⟩,
  ⟨3756383,4023734⟩,
  ⟨3756325,4023679⟩,
  ⟨3756266,4023625⟩,
  ⟨3756207,4023570⟩,
  ⟨3756149,4023515⟩,
  ⟨3756090,4023461⟩,
  ⟨3756032,4023406⟩,
  ⟨3755973,4023352⟩,
  ⟨3755914,4023297⟩,
  ⟨3755856,4023242⟩,
  ⟨3755797,4023188⟩,
  ⟨3755739,4023133⟩,
  ⟨3755680,4023079⟩,
  ⟨3755622,4023024⟩,
  ⟨3755563,4022970⟩,
  ⟨3755504,4022915⟩,
  ⟨3755446,4022860⟩,
  ⟨3755387,4022806⟩,
  ⟨3755329,4022751⟩,
  ⟨3755270,4022697⟩,
  ⟨3755212,4022642⟩,
  ⟨3755153,4022588⟩
]

theorem screenA433200Block08608_08640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08608 screenA433200Boundary08640 screenA433200Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8608 screenA433200Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08640_08672 : List CellEndpoint := [
  ⟨3755095,4022533⟩,
  ⟨3755036,4022479⟩,
  ⟨3754978,4022424⟩,
  ⟨3754919,4022370⟩,
  ⟨3754861,4022315⟩,
  ⟨3754802,4022261⟩,
  ⟨3754744,4022206⟩,
  ⟨3754685,4022152⟩,
  ⟨3754627,4022098⟩,
  ⟨3754568,4022043⟩,
  ⟨3754510,4021989⟩,
  ⟨3754452,4021934⟩,
  ⟨3754393,4021880⟩,
  ⟨3754335,4021825⟩,
  ⟨3754276,4021771⟩,
  ⟨3754218,4021716⟩,
  ⟨3754159,4021662⟩,
  ⟨3754101,4021608⟩,
  ⟨3754043,4021553⟩,
  ⟨3753984,4021499⟩,
  ⟨3753926,4021444⟩,
  ⟨3753867,4021390⟩,
  ⟨3753809,4021336⟩,
  ⟨3753751,4021281⟩,
  ⟨3753692,4021227⟩,
  ⟨3753634,4021173⟩,
  ⟨3753576,4021118⟩,
  ⟨3753517,4021064⟩,
  ⟨3753459,4021009⟩,
  ⟨3753401,4020955⟩,
  ⟨3753342,4020901⟩,
  ⟨3753284,4020846⟩
]

theorem screenA433200Block08640_08672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08640 screenA433200Boundary08672 screenA433200Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8640 screenA433200Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08672_08704 : List CellEndpoint := [
  ⟨3753226,4020792⟩,
  ⟨3753167,4020738⟩,
  ⟨3753109,4020683⟩,
  ⟨3753051,4020629⟩,
  ⟨3752992,4020575⟩,
  ⟨3752934,4020521⟩,
  ⟨3752876,4020466⟩,
  ⟨3752817,4020412⟩,
  ⟨3752759,4020358⟩,
  ⟨3752701,4020303⟩,
  ⟨3752643,4020249⟩,
  ⟨3752584,4020195⟩,
  ⟨3752526,4020141⟩,
  ⟨3752468,4020086⟩,
  ⟨3752410,4020032⟩,
  ⟨3752351,4019978⟩,
  ⟨3752293,4019924⟩,
  ⟨3752235,4019869⟩,
  ⟨3752177,4019815⟩,
  ⟨3752119,4019761⟩,
  ⟨3752060,4019707⟩,
  ⟨3752002,4019653⟩,
  ⟨3751944,4019598⟩,
  ⟨3751886,4019544⟩,
  ⟨3751828,4019490⟩,
  ⟨3751769,4019436⟩,
  ⟨3751711,4019382⟩,
  ⟨3751653,4019327⟩,
  ⟨3751595,4019273⟩,
  ⟨3751537,4019219⟩,
  ⟨3751479,4019165⟩,
  ⟨3751420,4019111⟩
]

theorem screenA433200Block08672_08704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08672 screenA433200Boundary08704 screenA433200Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8672 screenA433200Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08192_08256 : List CellEndpoint := screenA433200Rows08192_08224++screenA433200Rows08224_08256
theorem screenA433200Block08192_08256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary08256 screenA433200Rows08192_08256 :=
  screenA433200Block08192_08224.append screenA433200Block08224_08256

def screenA433200Rows08256_08320 : List CellEndpoint := screenA433200Rows08256_08288++screenA433200Rows08288_08320
theorem screenA433200Block08256_08320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08256 screenA433200Boundary08320 screenA433200Rows08256_08320 :=
  screenA433200Block08256_08288.append screenA433200Block08288_08320

def screenA433200Rows08192_08320 : List CellEndpoint := screenA433200Rows08192_08256++screenA433200Rows08256_08320
theorem screenA433200Block08192_08320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary08320 screenA433200Rows08192_08320 :=
  screenA433200Block08192_08256.append screenA433200Block08256_08320

def screenA433200Rows08320_08384 : List CellEndpoint := screenA433200Rows08320_08352++screenA433200Rows08352_08384
theorem screenA433200Block08320_08384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08320 screenA433200Boundary08384 screenA433200Rows08320_08384 :=
  screenA433200Block08320_08352.append screenA433200Block08352_08384

def screenA433200Rows08384_08448 : List CellEndpoint := screenA433200Rows08384_08416++screenA433200Rows08416_08448
theorem screenA433200Block08384_08448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08384 screenA433200Boundary08448 screenA433200Rows08384_08448 :=
  screenA433200Block08384_08416.append screenA433200Block08416_08448

def screenA433200Rows08320_08448 : List CellEndpoint := screenA433200Rows08320_08384++screenA433200Rows08384_08448
theorem screenA433200Block08320_08448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08320 screenA433200Boundary08448 screenA433200Rows08320_08448 :=
  screenA433200Block08320_08384.append screenA433200Block08384_08448

def screenA433200Rows08192_08448 : List CellEndpoint := screenA433200Rows08192_08320++screenA433200Rows08320_08448
theorem screenA433200Block08192_08448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary08448 screenA433200Rows08192_08448 :=
  screenA433200Block08192_08320.append screenA433200Block08320_08448

def screenA433200Rows08448_08512 : List CellEndpoint := screenA433200Rows08448_08480++screenA433200Rows08480_08512
theorem screenA433200Block08448_08512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08448 screenA433200Boundary08512 screenA433200Rows08448_08512 :=
  screenA433200Block08448_08480.append screenA433200Block08480_08512

def screenA433200Rows08512_08576 : List CellEndpoint := screenA433200Rows08512_08544++screenA433200Rows08544_08576
theorem screenA433200Block08512_08576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08512 screenA433200Boundary08576 screenA433200Rows08512_08576 :=
  screenA433200Block08512_08544.append screenA433200Block08544_08576

def screenA433200Rows08448_08576 : List CellEndpoint := screenA433200Rows08448_08512++screenA433200Rows08512_08576
theorem screenA433200Block08448_08576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08448 screenA433200Boundary08576 screenA433200Rows08448_08576 :=
  screenA433200Block08448_08512.append screenA433200Block08512_08576

def screenA433200Rows08576_08640 : List CellEndpoint := screenA433200Rows08576_08608++screenA433200Rows08608_08640
theorem screenA433200Block08576_08640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08576 screenA433200Boundary08640 screenA433200Rows08576_08640 :=
  screenA433200Block08576_08608.append screenA433200Block08608_08640

def screenA433200Rows08640_08704 : List CellEndpoint := screenA433200Rows08640_08672++screenA433200Rows08672_08704
theorem screenA433200Block08640_08704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08640 screenA433200Boundary08704 screenA433200Rows08640_08704 :=
  screenA433200Block08640_08672.append screenA433200Block08672_08704

def screenA433200Rows08576_08704 : List CellEndpoint := screenA433200Rows08576_08640++screenA433200Rows08640_08704
theorem screenA433200Block08576_08704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08576 screenA433200Boundary08704 screenA433200Rows08576_08704 :=
  screenA433200Block08576_08640.append screenA433200Block08640_08704

def screenA433200Rows08448_08704 : List CellEndpoint := screenA433200Rows08448_08576++screenA433200Rows08576_08704
theorem screenA433200Block08448_08704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08448 screenA433200Boundary08704 screenA433200Rows08448_08704 :=
  screenA433200Block08448_08576.append screenA433200Block08576_08704

def screenA433200Rows08192_08704 : List CellEndpoint := screenA433200Rows08192_08448++screenA433200Rows08448_08704
theorem screenA433200Block08192_08704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary08704 screenA433200Rows08192_08704 :=
  screenA433200Block08192_08448.append screenA433200Block08448_08704

end V8.RealModel.ScreenGrid
