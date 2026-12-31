import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows12288_12320 : List CellEndpoint := [
  ⟨3638035,3915603⟩,
  ⟨3637992,3915564⟩,
  ⟨3637949,3915525⟩,
  ⟨3637906,3915486⟩,
  ⟨3637862,3915446⟩,
  ⟨3637819,3915407⟩,
  ⟨3637776,3915368⟩,
  ⟨3637733,3915329⟩,
  ⟨3637690,3915289⟩,
  ⟨3637646,3915250⟩,
  ⟨3637603,3915211⟩,
  ⟨3637560,3915172⟩,
  ⟨3637517,3915133⟩,
  ⟨3637474,3915093⟩,
  ⟨3637431,3915054⟩,
  ⟨3637387,3915015⟩,
  ⟨3637344,3914976⟩,
  ⟨3637301,3914936⟩,
  ⟨3637258,3914897⟩,
  ⟨3637215,3914858⟩,
  ⟨3637172,3914819⟩,
  ⟨3637128,3914780⟩,
  ⟨3637085,3914740⟩,
  ⟨3637042,3914701⟩,
  ⟨3636999,3914662⟩,
  ⟨3636956,3914623⟩,
  ⟨3636913,3914584⟩,
  ⟨3636870,3914544⟩,
  ⟨3636826,3914505⟩,
  ⟨3636783,3914466⟩,
  ⟨3636740,3914427⟩,
  ⟨3636697,3914388⟩
]

theorem screenB552400Block12288_12320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary12320 screenB552400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12288 screenB552400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12320_12352 : List CellEndpoint := [
  ⟨3636654,3914348⟩,
  ⟨3636611,3914309⟩,
  ⟨3636568,3914270⟩,
  ⟨3636525,3914231⟩,
  ⟨3636482,3914192⟩,
  ⟨3636438,3914153⟩,
  ⟨3636395,3914113⟩,
  ⟨3636352,3914074⟩,
  ⟨3636309,3914035⟩,
  ⟨3636266,3913996⟩,
  ⟨3636223,3913957⟩,
  ⟨3636180,3913918⟩,
  ⟨3636137,3913879⟩,
  ⟨3636094,3913839⟩,
  ⟨3636051,3913800⟩,
  ⟨3636008,3913761⟩,
  ⟨3635964,3913722⟩,
  ⟨3635921,3913683⟩,
  ⟨3635878,3913644⟩,
  ⟨3635835,3913605⟩,
  ⟨3635792,3913566⟩,
  ⟨3635749,3913526⟩,
  ⟨3635706,3913487⟩,
  ⟨3635663,3913448⟩,
  ⟨3635620,3913409⟩,
  ⟨3635577,3913370⟩,
  ⟨3635534,3913331⟩,
  ⟨3635491,3913292⟩,
  ⟨3635448,3913253⟩,
  ⟨3635405,3913214⟩,
  ⟨3635362,3913175⟩,
  ⟨3635319,3913135⟩
]

theorem screenB552400Block12320_12352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12320 screenB552400Boundary12352 screenB552400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12320 screenB552400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12352_12384 : List CellEndpoint := [
  ⟨3635276,3913096⟩,
  ⟨3635233,3913057⟩,
  ⟨3635190,3913018⟩,
  ⟨3635147,3912979⟩,
  ⟨3635104,3912940⟩,
  ⟨3635061,3912901⟩,
  ⟨3635018,3912862⟩,
  ⟨3634975,3912823⟩,
  ⟨3634932,3912784⟩,
  ⟨3634889,3912745⟩,
  ⟨3634846,3912706⟩,
  ⟨3634802,3912667⟩,
  ⟨3634759,3912628⟩,
  ⟨3634716,3912588⟩,
  ⟨3634674,3912549⟩,
  ⟨3634631,3912510⟩,
  ⟨3634588,3912471⟩,
  ⟨3634545,3912432⟩,
  ⟨3634502,3912393⟩,
  ⟨3634459,3912354⟩,
  ⟨3634416,3912315⟩,
  ⟨3634373,3912276⟩,
  ⟨3634330,3912237⟩,
  ⟨3634287,3912198⟩,
  ⟨3634244,3912159⟩,
  ⟨3634201,3912120⟩,
  ⟨3634158,3912081⟩,
  ⟨3634115,3912042⟩,
  ⟨3634072,3912003⟩,
  ⟨3634029,3911964⟩,
  ⟨3633986,3911925⟩,
  ⟨3633943,3911886⟩
]

theorem screenB552400Block12352_12384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12352 screenB552400Boundary12384 screenB552400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12352 screenB552400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12384_12416 : List CellEndpoint := [
  ⟨3633900,3911847⟩,
  ⟨3633857,3911808⟩,
  ⟨3633814,3911769⟩,
  ⟨3633771,3911730⟩,
  ⟨3633728,3911691⟩,
  ⟨3633685,3911652⟩,
  ⟨3633643,3911613⟩,
  ⟨3633600,3911574⟩,
  ⟨3633557,3911535⟩,
  ⟨3633514,3911496⟩,
  ⟨3633471,3911457⟩,
  ⟨3633428,3911418⟩,
  ⟨3633385,3911379⟩,
  ⟨3633342,3911340⟩,
  ⟨3633299,3911301⟩,
  ⟨3633256,3911263⟩,
  ⟨3633213,3911224⟩,
  ⟨3633171,3911185⟩,
  ⟨3633128,3911146⟩,
  ⟨3633085,3911107⟩,
  ⟨3633042,3911068⟩,
  ⟨3632999,3911029⟩,
  ⟨3632956,3910990⟩,
  ⟨3632913,3910951⟩,
  ⟨3632870,3910912⟩,
  ⟨3632828,3910873⟩,
  ⟨3632785,3910834⟩,
  ⟨3632742,3910795⟩,
  ⟨3632699,3910756⟩,
  ⟨3632656,3910717⟩,
  ⟨3632613,3910679⟩,
  ⟨3632570,3910640⟩
]

theorem screenB552400Block12384_12416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12384 screenB552400Boundary12416 screenB552400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12384 screenB552400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12416_12448 : List CellEndpoint := [
  ⟨3632528,3910601⟩,
  ⟨3632485,3910562⟩,
  ⟨3632442,3910523⟩,
  ⟨3632399,3910484⟩,
  ⟨3632356,3910445⟩,
  ⟨3632313,3910406⟩,
  ⟨3632270,3910367⟩,
  ⟨3632228,3910328⟩,
  ⟨3632185,3910290⟩,
  ⟨3632142,3910251⟩,
  ⟨3632099,3910212⟩,
  ⟨3632056,3910173⟩,
  ⟨3632014,3910134⟩,
  ⟨3631971,3910095⟩,
  ⟨3631928,3910056⟩,
  ⟨3631885,3910017⟩,
  ⟨3631842,3909979⟩,
  ⟨3631799,3909940⟩,
  ⟨3631757,3909901⟩,
  ⟨3631714,3909862⟩,
  ⟨3631671,3909823⟩,
  ⟨3631628,3909784⟩,
  ⟨3631585,3909746⟩,
  ⟨3631543,3909707⟩,
  ⟨3631500,3909668⟩,
  ⟨3631457,3909629⟩,
  ⟨3631414,3909590⟩,
  ⟨3631371,3909551⟩,
  ⟨3631329,3909512⟩,
  ⟨3631286,3909474⟩,
  ⟨3631243,3909435⟩,
  ⟨3631200,3909396⟩
]

theorem screenB552400Block12416_12448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12416 screenB552400Boundary12448 screenB552400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12416 screenB552400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12448_12480 : List CellEndpoint := [
  ⟨3631158,3909357⟩,
  ⟨3631115,3909318⟩,
  ⟨3631072,3909280⟩,
  ⟨3631029,3909241⟩,
  ⟨3630987,3909202⟩,
  ⟨3630944,3909163⟩,
  ⟨3630901,3909124⟩,
  ⟨3630858,3909086⟩,
  ⟨3630816,3909047⟩,
  ⟨3630773,3909008⟩,
  ⟨3630730,3908969⟩,
  ⟨3630687,3908930⟩,
  ⟨3630645,3908892⟩,
  ⟨3630602,3908853⟩,
  ⟨3630559,3908814⟩,
  ⟨3630516,3908775⟩,
  ⟨3630474,3908737⟩,
  ⟨3630431,3908698⟩,
  ⟨3630388,3908659⟩,
  ⟨3630346,3908620⟩,
  ⟨3630303,3908581⟩,
  ⟨3630260,3908543⟩,
  ⟨3630217,3908504⟩,
  ⟨3630175,3908465⟩,
  ⟨3630132,3908426⟩,
  ⟨3630089,3908388⟩,
  ⟨3630047,3908349⟩,
  ⟨3630004,3908310⟩,
  ⟨3629961,3908271⟩,
  ⟨3629918,3908233⟩,
  ⟨3629876,3908194⟩,
  ⟨3629833,3908155⟩
]

theorem screenB552400Block12448_12480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12448 screenB552400Boundary12480 screenB552400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12448 screenB552400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12480_12512 : List CellEndpoint := [
  ⟨3629790,3908117⟩,
  ⟨3629748,3908078⟩,
  ⟨3629705,3908039⟩,
  ⟨3629662,3908000⟩,
  ⟨3629620,3907962⟩,
  ⟨3629577,3907923⟩,
  ⟨3629534,3907884⟩,
  ⟨3629492,3907845⟩,
  ⟨3629449,3907807⟩,
  ⟨3629406,3907768⟩,
  ⟨3629364,3907729⟩,
  ⟨3629321,3907691⟩,
  ⟨3629278,3907652⟩,
  ⟨3629236,3907613⟩,
  ⟨3629193,3907575⟩,
  ⟨3629151,3907536⟩,
  ⟨3629108,3907497⟩,
  ⟨3629065,3907459⟩,
  ⟨3629023,3907420⟩,
  ⟨3628980,3907381⟩,
  ⟨3628937,3907343⟩,
  ⟨3628895,3907304⟩,
  ⟨3628852,3907265⟩,
  ⟨3628810,3907227⟩,
  ⟨3628767,3907188⟩,
  ⟨3628724,3907149⟩,
  ⟨3628682,3907111⟩,
  ⟨3628639,3907072⟩,
  ⟨3628596,3907033⟩,
  ⟨3628554,3906995⟩,
  ⟨3628511,3906956⟩,
  ⟨3628469,3906917⟩
]

theorem screenB552400Block12480_12512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12480 screenB552400Boundary12512 screenB552400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12480 screenB552400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12512_12544 : List CellEndpoint := [
  ⟨3628426,3906879⟩,
  ⟨3628383,3906840⟩,
  ⟨3628341,3906801⟩,
  ⟨3628298,3906763⟩,
  ⟨3628256,3906724⟩,
  ⟨3628213,3906686⟩,
  ⟨3628171,3906647⟩,
  ⟨3628128,3906608⟩,
  ⟨3628085,3906570⟩,
  ⟨3628043,3906531⟩,
  ⟨3628000,3906492⟩,
  ⟨3627958,3906454⟩,
  ⟨3627915,3906415⟩,
  ⟨3627873,3906377⟩,
  ⟨3627830,3906338⟩,
  ⟨3627787,3906299⟩,
  ⟨3627745,3906261⟩,
  ⟨3627702,3906222⟩,
  ⟨3627660,3906184⟩,
  ⟨3627617,3906145⟩,
  ⟨3627575,3906106⟩,
  ⟨3627532,3906068⟩,
  ⟨3627490,3906029⟩,
  ⟨3627447,3905991⟩,
  ⟨3627405,3905952⟩,
  ⟨3627362,3905914⟩,
  ⟨3627320,3905875⟩,
  ⟨3627277,3905836⟩,
  ⟨3627234,3905798⟩,
  ⟨3627192,3905759⟩,
  ⟨3627149,3905721⟩,
  ⟨3627107,3905682⟩
]

theorem screenB552400Block12512_12544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12512 screenB552400Boundary12544 screenB552400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12512 screenB552400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12544_12576 : List CellEndpoint := [
  ⟨3627064,3905644⟩,
  ⟨3627022,3905605⟩,
  ⟨3626979,3905567⟩,
  ⟨3626937,3905528⟩,
  ⟨3626894,3905489⟩,
  ⟨3626852,3905451⟩,
  ⟨3626809,3905412⟩,
  ⟨3626767,3905374⟩,
  ⟨3626725,3905335⟩,
  ⟨3626682,3905297⟩,
  ⟨3626640,3905258⟩,
  ⟨3626597,3905220⟩,
  ⟨3626555,3905181⟩,
  ⟨3626512,3905143⟩,
  ⟨3626470,3905104⟩,
  ⟨3626427,3905066⟩,
  ⟨3626385,3905027⟩,
  ⟨3626342,3904989⟩,
  ⟨3626300,3904950⟩,
  ⟨3626257,3904912⟩,
  ⟨3626215,3904873⟩,
  ⟨3626172,3904835⟩,
  ⟨3626130,3904796⟩,
  ⟨3626088,3904758⟩,
  ⟨3626045,3904719⟩,
  ⟨3626003,3904681⟩,
  ⟨3625960,3904642⟩,
  ⟨3625918,3904604⟩,
  ⟨3625875,3904565⟩,
  ⟨3625833,3904527⟩,
  ⟨3625790,3904488⟩,
  ⟨3625748,3904450⟩
]

theorem screenB552400Block12544_12576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12544 screenB552400Boundary12576 screenB552400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12544 screenB552400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12576_12608 : List CellEndpoint := [
  ⟨3625706,3904411⟩,
  ⟨3625663,3904373⟩,
  ⟨3625621,3904334⟩,
  ⟨3625578,3904296⟩,
  ⟨3625536,3904258⟩,
  ⟨3625494,3904219⟩,
  ⟨3625451,3904181⟩,
  ⟨3625409,3904142⟩,
  ⟨3625366,3904104⟩,
  ⟨3625324,3904065⟩,
  ⟨3625282,3904027⟩,
  ⟨3625239,3903988⟩,
  ⟨3625197,3903950⟩,
  ⟨3625154,3903912⟩,
  ⟨3625112,3903873⟩,
  ⟨3625070,3903835⟩,
  ⟨3625027,3903796⟩,
  ⟨3624985,3903758⟩,
  ⟨3624943,3903719⟩,
  ⟨3624900,3903681⟩,
  ⟨3624858,3903643⟩,
  ⟨3624815,3903604⟩,
  ⟨3624773,3903566⟩,
  ⟨3624731,3903527⟩,
  ⟨3624688,3903489⟩,
  ⟨3624646,3903451⟩,
  ⟨3624604,3903412⟩,
  ⟨3624561,3903374⟩,
  ⟨3624519,3903335⟩,
  ⟨3624477,3903297⟩,
  ⟨3624434,3903259⟩,
  ⟨3624392,3903220⟩
]

theorem screenB552400Block12576_12608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12576 screenB552400Boundary12608 screenB552400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12576 screenB552400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12608_12640 : List CellEndpoint := [
  ⟨3624350,3903182⟩,
  ⟨3624307,3903144⟩,
  ⟨3624265,3903105⟩,
  ⟨3624223,3903067⟩,
  ⟨3624180,3903028⟩,
  ⟨3624138,3902990⟩,
  ⟨3624096,3902952⟩,
  ⟨3624053,3902913⟩,
  ⟨3624011,3902875⟩,
  ⟨3623969,3902837⟩,
  ⟨3623926,3902798⟩,
  ⟨3623884,3902760⟩,
  ⟨3623842,3902722⟩,
  ⟨3623799,3902683⟩,
  ⟨3623757,3902645⟩,
  ⟨3623715,3902607⟩,
  ⟨3623672,3902568⟩,
  ⟨3623630,3902530⟩,
  ⟨3623588,3902492⟩,
  ⟨3623546,3902453⟩,
  ⟨3623503,3902415⟩,
  ⟨3623461,3902377⟩,
  ⟨3623419,3902338⟩,
  ⟨3623377,3902300⟩,
  ⟨3623334,3902262⟩,
  ⟨3623292,3902223⟩,
  ⟨3623250,3902185⟩,
  ⟨3623207,3902147⟩,
  ⟨3623165,3902108⟩,
  ⟨3623123,3902070⟩,
  ⟨3623081,3902032⟩,
  ⟨3623038,3901993⟩
]

theorem screenB552400Block12608_12640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12608 screenB552400Boundary12640 screenB552400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12608 screenB552400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12640_12672 : List CellEndpoint := [
  ⟨3622996,3901955⟩,
  ⟨3622954,3901917⟩,
  ⟨3622912,3901879⟩,
  ⟨3622869,3901840⟩,
  ⟨3622827,3901802⟩,
  ⟨3622785,3901764⟩,
  ⟨3622743,3901725⟩,
  ⟨3622700,3901687⟩,
  ⟨3622658,3901649⟩,
  ⟨3622616,3901611⟩,
  ⟨3622574,3901572⟩,
  ⟨3622531,3901534⟩,
  ⟨3622489,3901496⟩,
  ⟨3622447,3901458⟩,
  ⟨3622405,3901419⟩,
  ⟨3622363,3901381⟩,
  ⟨3622320,3901343⟩,
  ⟨3622278,3901305⟩,
  ⟨3622236,3901266⟩,
  ⟨3622194,3901228⟩,
  ⟨3622152,3901190⟩,
  ⟨3622109,3901152⟩,
  ⟨3622067,3901113⟩,
  ⟨3622025,3901075⟩,
  ⟨3621983,3901037⟩,
  ⟨3621941,3900999⟩,
  ⟨3621898,3900961⟩,
  ⟨3621856,3900922⟩,
  ⟨3621814,3900884⟩,
  ⟨3621772,3900846⟩,
  ⟨3621730,3900808⟩,
  ⟨3621688,3900769⟩
]

theorem screenB552400Block12640_12672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12640 screenB552400Boundary12672 screenB552400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12640 screenB552400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12672_12704 : List CellEndpoint := [
  ⟨3621645,3900731⟩,
  ⟨3621603,3900693⟩,
  ⟨3621561,3900655⟩,
  ⟨3621519,3900617⟩,
  ⟨3621477,3900578⟩,
  ⟨3621435,3900540⟩,
  ⟨3621392,3900502⟩,
  ⟨3621350,3900464⟩,
  ⟨3621308,3900426⟩,
  ⟨3621266,3900388⟩,
  ⟨3621224,3900349⟩,
  ⟨3621182,3900311⟩,
  ⟨3621140,3900273⟩,
  ⟨3621097,3900235⟩,
  ⟨3621055,3900197⟩,
  ⟨3621013,3900158⟩,
  ⟨3620971,3900120⟩,
  ⟨3620929,3900082⟩,
  ⟨3620887,3900044⟩,
  ⟨3620845,3900006⟩,
  ⟨3620802,3899968⟩,
  ⟨3620760,3899930⟩,
  ⟨3620718,3899891⟩,
  ⟨3620676,3899853⟩,
  ⟨3620634,3899815⟩,
  ⟨3620592,3899777⟩,
  ⟨3620550,3899739⟩,
  ⟨3620508,3899701⟩,
  ⟨3620466,3899663⟩,
  ⟨3620424,3899624⟩,
  ⟨3620381,3899586⟩,
  ⟨3620339,3899548⟩
]

theorem screenB552400Block12672_12704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12672 screenB552400Boundary12704 screenB552400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12672 screenB552400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12704_12736 : List CellEndpoint := [
  ⟨3620297,3899510⟩,
  ⟨3620255,3899472⟩,
  ⟨3620213,3899434⟩,
  ⟨3620171,3899396⟩,
  ⟨3620129,3899358⟩,
  ⟨3620087,3899319⟩,
  ⟨3620045,3899281⟩,
  ⟨3620003,3899243⟩,
  ⟨3619961,3899205⟩,
  ⟨3619919,3899167⟩,
  ⟨3619877,3899129⟩,
  ⟨3619835,3899091⟩,
  ⟨3619792,3899053⟩,
  ⟨3619750,3899015⟩,
  ⟨3619708,3898977⟩,
  ⟨3619666,3898939⟩,
  ⟨3619624,3898900⟩,
  ⟨3619582,3898862⟩,
  ⟨3619540,3898824⟩,
  ⟨3619498,3898786⟩,
  ⟨3619456,3898748⟩,
  ⟨3619414,3898710⟩,
  ⟨3619372,3898672⟩,
  ⟨3619330,3898634⟩,
  ⟨3619288,3898596⟩,
  ⟨3619246,3898558⟩,
  ⟨3619204,3898520⟩,
  ⟨3619162,3898482⟩,
  ⟨3619120,3898444⟩,
  ⟨3619078,3898406⟩,
  ⟨3619036,3898368⟩,
  ⟨3618994,3898330⟩
]

theorem screenB552400Block12704_12736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12704 screenB552400Boundary12736 screenB552400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12704 screenB552400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12736_12768 : List CellEndpoint := [
  ⟨3618952,3898292⟩,
  ⟨3618910,3898254⟩,
  ⟨3618868,3898216⟩,
  ⟨3618826,3898177⟩,
  ⟨3618784,3898139⟩,
  ⟨3618742,3898101⟩,
  ⟨3618700,3898063⟩,
  ⟨3618658,3898025⟩,
  ⟨3618616,3897987⟩,
  ⟨3618574,3897949⟩,
  ⟨3618532,3897911⟩,
  ⟨3618490,3897873⟩,
  ⟨3618448,3897835⟩,
  ⟨3618406,3897797⟩,
  ⟨3618364,3897759⟩,
  ⟨3618322,3897721⟩,
  ⟨3618280,3897683⟩,
  ⟨3618238,3897645⟩,
  ⟨3618196,3897607⟩,
  ⟨3618155,3897569⟩,
  ⟨3618113,3897531⟩,
  ⟨3618071,3897493⟩,
  ⟨3618029,3897455⟩,
  ⟨3617987,3897417⟩,
  ⟨3617945,3897380⟩,
  ⟨3617903,3897342⟩,
  ⟨3617861,3897304⟩,
  ⟨3617819,3897266⟩,
  ⟨3617777,3897228⟩,
  ⟨3617735,3897190⟩,
  ⟨3617693,3897152⟩,
  ⟨3617651,3897114⟩
]

theorem screenB552400Block12736_12768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12736 screenB552400Boundary12768 screenB552400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12736 screenB552400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12768_12800 : List CellEndpoint := [
  ⟨3617609,3897076⟩,
  ⟨3617567,3897038⟩,
  ⟨3617526,3897000⟩,
  ⟨3617484,3896962⟩,
  ⟨3617442,3896924⟩,
  ⟨3617400,3896886⟩,
  ⟨3617358,3896848⟩,
  ⟨3617316,3896810⟩,
  ⟨3617274,3896772⟩,
  ⟨3617232,3896734⟩,
  ⟨3617190,3896696⟩,
  ⟨3617148,3896659⟩,
  ⟨3617107,3896621⟩,
  ⟨3617065,3896583⟩,
  ⟨3617023,3896545⟩,
  ⟨3616981,3896507⟩,
  ⟨3616939,3896469⟩,
  ⟨3616897,3896431⟩,
  ⟨3616855,3896393⟩,
  ⟨3616813,3896355⟩,
  ⟨3616772,3896317⟩,
  ⟨3616730,3896279⟩,
  ⟨3616688,3896242⟩,
  ⟨3616646,3896204⟩,
  ⟨3616604,3896166⟩,
  ⟨3616562,3896128⟩,
  ⟨3616520,3896090⟩,
  ⟨3616479,3896052⟩,
  ⟨3616437,3896014⟩,
  ⟨3616395,3895976⟩,
  ⟨3616353,3895939⟩,
  ⟨3616311,3895901⟩
]

theorem screenB552400Block12768_12800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12768 screenB552400Boundary12800 screenB552400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12768 screenB552400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12800_12832 : List CellEndpoint := [
  ⟨3616269,3895863⟩,
  ⟨3616227,3895825⟩,
  ⟨3616186,3895787⟩,
  ⟨3616144,3895749⟩,
  ⟨3616102,3895711⟩,
  ⟨3616060,3895673⟩,
  ⟨3616018,3895636⟩,
  ⟨3615976,3895598⟩,
  ⟨3615935,3895560⟩,
  ⟨3615893,3895522⟩,
  ⟨3615851,3895484⟩,
  ⟨3615809,3895446⟩,
  ⟨3615767,3895409⟩,
  ⟨3615726,3895371⟩,
  ⟨3615684,3895333⟩,
  ⟨3615642,3895295⟩,
  ⟨3615600,3895257⟩,
  ⟨3615558,3895219⟩,
  ⟨3615517,3895182⟩,
  ⟨3615475,3895144⟩,
  ⟨3615433,3895106⟩,
  ⟨3615391,3895068⟩,
  ⟨3615349,3895030⟩,
  ⟨3615308,3894993⟩,
  ⟨3615266,3894955⟩,
  ⟨3615224,3894917⟩,
  ⟨3615182,3894879⟩,
  ⟨3615141,3894841⟩,
  ⟨3615099,3894804⟩,
  ⟨3615057,3894766⟩,
  ⟨3615015,3894728⟩,
  ⟨3614974,3894690⟩
]

theorem screenB552400Block12800_12832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12800 screenB552400Boundary12832 screenB552400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12800 screenB552400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12832_12864 : List CellEndpoint := [
  ⟨3614932,3894652⟩,
  ⟨3614890,3894615⟩,
  ⟨3614848,3894577⟩,
  ⟨3614807,3894539⟩,
  ⟨3614765,3894501⟩,
  ⟨3614723,3894464⟩,
  ⟨3614681,3894426⟩,
  ⟨3614640,3894388⟩,
  ⟨3614598,3894350⟩,
  ⟨3614556,3894312⟩,
  ⟨3614514,3894275⟩,
  ⟨3614473,3894237⟩,
  ⟨3614431,3894199⟩,
  ⟨3614389,3894161⟩,
  ⟨3614347,3894124⟩,
  ⟨3614306,3894086⟩,
  ⟨3614264,3894048⟩,
  ⟨3614222,3894011⟩,
  ⟨3614181,3893973⟩,
  ⟨3614139,3893935⟩,
  ⟨3614097,3893897⟩,
  ⟨3614056,3893860⟩,
  ⟨3614014,3893822⟩,
  ⟨3613972,3893784⟩,
  ⟨3613930,3893746⟩,
  ⟨3613889,3893709⟩,
  ⟨3613847,3893671⟩,
  ⟨3613805,3893633⟩,
  ⟨3613764,3893596⟩,
  ⟨3613722,3893558⟩,
  ⟨3613680,3893520⟩,
  ⟨3613639,3893482⟩
]

theorem screenB552400Block12832_12864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12832 screenB552400Boundary12864 screenB552400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12832 screenB552400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12864_12896 : List CellEndpoint := [
  ⟨3613597,3893445⟩,
  ⟨3613555,3893407⟩,
  ⟨3613514,3893369⟩,
  ⟨3613472,3893332⟩,
  ⟨3613430,3893294⟩,
  ⟨3613389,3893256⟩,
  ⟨3613347,3893219⟩,
  ⟨3613305,3893181⟩,
  ⟨3613264,3893143⟩,
  ⟨3613222,3893106⟩,
  ⟨3613180,3893068⟩,
  ⟨3613139,3893030⟩,
  ⟨3613097,3892993⟩,
  ⟨3613056,3892955⟩,
  ⟨3613014,3892917⟩,
  ⟨3612972,3892880⟩,
  ⟨3612931,3892842⟩,
  ⟨3612889,3892804⟩,
  ⟨3612847,3892767⟩,
  ⟨3612806,3892729⟩,
  ⟨3612764,3892691⟩,
  ⟨3612723,3892654⟩,
  ⟨3612681,3892616⟩,
  ⟨3612639,3892578⟩,
  ⟨3612598,3892541⟩,
  ⟨3612556,3892503⟩,
  ⟨3612515,3892465⟩,
  ⟨3612473,3892428⟩,
  ⟨3612431,3892390⟩,
  ⟨3612390,3892353⟩,
  ⟨3612348,3892315⟩,
  ⟨3612307,3892277⟩
]

theorem screenB552400Block12864_12896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12864 screenB552400Boundary12896 screenB552400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12864 screenB552400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12896_12928 : List CellEndpoint := [
  ⟨3612265,3892240⟩,
  ⟨3612223,3892202⟩,
  ⟨3612182,3892164⟩,
  ⟨3612140,3892127⟩,
  ⟨3612099,3892089⟩,
  ⟨3612057,3892052⟩,
  ⟨3612016,3892014⟩,
  ⟨3611974,3891976⟩,
  ⟨3611932,3891939⟩,
  ⟨3611891,3891901⟩,
  ⟨3611849,3891864⟩,
  ⟨3611808,3891826⟩,
  ⟨3611766,3891789⟩,
  ⟨3611725,3891751⟩,
  ⟨3611683,3891713⟩,
  ⟨3611642,3891676⟩,
  ⟨3611600,3891638⟩,
  ⟨3611558,3891601⟩,
  ⟨3611517,3891563⟩,
  ⟨3611475,3891526⟩,
  ⟨3611434,3891488⟩,
  ⟨3611392,3891450⟩,
  ⟨3611351,3891413⟩,
  ⟨3611309,3891375⟩,
  ⟨3611268,3891338⟩,
  ⟨3611226,3891300⟩,
  ⟨3611185,3891263⟩,
  ⟨3611143,3891225⟩,
  ⟨3611102,3891188⟩,
  ⟨3611060,3891150⟩,
  ⟨3611019,3891112⟩,
  ⟨3610977,3891075⟩
]

theorem screenB552400Block12896_12928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12896 screenB552400Boundary12928 screenB552400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12896 screenB552400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12928_12960 : List CellEndpoint := [
  ⟨3610935,3891037⟩,
  ⟨3610894,3891000⟩,
  ⟨3610852,3890962⟩,
  ⟨3610811,3890925⟩,
  ⟨3610769,3890887⟩,
  ⟨3610728,3890850⟩,
  ⟨3610686,3890812⟩,
  ⟨3610645,3890775⟩,
  ⟨3610603,3890737⟩,
  ⟨3610562,3890700⟩,
  ⟨3610520,3890662⟩,
  ⟨3610479,3890625⟩,
  ⟨3610437,3890587⟩,
  ⟨3610396,3890550⟩,
  ⟨3610355,3890512⟩,
  ⟨3610313,3890475⟩,
  ⟨3610272,3890437⟩,
  ⟨3610230,3890400⟩,
  ⟨3610189,3890362⟩,
  ⟨3610147,3890325⟩,
  ⟨3610106,3890287⟩,
  ⟨3610064,3890250⟩,
  ⟨3610023,3890212⟩,
  ⟨3609981,3890175⟩,
  ⟨3609940,3890137⟩,
  ⟨3609898,3890100⟩,
  ⟨3609857,3890062⟩,
  ⟨3609816,3890025⟩,
  ⟨3609774,3889987⟩,
  ⟨3609733,3889950⟩,
  ⟨3609691,3889913⟩,
  ⟨3609650,3889875⟩
]

theorem screenB552400Block12928_12960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12928 screenB552400Boundary12960 screenB552400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12928 screenB552400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12960_12992 : List CellEndpoint := [
  ⟨3609608,3889838⟩,
  ⟨3609567,3889800⟩,
  ⟨3609525,3889763⟩,
  ⟨3609484,3889725⟩,
  ⟨3609443,3889688⟩,
  ⟨3609401,3889650⟩,
  ⟨3609360,3889613⟩,
  ⟨3609318,3889576⟩,
  ⟨3609277,3889538⟩,
  ⟨3609236,3889501⟩,
  ⟨3609194,3889463⟩,
  ⟨3609153,3889426⟩,
  ⟨3609111,3889388⟩,
  ⟨3609070,3889351⟩,
  ⟨3609029,3889314⟩,
  ⟨3608987,3889276⟩,
  ⟨3608946,3889239⟩,
  ⟨3608904,3889201⟩,
  ⟨3608863,3889164⟩,
  ⟨3608822,3889127⟩,
  ⟨3608780,3889089⟩,
  ⟨3608739,3889052⟩,
  ⟨3608697,3889014⟩,
  ⟨3608656,3888977⟩,
  ⟨3608615,3888940⟩,
  ⟨3608573,3888902⟩,
  ⟨3608532,3888865⟩,
  ⟨3608491,3888827⟩,
  ⟨3608449,3888790⟩,
  ⟨3608408,3888753⟩,
  ⟨3608367,3888715⟩,
  ⟨3608325,3888678⟩
]

theorem screenB552400Block12960_12992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12960 screenB552400Boundary12992 screenB552400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12960 screenB552400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12992_13024 : List CellEndpoint := [
  ⟨3608284,3888641⟩,
  ⟨3608243,3888603⟩,
  ⟨3608201,3888566⟩,
  ⟨3608160,3888528⟩,
  ⟨3608118,3888491⟩,
  ⟨3608077,3888454⟩,
  ⟨3608036,3888416⟩,
  ⟨3607995,3888379⟩,
  ⟨3607953,3888342⟩,
  ⟨3607912,3888304⟩,
  ⟨3607871,3888267⟩,
  ⟨3607829,3888230⟩,
  ⟨3607788,3888192⟩,
  ⟨3607747,3888155⟩,
  ⟨3607705,3888118⟩,
  ⟨3607664,3888080⟩,
  ⟨3607623,3888043⟩,
  ⟨3607581,3888006⟩,
  ⟨3607540,3887968⟩,
  ⟨3607499,3887931⟩,
  ⟨3607457,3887894⟩,
  ⟨3607416,3887856⟩,
  ⟨3607375,3887819⟩,
  ⟨3607334,3887782⟩,
  ⟨3607292,3887744⟩,
  ⟨3607251,3887707⟩,
  ⟨3607210,3887670⟩,
  ⟨3607168,3887633⟩,
  ⟨3607127,3887595⟩,
  ⟨3607086,3887558⟩,
  ⟨3607045,3887521⟩,
  ⟨3607003,3887483⟩
]

theorem screenB552400Block12992_13024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12992 screenB552400Boundary13024 screenB552400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 12992 screenB552400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13024_13056 : List CellEndpoint := [
  ⟨3606962,3887446⟩,
  ⟨3606921,3887409⟩,
  ⟨3606880,3887371⟩,
  ⟨3606838,3887334⟩,
  ⟨3606797,3887297⟩,
  ⟨3606756,3887260⟩,
  ⟨3606715,3887222⟩,
  ⟨3606673,3887185⟩,
  ⟨3606632,3887148⟩,
  ⟨3606591,3887111⟩,
  ⟨3606550,3887073⟩,
  ⟨3606508,3887036⟩,
  ⟨3606467,3886999⟩,
  ⟨3606426,3886962⟩,
  ⟨3606385,3886924⟩,
  ⟨3606343,3886887⟩,
  ⟨3606302,3886850⟩,
  ⟨3606261,3886813⟩,
  ⟨3606220,3886775⟩,
  ⟨3606179,3886738⟩,
  ⟨3606137,3886701⟩,
  ⟨3606096,3886664⟩,
  ⟨3606055,3886626⟩,
  ⟨3606014,3886589⟩,
  ⟨3605973,3886552⟩,
  ⟨3605931,3886515⟩,
  ⟨3605890,3886477⟩,
  ⟨3605849,3886440⟩,
  ⟨3605808,3886403⟩,
  ⟨3605767,3886366⟩,
  ⟨3605725,3886329⟩,
  ⟨3605684,3886291⟩
]

theorem screenB552400Block13024_13056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13024 screenB552400Boundary13056 screenB552400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13024 screenB552400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13056_13088 : List CellEndpoint := [
  ⟨3605643,3886254⟩,
  ⟨3605602,3886217⟩,
  ⟨3605561,3886180⟩,
  ⟨3605519,3886143⟩,
  ⟨3605478,3886105⟩,
  ⟨3605437,3886068⟩,
  ⟨3605396,3886031⟩,
  ⟨3605355,3885994⟩,
  ⟨3605314,3885957⟩,
  ⟨3605272,3885919⟩,
  ⟨3605231,3885882⟩,
  ⟨3605190,3885845⟩,
  ⟨3605149,3885808⟩,
  ⟨3605108,3885771⟩,
  ⟨3605067,3885734⟩,
  ⟨3605025,3885696⟩,
  ⟨3604984,3885659⟩,
  ⟨3604943,3885622⟩,
  ⟨3604902,3885585⟩,
  ⟨3604861,3885548⟩,
  ⟨3604820,3885511⟩,
  ⟨3604779,3885473⟩,
  ⟨3604737,3885436⟩,
  ⟨3604696,3885399⟩,
  ⟨3604655,3885362⟩,
  ⟨3604614,3885325⟩,
  ⟨3604573,3885288⟩,
  ⟨3604532,3885251⟩,
  ⟨3604491,3885213⟩,
  ⟨3604450,3885176⟩,
  ⟨3604408,3885139⟩,
  ⟨3604367,3885102⟩
]

theorem screenB552400Block13056_13088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13056 screenB552400Boundary13088 screenB552400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13056 screenB552400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13088_13120 : List CellEndpoint := [
  ⟨3604326,3885065⟩,
  ⟨3604285,3885028⟩,
  ⟨3604244,3884991⟩,
  ⟨3604203,3884954⟩,
  ⟨3604162,3884916⟩,
  ⟨3604121,3884879⟩,
  ⟨3604080,3884842⟩,
  ⟨3604038,3884805⟩,
  ⟨3603997,3884768⟩,
  ⟨3603956,3884731⟩,
  ⟨3603915,3884694⟩,
  ⟨3603874,3884657⟩,
  ⟨3603833,3884620⟩,
  ⟨3603792,3884582⟩,
  ⟨3603751,3884545⟩,
  ⟨3603710,3884508⟩,
  ⟨3603669,3884471⟩,
  ⟨3603628,3884434⟩,
  ⟨3603587,3884397⟩,
  ⟨3603545,3884360⟩,
  ⟨3603504,3884323⟩,
  ⟨3603463,3884286⟩,
  ⟨3603422,3884249⟩,
  ⟨3603381,3884212⟩,
  ⟨3603340,3884175⟩,
  ⟨3603299,3884138⟩,
  ⟨3603258,3884100⟩,
  ⟨3603217,3884063⟩,
  ⟨3603176,3884026⟩,
  ⟨3603135,3883989⟩,
  ⟨3603094,3883952⟩,
  ⟨3603053,3883915⟩
]

theorem screenB552400Block13088_13120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13088 screenB552400Boundary13120 screenB552400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13088 screenB552400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13120_13152 : List CellEndpoint := [
  ⟨3603012,3883878⟩,
  ⟨3602971,3883841⟩,
  ⟨3602930,3883804⟩,
  ⟨3602889,3883767⟩,
  ⟨3602848,3883730⟩,
  ⟨3602807,3883693⟩,
  ⟨3602766,3883656⟩,
  ⟨3602725,3883619⟩,
  ⟨3602684,3883582⟩,
  ⟨3602643,3883545⟩,
  ⟨3602602,3883508⟩,
  ⟨3602561,3883471⟩,
  ⟨3602520,3883434⟩,
  ⟨3602479,3883397⟩,
  ⟨3602438,3883360⟩,
  ⟨3602397,3883323⟩,
  ⟨3602356,3883286⟩,
  ⟨3602315,3883249⟩,
  ⟨3602274,3883212⟩,
  ⟨3602233,3883175⟩,
  ⟨3602192,3883138⟩,
  ⟨3602151,3883101⟩,
  ⟨3602110,3883064⟩,
  ⟨3602069,3883027⟩,
  ⟨3602028,3882990⟩,
  ⟨3601987,3882953⟩,
  ⟨3601946,3882916⟩,
  ⟨3601905,3882879⟩,
  ⟨3601864,3882842⟩,
  ⟨3601823,3882805⟩,
  ⟨3601782,3882768⟩,
  ⟨3601741,3882731⟩
]

theorem screenB552400Block13120_13152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13120 screenB552400Boundary13152 screenB552400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13120 screenB552400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13152_13184 : List CellEndpoint := [
  ⟨3601700,3882694⟩,
  ⟨3601659,3882657⟩,
  ⟨3601618,3882620⟩,
  ⟨3601577,3882583⟩,
  ⟨3601536,3882546⟩,
  ⟨3601495,3882509⟩,
  ⟨3601455,3882472⟩,
  ⟨3601414,3882435⟩,
  ⟨3601373,3882398⟩,
  ⟨3601332,3882361⟩,
  ⟨3601291,3882325⟩,
  ⟨3601250,3882288⟩,
  ⟨3601209,3882251⟩,
  ⟨3601168,3882214⟩,
  ⟨3601127,3882177⟩,
  ⟨3601086,3882140⟩,
  ⟨3601045,3882103⟩,
  ⟨3601004,3882066⟩,
  ⟨3600964,3882029⟩,
  ⟨3600923,3881992⟩,
  ⟨3600882,3881955⟩,
  ⟨3600841,3881918⟩,
  ⟨3600800,3881881⟩,
  ⟨3600759,3881845⟩,
  ⟨3600718,3881808⟩,
  ⟨3600677,3881771⟩,
  ⟨3600636,3881734⟩,
  ⟨3600595,3881697⟩,
  ⟨3600555,3881660⟩,
  ⟨3600514,3881623⟩,
  ⟨3600473,3881586⟩,
  ⟨3600432,3881549⟩
]

theorem screenB552400Block13152_13184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13152 screenB552400Boundary13184 screenB552400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13152 screenB552400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13184_13216 : List CellEndpoint := [
  ⟨3600391,3881512⟩,
  ⟨3600350,3881476⟩,
  ⟨3600309,3881439⟩,
  ⟨3600268,3881402⟩,
  ⟨3600228,3881365⟩,
  ⟨3600187,3881328⟩,
  ⟨3600146,3881291⟩,
  ⟨3600105,3881254⟩,
  ⟨3600064,3881217⟩,
  ⟨3600023,3881181⟩,
  ⟨3599982,3881144⟩,
  ⟨3599942,3881107⟩,
  ⟨3599901,3881070⟩,
  ⟨3599860,3881033⟩,
  ⟨3599819,3880996⟩,
  ⟨3599778,3880959⟩,
  ⟨3599737,3880923⟩,
  ⟨3599697,3880886⟩,
  ⟨3599656,3880849⟩,
  ⟨3599615,3880812⟩,
  ⟨3599574,3880775⟩,
  ⟨3599533,3880738⟩,
  ⟨3599492,3880702⟩,
  ⟨3599452,3880665⟩,
  ⟨3599411,3880628⟩,
  ⟨3599370,3880591⟩,
  ⟨3599329,3880554⟩,
  ⟨3599288,3880517⟩,
  ⟨3599248,3880481⟩,
  ⟨3599207,3880444⟩,
  ⟨3599166,3880407⟩,
  ⟨3599125,3880370⟩
]

theorem screenB552400Block13184_13216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13184 screenB552400Boundary13216 screenB552400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13184 screenB552400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13216_13248 : List CellEndpoint := [
  ⟨3599084,3880333⟩,
  ⟨3599044,3880297⟩,
  ⟨3599003,3880260⟩,
  ⟨3598962,3880223⟩,
  ⟨3598921,3880186⟩,
  ⟨3598880,3880149⟩,
  ⟨3598840,3880113⟩,
  ⟨3598799,3880076⟩,
  ⟨3598758,3880039⟩,
  ⟨3598717,3880002⟩,
  ⟨3598676,3879965⟩,
  ⟨3598636,3879929⟩,
  ⟨3598595,3879892⟩,
  ⟨3598554,3879855⟩,
  ⟨3598513,3879818⟩,
  ⟨3598473,3879782⟩,
  ⟨3598432,3879745⟩,
  ⟨3598391,3879708⟩,
  ⟨3598350,3879671⟩,
  ⟨3598310,3879635⟩,
  ⟨3598269,3879598⟩,
  ⟨3598228,3879561⟩,
  ⟨3598187,3879524⟩,
  ⟨3598147,3879488⟩,
  ⟨3598106,3879451⟩,
  ⟨3598065,3879414⟩,
  ⟨3598025,3879377⟩,
  ⟨3597984,3879341⟩,
  ⟨3597943,3879304⟩,
  ⟨3597902,3879267⟩,
  ⟨3597862,3879230⟩,
  ⟨3597821,3879194⟩
]

theorem screenB552400Block13216_13248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13216 screenB552400Boundary13248 screenB552400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13216 screenB552400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13248_13280 : List CellEndpoint := [
  ⟨3597780,3879157⟩,
  ⟨3597739,3879120⟩,
  ⟨3597699,3879083⟩,
  ⟨3597658,3879047⟩,
  ⟨3597617,3879010⟩,
  ⟨3597577,3878973⟩,
  ⟨3597536,3878937⟩,
  ⟨3597495,3878900⟩,
  ⟨3597454,3878863⟩,
  ⟨3597414,3878826⟩,
  ⟨3597373,3878790⟩,
  ⟨3597332,3878753⟩,
  ⟨3597292,3878716⟩,
  ⟨3597251,3878680⟩,
  ⟨3597210,3878643⟩,
  ⟨3597170,3878606⟩,
  ⟨3597129,3878570⟩,
  ⟨3597088,3878533⟩,
  ⟨3597048,3878496⟩,
  ⟨3597007,3878460⟩,
  ⟨3596966,3878423⟩,
  ⟨3596926,3878386⟩,
  ⟨3596885,3878350⟩,
  ⟨3596844,3878313⟩,
  ⟨3596804,3878276⟩,
  ⟨3596763,3878240⟩,
  ⟨3596722,3878203⟩,
  ⟨3596682,3878166⟩,
  ⟨3596641,3878130⟩,
  ⟨3596600,3878093⟩,
  ⟨3596560,3878056⟩,
  ⟨3596519,3878020⟩
]

theorem screenB552400Block13248_13280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13248 screenB552400Boundary13280 screenB552400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13248 screenB552400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13280_13312 : List CellEndpoint := [
  ⟨3596478,3877983⟩,
  ⟨3596438,3877946⟩,
  ⟨3596397,3877910⟩,
  ⟨3596356,3877873⟩,
  ⟨3596316,3877836⟩,
  ⟨3596275,3877800⟩,
  ⟨3596235,3877763⟩,
  ⟨3596194,3877726⟩,
  ⟨3596153,3877690⟩,
  ⟨3596113,3877653⟩,
  ⟨3596072,3877617⟩,
  ⟨3596031,3877580⟩,
  ⟨3595991,3877543⟩,
  ⟨3595950,3877507⟩,
  ⟨3595910,3877470⟩,
  ⟨3595869,3877433⟩,
  ⟨3595828,3877397⟩,
  ⟨3595788,3877360⟩,
  ⟨3595747,3877324⟩,
  ⟨3595707,3877287⟩,
  ⟨3595666,3877250⟩,
  ⟨3595625,3877214⟩,
  ⟨3595585,3877177⟩,
  ⟨3595544,3877141⟩,
  ⟨3595504,3877104⟩,
  ⟨3595463,3877067⟩,
  ⟨3595423,3877031⟩,
  ⟨3595382,3876994⟩,
  ⟨3595341,3876958⟩,
  ⟨3595301,3876921⟩,
  ⟨3595260,3876885⟩,
  ⟨3595220,3876848⟩
]

theorem screenB552400Block13280_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13280 screenB552400Boundary13312 screenB552400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13280 screenB552400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows12288_12352 : List CellEndpoint := screenB552400Rows12288_12320++screenB552400Rows12320_12352
theorem screenB552400Block12288_12352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary12352 screenB552400Rows12288_12352 :=
  screenB552400Block12288_12320.append screenB552400Block12320_12352

def screenB552400Rows12352_12416 : List CellEndpoint := screenB552400Rows12352_12384++screenB552400Rows12384_12416
theorem screenB552400Block12352_12416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12352 screenB552400Boundary12416 screenB552400Rows12352_12416 :=
  screenB552400Block12352_12384.append screenB552400Block12384_12416

def screenB552400Rows12288_12416 : List CellEndpoint := screenB552400Rows12288_12352++screenB552400Rows12352_12416
theorem screenB552400Block12288_12416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary12416 screenB552400Rows12288_12416 :=
  screenB552400Block12288_12352.append screenB552400Block12352_12416

def screenB552400Rows12416_12480 : List CellEndpoint := screenB552400Rows12416_12448++screenB552400Rows12448_12480
theorem screenB552400Block12416_12480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12416 screenB552400Boundary12480 screenB552400Rows12416_12480 :=
  screenB552400Block12416_12448.append screenB552400Block12448_12480

def screenB552400Rows12480_12544 : List CellEndpoint := screenB552400Rows12480_12512++screenB552400Rows12512_12544
theorem screenB552400Block12480_12544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12480 screenB552400Boundary12544 screenB552400Rows12480_12544 :=
  screenB552400Block12480_12512.append screenB552400Block12512_12544

def screenB552400Rows12416_12544 : List CellEndpoint := screenB552400Rows12416_12480++screenB552400Rows12480_12544
theorem screenB552400Block12416_12544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12416 screenB552400Boundary12544 screenB552400Rows12416_12544 :=
  screenB552400Block12416_12480.append screenB552400Block12480_12544

def screenB552400Rows12288_12544 : List CellEndpoint := screenB552400Rows12288_12416++screenB552400Rows12416_12544
theorem screenB552400Block12288_12544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary12544 screenB552400Rows12288_12544 :=
  screenB552400Block12288_12416.append screenB552400Block12416_12544

def screenB552400Rows12544_12608 : List CellEndpoint := screenB552400Rows12544_12576++screenB552400Rows12576_12608
theorem screenB552400Block12544_12608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12544 screenB552400Boundary12608 screenB552400Rows12544_12608 :=
  screenB552400Block12544_12576.append screenB552400Block12576_12608

def screenB552400Rows12608_12672 : List CellEndpoint := screenB552400Rows12608_12640++screenB552400Rows12640_12672
theorem screenB552400Block12608_12672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12608 screenB552400Boundary12672 screenB552400Rows12608_12672 :=
  screenB552400Block12608_12640.append screenB552400Block12640_12672

def screenB552400Rows12544_12672 : List CellEndpoint := screenB552400Rows12544_12608++screenB552400Rows12608_12672
theorem screenB552400Block12544_12672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12544 screenB552400Boundary12672 screenB552400Rows12544_12672 :=
  screenB552400Block12544_12608.append screenB552400Block12608_12672

def screenB552400Rows12672_12736 : List CellEndpoint := screenB552400Rows12672_12704++screenB552400Rows12704_12736
theorem screenB552400Block12672_12736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12672 screenB552400Boundary12736 screenB552400Rows12672_12736 :=
  screenB552400Block12672_12704.append screenB552400Block12704_12736

def screenB552400Rows12736_12800 : List CellEndpoint := screenB552400Rows12736_12768++screenB552400Rows12768_12800
theorem screenB552400Block12736_12800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12736 screenB552400Boundary12800 screenB552400Rows12736_12800 :=
  screenB552400Block12736_12768.append screenB552400Block12768_12800

def screenB552400Rows12672_12800 : List CellEndpoint := screenB552400Rows12672_12736++screenB552400Rows12736_12800
theorem screenB552400Block12672_12800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12672 screenB552400Boundary12800 screenB552400Rows12672_12800 :=
  screenB552400Block12672_12736.append screenB552400Block12736_12800

def screenB552400Rows12544_12800 : List CellEndpoint := screenB552400Rows12544_12672++screenB552400Rows12672_12800
theorem screenB552400Block12544_12800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12544 screenB552400Boundary12800 screenB552400Rows12544_12800 :=
  screenB552400Block12544_12672.append screenB552400Block12672_12800

def screenB552400Rows12288_12800 : List CellEndpoint := screenB552400Rows12288_12544++screenB552400Rows12544_12800
theorem screenB552400Block12288_12800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary12800 screenB552400Rows12288_12800 :=
  screenB552400Block12288_12544.append screenB552400Block12544_12800

def screenB552400Rows12800_12864 : List CellEndpoint := screenB552400Rows12800_12832++screenB552400Rows12832_12864
theorem screenB552400Block12800_12864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12800 screenB552400Boundary12864 screenB552400Rows12800_12864 :=
  screenB552400Block12800_12832.append screenB552400Block12832_12864

def screenB552400Rows12864_12928 : List CellEndpoint := screenB552400Rows12864_12896++screenB552400Rows12896_12928
theorem screenB552400Block12864_12928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12864 screenB552400Boundary12928 screenB552400Rows12864_12928 :=
  screenB552400Block12864_12896.append screenB552400Block12896_12928

def screenB552400Rows12800_12928 : List CellEndpoint := screenB552400Rows12800_12864++screenB552400Rows12864_12928
theorem screenB552400Block12800_12928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12800 screenB552400Boundary12928 screenB552400Rows12800_12928 :=
  screenB552400Block12800_12864.append screenB552400Block12864_12928

def screenB552400Rows12928_12992 : List CellEndpoint := screenB552400Rows12928_12960++screenB552400Rows12960_12992
theorem screenB552400Block12928_12992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12928 screenB552400Boundary12992 screenB552400Rows12928_12992 :=
  screenB552400Block12928_12960.append screenB552400Block12960_12992

def screenB552400Rows12992_13056 : List CellEndpoint := screenB552400Rows12992_13024++screenB552400Rows13024_13056
theorem screenB552400Block12992_13056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12992 screenB552400Boundary13056 screenB552400Rows12992_13056 :=
  screenB552400Block12992_13024.append screenB552400Block13024_13056

def screenB552400Rows12928_13056 : List CellEndpoint := screenB552400Rows12928_12992++screenB552400Rows12992_13056
theorem screenB552400Block12928_13056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12928 screenB552400Boundary13056 screenB552400Rows12928_13056 :=
  screenB552400Block12928_12992.append screenB552400Block12992_13056

def screenB552400Rows12800_13056 : List CellEndpoint := screenB552400Rows12800_12928++screenB552400Rows12928_13056
theorem screenB552400Block12800_13056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12800 screenB552400Boundary13056 screenB552400Rows12800_13056 :=
  screenB552400Block12800_12928.append screenB552400Block12928_13056

def screenB552400Rows13056_13120 : List CellEndpoint := screenB552400Rows13056_13088++screenB552400Rows13088_13120
theorem screenB552400Block13056_13120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13056 screenB552400Boundary13120 screenB552400Rows13056_13120 :=
  screenB552400Block13056_13088.append screenB552400Block13088_13120

def screenB552400Rows13120_13184 : List CellEndpoint := screenB552400Rows13120_13152++screenB552400Rows13152_13184
theorem screenB552400Block13120_13184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13120 screenB552400Boundary13184 screenB552400Rows13120_13184 :=
  screenB552400Block13120_13152.append screenB552400Block13152_13184

def screenB552400Rows13056_13184 : List CellEndpoint := screenB552400Rows13056_13120++screenB552400Rows13120_13184
theorem screenB552400Block13056_13184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13056 screenB552400Boundary13184 screenB552400Rows13056_13184 :=
  screenB552400Block13056_13120.append screenB552400Block13120_13184

def screenB552400Rows13184_13248 : List CellEndpoint := screenB552400Rows13184_13216++screenB552400Rows13216_13248
theorem screenB552400Block13184_13248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13184 screenB552400Boundary13248 screenB552400Rows13184_13248 :=
  screenB552400Block13184_13216.append screenB552400Block13216_13248

def screenB552400Rows13248_13312 : List CellEndpoint := screenB552400Rows13248_13280++screenB552400Rows13280_13312
theorem screenB552400Block13248_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13248 screenB552400Boundary13312 screenB552400Rows13248_13312 :=
  screenB552400Block13248_13280.append screenB552400Block13280_13312

def screenB552400Rows13184_13312 : List CellEndpoint := screenB552400Rows13184_13248++screenB552400Rows13248_13312
theorem screenB552400Block13184_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13184 screenB552400Boundary13312 screenB552400Rows13184_13312 :=
  screenB552400Block13184_13248.append screenB552400Block13248_13312

def screenB552400Rows13056_13312 : List CellEndpoint := screenB552400Rows13056_13184++screenB552400Rows13184_13312
theorem screenB552400Block13056_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13056 screenB552400Boundary13312 screenB552400Rows13056_13312 :=
  screenB552400Block13056_13184.append screenB552400Block13184_13312

def screenB552400Rows12800_13312 : List CellEndpoint := screenB552400Rows12800_13056++screenB552400Rows13056_13312
theorem screenB552400Block12800_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12800 screenB552400Boundary13312 screenB552400Rows12800_13312 :=
  screenB552400Block12800_13056.append screenB552400Block13056_13312

def screenB552400Rows12288_13312 : List CellEndpoint := screenB552400Rows12288_12800++screenB552400Rows12800_13312
theorem screenB552400Block12288_13312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary13312 screenB552400Rows12288_13312 :=
  screenB552400Block12288_12800.append screenB552400Block12800_13312

end V8.RealModel.ScreenGrid
