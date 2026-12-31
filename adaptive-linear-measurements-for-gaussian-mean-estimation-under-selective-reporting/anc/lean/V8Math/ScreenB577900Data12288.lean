import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows12288_12320 : List CellEndpoint := [
  ⟨3650063,3926545⟩,
  ⟨3650020,3926506⟩,
  ⟨3649977,3926467⟩,
  ⟨3649934,3926428⟩,
  ⟨3649891,3926389⟩,
  ⟨3649848,3926350⟩,
  ⟨3649805,3926310⟩,
  ⟨3649762,3926271⟩,
  ⟨3649719,3926232⟩,
  ⟨3649676,3926193⟩,
  ⟨3649633,3926154⟩,
  ⟨3649590,3926115⟩,
  ⟨3649547,3926076⟩,
  ⟨3649504,3926036⟩,
  ⟨3649461,3925997⟩,
  ⟨3649418,3925958⟩,
  ⟨3649375,3925919⟩,
  ⟨3649332,3925880⟩,
  ⟨3649289,3925841⟩,
  ⟨3649246,3925802⟩,
  ⟨3649203,3925763⟩,
  ⟨3649160,3925723⟩,
  ⟨3649118,3925684⟩,
  ⟨3649075,3925645⟩,
  ⟨3649032,3925606⟩,
  ⟨3648989,3925567⟩,
  ⟨3648946,3925528⟩,
  ⟨3648903,3925489⟩,
  ⟨3648860,3925450⟩,
  ⟨3648817,3925411⟩,
  ⟨3648774,3925372⟩,
  ⟨3648731,3925333⟩
]

theorem screenB577900Block12288_12320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary12320 screenB577900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12288 screenB577900Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12320_12352 : List CellEndpoint := [
  ⟨3648688,3925293⟩,
  ⟨3648645,3925254⟩,
  ⟨3648602,3925215⟩,
  ⟨3648560,3925176⟩,
  ⟨3648517,3925137⟩,
  ⟨3648474,3925098⟩,
  ⟨3648431,3925059⟩,
  ⟨3648388,3925020⟩,
  ⟨3648345,3924981⟩,
  ⟨3648302,3924942⟩,
  ⟨3648259,3924903⟩,
  ⟨3648216,3924864⟩,
  ⟨3648174,3924825⟩,
  ⟨3648131,3924786⟩,
  ⟨3648088,3924747⟩,
  ⟨3648045,3924708⟩,
  ⟨3648002,3924669⟩,
  ⟨3647959,3924630⟩,
  ⟨3647916,3924591⟩,
  ⟨3647874,3924552⟩,
  ⟨3647831,3924512⟩,
  ⟨3647788,3924473⟩,
  ⟨3647745,3924434⟩,
  ⟨3647702,3924395⟩,
  ⟨3647659,3924356⟩,
  ⟨3647616,3924317⟩,
  ⟨3647574,3924278⟩,
  ⟨3647531,3924239⟩,
  ⟨3647488,3924200⟩,
  ⟨3647445,3924161⟩,
  ⟨3647402,3924122⟩,
  ⟨3647359,3924083⟩
]

theorem screenB577900Block12320_12352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12320 screenB577900Boundary12352 screenB577900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12320 screenB577900Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12352_12384 : List CellEndpoint := [
  ⟨3647317,3924044⟩,
  ⟨3647274,3924005⟩,
  ⟨3647231,3923966⟩,
  ⟨3647188,3923928⟩,
  ⟨3647145,3923889⟩,
  ⟨3647103,3923850⟩,
  ⟨3647060,3923811⟩,
  ⟨3647017,3923772⟩,
  ⟨3646974,3923733⟩,
  ⟨3646931,3923694⟩,
  ⟨3646888,3923655⟩,
  ⟨3646846,3923616⟩,
  ⟨3646803,3923577⟩,
  ⟨3646760,3923538⟩,
  ⟨3646717,3923499⟩,
  ⟨3646675,3923460⟩,
  ⟨3646632,3923421⟩,
  ⟨3646589,3923382⟩,
  ⟨3646546,3923343⟩,
  ⟨3646503,3923304⟩,
  ⟨3646461,3923265⟩,
  ⟨3646418,3923226⟩,
  ⟨3646375,3923187⟩,
  ⟨3646332,3923149⟩,
  ⟨3646290,3923110⟩,
  ⟨3646247,3923071⟩,
  ⟨3646204,3923032⟩,
  ⟨3646161,3922993⟩,
  ⟨3646119,3922954⟩,
  ⟨3646076,3922915⟩,
  ⟨3646033,3922876⟩,
  ⟨3645990,3922837⟩
]

theorem screenB577900Block12352_12384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12352 screenB577900Boundary12384 screenB577900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12352 screenB577900Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12384_12416 : List CellEndpoint := [
  ⟨3645948,3922798⟩,
  ⟨3645905,3922759⟩,
  ⟨3645862,3922721⟩,
  ⟨3645819,3922682⟩,
  ⟨3645777,3922643⟩,
  ⟨3645734,3922604⟩,
  ⟨3645691,3922565⟩,
  ⟨3645648,3922526⟩,
  ⟨3645606,3922487⟩,
  ⟨3645563,3922448⟩,
  ⟨3645520,3922410⟩,
  ⟨3645478,3922371⟩,
  ⟨3645435,3922332⟩,
  ⟨3645392,3922293⟩,
  ⟨3645349,3922254⟩,
  ⟨3645307,3922215⟩,
  ⟨3645264,3922176⟩,
  ⟨3645221,3922138⟩,
  ⟨3645179,3922099⟩,
  ⟨3645136,3922060⟩,
  ⟨3645093,3922021⟩,
  ⟨3645051,3921982⟩,
  ⟨3645008,3921943⟩,
  ⟨3644965,3921904⟩,
  ⟨3644922,3921866⟩,
  ⟨3644880,3921827⟩,
  ⟨3644837,3921788⟩,
  ⟨3644794,3921749⟩,
  ⟨3644752,3921710⟩,
  ⟨3644709,3921672⟩,
  ⟨3644666,3921633⟩,
  ⟨3644624,3921594⟩
]

theorem screenB577900Block12384_12416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12384 screenB577900Boundary12416 screenB577900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12384 screenB577900Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12416_12448 : List CellEndpoint := [
  ⟨3644581,3921555⟩,
  ⟨3644539,3921516⟩,
  ⟨3644496,3921478⟩,
  ⟨3644453,3921439⟩,
  ⟨3644411,3921400⟩,
  ⟨3644368,3921361⟩,
  ⟨3644325,3921322⟩,
  ⟨3644283,3921284⟩,
  ⟨3644240,3921245⟩,
  ⟨3644197,3921206⟩,
  ⟨3644155,3921167⟩,
  ⟨3644112,3921128⟩,
  ⟨3644070,3921090⟩,
  ⟨3644027,3921051⟩,
  ⟨3643984,3921012⟩,
  ⟨3643942,3920973⟩,
  ⟨3643899,3920935⟩,
  ⟨3643856,3920896⟩,
  ⟨3643814,3920857⟩,
  ⟨3643771,3920818⟩,
  ⟨3643729,3920780⟩,
  ⟨3643686,3920741⟩,
  ⟨3643643,3920702⟩,
  ⟨3643601,3920663⟩,
  ⟨3643558,3920625⟩,
  ⟨3643516,3920586⟩,
  ⟨3643473,3920547⟩,
  ⟨3643431,3920508⟩,
  ⟨3643388,3920470⟩,
  ⟨3643345,3920431⟩,
  ⟨3643303,3920392⟩,
  ⟨3643260,3920353⟩
]

theorem screenB577900Block12416_12448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12416 screenB577900Boundary12448 screenB577900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12416 screenB577900Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12448_12480 : List CellEndpoint := [
  ⟨3643218,3920315⟩,
  ⟨3643175,3920276⟩,
  ⟨3643133,3920237⟩,
  ⟨3643090,3920199⟩,
  ⟨3643048,3920160⟩,
  ⟨3643005,3920121⟩,
  ⟨3642962,3920082⟩,
  ⟨3642920,3920044⟩,
  ⟨3642877,3920005⟩,
  ⟨3642835,3919966⟩,
  ⟨3642792,3919928⟩,
  ⟨3642750,3919889⟩,
  ⟨3642707,3919850⟩,
  ⟨3642665,3919812⟩,
  ⟨3642622,3919773⟩,
  ⟨3642580,3919734⟩,
  ⟨3642537,3919696⟩,
  ⟨3642495,3919657⟩,
  ⟨3642452,3919618⟩,
  ⟨3642410,3919580⟩,
  ⟨3642367,3919541⟩,
  ⟨3642325,3919502⟩,
  ⟨3642282,3919464⟩,
  ⟨3642240,3919425⟩,
  ⟨3642197,3919386⟩,
  ⟨3642155,3919348⟩,
  ⟨3642112,3919309⟩,
  ⟨3642070,3919270⟩,
  ⟨3642027,3919232⟩,
  ⟨3641985,3919193⟩,
  ⟨3641942,3919154⟩,
  ⟨3641900,3919116⟩
]

theorem screenB577900Block12448_12480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12448 screenB577900Boundary12480 screenB577900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12448 screenB577900Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12480_12512 : List CellEndpoint := [
  ⟨3641857,3919077⟩,
  ⟨3641815,3919039⟩,
  ⟨3641772,3919000⟩,
  ⟨3641730,3918961⟩,
  ⟨3641687,3918923⟩,
  ⟨3641645,3918884⟩,
  ⟨3641602,3918845⟩,
  ⟨3641560,3918807⟩,
  ⟨3641517,3918768⟩,
  ⟨3641475,3918730⟩,
  ⟨3641433,3918691⟩,
  ⟨3641390,3918652⟩,
  ⟨3641348,3918614⟩,
  ⟨3641305,3918575⟩,
  ⟨3641263,3918537⟩,
  ⟨3641220,3918498⟩,
  ⟨3641178,3918459⟩,
  ⟨3641135,3918421⟩,
  ⟨3641093,3918382⟩,
  ⟨3641051,3918344⟩,
  ⟨3641008,3918305⟩,
  ⟨3640966,3918267⟩,
  ⟨3640923,3918228⟩,
  ⟨3640881,3918189⟩,
  ⟨3640839,3918151⟩,
  ⟨3640796,3918112⟩,
  ⟨3640754,3918074⟩,
  ⟨3640711,3918035⟩,
  ⟨3640669,3917997⟩,
  ⟨3640626,3917958⟩,
  ⟨3640584,3917919⟩,
  ⟨3640542,3917881⟩
]

theorem screenB577900Block12480_12512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12480 screenB577900Boundary12512 screenB577900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12480 screenB577900Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12512_12544 : List CellEndpoint := [
  ⟨3640499,3917842⟩,
  ⟨3640457,3917804⟩,
  ⟨3640414,3917765⟩,
  ⟨3640372,3917727⟩,
  ⟨3640330,3917688⟩,
  ⟨3640287,3917650⟩,
  ⟨3640245,3917611⟩,
  ⟨3640203,3917573⟩,
  ⟨3640160,3917534⟩,
  ⟨3640118,3917496⟩,
  ⟨3640075,3917457⟩,
  ⟨3640033,3917419⟩,
  ⟨3639991,3917380⟩,
  ⟨3639948,3917342⟩,
  ⟨3639906,3917303⟩,
  ⟨3639864,3917265⟩,
  ⟨3639821,3917226⟩,
  ⟨3639779,3917188⟩,
  ⟨3639737,3917149⟩,
  ⟨3639694,3917111⟩,
  ⟨3639652,3917072⟩,
  ⟨3639610,3917034⟩,
  ⟨3639567,3916995⟩,
  ⟨3639525,3916957⟩,
  ⟨3639483,3916918⟩,
  ⟨3639440,3916880⟩,
  ⟨3639398,3916841⟩,
  ⟨3639356,3916803⟩,
  ⟨3639313,3916764⟩,
  ⟨3639271,3916726⟩,
  ⟨3639229,3916687⟩,
  ⟨3639186,3916649⟩
]

theorem screenB577900Block12512_12544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12512 screenB577900Boundary12544 screenB577900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12512 screenB577900Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12544_12576 : List CellEndpoint := [
  ⟨3639144,3916610⟩,
  ⟨3639102,3916572⟩,
  ⟨3639059,3916534⟩,
  ⟨3639017,3916495⟩,
  ⟨3638975,3916457⟩,
  ⟨3638933,3916418⟩,
  ⟨3638890,3916380⟩,
  ⟨3638848,3916341⟩,
  ⟨3638806,3916303⟩,
  ⟨3638763,3916264⟩,
  ⟨3638721,3916226⟩,
  ⟨3638679,3916188⟩,
  ⟨3638637,3916149⟩,
  ⟨3638594,3916111⟩,
  ⟨3638552,3916072⟩,
  ⟨3638510,3916034⟩,
  ⟨3638468,3915996⟩,
  ⟨3638425,3915957⟩,
  ⟨3638383,3915919⟩,
  ⟨3638341,3915880⟩,
  ⟨3638298,3915842⟩,
  ⟨3638256,3915804⟩,
  ⟨3638214,3915765⟩,
  ⟨3638172,3915727⟩,
  ⟨3638129,3915688⟩,
  ⟨3638087,3915650⟩,
  ⟨3638045,3915612⟩,
  ⟨3638003,3915573⟩,
  ⟨3637961,3915535⟩,
  ⟨3637918,3915496⟩,
  ⟨3637876,3915458⟩,
  ⟨3637834,3915420⟩
]

theorem screenB577900Block12544_12576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12544 screenB577900Boundary12576 screenB577900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12544 screenB577900Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12576_12608 : List CellEndpoint := [
  ⟨3637792,3915381⟩,
  ⟨3637749,3915343⟩,
  ⟨3637707,3915305⟩,
  ⟨3637665,3915266⟩,
  ⟨3637623,3915228⟩,
  ⟨3637581,3915190⟩,
  ⟨3637538,3915151⟩,
  ⟨3637496,3915113⟩,
  ⟨3637454,3915074⟩,
  ⟨3637412,3915036⟩,
  ⟨3637370,3914998⟩,
  ⟨3637327,3914959⟩,
  ⟨3637285,3914921⟩,
  ⟨3637243,3914883⟩,
  ⟨3637201,3914844⟩,
  ⟨3637159,3914806⟩,
  ⟨3637116,3914768⟩,
  ⟨3637074,3914729⟩,
  ⟨3637032,3914691⟩,
  ⟨3636990,3914653⟩,
  ⟨3636948,3914615⟩,
  ⟨3636906,3914576⟩,
  ⟨3636863,3914538⟩,
  ⟨3636821,3914500⟩,
  ⟨3636779,3914461⟩,
  ⟨3636737,3914423⟩,
  ⟨3636695,3914385⟩,
  ⟨3636653,3914346⟩,
  ⟨3636611,3914308⟩,
  ⟨3636568,3914270⟩,
  ⟨3636526,3914232⟩,
  ⟨3636484,3914193⟩
]

theorem screenB577900Block12576_12608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12576 screenB577900Boundary12608 screenB577900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12576 screenB577900Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12608_12640 : List CellEndpoint := [
  ⟨3636442,3914155⟩,
  ⟨3636400,3914117⟩,
  ⟨3636358,3914078⟩,
  ⟨3636316,3914040⟩,
  ⟨3636273,3914002⟩,
  ⟨3636231,3913964⟩,
  ⟨3636189,3913925⟩,
  ⟨3636147,3913887⟩,
  ⟨3636105,3913849⟩,
  ⟨3636063,3913811⟩,
  ⟨3636021,3913772⟩,
  ⟨3635979,3913734⟩,
  ⟨3635937,3913696⟩,
  ⟨3635894,3913658⟩,
  ⟨3635852,3913619⟩,
  ⟨3635810,3913581⟩,
  ⟨3635768,3913543⟩,
  ⟨3635726,3913505⟩,
  ⟨3635684,3913466⟩,
  ⟨3635642,3913428⟩,
  ⟨3635600,3913390⟩,
  ⟨3635558,3913352⟩,
  ⟨3635516,3913313⟩,
  ⟨3635474,3913275⟩,
  ⟨3635431,3913237⟩,
  ⟨3635389,3913199⟩,
  ⟨3635347,3913161⟩,
  ⟨3635305,3913122⟩,
  ⟨3635263,3913084⟩,
  ⟨3635221,3913046⟩,
  ⟨3635179,3913008⟩,
  ⟨3635137,3912970⟩
]

theorem screenB577900Block12608_12640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12608 screenB577900Boundary12640 screenB577900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12608 screenB577900Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12640_12672 : List CellEndpoint := [
  ⟨3635095,3912931⟩,
  ⟨3635053,3912893⟩,
  ⟨3635011,3912855⟩,
  ⟨3634969,3912817⟩,
  ⟨3634927,3912779⟩,
  ⟨3634885,3912740⟩,
  ⟨3634843,3912702⟩,
  ⟨3634801,3912664⟩,
  ⟨3634759,3912626⟩,
  ⟨3634717,3912588⟩,
  ⟨3634675,3912550⟩,
  ⟨3634633,3912511⟩,
  ⟨3634591,3912473⟩,
  ⟨3634548,3912435⟩,
  ⟨3634506,3912397⟩,
  ⟨3634464,3912359⟩,
  ⟨3634422,3912321⟩,
  ⟨3634380,3912282⟩,
  ⟨3634338,3912244⟩,
  ⟨3634296,3912206⟩,
  ⟨3634254,3912168⟩,
  ⟨3634212,3912130⟩,
  ⟨3634170,3912092⟩,
  ⟨3634128,3912054⟩,
  ⟨3634086,3912015⟩,
  ⟨3634044,3911977⟩,
  ⟨3634002,3911939⟩,
  ⟨3633960,3911901⟩,
  ⟨3633919,3911863⟩,
  ⟨3633877,3911825⟩,
  ⟨3633835,3911787⟩,
  ⟨3633793,3911749⟩
]

theorem screenB577900Block12640_12672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12640 screenB577900Boundary12672 screenB577900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12640 screenB577900Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12672_12704 : List CellEndpoint := [
  ⟨3633751,3911710⟩,
  ⟨3633709,3911672⟩,
  ⟨3633667,3911634⟩,
  ⟨3633625,3911596⟩,
  ⟨3633583,3911558⟩,
  ⟨3633541,3911520⟩,
  ⟨3633499,3911482⟩,
  ⟨3633457,3911444⟩,
  ⟨3633415,3911406⟩,
  ⟨3633373,3911368⟩,
  ⟨3633331,3911330⟩,
  ⟨3633289,3911291⟩,
  ⟨3633247,3911253⟩,
  ⟨3633205,3911215⟩,
  ⟨3633163,3911177⟩,
  ⟨3633121,3911139⟩,
  ⟨3633080,3911101⟩,
  ⟨3633038,3911063⟩,
  ⟨3632996,3911025⟩,
  ⟨3632954,3910987⟩,
  ⟨3632912,3910949⟩,
  ⟨3632870,3910911⟩,
  ⟨3632828,3910873⟩,
  ⟨3632786,3910835⟩,
  ⟨3632744,3910797⟩,
  ⟨3632702,3910759⟩,
  ⟨3632660,3910721⟩,
  ⟨3632619,3910683⟩,
  ⟨3632577,3910644⟩,
  ⟨3632535,3910606⟩,
  ⟨3632493,3910568⟩,
  ⟨3632451,3910530⟩
]

theorem screenB577900Block12672_12704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12672 screenB577900Boundary12704 screenB577900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12672 screenB577900Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12704_12736 : List CellEndpoint := [
  ⟨3632409,3910492⟩,
  ⟨3632367,3910454⟩,
  ⟨3632325,3910416⟩,
  ⟨3632283,3910378⟩,
  ⟨3632242,3910340⟩,
  ⟨3632200,3910302⟩,
  ⟨3632158,3910264⟩,
  ⟨3632116,3910226⟩,
  ⟨3632074,3910188⟩,
  ⟨3632032,3910150⟩,
  ⟨3631990,3910112⟩,
  ⟨3631949,3910074⟩,
  ⟨3631907,3910036⟩,
  ⟨3631865,3909998⟩,
  ⟨3631823,3909960⟩,
  ⟨3631781,3909922⟩,
  ⟨3631739,3909884⟩,
  ⟨3631698,3909846⟩,
  ⟨3631656,3909808⟩,
  ⟨3631614,3909770⟩,
  ⟨3631572,3909732⟩,
  ⟨3631530,3909694⟩,
  ⟨3631488,3909656⟩,
  ⟨3631446,3909619⟩,
  ⟨3631405,3909581⟩,
  ⟨3631363,3909543⟩,
  ⟨3631321,3909505⟩,
  ⟨3631279,3909467⟩,
  ⟨3631237,3909429⟩,
  ⟨3631196,3909391⟩,
  ⟨3631154,3909353⟩,
  ⟨3631112,3909315⟩
]

theorem screenB577900Block12704_12736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12704 screenB577900Boundary12736 screenB577900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12704 screenB577900Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12736_12768 : List CellEndpoint := [
  ⟨3631070,3909277⟩,
  ⟨3631028,3909239⟩,
  ⟨3630987,3909201⟩,
  ⟨3630945,3909163⟩,
  ⟨3630903,3909125⟩,
  ⟨3630861,3909087⟩,
  ⟨3630819,3909049⟩,
  ⟨3630778,3909011⟩,
  ⟨3630736,3908974⟩,
  ⟨3630694,3908936⟩,
  ⟨3630652,3908898⟩,
  ⟨3630610,3908860⟩,
  ⟨3630569,3908822⟩,
  ⟨3630527,3908784⟩,
  ⟨3630485,3908746⟩,
  ⟨3630443,3908708⟩,
  ⟨3630402,3908670⟩,
  ⟨3630360,3908632⟩,
  ⟨3630318,3908595⟩,
  ⟨3630276,3908557⟩,
  ⟨3630235,3908519⟩,
  ⟨3630193,3908481⟩,
  ⟨3630151,3908443⟩,
  ⟨3630109,3908405⟩,
  ⟨3630068,3908367⟩,
  ⟨3630026,3908329⟩,
  ⟨3629984,3908291⟩,
  ⟨3629942,3908254⟩,
  ⟨3629901,3908216⟩,
  ⟨3629859,3908178⟩,
  ⟨3629817,3908140⟩,
  ⟨3629776,3908102⟩
]

theorem screenB577900Block12736_12768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12736 screenB577900Boundary12768 screenB577900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12736 screenB577900Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12768_12800 : List CellEndpoint := [
  ⟨3629734,3908064⟩,
  ⟨3629692,3908026⟩,
  ⟨3629650,3907989⟩,
  ⟨3629609,3907951⟩,
  ⟨3629567,3907913⟩,
  ⟨3629525,3907875⟩,
  ⟨3629484,3907837⟩,
  ⟨3629442,3907799⟩,
  ⟨3629400,3907762⟩,
  ⟨3629358,3907724⟩,
  ⟨3629317,3907686⟩,
  ⟨3629275,3907648⟩,
  ⟨3629233,3907610⟩,
  ⟨3629192,3907572⟩,
  ⟨3629150,3907535⟩,
  ⟨3629108,3907497⟩,
  ⟨3629067,3907459⟩,
  ⟨3629025,3907421⟩,
  ⟨3628983,3907383⟩,
  ⟨3628942,3907346⟩,
  ⟨3628900,3907308⟩,
  ⟨3628858,3907270⟩,
  ⟨3628817,3907232⟩,
  ⟨3628775,3907194⟩,
  ⟨3628733,3907157⟩,
  ⟨3628692,3907119⟩,
  ⟨3628650,3907081⟩,
  ⟨3628608,3907043⟩,
  ⟨3628567,3907005⟩,
  ⟨3628525,3906968⟩,
  ⟨3628483,3906930⟩,
  ⟨3628442,3906892⟩
]

theorem screenB577900Block12768_12800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12768 screenB577900Boundary12800 screenB577900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12768 screenB577900Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12800_12832 : List CellEndpoint := [
  ⟨3628400,3906854⟩,
  ⟨3628359,3906817⟩,
  ⟨3628317,3906779⟩,
  ⟨3628275,3906741⟩,
  ⟨3628234,3906703⟩,
  ⟨3628192,3906665⟩,
  ⟨3628150,3906628⟩,
  ⟨3628109,3906590⟩,
  ⟨3628067,3906552⟩,
  ⟨3628026,3906514⟩,
  ⟨3627984,3906477⟩,
  ⟨3627942,3906439⟩,
  ⟨3627901,3906401⟩,
  ⟨3627859,3906364⟩,
  ⟨3627818,3906326⟩,
  ⟨3627776,3906288⟩,
  ⟨3627734,3906250⟩,
  ⟨3627693,3906213⟩,
  ⟨3627651,3906175⟩,
  ⟨3627610,3906137⟩,
  ⟨3627568,3906099⟩,
  ⟨3627526,3906062⟩,
  ⟨3627485,3906024⟩,
  ⟨3627443,3905986⟩,
  ⟨3627402,3905949⟩,
  ⟨3627360,3905911⟩,
  ⟨3627319,3905873⟩,
  ⟨3627277,3905835⟩,
  ⟨3627235,3905798⟩,
  ⟨3627194,3905760⟩,
  ⟨3627152,3905722⟩,
  ⟨3627111,3905685⟩
]

theorem screenB577900Block12800_12832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12800 screenB577900Boundary12832 screenB577900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12800 screenB577900Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12832_12864 : List CellEndpoint := [
  ⟨3627069,3905647⟩,
  ⟨3627028,3905609⟩,
  ⟨3626986,3905572⟩,
  ⟨3626945,3905534⟩,
  ⟨3626903,3905496⟩,
  ⟨3626861,3905459⟩,
  ⟨3626820,3905421⟩,
  ⟨3626778,3905383⟩,
  ⟨3626737,3905346⟩,
  ⟨3626695,3905308⟩,
  ⟨3626654,3905270⟩,
  ⟨3626612,3905233⟩,
  ⟨3626571,3905195⟩,
  ⟨3626529,3905157⟩,
  ⟨3626488,3905120⟩,
  ⟨3626446,3905082⟩,
  ⟨3626405,3905044⟩,
  ⟨3626363,3905007⟩,
  ⟨3626322,3904969⟩,
  ⟨3626280,3904931⟩,
  ⟨3626239,3904894⟩,
  ⟨3626197,3904856⟩,
  ⟨3626156,3904819⟩,
  ⟨3626114,3904781⟩,
  ⟨3626073,3904743⟩,
  ⟨3626031,3904706⟩,
  ⟨3625990,3904668⟩,
  ⟨3625948,3904630⟩,
  ⟨3625907,3904593⟩,
  ⟨3625865,3904555⟩,
  ⟨3625824,3904518⟩,
  ⟨3625782,3904480⟩
]

theorem screenB577900Block12832_12864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12832 screenB577900Boundary12864 screenB577900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12832 screenB577900Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12864_12896 : List CellEndpoint := [
  ⟨3625741,3904442⟩,
  ⟨3625699,3904405⟩,
  ⟨3625658,3904367⟩,
  ⟨3625616,3904330⟩,
  ⟨3625575,3904292⟩,
  ⟨3625533,3904254⟩,
  ⟨3625492,3904217⟩,
  ⟨3625451,3904179⟩,
  ⟨3625409,3904142⟩,
  ⟨3625368,3904104⟩,
  ⟨3625326,3904066⟩,
  ⟨3625285,3904029⟩,
  ⟨3625243,3903991⟩,
  ⟨3625202,3903954⟩,
  ⟨3625160,3903916⟩,
  ⟨3625119,3903879⟩,
  ⟨3625078,3903841⟩,
  ⟨3625036,3903804⟩,
  ⟨3624995,3903766⟩,
  ⟨3624953,3903728⟩,
  ⟨3624912,3903691⟩,
  ⟨3624871,3903653⟩,
  ⟨3624829,3903616⟩,
  ⟨3624788,3903578⟩,
  ⟨3624746,3903541⟩,
  ⟨3624705,3903503⟩,
  ⟨3624663,3903466⟩,
  ⟨3624622,3903428⟩,
  ⟨3624581,3903391⟩,
  ⟨3624539,3903353⟩,
  ⟨3624498,3903315⟩,
  ⟨3624456,3903278⟩
]

theorem screenB577900Block12864_12896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12864 screenB577900Boundary12896 screenB577900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12864 screenB577900Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12896_12928 : List CellEndpoint := [
  ⟨3624415,3903240⟩,
  ⟨3624374,3903203⟩,
  ⟨3624332,3903165⟩,
  ⟨3624291,3903128⟩,
  ⟨3624249,3903090⟩,
  ⟨3624208,3903053⟩,
  ⟨3624167,3903015⟩,
  ⟨3624125,3902978⟩,
  ⟨3624084,3902940⟩,
  ⟨3624043,3902903⟩,
  ⟨3624001,3902865⟩,
  ⟨3623960,3902828⟩,
  ⟨3623919,3902790⟩,
  ⟨3623877,3902753⟩,
  ⟨3623836,3902715⟩,
  ⟨3623794,3902678⟩,
  ⟨3623753,3902640⟩,
  ⟨3623712,3902603⟩,
  ⟨3623670,3902565⟩,
  ⟨3623629,3902528⟩,
  ⟨3623588,3902491⟩,
  ⟨3623546,3902453⟩,
  ⟨3623505,3902416⟩,
  ⟨3623464,3902378⟩,
  ⟨3623422,3902341⟩,
  ⟨3623381,3902303⟩,
  ⟨3623340,3902266⟩,
  ⟨3623298,3902228⟩,
  ⟨3623257,3902191⟩,
  ⟨3623216,3902153⟩,
  ⟨3623174,3902116⟩,
  ⟨3623133,3902079⟩
]

theorem screenB577900Block12896_12928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12896 screenB577900Boundary12928 screenB577900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12896 screenB577900Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12928_12960 : List CellEndpoint := [
  ⟨3623092,3902041⟩,
  ⟨3623051,3902004⟩,
  ⟨3623009,3901966⟩,
  ⟨3622968,3901929⟩,
  ⟨3622927,3901891⟩,
  ⟨3622885,3901854⟩,
  ⟨3622844,3901817⟩,
  ⟨3622803,3901779⟩,
  ⟨3622761,3901742⟩,
  ⟨3622720,3901704⟩,
  ⟨3622679,3901667⟩,
  ⟨3622638,3901629⟩,
  ⟨3622596,3901592⟩,
  ⟨3622555,3901555⟩,
  ⟨3622514,3901517⟩,
  ⟨3622472,3901480⟩,
  ⟨3622431,3901442⟩,
  ⟨3622390,3901405⟩,
  ⟨3622349,3901368⟩,
  ⟨3622307,3901330⟩,
  ⟨3622266,3901293⟩,
  ⟨3622225,3901255⟩,
  ⟨3622184,3901218⟩,
  ⟨3622142,3901181⟩,
  ⟨3622101,3901143⟩,
  ⟨3622060,3901106⟩,
  ⟨3622019,3901069⟩,
  ⟨3621977,3901031⟩,
  ⟨3621936,3900994⟩,
  ⟨3621895,3900956⟩,
  ⟨3621854,3900919⟩,
  ⟨3621812,3900882⟩
]

theorem screenB577900Block12928_12960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12928 screenB577900Boundary12960 screenB577900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12928 screenB577900Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12960_12992 : List CellEndpoint := [
  ⟨3621771,3900844⟩,
  ⟨3621730,3900807⟩,
  ⟨3621689,3900770⟩,
  ⟨3621648,3900732⟩,
  ⟨3621606,3900695⟩,
  ⟨3621565,3900658⟩,
  ⟨3621524,3900620⟩,
  ⟨3621483,3900583⟩,
  ⟨3621441,3900546⟩,
  ⟨3621400,3900508⟩,
  ⟨3621359,3900471⟩,
  ⟨3621318,3900434⟩,
  ⟨3621277,3900396⟩,
  ⟨3621235,3900359⟩,
  ⟨3621194,3900322⟩,
  ⟨3621153,3900284⟩,
  ⟨3621112,3900247⟩,
  ⟨3621071,3900210⟩,
  ⟨3621029,3900172⟩,
  ⟨3620988,3900135⟩,
  ⟨3620947,3900098⟩,
  ⟨3620906,3900061⟩,
  ⟨3620865,3900023⟩,
  ⟨3620824,3899986⟩,
  ⟨3620782,3899949⟩,
  ⟨3620741,3899911⟩,
  ⟨3620700,3899874⟩,
  ⟨3620659,3899837⟩,
  ⟨3620618,3899799⟩,
  ⟨3620577,3899762⟩,
  ⟨3620535,3899725⟩,
  ⟨3620494,3899688⟩
]

theorem screenB577900Block12960_12992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12960 screenB577900Boundary12992 screenB577900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12960 screenB577900Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12992_13024 : List CellEndpoint := [
  ⟨3620453,3899650⟩,
  ⟨3620412,3899613⟩,
  ⟨3620371,3899576⟩,
  ⟨3620330,3899539⟩,
  ⟨3620289,3899501⟩,
  ⟨3620247,3899464⟩,
  ⟨3620206,3899427⟩,
  ⟨3620165,3899390⟩,
  ⟨3620124,3899352⟩,
  ⟨3620083,3899315⟩,
  ⟨3620042,3899278⟩,
  ⟨3620001,3899240⟩,
  ⟨3619960,3899203⟩,
  ⟨3619918,3899166⟩,
  ⟨3619877,3899129⟩,
  ⟨3619836,3899092⟩,
  ⟨3619795,3899054⟩,
  ⟨3619754,3899017⟩,
  ⟨3619713,3898980⟩,
  ⟨3619672,3898943⟩,
  ⟨3619631,3898905⟩,
  ⟨3619590,3898868⟩,
  ⟨3619548,3898831⟩,
  ⟨3619507,3898794⟩,
  ⟨3619466,3898757⟩,
  ⟨3619425,3898719⟩,
  ⟨3619384,3898682⟩,
  ⟨3619343,3898645⟩,
  ⟨3619302,3898608⟩,
  ⟨3619261,3898570⟩,
  ⟨3619220,3898533⟩,
  ⟨3619179,3898496⟩
]

theorem screenB577900Block12992_13024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12992 screenB577900Boundary13024 screenB577900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12992 screenB577900Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13024_13056 : List CellEndpoint := [
  ⟨3619138,3898459⟩,
  ⟨3619097,3898422⟩,
  ⟨3619056,3898385⟩,
  ⟨3619014,3898347⟩,
  ⟨3618973,3898310⟩,
  ⟨3618932,3898273⟩,
  ⟨3618891,3898236⟩,
  ⟨3618850,3898199⟩,
  ⟨3618809,3898161⟩,
  ⟨3618768,3898124⟩,
  ⟨3618727,3898087⟩,
  ⟨3618686,3898050⟩,
  ⟨3618645,3898013⟩,
  ⟨3618604,3897976⟩,
  ⟨3618563,3897938⟩,
  ⟨3618522,3897901⟩,
  ⟨3618481,3897864⟩,
  ⟨3618440,3897827⟩,
  ⟨3618399,3897790⟩,
  ⟨3618358,3897753⟩,
  ⟨3618317,3897716⟩,
  ⟨3618276,3897678⟩,
  ⟨3618235,3897641⟩,
  ⟨3618194,3897604⟩,
  ⟨3618153,3897567⟩,
  ⟨3618112,3897530⟩,
  ⟨3618071,3897493⟩,
  ⟨3618030,3897456⟩,
  ⟨3617989,3897419⟩,
  ⟨3617948,3897381⟩,
  ⟨3617907,3897344⟩,
  ⟨3617866,3897307⟩
]

theorem screenB577900Block13024_13056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13024 screenB577900Boundary13056 screenB577900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13024 screenB577900Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13056_13088 : List CellEndpoint := [
  ⟨3617825,3897270⟩,
  ⟨3617784,3897233⟩,
  ⟨3617743,3897196⟩,
  ⟨3617702,3897159⟩,
  ⟨3617661,3897122⟩,
  ⟨3617620,3897085⟩,
  ⟨3617579,3897047⟩,
  ⟨3617538,3897010⟩,
  ⟨3617497,3896973⟩,
  ⟨3617456,3896936⟩,
  ⟨3617415,3896899⟩,
  ⟨3617374,3896862⟩,
  ⟨3617333,3896825⟩,
  ⟨3617292,3896788⟩,
  ⟨3617251,3896751⟩,
  ⟨3617210,3896714⟩,
  ⟨3617169,3896677⟩,
  ⟨3617128,3896640⟩,
  ⟨3617087,3896602⟩,
  ⟨3617046,3896565⟩,
  ⟨3617006,3896528⟩,
  ⟨3616965,3896491⟩,
  ⟨3616924,3896454⟩,
  ⟨3616883,3896417⟩,
  ⟨3616842,3896380⟩,
  ⟨3616801,3896343⟩,
  ⟨3616760,3896306⟩,
  ⟨3616719,3896269⟩,
  ⟨3616678,3896232⟩,
  ⟨3616637,3896195⟩,
  ⟨3616596,3896158⟩,
  ⟨3616555,3896121⟩
]

theorem screenB577900Block13056_13088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13056 screenB577900Boundary13088 screenB577900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13056 screenB577900Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13088_13120 : List CellEndpoint := [
  ⟨3616514,3896084⟩,
  ⟨3616473,3896047⟩,
  ⟨3616433,3896010⟩,
  ⟨3616392,3895973⟩,
  ⟨3616351,3895936⟩,
  ⟨3616310,3895899⟩,
  ⟨3616269,3895862⟩,
  ⟨3616228,3895825⟩,
  ⟨3616187,3895788⟩,
  ⟨3616146,3895751⟩,
  ⟨3616105,3895714⟩,
  ⟨3616065,3895677⟩,
  ⟨3616024,3895640⟩,
  ⟨3615983,3895603⟩,
  ⟨3615942,3895566⟩,
  ⟨3615901,3895529⟩,
  ⟨3615860,3895492⟩,
  ⟨3615819,3895455⟩,
  ⟨3615778,3895418⟩,
  ⟨3615737,3895381⟩,
  ⟨3615697,3895344⟩,
  ⟨3615656,3895307⟩,
  ⟨3615615,3895270⟩,
  ⟨3615574,3895233⟩,
  ⟨3615533,3895196⟩,
  ⟨3615492,3895159⟩,
  ⟨3615451,3895122⟩,
  ⟨3615411,3895085⟩,
  ⟨3615370,3895048⟩,
  ⟨3615329,3895011⟩,
  ⟨3615288,3894974⟩,
  ⟨3615247,3894937⟩
]

theorem screenB577900Block13088_13120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13088 screenB577900Boundary13120 screenB577900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13088 screenB577900Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13120_13152 : List CellEndpoint := [
  ⟨3615206,3894900⟩,
  ⟨3615166,3894863⟩,
  ⟨3615125,3894826⟩,
  ⟨3615084,3894789⟩,
  ⟨3615043,3894752⟩,
  ⟨3615002,3894715⟩,
  ⟨3614961,3894678⟩,
  ⟨3614921,3894642⟩,
  ⟨3614880,3894605⟩,
  ⟨3614839,3894568⟩,
  ⟨3614798,3894531⟩,
  ⟨3614757,3894494⟩,
  ⟨3614717,3894457⟩,
  ⟨3614676,3894420⟩,
  ⟨3614635,3894383⟩,
  ⟨3614594,3894346⟩,
  ⟨3614553,3894309⟩,
  ⟨3614513,3894272⟩,
  ⟨3614472,3894235⟩,
  ⟨3614431,3894198⟩,
  ⟨3614390,3894162⟩,
  ⟨3614349,3894125⟩,
  ⟨3614309,3894088⟩,
  ⟨3614268,3894051⟩,
  ⟨3614227,3894014⟩,
  ⟨3614186,3893977⟩,
  ⟨3614146,3893940⟩,
  ⟨3614105,3893903⟩,
  ⟨3614064,3893866⟩,
  ⟨3614023,3893830⟩,
  ⟨3613983,3893793⟩,
  ⟨3613942,3893756⟩
]

theorem screenB577900Block13120_13152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13120 screenB577900Boundary13152 screenB577900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13120 screenB577900Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13152_13184 : List CellEndpoint := [
  ⟨3613901,3893719⟩,
  ⟨3613860,3893682⟩,
  ⟨3613820,3893645⟩,
  ⟨3613779,3893608⟩,
  ⟨3613738,3893571⟩,
  ⟨3613697,3893535⟩,
  ⟨3613657,3893498⟩,
  ⟨3613616,3893461⟩,
  ⟨3613575,3893424⟩,
  ⟨3613534,3893387⟩,
  ⟨3613494,3893350⟩,
  ⟨3613453,3893314⟩,
  ⟨3613412,3893277⟩,
  ⟨3613371,3893240⟩,
  ⟨3613331,3893203⟩,
  ⟨3613290,3893166⟩,
  ⟨3613249,3893129⟩,
  ⟨3613209,3893093⟩,
  ⟨3613168,3893056⟩,
  ⟨3613127,3893019⟩,
  ⟨3613087,3892982⟩,
  ⟨3613046,3892945⟩,
  ⟨3613005,3892908⟩,
  ⟨3612964,3892872⟩,
  ⟨3612924,3892835⟩,
  ⟨3612883,3892798⟩,
  ⟨3612842,3892761⟩,
  ⟨3612802,3892724⟩,
  ⟨3612761,3892688⟩,
  ⟨3612720,3892651⟩,
  ⟨3612680,3892614⟩,
  ⟨3612639,3892577⟩
]

theorem screenB577900Block13152_13184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13152 screenB577900Boundary13184 screenB577900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13152 screenB577900Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13184_13216 : List CellEndpoint := [
  ⟨3612598,3892540⟩,
  ⟨3612558,3892504⟩,
  ⟨3612517,3892467⟩,
  ⟨3612476,3892430⟩,
  ⟨3612436,3892393⟩,
  ⟨3612395,3892356⟩,
  ⟨3612354,3892320⟩,
  ⟨3612314,3892283⟩,
  ⟨3612273,3892246⟩,
  ⟨3612232,3892209⟩,
  ⟨3612192,3892173⟩,
  ⟨3612151,3892136⟩,
  ⟨3612110,3892099⟩,
  ⟨3612070,3892062⟩,
  ⟨3612029,3892026⟩,
  ⟨3611989,3891989⟩,
  ⟨3611948,3891952⟩,
  ⟨3611907,3891915⟩,
  ⟨3611867,3891879⟩,
  ⟨3611826,3891842⟩,
  ⟨3611785,3891805⟩,
  ⟨3611745,3891768⟩,
  ⟨3611704,3891732⟩,
  ⟨3611664,3891695⟩,
  ⟨3611623,3891658⟩,
  ⟨3611582,3891621⟩,
  ⟨3611542,3891585⟩,
  ⟨3611501,3891548⟩,
  ⟨3611460,3891511⟩,
  ⟨3611420,3891474⟩,
  ⟨3611379,3891438⟩,
  ⟨3611339,3891401⟩
]

theorem screenB577900Block13184_13216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13184 screenB577900Boundary13216 screenB577900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13184 screenB577900Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13216_13248 : List CellEndpoint := [
  ⟨3611298,3891364⟩,
  ⟨3611257,3891328⟩,
  ⟨3611217,3891291⟩,
  ⟨3611176,3891254⟩,
  ⟨3611136,3891218⟩,
  ⟨3611095,3891181⟩,
  ⟨3611055,3891144⟩,
  ⟨3611014,3891107⟩,
  ⟨3610973,3891071⟩,
  ⟨3610933,3891034⟩,
  ⟨3610892,3890997⟩,
  ⟨3610852,3890961⟩,
  ⟨3610811,3890924⟩,
  ⟨3610770,3890887⟩,
  ⟨3610730,3890851⟩,
  ⟨3610689,3890814⟩,
  ⟨3610649,3890777⟩,
  ⟨3610608,3890741⟩,
  ⟨3610568,3890704⟩,
  ⟨3610527,3890667⟩,
  ⟨3610486,3890631⟩,
  ⟨3610446,3890594⟩,
  ⟨3610405,3890557⟩,
  ⟨3610365,3890521⟩,
  ⟨3610324,3890484⟩,
  ⟨3610284,3890447⟩,
  ⟨3610243,3890411⟩,
  ⟨3610203,3890374⟩,
  ⟨3610162,3890337⟩,
  ⟨3610122,3890301⟩,
  ⟨3610081,3890264⟩,
  ⟨3610040,3890227⟩
]

theorem screenB577900Block13216_13248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13216 screenB577900Boundary13248 screenB577900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13216 screenB577900Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13248_13280 : List CellEndpoint := [
  ⟨3610000,3890191⟩,
  ⟨3609959,3890154⟩,
  ⟨3609919,3890118⟩,
  ⟨3609878,3890081⟩,
  ⟨3609838,3890044⟩,
  ⟨3609797,3890008⟩,
  ⟨3609757,3889971⟩,
  ⟨3609716,3889934⟩,
  ⟨3609676,3889898⟩,
  ⟨3609635,3889861⟩,
  ⟨3609595,3889825⟩,
  ⟨3609554,3889788⟩,
  ⟨3609514,3889751⟩,
  ⟨3609473,3889715⟩,
  ⟨3609433,3889678⟩,
  ⟨3609392,3889642⟩,
  ⟨3609352,3889605⟩,
  ⟨3609311,3889568⟩,
  ⟨3609271,3889532⟩,
  ⟨3609230,3889495⟩,
  ⟨3609190,3889459⟩,
  ⟨3609149,3889422⟩,
  ⟨3609109,3889385⟩,
  ⟨3609069,3889349⟩,
  ⟨3609028,3889312⟩,
  ⟨3608988,3889276⟩,
  ⟨3608947,3889239⟩,
  ⟨3608907,3889203⟩,
  ⟨3608866,3889166⟩,
  ⟨3608826,3889129⟩,
  ⟨3608785,3889093⟩,
  ⟨3608745,3889056⟩
]

theorem screenB577900Block13248_13280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13248 screenB577900Boundary13280 screenB577900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13248 screenB577900Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13280_13312 : List CellEndpoint := [
  ⟨3608704,3889020⟩,
  ⟨3608664,3888983⟩,
  ⟨3608624,3888947⟩,
  ⟨3608583,3888910⟩,
  ⟨3608543,3888874⟩,
  ⟨3608502,3888837⟩,
  ⟨3608462,3888801⟩,
  ⟨3608421,3888764⟩,
  ⟨3608381,3888727⟩,
  ⟨3608341,3888691⟩,
  ⟨3608300,3888654⟩,
  ⟨3608260,3888618⟩,
  ⟨3608219,3888581⟩,
  ⟨3608179,3888545⟩,
  ⟨3608138,3888508⟩,
  ⟨3608098,3888472⟩,
  ⟨3608058,3888435⟩,
  ⟨3608017,3888399⟩,
  ⟨3607977,3888362⟩,
  ⟨3607936,3888326⟩,
  ⟨3607896,3888289⟩,
  ⟨3607856,3888253⟩,
  ⟨3607815,3888216⟩,
  ⟨3607775,3888180⟩,
  ⟨3607734,3888143⟩,
  ⟨3607694,3888107⟩,
  ⟨3607654,3888070⟩,
  ⟨3607613,3888034⟩,
  ⟨3607573,3887997⟩,
  ⟨3607533,3887961⟩,
  ⟨3607492,3887924⟩,
  ⟨3607452,3887888⟩
]

theorem screenB577900Block13280_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13280 screenB577900Boundary13312 screenB577900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13280 screenB577900Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12288_12352 : List CellEndpoint := screenB577900Rows12288_12320++screenB577900Rows12320_12352
theorem screenB577900Block12288_12352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary12352 screenB577900Rows12288_12352 :=
  screenB577900Block12288_12320.append screenB577900Block12320_12352

def screenB577900Rows12352_12416 : List CellEndpoint := screenB577900Rows12352_12384++screenB577900Rows12384_12416
theorem screenB577900Block12352_12416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12352 screenB577900Boundary12416 screenB577900Rows12352_12416 :=
  screenB577900Block12352_12384.append screenB577900Block12384_12416

def screenB577900Rows12288_12416 : List CellEndpoint := screenB577900Rows12288_12352++screenB577900Rows12352_12416
theorem screenB577900Block12288_12416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary12416 screenB577900Rows12288_12416 :=
  screenB577900Block12288_12352.append screenB577900Block12352_12416

def screenB577900Rows12416_12480 : List CellEndpoint := screenB577900Rows12416_12448++screenB577900Rows12448_12480
theorem screenB577900Block12416_12480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12416 screenB577900Boundary12480 screenB577900Rows12416_12480 :=
  screenB577900Block12416_12448.append screenB577900Block12448_12480

def screenB577900Rows12480_12544 : List CellEndpoint := screenB577900Rows12480_12512++screenB577900Rows12512_12544
theorem screenB577900Block12480_12544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12480 screenB577900Boundary12544 screenB577900Rows12480_12544 :=
  screenB577900Block12480_12512.append screenB577900Block12512_12544

def screenB577900Rows12416_12544 : List CellEndpoint := screenB577900Rows12416_12480++screenB577900Rows12480_12544
theorem screenB577900Block12416_12544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12416 screenB577900Boundary12544 screenB577900Rows12416_12544 :=
  screenB577900Block12416_12480.append screenB577900Block12480_12544

def screenB577900Rows12288_12544 : List CellEndpoint := screenB577900Rows12288_12416++screenB577900Rows12416_12544
theorem screenB577900Block12288_12544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary12544 screenB577900Rows12288_12544 :=
  screenB577900Block12288_12416.append screenB577900Block12416_12544

def screenB577900Rows12544_12608 : List CellEndpoint := screenB577900Rows12544_12576++screenB577900Rows12576_12608
theorem screenB577900Block12544_12608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12544 screenB577900Boundary12608 screenB577900Rows12544_12608 :=
  screenB577900Block12544_12576.append screenB577900Block12576_12608

def screenB577900Rows12608_12672 : List CellEndpoint := screenB577900Rows12608_12640++screenB577900Rows12640_12672
theorem screenB577900Block12608_12672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12608 screenB577900Boundary12672 screenB577900Rows12608_12672 :=
  screenB577900Block12608_12640.append screenB577900Block12640_12672

def screenB577900Rows12544_12672 : List CellEndpoint := screenB577900Rows12544_12608++screenB577900Rows12608_12672
theorem screenB577900Block12544_12672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12544 screenB577900Boundary12672 screenB577900Rows12544_12672 :=
  screenB577900Block12544_12608.append screenB577900Block12608_12672

def screenB577900Rows12672_12736 : List CellEndpoint := screenB577900Rows12672_12704++screenB577900Rows12704_12736
theorem screenB577900Block12672_12736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12672 screenB577900Boundary12736 screenB577900Rows12672_12736 :=
  screenB577900Block12672_12704.append screenB577900Block12704_12736

def screenB577900Rows12736_12800 : List CellEndpoint := screenB577900Rows12736_12768++screenB577900Rows12768_12800
theorem screenB577900Block12736_12800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12736 screenB577900Boundary12800 screenB577900Rows12736_12800 :=
  screenB577900Block12736_12768.append screenB577900Block12768_12800

def screenB577900Rows12672_12800 : List CellEndpoint := screenB577900Rows12672_12736++screenB577900Rows12736_12800
theorem screenB577900Block12672_12800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12672 screenB577900Boundary12800 screenB577900Rows12672_12800 :=
  screenB577900Block12672_12736.append screenB577900Block12736_12800

def screenB577900Rows12544_12800 : List CellEndpoint := screenB577900Rows12544_12672++screenB577900Rows12672_12800
theorem screenB577900Block12544_12800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12544 screenB577900Boundary12800 screenB577900Rows12544_12800 :=
  screenB577900Block12544_12672.append screenB577900Block12672_12800

def screenB577900Rows12288_12800 : List CellEndpoint := screenB577900Rows12288_12544++screenB577900Rows12544_12800
theorem screenB577900Block12288_12800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary12800 screenB577900Rows12288_12800 :=
  screenB577900Block12288_12544.append screenB577900Block12544_12800

def screenB577900Rows12800_12864 : List CellEndpoint := screenB577900Rows12800_12832++screenB577900Rows12832_12864
theorem screenB577900Block12800_12864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12800 screenB577900Boundary12864 screenB577900Rows12800_12864 :=
  screenB577900Block12800_12832.append screenB577900Block12832_12864

def screenB577900Rows12864_12928 : List CellEndpoint := screenB577900Rows12864_12896++screenB577900Rows12896_12928
theorem screenB577900Block12864_12928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12864 screenB577900Boundary12928 screenB577900Rows12864_12928 :=
  screenB577900Block12864_12896.append screenB577900Block12896_12928

def screenB577900Rows12800_12928 : List CellEndpoint := screenB577900Rows12800_12864++screenB577900Rows12864_12928
theorem screenB577900Block12800_12928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12800 screenB577900Boundary12928 screenB577900Rows12800_12928 :=
  screenB577900Block12800_12864.append screenB577900Block12864_12928

def screenB577900Rows12928_12992 : List CellEndpoint := screenB577900Rows12928_12960++screenB577900Rows12960_12992
theorem screenB577900Block12928_12992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12928 screenB577900Boundary12992 screenB577900Rows12928_12992 :=
  screenB577900Block12928_12960.append screenB577900Block12960_12992

def screenB577900Rows12992_13056 : List CellEndpoint := screenB577900Rows12992_13024++screenB577900Rows13024_13056
theorem screenB577900Block12992_13056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12992 screenB577900Boundary13056 screenB577900Rows12992_13056 :=
  screenB577900Block12992_13024.append screenB577900Block13024_13056

def screenB577900Rows12928_13056 : List CellEndpoint := screenB577900Rows12928_12992++screenB577900Rows12992_13056
theorem screenB577900Block12928_13056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12928 screenB577900Boundary13056 screenB577900Rows12928_13056 :=
  screenB577900Block12928_12992.append screenB577900Block12992_13056

def screenB577900Rows12800_13056 : List CellEndpoint := screenB577900Rows12800_12928++screenB577900Rows12928_13056
theorem screenB577900Block12800_13056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12800 screenB577900Boundary13056 screenB577900Rows12800_13056 :=
  screenB577900Block12800_12928.append screenB577900Block12928_13056

def screenB577900Rows13056_13120 : List CellEndpoint := screenB577900Rows13056_13088++screenB577900Rows13088_13120
theorem screenB577900Block13056_13120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13056 screenB577900Boundary13120 screenB577900Rows13056_13120 :=
  screenB577900Block13056_13088.append screenB577900Block13088_13120

def screenB577900Rows13120_13184 : List CellEndpoint := screenB577900Rows13120_13152++screenB577900Rows13152_13184
theorem screenB577900Block13120_13184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13120 screenB577900Boundary13184 screenB577900Rows13120_13184 :=
  screenB577900Block13120_13152.append screenB577900Block13152_13184

def screenB577900Rows13056_13184 : List CellEndpoint := screenB577900Rows13056_13120++screenB577900Rows13120_13184
theorem screenB577900Block13056_13184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13056 screenB577900Boundary13184 screenB577900Rows13056_13184 :=
  screenB577900Block13056_13120.append screenB577900Block13120_13184

def screenB577900Rows13184_13248 : List CellEndpoint := screenB577900Rows13184_13216++screenB577900Rows13216_13248
theorem screenB577900Block13184_13248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13184 screenB577900Boundary13248 screenB577900Rows13184_13248 :=
  screenB577900Block13184_13216.append screenB577900Block13216_13248

def screenB577900Rows13248_13312 : List CellEndpoint := screenB577900Rows13248_13280++screenB577900Rows13280_13312
theorem screenB577900Block13248_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13248 screenB577900Boundary13312 screenB577900Rows13248_13312 :=
  screenB577900Block13248_13280.append screenB577900Block13280_13312

def screenB577900Rows13184_13312 : List CellEndpoint := screenB577900Rows13184_13248++screenB577900Rows13248_13312
theorem screenB577900Block13184_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13184 screenB577900Boundary13312 screenB577900Rows13184_13312 :=
  screenB577900Block13184_13248.append screenB577900Block13248_13312

def screenB577900Rows13056_13312 : List CellEndpoint := screenB577900Rows13056_13184++screenB577900Rows13184_13312
theorem screenB577900Block13056_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13056 screenB577900Boundary13312 screenB577900Rows13056_13312 :=
  screenB577900Block13056_13184.append screenB577900Block13184_13312

def screenB577900Rows12800_13312 : List CellEndpoint := screenB577900Rows12800_13056++screenB577900Rows13056_13312
theorem screenB577900Block12800_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12800 screenB577900Boundary13312 screenB577900Rows12800_13312 :=
  screenB577900Block12800_13056.append screenB577900Block13056_13312

def screenB577900Rows12288_13312 : List CellEndpoint := screenB577900Rows12288_12800++screenB577900Rows12800_13312
theorem screenB577900Block12288_13312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary13312 screenB577900Rows12288_13312 :=
  screenB577900Block12288_12800.append screenB577900Block12800_13312

end V8.RealModel.ScreenGrid
