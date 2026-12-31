import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows08704_08736 : List CellEndpoint := [
  ⟨3751362,4019057⟩,
  ⟨3751304,4019002⟩,
  ⟨3751246,4018948⟩,
  ⟨3751188,4018894⟩,
  ⟨3751130,4018840⟩,
  ⟨3751072,4018786⟩,
  ⟨3751014,4018732⟩,
  ⟨3750955,4018678⟩,
  ⟨3750897,4018624⟩,
  ⟨3750839,4018570⟩,
  ⟨3750781,4018515⟩,
  ⟨3750723,4018461⟩,
  ⟨3750665,4018407⟩,
  ⟨3750607,4018353⟩,
  ⟨3750549,4018299⟩,
  ⟨3750491,4018245⟩,
  ⟨3750433,4018191⟩,
  ⟨3750375,4018137⟩,
  ⟨3750317,4018083⟩,
  ⟨3750259,4018029⟩,
  ⟨3750200,4017975⟩,
  ⟨3750142,4017921⟩,
  ⟨3750084,4017867⟩,
  ⟨3750026,4017813⟩,
  ⟨3749968,4017759⟩,
  ⟨3749910,4017705⟩,
  ⟨3749852,4017651⟩,
  ⟨3749794,4017597⟩,
  ⟨3749736,4017543⟩,
  ⟨3749678,4017489⟩,
  ⟨3749620,4017435⟩,
  ⟨3749562,4017381⟩
]

theorem screenA433200Block08704_08736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08704 screenA433200Boundary08736 screenA433200Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8704 screenA433200Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08736_08768 : List CellEndpoint := [
  ⟨3749504,4017327⟩,
  ⟨3749447,4017273⟩,
  ⟨3749389,4017219⟩,
  ⟨3749331,4017165⟩,
  ⟨3749273,4017111⟩,
  ⟨3749215,4017057⟩,
  ⟨3749157,4017003⟩,
  ⟨3749099,4016949⟩,
  ⟨3749041,4016895⟩,
  ⟨3748983,4016841⟩,
  ⟨3748925,4016787⟩,
  ⟨3748867,4016734⟩,
  ⟨3748809,4016680⟩,
  ⟨3748751,4016626⟩,
  ⟨3748694,4016572⟩,
  ⟨3748636,4016518⟩,
  ⟨3748578,4016464⟩,
  ⟨3748520,4016410⟩,
  ⟨3748462,4016356⟩,
  ⟨3748404,4016302⟩,
  ⟨3748346,4016249⟩,
  ⟨3748288,4016195⟩,
  ⟨3748231,4016141⟩,
  ⟨3748173,4016087⟩,
  ⟨3748115,4016033⟩,
  ⟨3748057,4015979⟩,
  ⟨3747999,4015926⟩,
  ⟨3747941,4015872⟩,
  ⟨3747884,4015818⟩,
  ⟨3747826,4015764⟩,
  ⟨3747768,4015710⟩,
  ⟨3747710,4015656⟩
]

theorem screenA433200Block08736_08768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08736 screenA433200Boundary08768 screenA433200Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8736 screenA433200Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08768_08800 : List CellEndpoint := [
  ⟨3747652,4015603⟩,
  ⟨3747595,4015549⟩,
  ⟨3747537,4015495⟩,
  ⟨3747479,4015441⟩,
  ⟨3747421,4015388⟩,
  ⟨3747364,4015334⟩,
  ⟨3747306,4015280⟩,
  ⟨3747248,4015226⟩,
  ⟨3747190,4015173⟩,
  ⟨3747133,4015119⟩,
  ⟨3747075,4015065⟩,
  ⟨3747017,4015011⟩,
  ⟨3746959,4014958⟩,
  ⟨3746902,4014904⟩,
  ⟨3746844,4014850⟩,
  ⟨3746786,4014796⟩,
  ⟨3746728,4014743⟩,
  ⟨3746671,4014689⟩,
  ⟨3746613,4014635⟩,
  ⟨3746555,4014582⟩,
  ⟨3746498,4014528⟩,
  ⟨3746440,4014474⟩,
  ⟨3746382,4014421⟩,
  ⟨3746325,4014367⟩,
  ⟨3746267,4014313⟩,
  ⟨3746209,4014260⟩,
  ⟨3746152,4014206⟩,
  ⟨3746094,4014152⟩,
  ⟨3746036,4014099⟩,
  ⟨3745979,4014045⟩,
  ⟨3745921,4013991⟩,
  ⟨3745864,4013938⟩
]

theorem screenA433200Block08768_08800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08768 screenA433200Boundary08800 screenA433200Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8768 screenA433200Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08800_08832 : List CellEndpoint := [
  ⟨3745806,4013884⟩,
  ⟨3745748,4013831⟩,
  ⟨3745691,4013777⟩,
  ⟨3745633,4013723⟩,
  ⟨3745576,4013670⟩,
  ⟨3745518,4013616⟩,
  ⟨3745460,4013563⟩,
  ⟨3745403,4013509⟩,
  ⟨3745345,4013455⟩,
  ⟨3745288,4013402⟩,
  ⟨3745230,4013348⟩,
  ⟨3745173,4013295⟩,
  ⟨3745115,4013241⟩,
  ⟨3745058,4013188⟩,
  ⟨3745000,4013134⟩,
  ⟨3744942,4013081⟩,
  ⟨3744885,4013027⟩,
  ⟨3744827,4012973⟩,
  ⟨3744770,4012920⟩,
  ⟨3744712,4012866⟩,
  ⟨3744655,4012813⟩,
  ⟨3744597,4012759⟩,
  ⟨3744540,4012706⟩,
  ⟨3744482,4012652⟩,
  ⟨3744425,4012599⟩,
  ⟨3744367,4012545⟩,
  ⟨3744310,4012492⟩,
  ⟨3744252,4012438⟩,
  ⟨3744195,4012385⟩,
  ⟨3744137,4012332⟩,
  ⟨3744080,4012278⟩,
  ⟨3744023,4012225⟩
]

theorem screenA433200Block08800_08832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08800 screenA433200Boundary08832 screenA433200Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8800 screenA433200Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08832_08864 : List CellEndpoint := [
  ⟨3743965,4012171⟩,
  ⟨3743908,4012118⟩,
  ⟨3743850,4012064⟩,
  ⟨3743793,4012011⟩,
  ⟨3743735,4011957⟩,
  ⟨3743678,4011904⟩,
  ⟨3743621,4011851⟩,
  ⟨3743563,4011797⟩,
  ⟨3743506,4011744⟩,
  ⟨3743448,4011690⟩,
  ⟨3743391,4011637⟩,
  ⟨3743334,4011584⟩,
  ⟨3743276,4011530⟩,
  ⟨3743219,4011477⟩,
  ⟨3743161,4011424⟩,
  ⟨3743104,4011370⟩,
  ⟨3743047,4011317⟩,
  ⟨3742989,4011263⟩,
  ⟨3742932,4011210⟩,
  ⟨3742875,4011157⟩,
  ⟨3742817,4011103⟩,
  ⟨3742760,4011050⟩,
  ⟨3742703,4010997⟩,
  ⟨3742645,4010943⟩,
  ⟨3742588,4010890⟩,
  ⟨3742531,4010837⟩,
  ⟨3742473,4010784⟩,
  ⟨3742416,4010730⟩,
  ⟨3742359,4010677⟩,
  ⟨3742302,4010624⟩,
  ⟨3742244,4010570⟩,
  ⟨3742187,4010517⟩
]

theorem screenA433200Block08832_08864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08832 screenA433200Boundary08864 screenA433200Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8832 screenA433200Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08864_08896 : List CellEndpoint := [
  ⟨3742130,4010464⟩,
  ⟨3742073,4010411⟩,
  ⟨3742015,4010357⟩,
  ⟨3741958,4010304⟩,
  ⟨3741901,4010251⟩,
  ⟨3741843,4010197⟩,
  ⟨3741786,4010144⟩,
  ⟨3741729,4010091⟩,
  ⟨3741672,4010038⟩,
  ⟨3741615,4009985⟩,
  ⟨3741557,4009931⟩,
  ⟨3741500,4009878⟩,
  ⟨3741443,4009825⟩,
  ⟨3741386,4009772⟩,
  ⟨3741329,4009719⟩,
  ⟨3741271,4009665⟩,
  ⟨3741214,4009612⟩,
  ⟨3741157,4009559⟩,
  ⟨3741100,4009506⟩,
  ⟨3741043,4009453⟩,
  ⟨3740985,4009399⟩,
  ⟨3740928,4009346⟩,
  ⟨3740871,4009293⟩,
  ⟨3740814,4009240⟩,
  ⟨3740757,4009187⟩,
  ⟨3740700,4009134⟩,
  ⟨3740643,4009081⟩,
  ⟨3740585,4009027⟩,
  ⟨3740528,4008974⟩,
  ⟨3740471,4008921⟩,
  ⟨3740414,4008868⟩,
  ⟨3740357,4008815⟩
]

theorem screenA433200Block08864_08896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08864 screenA433200Boundary08896 screenA433200Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8864 screenA433200Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08896_08928 : List CellEndpoint := [
  ⟨3740300,4008762⟩,
  ⟨3740243,4008709⟩,
  ⟨3740186,4008656⟩,
  ⟨3740129,4008603⟩,
  ⟨3740072,4008550⟩,
  ⟨3740014,4008496⟩,
  ⟨3739957,4008443⟩,
  ⟨3739900,4008390⟩,
  ⟨3739843,4008337⟩,
  ⟨3739786,4008284⟩,
  ⟨3739729,4008231⟩,
  ⟨3739672,4008178⟩,
  ⟨3739615,4008125⟩,
  ⟨3739558,4008072⟩,
  ⟨3739501,4008019⟩,
  ⟨3739444,4007966⟩,
  ⟨3739387,4007913⟩,
  ⟨3739330,4007860⟩,
  ⟨3739273,4007807⟩,
  ⟨3739216,4007754⟩,
  ⟨3739159,4007701⟩,
  ⟨3739102,4007648⟩,
  ⟨3739045,4007595⟩,
  ⟨3738988,4007542⟩,
  ⟨3738931,4007489⟩,
  ⟨3738874,4007436⟩,
  ⟨3738817,4007383⟩,
  ⟨3738760,4007330⟩,
  ⟨3738703,4007277⟩,
  ⟨3738646,4007224⟩,
  ⟨3738589,4007171⟩,
  ⟨3738532,4007118⟩
]

theorem screenA433200Block08896_08928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08896 screenA433200Boundary08928 screenA433200Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8896 screenA433200Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08928_08960 : List CellEndpoint := [
  ⟨3738475,4007065⟩,
  ⟨3738419,4007012⟩,
  ⟨3738362,4006960⟩,
  ⟨3738305,4006907⟩,
  ⟨3738248,4006854⟩,
  ⟨3738191,4006801⟩,
  ⟨3738134,4006748⟩,
  ⟨3738077,4006695⟩,
  ⟨3738020,4006642⟩,
  ⟨3737963,4006589⟩,
  ⟨3737906,4006536⟩,
  ⟨3737850,4006484⟩,
  ⟨3737793,4006431⟩,
  ⟨3737736,4006378⟩,
  ⟨3737679,4006325⟩,
  ⟨3737622,4006272⟩,
  ⟨3737565,4006219⟩,
  ⟨3737508,4006166⟩,
  ⟨3737452,4006114⟩,
  ⟨3737395,4006061⟩,
  ⟨3737338,4006008⟩,
  ⟨3737281,4005955⟩,
  ⟨3737224,4005902⟩,
  ⟨3737167,4005849⟩,
  ⟨3737111,4005797⟩,
  ⟨3737054,4005744⟩,
  ⟨3736997,4005691⟩,
  ⟨3736940,4005638⟩,
  ⟨3736883,4005585⟩,
  ⟨3736827,4005533⟩,
  ⟨3736770,4005480⟩,
  ⟨3736713,4005427⟩
]

theorem screenA433200Block08928_08960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08928 screenA433200Boundary08960 screenA433200Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8928 screenA433200Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08960_08992 : List CellEndpoint := [
  ⟨3736656,4005374⟩,
  ⟨3736600,4005322⟩,
  ⟨3736543,4005269⟩,
  ⟨3736486,4005216⟩,
  ⟨3736429,4005163⟩,
  ⟨3736373,4005111⟩,
  ⟨3736316,4005058⟩,
  ⟨3736259,4005005⟩,
  ⟨3736203,4004952⟩,
  ⟨3736146,4004900⟩,
  ⟨3736089,4004847⟩,
  ⟨3736032,4004794⟩,
  ⟨3735976,4004742⟩,
  ⟨3735919,4004689⟩,
  ⟨3735862,4004636⟩,
  ⟨3735806,4004584⟩,
  ⟨3735749,4004531⟩,
  ⟨3735692,4004478⟩,
  ⟨3735636,4004426⟩,
  ⟨3735579,4004373⟩,
  ⟨3735522,4004320⟩,
  ⟨3735466,4004268⟩,
  ⟨3735409,4004215⟩,
  ⟨3735352,4004162⟩,
  ⟨3735296,4004110⟩,
  ⟨3735239,4004057⟩,
  ⟨3735182,4004004⟩,
  ⟨3735126,4003952⟩,
  ⟨3735069,4003899⟩,
  ⟨3735013,4003847⟩,
  ⟨3734956,4003794⟩,
  ⟨3734899,4003741⟩
]

theorem screenA433200Block08960_08992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08960 screenA433200Boundary08992 screenA433200Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8960 screenA433200Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08992_09024 : List CellEndpoint := [
  ⟨3734843,4003689⟩,
  ⟨3734786,4003636⟩,
  ⟨3734730,4003584⟩,
  ⟨3734673,4003531⟩,
  ⟨3734616,4003478⟩,
  ⟨3734560,4003426⟩,
  ⟨3734503,4003373⟩,
  ⟨3734447,4003321⟩,
  ⟨3734390,4003268⟩,
  ⟨3734334,4003216⟩,
  ⟨3734277,4003163⟩,
  ⟨3734221,4003111⟩,
  ⟨3734164,4003058⟩,
  ⟨3734108,4003005⟩,
  ⟨3734051,4002953⟩,
  ⟨3733995,4002900⟩,
  ⟨3733938,4002848⟩,
  ⟨3733882,4002795⟩,
  ⟨3733825,4002743⟩,
  ⟨3733769,4002690⟩,
  ⟨3733712,4002638⟩,
  ⟨3733656,4002585⟩,
  ⟨3733599,4002533⟩,
  ⟨3733543,4002481⟩,
  ⟨3733486,4002428⟩,
  ⟨3733430,4002376⟩,
  ⟨3733373,4002323⟩,
  ⟨3733317,4002271⟩,
  ⟨3733260,4002218⟩,
  ⟨3733204,4002166⟩,
  ⟨3733147,4002113⟩,
  ⟨3733091,4002061⟩
]

theorem screenA433200Block08992_09024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08992 screenA433200Boundary09024 screenA433200Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 8992 screenA433200Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09024_09056 : List CellEndpoint := [
  ⟨3733035,4002008⟩,
  ⟨3732978,4001956⟩,
  ⟨3732922,4001904⟩,
  ⟨3732865,4001851⟩,
  ⟨3732809,4001799⟩,
  ⟨3732753,4001746⟩,
  ⟨3732696,4001694⟩,
  ⟨3732640,4001642⟩,
  ⟨3732583,4001589⟩,
  ⟨3732527,4001537⟩,
  ⟨3732471,4001484⟩,
  ⟨3732414,4001432⟩,
  ⟨3732358,4001380⟩,
  ⟨3732301,4001327⟩,
  ⟨3732245,4001275⟩,
  ⟨3732189,4001223⟩,
  ⟨3732132,4001170⟩,
  ⟨3732076,4001118⟩,
  ⟨3732020,4001066⟩,
  ⟨3731963,4001013⟩,
  ⟨3731907,4000961⟩,
  ⟨3731851,4000909⟩,
  ⟨3731794,4000856⟩,
  ⟨3731738,4000804⟩,
  ⟨3731682,4000752⟩,
  ⟨3731625,4000699⟩,
  ⟨3731569,4000647⟩,
  ⟨3731513,4000595⟩,
  ⟨3731457,4000543⟩,
  ⟨3731400,4000490⟩,
  ⟨3731344,4000438⟩,
  ⟨3731288,4000386⟩
]

theorem screenA433200Block09024_09056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09024 screenA433200Boundary09056 screenA433200Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9024 screenA433200Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09056_09088 : List CellEndpoint := [
  ⟨3731232,4000333⟩,
  ⟨3731175,4000281⟩,
  ⟨3731119,4000229⟩,
  ⟨3731063,4000177⟩,
  ⟨3731007,4000124⟩,
  ⟨3730950,4000072⟩,
  ⟨3730894,4000020⟩,
  ⟨3730838,3999968⟩,
  ⟨3730782,3999916⟩,
  ⟨3730725,3999863⟩,
  ⟨3730669,3999811⟩,
  ⟨3730613,3999759⟩,
  ⟨3730557,3999707⟩,
  ⟨3730501,3999655⟩,
  ⟨3730444,3999602⟩,
  ⟨3730388,3999550⟩,
  ⟨3730332,3999498⟩,
  ⟨3730276,3999446⟩,
  ⟨3730220,3999394⟩,
  ⟨3730163,3999341⟩,
  ⟨3730107,3999289⟩,
  ⟨3730051,3999237⟩,
  ⟨3729995,3999185⟩,
  ⟨3729939,3999133⟩,
  ⟨3729883,3999081⟩,
  ⟨3729827,3999029⟩,
  ⟨3729770,3998976⟩,
  ⟨3729714,3998924⟩,
  ⟨3729658,3998872⟩,
  ⟨3729602,3998820⟩,
  ⟨3729546,3998768⟩,
  ⟨3729490,3998716⟩
]

theorem screenA433200Block09056_09088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09056 screenA433200Boundary09088 screenA433200Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9056 screenA433200Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09088_09120 : List CellEndpoint := [
  ⟨3729434,3998664⟩,
  ⟨3729378,3998612⟩,
  ⟨3729322,3998560⟩,
  ⟨3729265,3998508⟩,
  ⟨3729209,3998455⟩,
  ⟨3729153,3998403⟩,
  ⟨3729097,3998351⟩,
  ⟨3729041,3998299⟩,
  ⟨3728985,3998247⟩,
  ⟨3728929,3998195⟩,
  ⟨3728873,3998143⟩,
  ⟨3728817,3998091⟩,
  ⟨3728761,3998039⟩,
  ⟨3728705,3997987⟩,
  ⟨3728649,3997935⟩,
  ⟨3728593,3997883⟩,
  ⟨3728537,3997831⟩,
  ⟨3728481,3997779⟩,
  ⟨3728425,3997727⟩,
  ⟨3728369,3997675⟩,
  ⟨3728313,3997623⟩,
  ⟨3728257,3997571⟩,
  ⟨3728201,3997519⟩,
  ⟨3728145,3997467⟩,
  ⟨3728089,3997415⟩,
  ⟨3728033,3997363⟩,
  ⟨3727977,3997311⟩,
  ⟨3727921,3997259⟩,
  ⟨3727865,3997207⟩,
  ⟨3727809,3997155⟩,
  ⟨3727753,3997103⟩,
  ⟨3727697,3997051⟩
]

theorem screenA433200Block09088_09120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09088 screenA433200Boundary09120 screenA433200Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9088 screenA433200Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09120_09152 : List CellEndpoint := [
  ⟨3727641,3996999⟩,
  ⟨3727585,3996947⟩,
  ⟨3727529,3996895⟩,
  ⟨3727473,3996844⟩,
  ⟨3727417,3996792⟩,
  ⟨3727362,3996740⟩,
  ⟨3727306,3996688⟩,
  ⟨3727250,3996636⟩,
  ⟨3727194,3996584⟩,
  ⟨3727138,3996532⟩,
  ⟨3727082,3996480⟩,
  ⟨3727026,3996428⟩,
  ⟨3726970,3996377⟩,
  ⟨3726914,3996325⟩,
  ⟨3726859,3996273⟩,
  ⟨3726803,3996221⟩,
  ⟨3726747,3996169⟩,
  ⟨3726691,3996117⟩,
  ⟨3726635,3996065⟩,
  ⟨3726579,3996014⟩,
  ⟨3726523,3995962⟩,
  ⟨3726468,3995910⟩,
  ⟨3726412,3995858⟩,
  ⟨3726356,3995806⟩,
  ⟨3726300,3995754⟩,
  ⟨3726244,3995703⟩,
  ⟨3726189,3995651⟩,
  ⟨3726133,3995599⟩,
  ⟨3726077,3995547⟩,
  ⟨3726021,3995495⟩,
  ⟨3725965,3995444⟩,
  ⟨3725910,3995392⟩
]

theorem screenA433200Block09120_09152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09120 screenA433200Boundary09152 screenA433200Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9120 screenA433200Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09152_09184 : List CellEndpoint := [
  ⟨3725854,3995340⟩,
  ⟨3725798,3995288⟩,
  ⟨3725742,3995237⟩,
  ⟨3725687,3995185⟩,
  ⟨3725631,3995133⟩,
  ⟨3725575,3995081⟩,
  ⟨3725519,3995030⟩,
  ⟨3725464,3994978⟩,
  ⟨3725408,3994926⟩,
  ⟨3725352,3994874⟩,
  ⟨3725296,3994823⟩,
  ⟨3725241,3994771⟩,
  ⟨3725185,3994719⟩,
  ⟨3725129,3994668⟩,
  ⟨3725074,3994616⟩,
  ⟨3725018,3994564⟩,
  ⟨3724962,3994512⟩,
  ⟨3724906,3994461⟩,
  ⟨3724851,3994409⟩,
  ⟨3724795,3994357⟩,
  ⟨3724739,3994306⟩,
  ⟨3724684,3994254⟩,
  ⟨3724628,3994202⟩,
  ⟨3724572,3994151⟩,
  ⟨3724517,3994099⟩,
  ⟨3724461,3994047⟩,
  ⟨3724405,3993996⟩,
  ⟨3724350,3993944⟩,
  ⟨3724294,3993892⟩,
  ⟨3724239,3993841⟩,
  ⟨3724183,3993789⟩,
  ⟨3724127,3993738⟩
]

theorem screenA433200Block09152_09184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09152 screenA433200Boundary09184 screenA433200Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9152 screenA433200Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows09184_09216 : List CellEndpoint := [
  ⟨3724072,3993686⟩,
  ⟨3724016,3993634⟩,
  ⟨3723960,3993583⟩,
  ⟨3723905,3993531⟩,
  ⟨3723849,3993480⟩,
  ⟨3723794,3993428⟩,
  ⟨3723738,3993376⟩,
  ⟨3723683,3993325⟩,
  ⟨3723627,3993273⟩,
  ⟨3723571,3993222⟩,
  ⟨3723516,3993170⟩,
  ⟨3723460,3993119⟩,
  ⟨3723405,3993067⟩,
  ⟨3723349,3993016⟩,
  ⟨3723294,3992964⟩,
  ⟨3723238,3992912⟩,
  ⟨3723182,3992861⟩,
  ⟨3723127,3992809⟩,
  ⟨3723071,3992758⟩,
  ⟨3723016,3992706⟩,
  ⟨3722960,3992655⟩,
  ⟨3722905,3992603⟩,
  ⟨3722849,3992552⟩,
  ⟨3722794,3992500⟩,
  ⟨3722738,3992449⟩,
  ⟨3722683,3992397⟩,
  ⟨3722627,3992346⟩,
  ⟨3722572,3992294⟩,
  ⟨3722516,3992243⟩,
  ⟨3722461,3992191⟩,
  ⟨3722405,3992140⟩,
  ⟨3722350,3992089⟩
]

theorem screenA433200Block09184_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09184 screenA433200Boundary09216 screenA433200Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 9184 screenA433200Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows08704_08768 : List CellEndpoint := screenA433200Rows08704_08736++screenA433200Rows08736_08768
theorem screenA433200Block08704_08768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08704 screenA433200Boundary08768 screenA433200Rows08704_08768 :=
  screenA433200Block08704_08736.append screenA433200Block08736_08768

def screenA433200Rows08768_08832 : List CellEndpoint := screenA433200Rows08768_08800++screenA433200Rows08800_08832
theorem screenA433200Block08768_08832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08768 screenA433200Boundary08832 screenA433200Rows08768_08832 :=
  screenA433200Block08768_08800.append screenA433200Block08800_08832

def screenA433200Rows08704_08832 : List CellEndpoint := screenA433200Rows08704_08768++screenA433200Rows08768_08832
theorem screenA433200Block08704_08832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08704 screenA433200Boundary08832 screenA433200Rows08704_08832 :=
  screenA433200Block08704_08768.append screenA433200Block08768_08832

def screenA433200Rows08832_08896 : List CellEndpoint := screenA433200Rows08832_08864++screenA433200Rows08864_08896
theorem screenA433200Block08832_08896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08832 screenA433200Boundary08896 screenA433200Rows08832_08896 :=
  screenA433200Block08832_08864.append screenA433200Block08864_08896

def screenA433200Rows08896_08960 : List CellEndpoint := screenA433200Rows08896_08928++screenA433200Rows08928_08960
theorem screenA433200Block08896_08960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08896 screenA433200Boundary08960 screenA433200Rows08896_08960 :=
  screenA433200Block08896_08928.append screenA433200Block08928_08960

def screenA433200Rows08832_08960 : List CellEndpoint := screenA433200Rows08832_08896++screenA433200Rows08896_08960
theorem screenA433200Block08832_08960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08832 screenA433200Boundary08960 screenA433200Rows08832_08960 :=
  screenA433200Block08832_08896.append screenA433200Block08896_08960

def screenA433200Rows08704_08960 : List CellEndpoint := screenA433200Rows08704_08832++screenA433200Rows08832_08960
theorem screenA433200Block08704_08960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08704 screenA433200Boundary08960 screenA433200Rows08704_08960 :=
  screenA433200Block08704_08832.append screenA433200Block08832_08960

def screenA433200Rows08960_09024 : List CellEndpoint := screenA433200Rows08960_08992++screenA433200Rows08992_09024
theorem screenA433200Block08960_09024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08960 screenA433200Boundary09024 screenA433200Rows08960_09024 :=
  screenA433200Block08960_08992.append screenA433200Block08992_09024

def screenA433200Rows09024_09088 : List CellEndpoint := screenA433200Rows09024_09056++screenA433200Rows09056_09088
theorem screenA433200Block09024_09088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09024 screenA433200Boundary09088 screenA433200Rows09024_09088 :=
  screenA433200Block09024_09056.append screenA433200Block09056_09088

def screenA433200Rows08960_09088 : List CellEndpoint := screenA433200Rows08960_09024++screenA433200Rows09024_09088
theorem screenA433200Block08960_09088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08960 screenA433200Boundary09088 screenA433200Rows08960_09088 :=
  screenA433200Block08960_09024.append screenA433200Block09024_09088

def screenA433200Rows09088_09152 : List CellEndpoint := screenA433200Rows09088_09120++screenA433200Rows09120_09152
theorem screenA433200Block09088_09152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09088 screenA433200Boundary09152 screenA433200Rows09088_09152 :=
  screenA433200Block09088_09120.append screenA433200Block09120_09152

def screenA433200Rows09152_09216 : List CellEndpoint := screenA433200Rows09152_09184++screenA433200Rows09184_09216
theorem screenA433200Block09152_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09152 screenA433200Boundary09216 screenA433200Rows09152_09216 :=
  screenA433200Block09152_09184.append screenA433200Block09184_09216

def screenA433200Rows09088_09216 : List CellEndpoint := screenA433200Rows09088_09152++screenA433200Rows09152_09216
theorem screenA433200Block09088_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09088 screenA433200Boundary09216 screenA433200Rows09088_09216 :=
  screenA433200Block09088_09152.append screenA433200Block09152_09216

def screenA433200Rows08960_09216 : List CellEndpoint := screenA433200Rows08960_09088++screenA433200Rows09088_09216
theorem screenA433200Block08960_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08960 screenA433200Boundary09216 screenA433200Rows08960_09216 :=
  screenA433200Block08960_09088.append screenA433200Block09088_09216

def screenA433200Rows08704_09216 : List CellEndpoint := screenA433200Rows08704_08960++screenA433200Rows08960_09216
theorem screenA433200Block08704_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08704 screenA433200Boundary09216 screenA433200Rows08704_09216 :=
  screenA433200Block08704_08960.append screenA433200Block08960_09216

end V8.RealModel.ScreenGrid
