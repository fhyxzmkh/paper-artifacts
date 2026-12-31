import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows10240_10272 : List CellEndpoint := [
  ⟨3695981,3967668⟩,
  ⟨3695931,3967621⟩,
  ⟨3695880,3967575⟩,
  ⟨3695830,3967528⟩,
  ⟨3695780,3967481⟩,
  ⟨3695729,3967435⟩,
  ⟨3695679,3967388⟩,
  ⟨3695629,3967342⟩,
  ⟨3695578,3967295⟩,
  ⟨3695528,3967249⟩,
  ⟨3695478,3967202⟩,
  ⟨3695427,3967156⟩,
  ⟨3695377,3967109⟩,
  ⟨3695327,3967063⟩,
  ⟨3695276,3967016⟩,
  ⟨3695226,3966970⟩,
  ⟨3695176,3966923⟩,
  ⟨3695125,3966877⟩,
  ⟨3695075,3966830⟩,
  ⟨3695025,3966784⟩,
  ⟨3694974,3966737⟩,
  ⟨3694924,3966691⟩,
  ⟨3694874,3966644⟩,
  ⟨3694823,3966598⟩,
  ⟨3694773,3966551⟩,
  ⟨3694723,3966505⟩,
  ⟨3694673,3966458⟩,
  ⟨3694622,3966412⟩,
  ⟨3694572,3966366⟩,
  ⟨3694522,3966319⟩,
  ⟨3694472,3966273⟩,
  ⟨3694421,3966226⟩
]

theorem screenA482200Block10240_10272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary10272 screenA482200Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10240 screenA482200Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10272_10304 : List CellEndpoint := [
  ⟨3694371,3966180⟩,
  ⟨3694321,3966133⟩,
  ⟨3694271,3966087⟩,
  ⟨3694220,3966041⟩,
  ⟨3694170,3965994⟩,
  ⟨3694120,3965948⟩,
  ⟨3694070,3965901⟩,
  ⟨3694019,3965855⟩,
  ⟨3693969,3965809⟩,
  ⟨3693919,3965762⟩,
  ⟨3693869,3965716⟩,
  ⟨3693819,3965669⟩,
  ⟨3693768,3965623⟩,
  ⟨3693718,3965577⟩,
  ⟨3693668,3965530⟩,
  ⟨3693618,3965484⟩,
  ⟨3693568,3965437⟩,
  ⟨3693518,3965391⟩,
  ⟨3693467,3965345⟩,
  ⟨3693417,3965298⟩,
  ⟨3693367,3965252⟩,
  ⟨3693317,3965206⟩,
  ⟨3693267,3965159⟩,
  ⟨3693216,3965113⟩,
  ⟨3693166,3965067⟩,
  ⟨3693116,3965020⟩,
  ⟨3693066,3964974⟩,
  ⟨3693016,3964928⟩,
  ⟨3692966,3964881⟩,
  ⟨3692916,3964835⟩,
  ⟨3692865,3964789⟩,
  ⟨3692815,3964742⟩
]

theorem screenA482200Block10272_10304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10272 screenA482200Boundary10304 screenA482200Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10272 screenA482200Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10304_10336 : List CellEndpoint := [
  ⟨3692765,3964696⟩,
  ⟨3692715,3964650⟩,
  ⟨3692665,3964603⟩,
  ⟨3692615,3964557⟩,
  ⟨3692565,3964511⟩,
  ⟨3692515,3964465⟩,
  ⟨3692465,3964418⟩,
  ⟨3692414,3964372⟩,
  ⟨3692364,3964326⟩,
  ⟨3692314,3964280⟩,
  ⟨3692264,3964233⟩,
  ⟨3692214,3964187⟩,
  ⟨3692164,3964141⟩,
  ⟨3692114,3964094⟩,
  ⟨3692064,3964048⟩,
  ⟨3692014,3964002⟩,
  ⟨3691964,3963956⟩,
  ⟨3691914,3963910⟩,
  ⟨3691864,3963863⟩,
  ⟨3691814,3963817⟩,
  ⟨3691763,3963771⟩,
  ⟨3691713,3963725⟩,
  ⟨3691663,3963678⟩,
  ⟨3691613,3963632⟩,
  ⟨3691563,3963586⟩,
  ⟨3691513,3963540⟩,
  ⟨3691463,3963494⟩,
  ⟨3691413,3963447⟩,
  ⟨3691363,3963401⟩,
  ⟨3691313,3963355⟩,
  ⟨3691263,3963309⟩,
  ⟨3691213,3963263⟩
]

theorem screenA482200Block10304_10336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10304 screenA482200Boundary10336 screenA482200Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10304 screenA482200Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10336_10368 : List CellEndpoint := [
  ⟨3691163,3963216⟩,
  ⟨3691113,3963170⟩,
  ⟨3691063,3963124⟩,
  ⟨3691013,3963078⟩,
  ⟨3690963,3963032⟩,
  ⟨3690913,3962986⟩,
  ⟨3690863,3962939⟩,
  ⟨3690813,3962893⟩,
  ⟨3690763,3962847⟩,
  ⟨3690713,3962801⟩,
  ⟨3690663,3962755⟩,
  ⟨3690613,3962709⟩,
  ⟨3690564,3962663⟩,
  ⟨3690514,3962617⟩,
  ⟨3690464,3962570⟩,
  ⟨3690414,3962524⟩,
  ⟨3690364,3962478⟩,
  ⟨3690314,3962432⟩,
  ⟨3690264,3962386⟩,
  ⟨3690214,3962340⟩,
  ⟨3690164,3962294⟩,
  ⟨3690114,3962248⟩,
  ⟨3690064,3962202⟩,
  ⟨3690014,3962155⟩,
  ⟨3689964,3962109⟩,
  ⟨3689915,3962063⟩,
  ⟨3689865,3962017⟩,
  ⟨3689815,3961971⟩,
  ⟨3689765,3961925⟩,
  ⟨3689715,3961879⟩,
  ⟨3689665,3961833⟩,
  ⟨3689615,3961787⟩
]

theorem screenA482200Block10336_10368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10336 screenA482200Boundary10368 screenA482200Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10336 screenA482200Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10368_10400 : List CellEndpoint := [
  ⟨3689565,3961741⟩,
  ⟨3689516,3961695⟩,
  ⟨3689466,3961649⟩,
  ⟨3689416,3961603⟩,
  ⟨3689366,3961557⟩,
  ⟨3689316,3961511⟩,
  ⟨3689266,3961465⟩,
  ⟨3689216,3961419⟩,
  ⟨3689167,3961373⟩,
  ⟨3689117,3961327⟩,
  ⟨3689067,3961281⟩,
  ⟨3689017,3961235⟩,
  ⟨3688967,3961189⟩,
  ⟨3688917,3961143⟩,
  ⟨3688868,3961097⟩,
  ⟨3688818,3961051⟩,
  ⟨3688768,3961005⟩,
  ⟨3688718,3960959⟩,
  ⟨3688668,3960913⟩,
  ⟨3688619,3960867⟩,
  ⟨3688569,3960821⟩,
  ⟨3688519,3960775⟩,
  ⟨3688469,3960729⟩,
  ⟨3688419,3960683⟩,
  ⟨3688370,3960637⟩,
  ⟨3688320,3960591⟩,
  ⟨3688270,3960545⟩,
  ⟨3688220,3960499⟩,
  ⟨3688171,3960453⟩,
  ⟨3688121,3960407⟩,
  ⟨3688071,3960361⟩,
  ⟨3688021,3960315⟩
]

theorem screenA482200Block10368_10400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10368 screenA482200Boundary10400 screenA482200Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10368 screenA482200Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10400_10432 : List CellEndpoint := [
  ⟨3687972,3960269⟩,
  ⟨3687922,3960223⟩,
  ⟨3687872,3960178⟩,
  ⟨3687822,3960132⟩,
  ⟨3687773,3960086⟩,
  ⟨3687723,3960040⟩,
  ⟨3687673,3959994⟩,
  ⟨3687623,3959948⟩,
  ⟨3687574,3959902⟩,
  ⟨3687524,3959856⟩,
  ⟨3687474,3959810⟩,
  ⟨3687425,3959764⟩,
  ⟨3687375,3959719⟩,
  ⟨3687325,3959673⟩,
  ⟨3687275,3959627⟩,
  ⟨3687226,3959581⟩,
  ⟨3687176,3959535⟩,
  ⟨3687126,3959489⟩,
  ⟨3687077,3959443⟩,
  ⟨3687027,3959398⟩,
  ⟨3686977,3959352⟩,
  ⟨3686928,3959306⟩,
  ⟨3686878,3959260⟩,
  ⟨3686828,3959214⟩,
  ⟨3686779,3959168⟩,
  ⟨3686729,3959123⟩,
  ⟨3686679,3959077⟩,
  ⟨3686630,3959031⟩,
  ⟨3686580,3958985⟩,
  ⟨3686530,3958939⟩,
  ⟨3686481,3958893⟩,
  ⟨3686431,3958848⟩
]

theorem screenA482200Block10400_10432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10400 screenA482200Boundary10432 screenA482200Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10400 screenA482200Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10432_10464 : List CellEndpoint := [
  ⟨3686382,3958802⟩,
  ⟨3686332,3958756⟩,
  ⟨3686282,3958710⟩,
  ⟨3686233,3958665⟩,
  ⟨3686183,3958619⟩,
  ⟨3686134,3958573⟩,
  ⟨3686084,3958527⟩,
  ⟨3686034,3958481⟩,
  ⟨3685985,3958436⟩,
  ⟨3685935,3958390⟩,
  ⟨3685886,3958344⟩,
  ⟨3685836,3958298⟩,
  ⟨3685786,3958253⟩,
  ⟨3685737,3958207⟩,
  ⟨3685687,3958161⟩,
  ⟨3685638,3958115⟩,
  ⟨3685588,3958070⟩,
  ⟨3685539,3958024⟩,
  ⟨3685489,3957978⟩,
  ⟨3685439,3957932⟩,
  ⟨3685390,3957887⟩,
  ⟨3685340,3957841⟩,
  ⟨3685291,3957795⟩,
  ⟨3685241,3957750⟩,
  ⟨3685192,3957704⟩,
  ⟨3685142,3957658⟩,
  ⟨3685093,3957613⟩,
  ⟨3685043,3957567⟩,
  ⟨3684994,3957521⟩,
  ⟨3684944,3957475⟩,
  ⟨3684895,3957430⟩,
  ⟨3684845,3957384⟩
]

theorem screenA482200Block10432_10464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10432 screenA482200Boundary10464 screenA482200Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10432 screenA482200Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10464_10496 : List CellEndpoint := [
  ⟨3684796,3957338⟩,
  ⟨3684746,3957293⟩,
  ⟨3684697,3957247⟩,
  ⟨3684647,3957201⟩,
  ⟨3684598,3957156⟩,
  ⟨3684548,3957110⟩,
  ⟨3684499,3957064⟩,
  ⟨3684449,3957019⟩,
  ⟨3684400,3956973⟩,
  ⟨3684350,3956928⟩,
  ⟨3684301,3956882⟩,
  ⟨3684251,3956836⟩,
  ⟨3684202,3956791⟩,
  ⟨3684152,3956745⟩,
  ⟨3684103,3956699⟩,
  ⟨3684053,3956654⟩,
  ⟨3684004,3956608⟩,
  ⟨3683955,3956563⟩,
  ⟨3683905,3956517⟩,
  ⟨3683856,3956471⟩,
  ⟨3683806,3956426⟩,
  ⟨3683757,3956380⟩,
  ⟨3683707,3956335⟩,
  ⟨3683658,3956289⟩,
  ⟨3683609,3956243⟩,
  ⟨3683559,3956198⟩,
  ⟨3683510,3956152⟩,
  ⟨3683460,3956107⟩,
  ⟨3683411,3956061⟩,
  ⟨3683362,3956016⟩,
  ⟨3683312,3955970⟩,
  ⟨3683263,3955924⟩
]

theorem screenA482200Block10464_10496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10464 screenA482200Boundary10496 screenA482200Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10464 screenA482200Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10496_10528 : List CellEndpoint := [
  ⟨3683214,3955879⟩,
  ⟨3683164,3955833⟩,
  ⟨3683115,3955788⟩,
  ⟨3683065,3955742⟩,
  ⟨3683016,3955697⟩,
  ⟨3682967,3955651⟩,
  ⟨3682917,3955606⟩,
  ⟨3682868,3955560⟩,
  ⟨3682819,3955515⟩,
  ⟨3682769,3955469⟩,
  ⟨3682720,3955424⟩,
  ⟨3682671,3955378⟩,
  ⟨3682621,3955333⟩,
  ⟨3682572,3955287⟩,
  ⟨3682523,3955242⟩,
  ⟨3682473,3955196⟩,
  ⟨3682424,3955151⟩,
  ⟨3682375,3955105⟩,
  ⟨3682325,3955060⟩,
  ⟨3682276,3955014⟩,
  ⟨3682227,3954969⟩,
  ⟨3682178,3954923⟩,
  ⟨3682128,3954878⟩,
  ⟨3682079,3954832⟩,
  ⟨3682030,3954787⟩,
  ⟨3681980,3954741⟩,
  ⟨3681931,3954696⟩,
  ⟨3681882,3954651⟩,
  ⟨3681833,3954605⟩,
  ⟨3681783,3954560⟩,
  ⟨3681734,3954514⟩,
  ⟨3681685,3954469⟩
]

theorem screenA482200Block10496_10528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10496 screenA482200Boundary10528 screenA482200Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10496 screenA482200Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10528_10560 : List CellEndpoint := [
  ⟨3681636,3954423⟩,
  ⟨3681586,3954378⟩,
  ⟨3681537,3954333⟩,
  ⟨3681488,3954287⟩,
  ⟨3681439,3954242⟩,
  ⟨3681389,3954196⟩,
  ⟨3681340,3954151⟩,
  ⟨3681291,3954106⟩,
  ⟨3681242,3954060⟩,
  ⟨3681192,3954015⟩,
  ⟨3681143,3953969⟩,
  ⟨3681094,3953924⟩,
  ⟨3681045,3953879⟩,
  ⟨3680996,3953833⟩,
  ⟨3680946,3953788⟩,
  ⟨3680897,3953742⟩,
  ⟨3680848,3953697⟩,
  ⟨3680799,3953652⟩,
  ⟨3680750,3953606⟩,
  ⟨3680700,3953561⟩,
  ⟨3680651,3953516⟩,
  ⟨3680602,3953470⟩,
  ⟨3680553,3953425⟩,
  ⟨3680504,3953380⟩,
  ⟨3680454,3953334⟩,
  ⟨3680405,3953289⟩,
  ⟨3680356,3953244⟩,
  ⟨3680307,3953198⟩,
  ⟨3680258,3953153⟩,
  ⟨3680209,3953108⟩,
  ⟨3680159,3953062⟩,
  ⟨3680110,3953017⟩
]

theorem screenA482200Block10528_10560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10528 screenA482200Boundary10560 screenA482200Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10528 screenA482200Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10560_10592 : List CellEndpoint := [
  ⟨3680061,3952972⟩,
  ⟨3680012,3952927⟩,
  ⟨3679963,3952881⟩,
  ⟨3679914,3952836⟩,
  ⟨3679865,3952791⟩,
  ⟨3679816,3952745⟩,
  ⟨3679766,3952700⟩,
  ⟨3679717,3952655⟩,
  ⟨3679668,3952610⟩,
  ⟨3679619,3952564⟩,
  ⟨3679570,3952519⟩,
  ⟨3679521,3952474⟩,
  ⟨3679472,3952428⟩,
  ⟨3679423,3952383⟩,
  ⟨3679374,3952338⟩,
  ⟨3679325,3952293⟩,
  ⟨3679276,3952247⟩,
  ⟨3679226,3952202⟩,
  ⟨3679177,3952157⟩,
  ⟨3679128,3952112⟩,
  ⟨3679079,3952067⟩,
  ⟨3679030,3952021⟩,
  ⟨3678981,3951976⟩,
  ⟨3678932,3951931⟩,
  ⟨3678883,3951886⟩,
  ⟨3678834,3951840⟩,
  ⟨3678785,3951795⟩,
  ⟨3678736,3951750⟩,
  ⟨3678687,3951705⟩,
  ⟨3678638,3951660⟩,
  ⟨3678589,3951614⟩,
  ⟨3678540,3951569⟩
]

theorem screenA482200Block10560_10592 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10560 screenA482200Boundary10592 screenA482200Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10560 screenA482200Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10592_10624 : List CellEndpoint := [
  ⟨3678491,3951524⟩,
  ⟨3678442,3951479⟩,
  ⟨3678393,3951434⟩,
  ⟨3678344,3951389⟩,
  ⟨3678295,3951343⟩,
  ⟨3678246,3951298⟩,
  ⟨3678197,3951253⟩,
  ⟨3678148,3951208⟩,
  ⟨3678099,3951163⟩,
  ⟨3678050,3951118⟩,
  ⟨3678001,3951073⟩,
  ⟨3677952,3951027⟩,
  ⟨3677903,3950982⟩,
  ⟨3677854,3950937⟩,
  ⟨3677805,3950892⟩,
  ⟨3677756,3950847⟩,
  ⟨3677707,3950802⟩,
  ⟨3677658,3950757⟩,
  ⟨3677609,3950712⟩,
  ⟨3677560,3950666⟩,
  ⟨3677511,3950621⟩,
  ⟨3677462,3950576⟩,
  ⟨3677413,3950531⟩,
  ⟨3677364,3950486⟩,
  ⟨3677315,3950441⟩,
  ⟨3677267,3950396⟩,
  ⟨3677218,3950351⟩,
  ⟨3677169,3950306⟩,
  ⟨3677120,3950261⟩,
  ⟨3677071,3950216⟩,
  ⟨3677022,3950170⟩,
  ⟨3676973,3950125⟩
]

theorem screenA482200Block10592_10624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10592 screenA482200Boundary10624 screenA482200Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10592 screenA482200Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10624_10656 : List CellEndpoint := [
  ⟨3676924,3950080⟩,
  ⟨3676875,3950035⟩,
  ⟨3676826,3949990⟩,
  ⟨3676778,3949945⟩,
  ⟨3676729,3949900⟩,
  ⟨3676680,3949855⟩,
  ⟨3676631,3949810⟩,
  ⟨3676582,3949765⟩,
  ⟨3676533,3949720⟩,
  ⟨3676484,3949675⟩,
  ⟨3676435,3949630⟩,
  ⟨3676387,3949585⟩,
  ⟨3676338,3949540⟩,
  ⟨3676289,3949495⟩,
  ⟨3676240,3949450⟩,
  ⟨3676191,3949405⟩,
  ⟨3676142,3949360⟩,
  ⟨3676094,3949315⟩,
  ⟨3676045,3949270⟩,
  ⟨3675996,3949225⟩,
  ⟨3675947,3949180⟩,
  ⟨3675898,3949135⟩,
  ⟨3675849,3949090⟩,
  ⟨3675801,3949045⟩,
  ⟨3675752,3949000⟩,
  ⟨3675703,3948955⟩,
  ⟨3675654,3948910⟩,
  ⟨3675605,3948865⟩,
  ⟨3675557,3948820⟩,
  ⟨3675508,3948775⟩,
  ⟨3675459,3948730⟩,
  ⟨3675410,3948685⟩
]

theorem screenA482200Block10624_10656 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10624 screenA482200Boundary10656 screenA482200Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10624 screenA482200Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10656_10688 : List CellEndpoint := [
  ⟨3675361,3948640⟩,
  ⟨3675313,3948595⟩,
  ⟨3675264,3948551⟩,
  ⟨3675215,3948506⟩,
  ⟨3675166,3948461⟩,
  ⟨3675118,3948416⟩,
  ⟨3675069,3948371⟩,
  ⟨3675020,3948326⟩,
  ⟨3674971,3948281⟩,
  ⟨3674923,3948236⟩,
  ⟨3674874,3948191⟩,
  ⟨3674825,3948146⟩,
  ⟨3674776,3948101⟩,
  ⟨3674728,3948057⟩,
  ⟨3674679,3948012⟩,
  ⟨3674630,3947967⟩,
  ⟨3674582,3947922⟩,
  ⟨3674533,3947877⟩,
  ⟨3674484,3947832⟩,
  ⟨3674435,3947787⟩,
  ⟨3674387,3947742⟩,
  ⟨3674338,3947698⟩,
  ⟨3674289,3947653⟩,
  ⟨3674241,3947608⟩,
  ⟨3674192,3947563⟩,
  ⟨3674143,3947518⟩,
  ⟨3674095,3947473⟩,
  ⟨3674046,3947428⟩,
  ⟨3673997,3947384⟩,
  ⟨3673949,3947339⟩,
  ⟨3673900,3947294⟩,
  ⟨3673851,3947249⟩
]

theorem screenA482200Block10656_10688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10656 screenA482200Boundary10688 screenA482200Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10656 screenA482200Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10688_10720 : List CellEndpoint := [
  ⟨3673803,3947204⟩,
  ⟨3673754,3947160⟩,
  ⟨3673705,3947115⟩,
  ⟨3673657,3947070⟩,
  ⟨3673608,3947025⟩,
  ⟨3673559,3946980⟩,
  ⟨3673511,3946936⟩,
  ⟨3673462,3946891⟩,
  ⟨3673413,3946846⟩,
  ⟨3673365,3946801⟩,
  ⟨3673316,3946756⟩,
  ⟨3673268,3946712⟩,
  ⟨3673219,3946667⟩,
  ⟨3673170,3946622⟩,
  ⟨3673122,3946577⟩,
  ⟨3673073,3946533⟩,
  ⟨3673024,3946488⟩,
  ⟨3672976,3946443⟩,
  ⟨3672927,3946398⟩,
  ⟨3672879,3946354⟩,
  ⟨3672830,3946309⟩,
  ⟨3672781,3946264⟩,
  ⟨3672733,3946219⟩,
  ⟨3672684,3946175⟩,
  ⟨3672636,3946130⟩,
  ⟨3672587,3946085⟩,
  ⟨3672539,3946040⟩,
  ⟨3672490,3945996⟩,
  ⟨3672442,3945951⟩,
  ⟨3672393,3945906⟩,
  ⟨3672344,3945862⟩,
  ⟨3672296,3945817⟩
]

theorem screenA482200Block10688_10720 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10688 screenA482200Boundary10720 screenA482200Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10688 screenA482200Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10720_10752 : List CellEndpoint := [
  ⟨3672247,3945772⟩,
  ⟨3672199,3945727⟩,
  ⟨3672150,3945683⟩,
  ⟨3672102,3945638⟩,
  ⟨3672053,3945593⟩,
  ⟨3672005,3945549⟩,
  ⟨3671956,3945504⟩,
  ⟨3671908,3945459⟩,
  ⟨3671859,3945415⟩,
  ⟨3671811,3945370⟩,
  ⟨3671762,3945325⟩,
  ⟨3671714,3945281⟩,
  ⟨3671665,3945236⟩,
  ⟨3671617,3945191⟩,
  ⟨3671568,3945147⟩,
  ⟨3671520,3945102⟩,
  ⟨3671471,3945057⟩,
  ⟨3671423,3945013⟩,
  ⟨3671374,3944968⟩,
  ⟨3671326,3944924⟩,
  ⟨3671277,3944879⟩,
  ⟨3671229,3944834⟩,
  ⟨3671180,3944790⟩,
  ⟨3671132,3944745⟩,
  ⟨3671083,3944700⟩,
  ⟨3671035,3944656⟩,
  ⟨3670986,3944611⟩,
  ⟨3670938,3944567⟩,
  ⟨3670889,3944522⟩,
  ⟨3670841,3944477⟩,
  ⟨3670793,3944433⟩,
  ⟨3670744,3944388⟩
]

theorem screenA482200Block10720_10752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10720 screenA482200Boundary10752 screenA482200Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10720 screenA482200Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10240_10304 : List CellEndpoint := screenA482200Rows10240_10272++screenA482200Rows10272_10304
theorem screenA482200Block10240_10304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary10304 screenA482200Rows10240_10304 :=
  screenA482200Block10240_10272.append screenA482200Block10272_10304

def screenA482200Rows10304_10368 : List CellEndpoint := screenA482200Rows10304_10336++screenA482200Rows10336_10368
theorem screenA482200Block10304_10368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10304 screenA482200Boundary10368 screenA482200Rows10304_10368 :=
  screenA482200Block10304_10336.append screenA482200Block10336_10368

def screenA482200Rows10240_10368 : List CellEndpoint := screenA482200Rows10240_10304++screenA482200Rows10304_10368
theorem screenA482200Block10240_10368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary10368 screenA482200Rows10240_10368 :=
  screenA482200Block10240_10304.append screenA482200Block10304_10368

def screenA482200Rows10368_10432 : List CellEndpoint := screenA482200Rows10368_10400++screenA482200Rows10400_10432
theorem screenA482200Block10368_10432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10368 screenA482200Boundary10432 screenA482200Rows10368_10432 :=
  screenA482200Block10368_10400.append screenA482200Block10400_10432

def screenA482200Rows10432_10496 : List CellEndpoint := screenA482200Rows10432_10464++screenA482200Rows10464_10496
theorem screenA482200Block10432_10496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10432 screenA482200Boundary10496 screenA482200Rows10432_10496 :=
  screenA482200Block10432_10464.append screenA482200Block10464_10496

def screenA482200Rows10368_10496 : List CellEndpoint := screenA482200Rows10368_10432++screenA482200Rows10432_10496
theorem screenA482200Block10368_10496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10368 screenA482200Boundary10496 screenA482200Rows10368_10496 :=
  screenA482200Block10368_10432.append screenA482200Block10432_10496

def screenA482200Rows10240_10496 : List CellEndpoint := screenA482200Rows10240_10368++screenA482200Rows10368_10496
theorem screenA482200Block10240_10496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary10496 screenA482200Rows10240_10496 :=
  screenA482200Block10240_10368.append screenA482200Block10368_10496

def screenA482200Rows10496_10560 : List CellEndpoint := screenA482200Rows10496_10528++screenA482200Rows10528_10560
theorem screenA482200Block10496_10560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10496 screenA482200Boundary10560 screenA482200Rows10496_10560 :=
  screenA482200Block10496_10528.append screenA482200Block10528_10560

def screenA482200Rows10560_10624 : List CellEndpoint := screenA482200Rows10560_10592++screenA482200Rows10592_10624
theorem screenA482200Block10560_10624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10560 screenA482200Boundary10624 screenA482200Rows10560_10624 :=
  screenA482200Block10560_10592.append screenA482200Block10592_10624

def screenA482200Rows10496_10624 : List CellEndpoint := screenA482200Rows10496_10560++screenA482200Rows10560_10624
theorem screenA482200Block10496_10624 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10496 screenA482200Boundary10624 screenA482200Rows10496_10624 :=
  screenA482200Block10496_10560.append screenA482200Block10560_10624

def screenA482200Rows10624_10688 : List CellEndpoint := screenA482200Rows10624_10656++screenA482200Rows10656_10688
theorem screenA482200Block10624_10688 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10624 screenA482200Boundary10688 screenA482200Rows10624_10688 :=
  screenA482200Block10624_10656.append screenA482200Block10656_10688

def screenA482200Rows10688_10752 : List CellEndpoint := screenA482200Rows10688_10720++screenA482200Rows10720_10752
theorem screenA482200Block10688_10752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10688 screenA482200Boundary10752 screenA482200Rows10688_10752 :=
  screenA482200Block10688_10720.append screenA482200Block10720_10752

def screenA482200Rows10624_10752 : List CellEndpoint := screenA482200Rows10624_10688++screenA482200Rows10688_10752
theorem screenA482200Block10624_10752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10624 screenA482200Boundary10752 screenA482200Rows10624_10752 :=
  screenA482200Block10624_10688.append screenA482200Block10688_10752

def screenA482200Rows10496_10752 : List CellEndpoint := screenA482200Rows10496_10624++screenA482200Rows10624_10752
theorem screenA482200Block10496_10752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10496 screenA482200Boundary10752 screenA482200Rows10496_10752 :=
  screenA482200Block10496_10624.append screenA482200Block10624_10752

def screenA482200Rows10240_10752 : List CellEndpoint := screenA482200Rows10240_10496++screenA482200Rows10496_10752
theorem screenA482200Block10240_10752 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary10752 screenA482200Rows10240_10752 :=
  screenA482200Block10240_10496.append screenA482200Block10496_10752

end V8.RealModel.ScreenGrid
