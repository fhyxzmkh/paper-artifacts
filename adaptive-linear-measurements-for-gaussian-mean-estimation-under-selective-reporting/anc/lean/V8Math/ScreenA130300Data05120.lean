import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows05120_05152 : List CellEndpoint := [
  ⟨3698612,3968887⟩,
  ⟨3698513,3968794⟩,
  ⟨3698413,3968701⟩,
  ⟨3698314,3968608⟩,
  ⟨3698215,3968515⟩,
  ⟨3698116,3968422⟩,
  ⟨3698017,3968329⟩,
  ⟨3697918,3968236⟩,
  ⟨3697819,3968143⟩,
  ⟨3697719,3968050⟩,
  ⟨3697620,3967957⟩,
  ⟨3697521,3967864⟩,
  ⟨3697422,3967771⟩,
  ⟨3697323,3967678⟩,
  ⟨3697224,3967585⟩,
  ⟨3697125,3967492⟩,
  ⟨3697026,3967399⟩,
  ⟨3696927,3967307⟩,
  ⟨3696828,3967214⟩,
  ⟨3696729,3967121⟩,
  ⟨3696630,3967028⟩,
  ⟨3696531,3966935⟩,
  ⟨3696433,3966843⟩,
  ⟨3696334,3966750⟩,
  ⟨3696235,3966657⟩,
  ⟨3696136,3966565⟩,
  ⟨3696037,3966472⟩,
  ⟨3695938,3966379⟩,
  ⟨3695840,3966287⟩,
  ⟨3695741,3966194⟩,
  ⟨3695642,3966101⟩,
  ⟨3695543,3966009⟩
]

theorem screenA130300Block05120_05152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary05152 screenA130300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5120 screenA130300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05152_05184 : List CellEndpoint := [
  ⟨3695445,3965916⟩,
  ⟨3695346,3965824⟩,
  ⟨3695247,3965731⟩,
  ⟨3695149,3965638⟩,
  ⟨3695050,3965546⟩,
  ⟨3694951,3965453⟩,
  ⟨3694853,3965361⟩,
  ⟨3694754,3965268⟩,
  ⟨3694655,3965176⟩,
  ⟨3694557,3965084⟩,
  ⟨3694458,3964991⟩,
  ⟨3694360,3964899⟩,
  ⟨3694261,3964806⟩,
  ⟨3694163,3964714⟩,
  ⟨3694064,3964622⟩,
  ⟨3693966,3964529⟩,
  ⟨3693867,3964437⟩,
  ⟨3693769,3964345⟩,
  ⟨3693671,3964252⟩,
  ⟨3693572,3964160⟩,
  ⟨3693474,3964068⟩,
  ⟨3693375,3963975⟩,
  ⟨3693277,3963883⟩,
  ⟨3693179,3963791⟩,
  ⟨3693080,3963699⟩,
  ⟨3692982,3963607⟩,
  ⟨3692884,3963514⟩,
  ⟨3692786,3963422⟩,
  ⟨3692687,3963330⟩,
  ⟨3692589,3963238⟩,
  ⟨3692491,3963146⟩,
  ⟨3692393,3963054⟩
]

theorem screenA130300Block05152_05184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05152 screenA130300Boundary05184 screenA130300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5152 screenA130300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05184_05216 : List CellEndpoint := [
  ⟨3692294,3962962⟩,
  ⟨3692196,3962870⟩,
  ⟨3692098,3962778⟩,
  ⟨3692000,3962686⟩,
  ⟨3691902,3962594⟩,
  ⟨3691804,3962502⟩,
  ⟨3691706,3962410⟩,
  ⟨3691608,3962318⟩,
  ⟨3691510,3962226⟩,
  ⟨3691411,3962134⟩,
  ⟨3691313,3962042⟩,
  ⟨3691215,3961950⟩,
  ⟨3691117,3961858⟩,
  ⟨3691019,3961766⟩,
  ⟨3690922,3961674⟩,
  ⟨3690824,3961582⟩,
  ⟨3690726,3961491⟩,
  ⟨3690628,3961399⟩,
  ⟨3690530,3961307⟩,
  ⟨3690432,3961215⟩,
  ⟨3690334,3961123⟩,
  ⟨3690236,3961032⟩,
  ⟨3690138,3960940⟩,
  ⟨3690041,3960848⟩,
  ⟨3689943,3960757⟩,
  ⟨3689845,3960665⟩,
  ⟨3689747,3960573⟩,
  ⟨3689650,3960482⟩,
  ⟨3689552,3960390⟩,
  ⟨3689454,3960298⟩,
  ⟨3689356,3960207⟩,
  ⟨3689259,3960115⟩
]

theorem screenA130300Block05184_05216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05184 screenA130300Boundary05216 screenA130300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5184 screenA130300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05216_05248 : List CellEndpoint := [
  ⟨3689161,3960024⟩,
  ⟨3689063,3959932⟩,
  ⟨3688966,3959840⟩,
  ⟨3688868,3959749⟩,
  ⟨3688770,3959657⟩,
  ⟨3688673,3959566⟩,
  ⟨3688575,3959474⟩,
  ⟨3688478,3959383⟩,
  ⟨3688380,3959292⟩,
  ⟨3688283,3959200⟩,
  ⟨3688185,3959109⟩,
  ⟨3688088,3959017⟩,
  ⟨3687990,3958926⟩,
  ⟨3687893,3958835⟩,
  ⟨3687795,3958743⟩,
  ⟨3687698,3958652⟩,
  ⟨3687601,3958561⟩,
  ⟨3687503,3958469⟩,
  ⟨3687406,3958378⟩,
  ⟨3687308,3958287⟩,
  ⟨3687211,3958195⟩,
  ⟨3687114,3958104⟩,
  ⟨3687016,3958013⟩,
  ⟨3686919,3957922⟩,
  ⟨3686822,3957830⟩,
  ⟨3686725,3957739⟩,
  ⟨3686627,3957648⟩,
  ⟨3686530,3957557⟩,
  ⟨3686433,3957466⟩,
  ⟨3686336,3957375⟩,
  ⟨3686239,3957284⟩,
  ⟨3686141,3957193⟩
]

theorem screenA130300Block05216_05248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05216 screenA130300Boundary05248 screenA130300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5216 screenA130300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05248_05280 : List CellEndpoint := [
  ⟨3686044,3957101⟩,
  ⟨3685947,3957010⟩,
  ⟨3685850,3956919⟩,
  ⟨3685753,3956828⟩,
  ⟨3685656,3956737⟩,
  ⟨3685559,3956646⟩,
  ⟨3685462,3956555⟩,
  ⟨3685365,3956464⟩,
  ⟨3685268,3956373⟩,
  ⟨3685171,3956282⟩,
  ⟨3685074,3956192⟩,
  ⟨3684977,3956101⟩,
  ⟨3684880,3956010⟩,
  ⟨3684783,3955919⟩,
  ⟨3684686,3955828⟩,
  ⟨3684589,3955737⟩,
  ⟨3684492,3955646⟩,
  ⟨3684395,3955555⟩,
  ⟨3684298,3955465⟩,
  ⟨3684202,3955374⟩,
  ⟨3684105,3955283⟩,
  ⟨3684008,3955192⟩,
  ⟨3683911,3955102⟩,
  ⟨3683814,3955011⟩,
  ⟨3683718,3954920⟩,
  ⟨3683621,3954830⟩,
  ⟨3683524,3954739⟩,
  ⟨3683427,3954648⟩,
  ⟨3683331,3954558⟩,
  ⟨3683234,3954467⟩,
  ⟨3683137,3954376⟩,
  ⟨3683041,3954286⟩
]

theorem screenA130300Block05248_05280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05248 screenA130300Boundary05280 screenA130300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5248 screenA130300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05280_05312 : List CellEndpoint := [
  ⟨3682944,3954195⟩,
  ⟨3682847,3954105⟩,
  ⟨3682751,3954014⟩,
  ⟨3682654,3953923⟩,
  ⟨3682558,3953833⟩,
  ⟨3682461,3953742⟩,
  ⟨3682365,3953652⟩,
  ⟨3682268,3953561⟩,
  ⟨3682172,3953471⟩,
  ⟨3682075,3953381⟩,
  ⟨3681979,3953290⟩,
  ⟨3681882,3953200⟩,
  ⟨3681786,3953109⟩,
  ⟨3681689,3953019⟩,
  ⟨3681593,3952929⟩,
  ⟨3681497,3952838⟩,
  ⟨3681400,3952748⟩,
  ⟨3681304,3952658⟩,
  ⟨3681207,3952567⟩,
  ⟨3681111,3952477⟩,
  ⟨3681015,3952387⟩,
  ⟨3680918,3952296⟩,
  ⟨3680822,3952206⟩,
  ⟨3680726,3952116⟩,
  ⟨3680630,3952026⟩,
  ⟨3680533,3951935⟩,
  ⟨3680437,3951845⟩,
  ⟨3680341,3951755⟩,
  ⟨3680245,3951665⟩,
  ⟨3680149,3951575⟩,
  ⟨3680052,3951485⟩,
  ⟨3679956,3951395⟩
]

theorem screenA130300Block05280_05312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05280 screenA130300Boundary05312 screenA130300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5280 screenA130300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05312_05344 : List CellEndpoint := [
  ⟨3679860,3951304⟩,
  ⟨3679764,3951214⟩,
  ⟨3679668,3951124⟩,
  ⟨3679572,3951034⟩,
  ⟨3679476,3950944⟩,
  ⟨3679380,3950854⟩,
  ⟨3679284,3950764⟩,
  ⟨3679188,3950674⟩,
  ⟨3679092,3950584⟩,
  ⟨3678996,3950494⟩,
  ⟨3678900,3950404⟩,
  ⟨3678804,3950314⟩,
  ⟨3678708,3950224⟩,
  ⟨3678612,3950135⟩,
  ⟨3678516,3950045⟩,
  ⟨3678420,3949955⟩,
  ⟨3678324,3949865⟩,
  ⟨3678228,3949775⟩,
  ⟨3678133,3949685⟩,
  ⟨3678037,3949595⟩,
  ⟨3677941,3949506⟩,
  ⟨3677845,3949416⟩,
  ⟨3677749,3949326⟩,
  ⟨3677654,3949236⟩,
  ⟨3677558,3949147⟩,
  ⟨3677462,3949057⟩,
  ⟨3677366,3948967⟩,
  ⟨3677271,3948878⟩,
  ⟨3677175,3948788⟩,
  ⟨3677079,3948698⟩,
  ⟨3676984,3948609⟩,
  ⟨3676888,3948519⟩
]

theorem screenA130300Block05312_05344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05312 screenA130300Boundary05344 screenA130300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5312 screenA130300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05344_05376 : List CellEndpoint := [
  ⟨3676792,3948429⟩,
  ⟨3676697,3948340⟩,
  ⟨3676601,3948250⟩,
  ⟨3676506,3948161⟩,
  ⟨3676410,3948071⟩,
  ⟨3676314,3947981⟩,
  ⟨3676219,3947892⟩,
  ⟨3676123,3947802⟩,
  ⟨3676028,3947713⟩,
  ⟨3675932,3947623⟩,
  ⟨3675837,3947534⟩,
  ⟨3675741,3947444⟩,
  ⟨3675646,3947355⟩,
  ⟨3675551,3947266⟩,
  ⟨3675455,3947176⟩,
  ⟨3675360,3947087⟩,
  ⟨3675264,3946997⟩,
  ⟨3675169,3946908⟩,
  ⟨3675074,3946819⟩,
  ⟨3674978,3946729⟩,
  ⟨3674883,3946640⟩,
  ⟨3674788,3946551⟩,
  ⟨3674692,3946461⟩,
  ⟨3674597,3946372⟩,
  ⟨3674502,3946283⟩,
  ⟨3674407,3946194⟩,
  ⟨3674311,3946104⟩,
  ⟨3674216,3946015⟩,
  ⟨3674121,3945926⟩,
  ⟨3674026,3945837⟩,
  ⟨3673931,3945748⟩,
  ⟨3673836,3945659⟩
]

theorem screenA130300Block05344_05376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05344 screenA130300Boundary05376 screenA130300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5344 screenA130300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05376_05408 : List CellEndpoint := [
  ⟨3673740,3945569⟩,
  ⟨3673645,3945480⟩,
  ⟨3673550,3945391⟩,
  ⟨3673455,3945302⟩,
  ⟨3673360,3945213⟩,
  ⟨3673265,3945124⟩,
  ⟨3673170,3945035⟩,
  ⟨3673075,3944946⟩,
  ⟨3672980,3944857⟩,
  ⟨3672885,3944768⟩,
  ⟨3672790,3944679⟩,
  ⟨3672695,3944590⟩,
  ⟨3672600,3944501⟩,
  ⟨3672505,3944412⟩,
  ⟨3672410,3944323⟩,
  ⟨3672315,3944234⟩,
  ⟨3672220,3944145⟩,
  ⟨3672125,3944056⟩,
  ⟨3672031,3943967⟩,
  ⟨3671936,3943878⟩,
  ⟨3671841,3943790⟩,
  ⟨3671746,3943701⟩,
  ⟨3671651,3943612⟩,
  ⟨3671557,3943523⟩,
  ⟨3671462,3943434⟩,
  ⟨3671367,3943346⟩,
  ⟨3671272,3943257⟩,
  ⟨3671178,3943168⟩,
  ⟨3671083,3943079⟩,
  ⟨3670988,3942991⟩,
  ⟨3670894,3942902⟩,
  ⟨3670799,3942813⟩
]

theorem screenA130300Block05376_05408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05376 screenA130300Boundary05408 screenA130300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5376 screenA130300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05408_05440 : List CellEndpoint := [
  ⟨3670704,3942725⟩,
  ⟨3670610,3942636⟩,
  ⟨3670515,3942547⟩,
  ⟨3670420,3942459⟩,
  ⟨3670326,3942370⟩,
  ⟨3670231,3942281⟩,
  ⟨3670137,3942193⟩,
  ⟨3670042,3942104⟩,
  ⟨3669948,3942016⟩,
  ⟨3669853,3941927⟩,
  ⟨3669759,3941839⟩,
  ⟨3669664,3941750⟩,
  ⟨3669570,3941662⟩,
  ⟨3669475,3941573⟩,
  ⟨3669381,3941485⟩,
  ⟨3669286,3941396⟩,
  ⟨3669192,3941308⟩,
  ⟨3669098,3941219⟩,
  ⟨3669003,3941131⟩,
  ⟨3668909,3941043⟩,
  ⟨3668814,3940954⟩,
  ⟨3668720,3940866⟩,
  ⟨3668626,3940778⟩,
  ⟨3668531,3940689⟩,
  ⟨3668437,3940601⟩,
  ⟨3668343,3940513⟩,
  ⟨3668249,3940424⟩,
  ⟨3668154,3940336⟩,
  ⟨3668060,3940248⟩,
  ⟨3667966,3940159⟩,
  ⟨3667872,3940071⟩,
  ⟨3667778,3939983⟩
]

theorem screenA130300Block05408_05440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05408 screenA130300Boundary05440 screenA130300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5408 screenA130300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05440_05472 : List CellEndpoint := [
  ⟨3667683,3939895⟩,
  ⟨3667589,3939807⟩,
  ⟨3667495,3939718⟩,
  ⟨3667401,3939630⟩,
  ⟨3667307,3939542⟩,
  ⟨3667213,3939454⟩,
  ⟨3667119,3939366⟩,
  ⟨3667025,3939278⟩,
  ⟨3666931,3939190⟩,
  ⟨3666837,3939102⟩,
  ⟨3666743,3939014⟩,
  ⟨3666649,3938925⟩,
  ⟨3666555,3938837⟩,
  ⟨3666461,3938749⟩,
  ⟨3666367,3938661⟩,
  ⟨3666273,3938573⟩,
  ⟨3666179,3938485⟩,
  ⟨3666085,3938397⟩,
  ⟨3665991,3938310⟩,
  ⟨3665897,3938222⟩,
  ⟨3665803,3938134⟩,
  ⟨3665710,3938046⟩,
  ⟨3665616,3937958⟩,
  ⟨3665522,3937870⟩,
  ⟨3665428,3937782⟩,
  ⟨3665334,3937694⟩,
  ⟨3665241,3937606⟩,
  ⟨3665147,3937519⟩,
  ⟨3665053,3937431⟩,
  ⟨3664959,3937343⟩,
  ⟨3664866,3937255⟩,
  ⟨3664772,3937168⟩
]

theorem screenA130300Block05440_05472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05440 screenA130300Boundary05472 screenA130300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5440 screenA130300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05472_05504 : List CellEndpoint := [
  ⟨3664678,3937080⟩,
  ⟨3664585,3936992⟩,
  ⟨3664491,3936904⟩,
  ⟨3664397,3936817⟩,
  ⟨3664304,3936729⟩,
  ⟨3664210,3936641⟩,
  ⟨3664116,3936554⟩,
  ⟨3664023,3936466⟩,
  ⟨3663929,3936378⟩,
  ⟨3663836,3936291⟩,
  ⟨3663742,3936203⟩,
  ⟨3663649,3936115⟩,
  ⟨3663555,3936028⟩,
  ⟨3663462,3935940⟩,
  ⟨3663368,3935853⟩,
  ⟨3663275,3935765⟩,
  ⟨3663181,3935678⟩,
  ⟨3663088,3935590⟩,
  ⟨3662994,3935503⟩,
  ⟨3662901,3935415⟩,
  ⟨3662808,3935328⟩,
  ⟨3662714,3935240⟩,
  ⟨3662621,3935153⟩,
  ⟨3662528,3935065⟩,
  ⟨3662434,3934978⟩,
  ⟨3662341,3934891⟩,
  ⟨3662248,3934803⟩,
  ⟨3662154,3934716⟩,
  ⟨3662061,3934629⟩,
  ⟨3661968,3934541⟩,
  ⟨3661875,3934454⟩,
  ⟨3661781,3934367⟩
]

theorem screenA130300Block05472_05504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05472 screenA130300Boundary05504 screenA130300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5472 screenA130300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05504_05536 : List CellEndpoint := [
  ⟨3661688,3934279⟩,
  ⟨3661595,3934192⟩,
  ⟨3661502,3934105⟩,
  ⟨3661409,3934018⟩,
  ⟨3661315,3933930⟩,
  ⟨3661222,3933843⟩,
  ⟨3661129,3933756⟩,
  ⟨3661036,3933669⟩,
  ⟨3660943,3933582⟩,
  ⟨3660850,3933494⟩,
  ⟨3660757,3933407⟩,
  ⟨3660664,3933320⟩,
  ⟨3660571,3933233⟩,
  ⟨3660478,3933146⟩,
  ⟨3660385,3933059⟩,
  ⟨3660292,3932972⟩,
  ⟨3660199,3932885⟩,
  ⟨3660106,3932798⟩,
  ⟨3660013,3932710⟩,
  ⟨3659920,3932623⟩,
  ⟨3659827,3932536⟩,
  ⟨3659734,3932449⟩,
  ⟨3659641,3932362⟩,
  ⟨3659548,3932275⟩,
  ⟨3659455,3932189⟩,
  ⟨3659363,3932102⟩,
  ⟨3659270,3932015⟩,
  ⟨3659177,3931928⟩,
  ⟨3659084,3931841⟩,
  ⟨3658991,3931754⟩,
  ⟨3658898,3931667⟩,
  ⟨3658806,3931580⟩
]

theorem screenA130300Block05504_05536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05504 screenA130300Boundary05536 screenA130300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5504 screenA130300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05536_05568 : List CellEndpoint := [
  ⟨3658713,3931493⟩,
  ⟨3658620,3931407⟩,
  ⟨3658528,3931320⟩,
  ⟨3658435,3931233⟩,
  ⟨3658342,3931146⟩,
  ⟨3658249,3931059⟩,
  ⟨3658157,3930973⟩,
  ⟨3658064,3930886⟩,
  ⟨3657972,3930799⟩,
  ⟨3657879,3930712⟩,
  ⟨3657786,3930626⟩,
  ⟨3657694,3930539⟩,
  ⟨3657601,3930452⟩,
  ⟨3657509,3930366⟩,
  ⟨3657416,3930279⟩,
  ⟨3657324,3930192⟩,
  ⟨3657231,3930106⟩,
  ⟨3657139,3930019⟩,
  ⟨3657046,3929933⟩,
  ⟨3656954,3929846⟩,
  ⟨3656861,3929759⟩,
  ⟨3656769,3929673⟩,
  ⟨3656676,3929586⟩,
  ⟨3656584,3929500⟩,
  ⟨3656491,3929413⟩,
  ⟨3656399,3929327⟩,
  ⟨3656307,3929240⟩,
  ⟨3656214,3929154⟩,
  ⟨3656122,3929067⟩,
  ⟨3656030,3928981⟩,
  ⟨3655937,3928895⟩,
  ⟨3655845,3928808⟩
]

theorem screenA130300Block05536_05568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05536 screenA130300Boundary05568 screenA130300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5536 screenA130300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05568_05600 : List CellEndpoint := [
  ⟨3655753,3928722⟩,
  ⟨3655660,3928635⟩,
  ⟨3655568,3928549⟩,
  ⟨3655476,3928463⟩,
  ⟨3655384,3928376⟩,
  ⟨3655292,3928290⟩,
  ⟨3655199,3928204⟩,
  ⟨3655107,3928117⟩,
  ⟨3655015,3928031⟩,
  ⟨3654923,3927945⟩,
  ⟨3654831,3927858⟩,
  ⟨3654739,3927772⟩,
  ⟨3654646,3927686⟩,
  ⟨3654554,3927600⟩,
  ⟨3654462,3927514⟩,
  ⟨3654370,3927427⟩,
  ⟨3654278,3927341⟩,
  ⟨3654186,3927255⟩,
  ⟨3654094,3927169⟩,
  ⟨3654002,3927083⟩,
  ⟨3653910,3926997⟩,
  ⟨3653818,3926911⟩,
  ⟨3653726,3926824⟩,
  ⟨3653634,3926738⟩,
  ⟨3653542,3926652⟩,
  ⟨3653450,3926566⟩,
  ⟨3653358,3926480⟩,
  ⟨3653266,3926394⟩,
  ⟨3653175,3926308⟩,
  ⟨3653083,3926222⟩,
  ⟨3652991,3926136⟩,
  ⟨3652899,3926050⟩
]

theorem screenA130300Block05568_05600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05568 screenA130300Boundary05600 screenA130300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5568 screenA130300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05600_05632 : List CellEndpoint := [
  ⟨3652807,3925964⟩,
  ⟨3652715,3925878⟩,
  ⟨3652624,3925792⟩,
  ⟨3652532,3925706⟩,
  ⟨3652440,3925620⟩,
  ⟨3652348,3925535⟩,
  ⟨3652256,3925449⟩,
  ⟨3652165,3925363⟩,
  ⟨3652073,3925277⟩,
  ⟨3651981,3925191⟩,
  ⟨3651890,3925105⟩,
  ⟨3651798,3925020⟩,
  ⟨3651706,3924934⟩,
  ⟨3651615,3924848⟩,
  ⟨3651523,3924762⟩,
  ⟨3651431,3924676⟩,
  ⟨3651340,3924591⟩,
  ⟨3651248,3924505⟩,
  ⟨3651157,3924419⟩,
  ⟨3651065,3924334⟩,
  ⟨3650974,3924248⟩,
  ⟨3650882,3924162⟩,
  ⟨3650791,3924077⟩,
  ⟨3650699,3923991⟩,
  ⟨3650608,3923905⟩,
  ⟨3650516,3923820⟩,
  ⟨3650425,3923734⟩,
  ⟨3650333,3923648⟩,
  ⟨3650242,3923563⟩,
  ⟨3650150,3923477⟩,
  ⟨3650059,3923392⟩,
  ⟨3649967,3923306⟩
]

theorem screenA130300Block05600_05632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05600 screenA130300Boundary05632 screenA130300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5600 screenA130300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05120_05184 : List CellEndpoint := screenA130300Rows05120_05152++screenA130300Rows05152_05184
theorem screenA130300Block05120_05184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary05184 screenA130300Rows05120_05184 :=
  screenA130300Block05120_05152.append screenA130300Block05152_05184

def screenA130300Rows05184_05248 : List CellEndpoint := screenA130300Rows05184_05216++screenA130300Rows05216_05248
theorem screenA130300Block05184_05248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05184 screenA130300Boundary05248 screenA130300Rows05184_05248 :=
  screenA130300Block05184_05216.append screenA130300Block05216_05248

def screenA130300Rows05120_05248 : List CellEndpoint := screenA130300Rows05120_05184++screenA130300Rows05184_05248
theorem screenA130300Block05120_05248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary05248 screenA130300Rows05120_05248 :=
  screenA130300Block05120_05184.append screenA130300Block05184_05248

def screenA130300Rows05248_05312 : List CellEndpoint := screenA130300Rows05248_05280++screenA130300Rows05280_05312
theorem screenA130300Block05248_05312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05248 screenA130300Boundary05312 screenA130300Rows05248_05312 :=
  screenA130300Block05248_05280.append screenA130300Block05280_05312

def screenA130300Rows05312_05376 : List CellEndpoint := screenA130300Rows05312_05344++screenA130300Rows05344_05376
theorem screenA130300Block05312_05376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05312 screenA130300Boundary05376 screenA130300Rows05312_05376 :=
  screenA130300Block05312_05344.append screenA130300Block05344_05376

def screenA130300Rows05248_05376 : List CellEndpoint := screenA130300Rows05248_05312++screenA130300Rows05312_05376
theorem screenA130300Block05248_05376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05248 screenA130300Boundary05376 screenA130300Rows05248_05376 :=
  screenA130300Block05248_05312.append screenA130300Block05312_05376

def screenA130300Rows05120_05376 : List CellEndpoint := screenA130300Rows05120_05248++screenA130300Rows05248_05376
theorem screenA130300Block05120_05376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary05376 screenA130300Rows05120_05376 :=
  screenA130300Block05120_05248.append screenA130300Block05248_05376

def screenA130300Rows05376_05440 : List CellEndpoint := screenA130300Rows05376_05408++screenA130300Rows05408_05440
theorem screenA130300Block05376_05440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05376 screenA130300Boundary05440 screenA130300Rows05376_05440 :=
  screenA130300Block05376_05408.append screenA130300Block05408_05440

def screenA130300Rows05440_05504 : List CellEndpoint := screenA130300Rows05440_05472++screenA130300Rows05472_05504
theorem screenA130300Block05440_05504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05440 screenA130300Boundary05504 screenA130300Rows05440_05504 :=
  screenA130300Block05440_05472.append screenA130300Block05472_05504

def screenA130300Rows05376_05504 : List CellEndpoint := screenA130300Rows05376_05440++screenA130300Rows05440_05504
theorem screenA130300Block05376_05504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05376 screenA130300Boundary05504 screenA130300Rows05376_05504 :=
  screenA130300Block05376_05440.append screenA130300Block05440_05504

def screenA130300Rows05504_05568 : List CellEndpoint := screenA130300Rows05504_05536++screenA130300Rows05536_05568
theorem screenA130300Block05504_05568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05504 screenA130300Boundary05568 screenA130300Rows05504_05568 :=
  screenA130300Block05504_05536.append screenA130300Block05536_05568

def screenA130300Rows05568_05632 : List CellEndpoint := screenA130300Rows05568_05600++screenA130300Rows05600_05632
theorem screenA130300Block05568_05632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05568 screenA130300Boundary05632 screenA130300Rows05568_05632 :=
  screenA130300Block05568_05600.append screenA130300Block05600_05632

def screenA130300Rows05504_05632 : List CellEndpoint := screenA130300Rows05504_05568++screenA130300Rows05568_05632
theorem screenA130300Block05504_05632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05504 screenA130300Boundary05632 screenA130300Rows05504_05632 :=
  screenA130300Block05504_05568.append screenA130300Block05568_05632

def screenA130300Rows05376_05632 : List CellEndpoint := screenA130300Rows05376_05504++screenA130300Rows05504_05632
theorem screenA130300Block05376_05632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05376 screenA130300Boundary05632 screenA130300Rows05376_05632 :=
  screenA130300Block05376_05504.append screenA130300Block05504_05632

def screenA130300Rows05120_05632 : List CellEndpoint := screenA130300Rows05120_05376++screenA130300Rows05376_05632
theorem screenA130300Block05120_05632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary05632 screenA130300Rows05120_05632 :=
  screenA130300Block05120_05376.append screenA130300Block05376_05632

end V8.RealModel.ScreenGrid
