import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows04608_04640 : List CellEndpoint := [
  ⟨3751795,4018824⟩,
  ⟨3751686,4018722⟩,
  ⟨3751578,4018619⟩,
  ⟨3751469,4018517⟩,
  ⟨3751360,4018415⟩,
  ⟨3751251,4018313⟩,
  ⟨3751143,4018210⟩,
  ⟨3751034,4018108⟩,
  ⟨3750925,4018006⟩,
  ⟨3750817,4017904⟩,
  ⟨3750708,4017802⟩,
  ⟨3750599,4017700⟩,
  ⟨3750491,4017598⟩,
  ⟨3750382,4017496⟩,
  ⟨3750274,4017394⟩,
  ⟨3750165,4017292⟩,
  ⟨3750057,4017190⟩,
  ⟨3749948,4017088⟩,
  ⟨3749840,4016986⟩,
  ⟨3749731,4016884⟩,
  ⟨3749623,4016782⟩,
  ⟨3749514,4016680⟩,
  ⟨3749406,4016578⟩,
  ⟨3749298,4016477⟩,
  ⟨3749189,4016375⟩,
  ⟨3749081,4016273⟩,
  ⟨3748973,4016171⟩,
  ⟨3748864,4016069⟩,
  ⟨3748756,4015968⟩,
  ⟨3748648,4015866⟩,
  ⟨3748540,4015764⟩,
  ⟨3748432,4015663⟩
]

theorem screenA130300Block04608_04640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04608 screenA130300Boundary04640 screenA130300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4608 screenA130300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04640_04672 : List CellEndpoint := [
  ⟨3748323,4015561⟩,
  ⟨3748215,4015459⟩,
  ⟨3748107,4015358⟩,
  ⟨3747999,4015256⟩,
  ⟨3747891,4015155⟩,
  ⟨3747783,4015053⟩,
  ⟨3747675,4014951⟩,
  ⟨3747567,4014850⟩,
  ⟨3747459,4014748⟩,
  ⟨3747351,4014647⟩,
  ⟨3747243,4014545⟩,
  ⟨3747135,4014444⟩,
  ⟨3747027,4014343⟩,
  ⟨3746919,4014241⟩,
  ⟨3746811,4014140⟩,
  ⟨3746703,4014038⟩,
  ⟨3746595,4013937⟩,
  ⟨3746487,4013836⟩,
  ⟨3746380,4013734⟩,
  ⟨3746272,4013633⟩,
  ⟨3746164,4013532⟩,
  ⟨3746056,4013431⟩,
  ⟨3745949,4013329⟩,
  ⟨3745841,4013228⟩,
  ⟨3745733,4013127⟩,
  ⟨3745626,4013026⟩,
  ⟨3745518,4012925⟩,
  ⟨3745410,4012824⟩,
  ⟨3745303,4012722⟩,
  ⟨3745195,4012621⟩,
  ⟨3745088,4012520⟩,
  ⟨3744980,4012419⟩
]

theorem screenA130300Block04640_04672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04640 screenA130300Boundary04672 screenA130300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4640 screenA130300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04672_04704 : List CellEndpoint := [
  ⟨3744872,4012318⟩,
  ⟨3744765,4012217⟩,
  ⟨3744657,4012116⟩,
  ⟨3744550,4012015⟩,
  ⟨3744443,4011914⟩,
  ⟨3744335,4011813⟩,
  ⟨3744228,4011712⟩,
  ⟨3744120,4011611⟩,
  ⟨3744013,4011511⟩,
  ⟨3743906,4011410⟩,
  ⟨3743798,4011309⟩,
  ⟨3743691,4011208⟩,
  ⟨3743584,4011107⟩,
  ⟨3743476,4011006⟩,
  ⟨3743369,4010906⟩,
  ⟨3743262,4010805⟩,
  ⟨3743155,4010704⟩,
  ⟨3743048,4010604⟩,
  ⟨3742940,4010503⟩,
  ⟨3742833,4010402⟩,
  ⟨3742726,4010302⟩,
  ⟨3742619,4010201⟩,
  ⟨3742512,4010100⟩,
  ⟨3742405,4010000⟩,
  ⟨3742298,4009899⟩,
  ⟨3742191,4009799⟩,
  ⟨3742084,4009698⟩,
  ⟨3741977,4009598⟩,
  ⟨3741870,4009497⟩,
  ⟨3741763,4009397⟩,
  ⟨3741656,4009296⟩,
  ⟨3741549,4009196⟩
]

theorem screenA130300Block04672_04704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04672 screenA130300Boundary04704 screenA130300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4672 screenA130300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04704_04736 : List CellEndpoint := [
  ⟨3741442,4009095⟩,
  ⟨3741335,4008995⟩,
  ⟨3741229,4008894⟩,
  ⟨3741122,4008794⟩,
  ⟨3741015,4008694⟩,
  ⟨3740908,4008593⟩,
  ⟨3740801,4008493⟩,
  ⟨3740695,4008393⟩,
  ⟨3740588,4008293⟩,
  ⟨3740481,4008192⟩,
  ⟨3740375,4008092⟩,
  ⟨3740268,4007992⟩,
  ⟨3740161,4007892⟩,
  ⟨3740055,4007791⟩,
  ⟨3739948,4007691⟩,
  ⟨3739841,4007591⟩,
  ⟨3739735,4007491⟩,
  ⟨3739628,4007391⟩,
  ⟨3739522,4007291⟩,
  ⟨3739415,4007191⟩,
  ⟨3739309,4007091⟩,
  ⟨3739202,4006991⟩,
  ⟨3739096,4006891⟩,
  ⟨3738989,4006791⟩,
  ⟨3738883,4006691⟩,
  ⟨3738777,4006591⟩,
  ⟨3738670,4006491⟩,
  ⟨3738564,4006391⟩,
  ⟨3738458,4006291⟩,
  ⟨3738351,4006191⟩,
  ⟨3738245,4006091⟩,
  ⟨3738139,4005992⟩
]

theorem screenA130300Block04704_04736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04704 screenA130300Boundary04736 screenA130300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4704 screenA130300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04736_04768 : List CellEndpoint := [
  ⟨3738032,4005892⟩,
  ⟨3737926,4005792⟩,
  ⟨3737820,4005692⟩,
  ⟨3737714,4005592⟩,
  ⟨3737608,4005493⟩,
  ⟨3737501,4005393⟩,
  ⟨3737395,4005293⟩,
  ⟨3737289,4005194⟩,
  ⟨3737183,4005094⟩,
  ⟨3737077,4004994⟩,
  ⟨3736971,4004895⟩,
  ⟨3736865,4004795⟩,
  ⟨3736759,4004695⟩,
  ⟨3736653,4004596⟩,
  ⟨3736547,4004496⟩,
  ⟨3736441,4004397⟩,
  ⟨3736335,4004297⟩,
  ⟨3736229,4004198⟩,
  ⟨3736123,4004098⟩,
  ⟨3736017,4003999⟩,
  ⟨3735911,4003899⟩,
  ⟨3735806,4003800⟩,
  ⟨3735700,4003701⟩,
  ⟨3735594,4003601⟩,
  ⟨3735488,4003502⟩,
  ⟨3735382,4003402⟩,
  ⟨3735277,4003303⟩,
  ⟨3735171,4003204⟩,
  ⟨3735065,4003105⟩,
  ⟨3734960,4003005⟩,
  ⟨3734854,4002906⟩,
  ⟨3734748,4002807⟩
]

theorem screenA130300Block04736_04768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04736 screenA130300Boundary04768 screenA130300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4736 screenA130300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04768_04800 : List CellEndpoint := [
  ⟨3734643,4002708⟩,
  ⟨3734537,4002608⟩,
  ⟨3734431,4002509⟩,
  ⟨3734326,4002410⟩,
  ⟨3734220,4002311⟩,
  ⟨3734115,4002212⟩,
  ⟨3734009,4002113⟩,
  ⟨3733904,4002014⟩,
  ⟨3733798,4001915⟩,
  ⟨3733693,4001815⟩,
  ⟨3733587,4001716⟩,
  ⟨3733482,4001617⟩,
  ⟨3733377,4001518⟩,
  ⟨3733271,4001419⟩,
  ⟨3733166,4001321⟩,
  ⟨3733061,4001222⟩,
  ⟨3732955,4001123⟩,
  ⟨3732850,4001024⟩,
  ⟨3732745,4000925⟩,
  ⟨3732639,4000826⟩,
  ⟨3732534,4000727⟩,
  ⟨3732429,4000628⟩,
  ⟨3732324,4000530⟩,
  ⟨3732219,4000431⟩,
  ⟨3732113,4000332⟩,
  ⟨3732008,4000233⟩,
  ⟨3731903,4000134⟩,
  ⟨3731798,4000036⟩,
  ⟨3731693,3999937⟩,
  ⟨3731588,3999838⟩,
  ⟨3731483,3999740⟩,
  ⟨3731378,3999641⟩
]

theorem screenA130300Block04768_04800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04768 screenA130300Boundary04800 screenA130300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4768 screenA130300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04800_04832 : List CellEndpoint := [
  ⟨3731273,3999542⟩,
  ⟨3731168,3999444⟩,
  ⟨3731063,3999345⟩,
  ⟨3730958,3999247⟩,
  ⟨3730853,3999148⟩,
  ⟨3730748,3999050⟩,
  ⟨3730643,3998951⟩,
  ⟨3730538,3998853⟩,
  ⟨3730433,3998754⟩,
  ⟨3730329,3998656⟩,
  ⟨3730224,3998557⟩,
  ⟨3730119,3998459⟩,
  ⟨3730014,3998360⟩,
  ⟨3729909,3998262⟩,
  ⟨3729805,3998164⟩,
  ⟨3729700,3998065⟩,
  ⟨3729595,3997967⟩,
  ⟨3729491,3997869⟩,
  ⟨3729386,3997770⟩,
  ⟨3729281,3997672⟩,
  ⟨3729177,3997574⟩,
  ⟨3729072,3997476⟩,
  ⟨3728967,3997377⟩,
  ⟨3728863,3997279⟩,
  ⟨3728758,3997181⟩,
  ⟨3728654,3997083⟩,
  ⟨3728549,3996985⟩,
  ⟨3728445,3996887⟩,
  ⟨3728340,3996788⟩,
  ⟨3728236,3996690⟩,
  ⟨3728131,3996592⟩,
  ⟨3728027,3996494⟩
]

theorem screenA130300Block04800_04832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04800 screenA130300Boundary04832 screenA130300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4800 screenA130300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04832_04864 : List CellEndpoint := [
  ⟨3727922,3996396⟩,
  ⟨3727818,3996298⟩,
  ⟨3727714,3996200⟩,
  ⟨3727609,3996102⟩,
  ⟨3727505,3996004⟩,
  ⟨3727401,3995906⟩,
  ⟨3727296,3995808⟩,
  ⟨3727192,3995710⟩,
  ⟨3727088,3995612⟩,
  ⟨3726984,3995515⟩,
  ⟨3726879,3995417⟩,
  ⟨3726775,3995319⟩,
  ⟨3726671,3995221⟩,
  ⟨3726567,3995123⟩,
  ⟨3726463,3995025⟩,
  ⟨3726359,3994928⟩,
  ⟨3726255,3994830⟩,
  ⟨3726151,3994732⟩,
  ⟨3726046,3994634⟩,
  ⟨3725942,3994537⟩,
  ⟨3725838,3994439⟩,
  ⟨3725734,3994341⟩,
  ⟨3725630,3994244⟩,
  ⟨3725526,3994146⟩,
  ⟨3725422,3994049⟩,
  ⟨3725319,3993951⟩,
  ⟨3725215,3993853⟩,
  ⟨3725111,3993756⟩,
  ⟨3725007,3993658⟩,
  ⟨3724903,3993561⟩,
  ⟨3724799,3993463⟩,
  ⟨3724695,3993366⟩
]

theorem screenA130300Block04832_04864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04832 screenA130300Boundary04864 screenA130300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4832 screenA130300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04864_04896 : List CellEndpoint := [
  ⟨3724592,3993268⟩,
  ⟨3724488,3993171⟩,
  ⟨3724384,3993073⟩,
  ⟨3724280,3992976⟩,
  ⟨3724177,3992879⟩,
  ⟨3724073,3992781⟩,
  ⟨3723969,3992684⟩,
  ⟨3723865,3992587⟩,
  ⟨3723762,3992489⟩,
  ⟨3723658,3992392⟩,
  ⟨3723555,3992295⟩,
  ⟨3723451,3992197⟩,
  ⟨3723347,3992100⟩,
  ⟨3723244,3992003⟩,
  ⟨3723140,3991906⟩,
  ⟨3723037,3991809⟩,
  ⟨3722933,3991711⟩,
  ⟨3722830,3991614⟩,
  ⟨3722726,3991517⟩,
  ⟨3722623,3991420⟩,
  ⟨3722519,3991323⟩,
  ⟨3722416,3991226⟩,
  ⟨3722313,3991129⟩,
  ⟨3722209,3991032⟩,
  ⟨3722106,3990935⟩,
  ⟨3722003,3990838⟩,
  ⟨3721899,3990741⟩,
  ⟨3721796,3990644⟩,
  ⟨3721693,3990547⟩,
  ⟨3721589,3990450⟩,
  ⟨3721486,3990353⟩,
  ⟨3721383,3990256⟩
]

theorem screenA130300Block04864_04896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04864 screenA130300Boundary04896 screenA130300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4864 screenA130300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04896_04928 : List CellEndpoint := [
  ⟨3721280,3990159⟩,
  ⟨3721177,3990062⟩,
  ⟨3721073,3989965⟩,
  ⟨3720970,3989868⟩,
  ⟨3720867,3989771⟩,
  ⟨3720764,3989675⟩,
  ⟨3720661,3989578⟩,
  ⟨3720558,3989481⟩,
  ⟨3720455,3989384⟩,
  ⟨3720352,3989288⟩,
  ⟨3720249,3989191⟩,
  ⟨3720146,3989094⟩,
  ⟨3720043,3988998⟩,
  ⟨3719940,3988901⟩,
  ⟨3719837,3988804⟩,
  ⟨3719734,3988708⟩,
  ⟨3719631,3988611⟩,
  ⟨3719528,3988514⟩,
  ⟨3719425,3988418⟩,
  ⟨3719322,3988321⟩,
  ⟨3719219,3988225⟩,
  ⟨3719117,3988128⟩,
  ⟨3719014,3988032⟩,
  ⟨3718911,3987935⟩,
  ⟨3718808,3987839⟩,
  ⟨3718705,3987742⟩,
  ⟨3718603,3987646⟩,
  ⟨3718500,3987549⟩,
  ⟨3718397,3987453⟩,
  ⟨3718295,3987357⟩,
  ⟨3718192,3987260⟩,
  ⟨3718089,3987164⟩
]

theorem screenA130300Block04896_04928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04896 screenA130300Boundary04928 screenA130300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4896 screenA130300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04928_04960 : List CellEndpoint := [
  ⟨3717987,3987068⟩,
  ⟨3717884,3986971⟩,
  ⟨3717782,3986875⟩,
  ⟨3717679,3986779⟩,
  ⟨3717576,3986682⟩,
  ⟨3717474,3986586⟩,
  ⟨3717371,3986490⟩,
  ⟨3717269,3986394⟩,
  ⟨3717166,3986297⟩,
  ⟨3717064,3986201⟩,
  ⟨3716961,3986105⟩,
  ⟨3716859,3986009⟩,
  ⟨3716757,3985913⟩,
  ⟨3716654,3985817⟩,
  ⟨3716552,3985721⟩,
  ⟨3716450,3985625⟩,
  ⟨3716347,3985529⟩,
  ⟨3716245,3985433⟩,
  ⟨3716143,3985336⟩,
  ⟨3716040,3985240⟩,
  ⟨3715938,3985144⟩,
  ⟨3715836,3985049⟩,
  ⟨3715734,3984953⟩,
  ⟨3715631,3984857⟩,
  ⟨3715529,3984761⟩,
  ⟨3715427,3984665⟩,
  ⟨3715325,3984569⟩,
  ⟨3715223,3984473⟩,
  ⟨3715121,3984377⟩,
  ⟨3715019,3984281⟩,
  ⟨3714916,3984186⟩,
  ⟨3714814,3984090⟩
]

theorem screenA130300Block04928_04960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04928 screenA130300Boundary04960 screenA130300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4928 screenA130300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04960_04992 : List CellEndpoint := [
  ⟨3714712,3983994⟩,
  ⟨3714610,3983898⟩,
  ⟨3714508,3983803⟩,
  ⟨3714406,3983707⟩,
  ⟨3714304,3983611⟩,
  ⟨3714202,3983515⟩,
  ⟨3714100,3983420⟩,
  ⟨3713999,3983324⟩,
  ⟨3713897,3983228⟩,
  ⟨3713795,3983133⟩,
  ⟨3713693,3983037⟩,
  ⟨3713591,3982942⟩,
  ⟨3713489,3982846⟩,
  ⟨3713387,3982750⟩,
  ⟨3713286,3982655⟩,
  ⟨3713184,3982559⟩,
  ⟨3713082,3982464⟩,
  ⟨3712980,3982368⟩,
  ⟨3712879,3982273⟩,
  ⟨3712777,3982177⟩,
  ⟨3712675,3982082⟩,
  ⟨3712574,3981987⟩,
  ⟨3712472,3981891⟩,
  ⟨3712370,3981796⟩,
  ⟨3712269,3981700⟩,
  ⟨3712167,3981605⟩,
  ⟨3712066,3981510⟩,
  ⟨3711964,3981414⟩,
  ⟨3711862,3981319⟩,
  ⟨3711761,3981224⟩,
  ⟨3711659,3981129⟩,
  ⟨3711558,3981033⟩
]

theorem screenA130300Block04960_04992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04960 screenA130300Boundary04992 screenA130300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4960 screenA130300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04992_05024 : List CellEndpoint := [
  ⟨3711456,3980938⟩,
  ⟨3711355,3980843⟩,
  ⟨3711254,3980748⟩,
  ⟨3711152,3980653⟩,
  ⟨3711051,3980557⟩,
  ⟨3710949,3980462⟩,
  ⟨3710848,3980367⟩,
  ⟨3710747,3980272⟩,
  ⟨3710645,3980177⟩,
  ⟨3710544,3980082⟩,
  ⟨3710443,3979987⟩,
  ⟨3710341,3979892⟩,
  ⟨3710240,3979797⟩,
  ⟨3710139,3979702⟩,
  ⟨3710038,3979607⟩,
  ⟨3709936,3979512⟩,
  ⟨3709835,3979417⟩,
  ⟨3709734,3979322⟩,
  ⟨3709633,3979227⟩,
  ⟨3709532,3979132⟩,
  ⟨3709431,3979037⟩,
  ⟨3709330,3978942⟩,
  ⟨3709228,3978847⟩,
  ⟨3709127,3978753⟩,
  ⟨3709026,3978658⟩,
  ⟨3708925,3978563⟩,
  ⟨3708824,3978468⟩,
  ⟨3708723,3978373⟩,
  ⟨3708622,3978279⟩,
  ⟨3708521,3978184⟩,
  ⟨3708420,3978089⟩,
  ⟨3708319,3977994⟩
]

theorem screenA130300Block04992_05024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04992 screenA130300Boundary05024 screenA130300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4992 screenA130300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05024_05056 : List CellEndpoint := [
  ⟨3708219,3977900⟩,
  ⟨3708118,3977805⟩,
  ⟨3708017,3977710⟩,
  ⟨3707916,3977616⟩,
  ⟨3707815,3977521⟩,
  ⟨3707714,3977427⟩,
  ⟨3707614,3977332⟩,
  ⟨3707513,3977237⟩,
  ⟨3707412,3977143⟩,
  ⟨3707311,3977048⟩,
  ⟨3707210,3976954⟩,
  ⟨3707110,3976859⟩,
  ⟨3707009,3976765⟩,
  ⟨3706908,3976670⟩,
  ⟨3706808,3976576⟩,
  ⟨3706707,3976481⟩,
  ⟨3706606,3976387⟩,
  ⟨3706506,3976293⟩,
  ⟨3706405,3976198⟩,
  ⟨3706305,3976104⟩,
  ⟨3706204,3976009⟩,
  ⟨3706104,3975915⟩,
  ⟨3706003,3975821⟩,
  ⟨3705903,3975727⟩,
  ⟨3705802,3975632⟩,
  ⟨3705702,3975538⟩,
  ⟨3705601,3975444⟩,
  ⟨3705501,3975349⟩,
  ⟨3705400,3975255⟩,
  ⟨3705300,3975161⟩,
  ⟨3705199,3975067⟩,
  ⟨3705099,3974973⟩
]

theorem screenA130300Block05024_05056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05024 screenA130300Boundary05056 screenA130300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5024 screenA130300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05056_05088 : List CellEndpoint := [
  ⟨3704999,3974879⟩,
  ⟨3704898,3974784⟩,
  ⟨3704798,3974690⟩,
  ⟨3704698,3974596⟩,
  ⟨3704598,3974502⟩,
  ⟨3704497,3974408⟩,
  ⟨3704397,3974314⟩,
  ⟨3704297,3974220⟩,
  ⟨3704197,3974126⟩,
  ⟨3704096,3974032⟩,
  ⟨3703996,3973938⟩,
  ⟨3703896,3973844⟩,
  ⟨3703796,3973750⟩,
  ⟨3703696,3973656⟩,
  ⟨3703596,3973562⟩,
  ⟨3703496,3973468⟩,
  ⟨3703396,3973374⟩,
  ⟨3703295,3973280⟩,
  ⟨3703195,3973187⟩,
  ⟨3703095,3973093⟩,
  ⟨3702995,3972999⟩,
  ⟨3702895,3972905⟩,
  ⟨3702795,3972811⟩,
  ⟨3702695,3972718⟩,
  ⟨3702596,3972624⟩,
  ⟨3702496,3972530⟩,
  ⟨3702396,3972436⟩,
  ⟨3702296,3972343⟩,
  ⟨3702196,3972249⟩,
  ⟨3702096,3972155⟩,
  ⟨3701996,3972062⟩,
  ⟨3701896,3971968⟩
]

theorem screenA130300Block05056_05088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05056 screenA130300Boundary05088 screenA130300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5056 screenA130300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows05088_05120 : List CellEndpoint := [
  ⟨3701797,3971874⟩,
  ⟨3701697,3971781⟩,
  ⟨3701597,3971687⟩,
  ⟨3701497,3971594⟩,
  ⟨3701398,3971500⟩,
  ⟨3701298,3971406⟩,
  ⟨3701198,3971313⟩,
  ⟨3701099,3971219⟩,
  ⟨3700999,3971126⟩,
  ⟨3700899,3971032⟩,
  ⟨3700800,3970939⟩,
  ⟨3700700,3970846⟩,
  ⟨3700600,3970752⟩,
  ⟨3700501,3970659⟩,
  ⟨3700401,3970565⟩,
  ⟨3700302,3970472⟩,
  ⟨3700202,3970379⟩,
  ⟨3700103,3970285⟩,
  ⟨3700003,3970192⟩,
  ⟨3699904,3970099⟩,
  ⟨3699804,3970005⟩,
  ⟨3699705,3969912⟩,
  ⟨3699605,3969819⟩,
  ⟨3699506,3969725⟩,
  ⟨3699407,3969632⟩,
  ⟨3699307,3969539⟩,
  ⟨3699208,3969446⟩,
  ⟨3699108,3969353⟩,
  ⟨3699009,3969259⟩,
  ⟨3698910,3969166⟩,
  ⟨3698810,3969073⟩,
  ⟨3698711,3968980⟩
]

theorem screenA130300Block05088_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05088 screenA130300Boundary05120 screenA130300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 5088 screenA130300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04608_04672 : List CellEndpoint := screenA130300Rows04608_04640++screenA130300Rows04640_04672
theorem screenA130300Block04608_04672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04608 screenA130300Boundary04672 screenA130300Rows04608_04672 :=
  screenA130300Block04608_04640.append screenA130300Block04640_04672

def screenA130300Rows04672_04736 : List CellEndpoint := screenA130300Rows04672_04704++screenA130300Rows04704_04736
theorem screenA130300Block04672_04736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04672 screenA130300Boundary04736 screenA130300Rows04672_04736 :=
  screenA130300Block04672_04704.append screenA130300Block04704_04736

def screenA130300Rows04608_04736 : List CellEndpoint := screenA130300Rows04608_04672++screenA130300Rows04672_04736
theorem screenA130300Block04608_04736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04608 screenA130300Boundary04736 screenA130300Rows04608_04736 :=
  screenA130300Block04608_04672.append screenA130300Block04672_04736

def screenA130300Rows04736_04800 : List CellEndpoint := screenA130300Rows04736_04768++screenA130300Rows04768_04800
theorem screenA130300Block04736_04800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04736 screenA130300Boundary04800 screenA130300Rows04736_04800 :=
  screenA130300Block04736_04768.append screenA130300Block04768_04800

def screenA130300Rows04800_04864 : List CellEndpoint := screenA130300Rows04800_04832++screenA130300Rows04832_04864
theorem screenA130300Block04800_04864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04800 screenA130300Boundary04864 screenA130300Rows04800_04864 :=
  screenA130300Block04800_04832.append screenA130300Block04832_04864

def screenA130300Rows04736_04864 : List CellEndpoint := screenA130300Rows04736_04800++screenA130300Rows04800_04864
theorem screenA130300Block04736_04864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04736 screenA130300Boundary04864 screenA130300Rows04736_04864 :=
  screenA130300Block04736_04800.append screenA130300Block04800_04864

def screenA130300Rows04608_04864 : List CellEndpoint := screenA130300Rows04608_04736++screenA130300Rows04736_04864
theorem screenA130300Block04608_04864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04608 screenA130300Boundary04864 screenA130300Rows04608_04864 :=
  screenA130300Block04608_04736.append screenA130300Block04736_04864

def screenA130300Rows04864_04928 : List CellEndpoint := screenA130300Rows04864_04896++screenA130300Rows04896_04928
theorem screenA130300Block04864_04928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04864 screenA130300Boundary04928 screenA130300Rows04864_04928 :=
  screenA130300Block04864_04896.append screenA130300Block04896_04928

def screenA130300Rows04928_04992 : List CellEndpoint := screenA130300Rows04928_04960++screenA130300Rows04960_04992
theorem screenA130300Block04928_04992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04928 screenA130300Boundary04992 screenA130300Rows04928_04992 :=
  screenA130300Block04928_04960.append screenA130300Block04960_04992

def screenA130300Rows04864_04992 : List CellEndpoint := screenA130300Rows04864_04928++screenA130300Rows04928_04992
theorem screenA130300Block04864_04992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04864 screenA130300Boundary04992 screenA130300Rows04864_04992 :=
  screenA130300Block04864_04928.append screenA130300Block04928_04992

def screenA130300Rows04992_05056 : List CellEndpoint := screenA130300Rows04992_05024++screenA130300Rows05024_05056
theorem screenA130300Block04992_05056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04992 screenA130300Boundary05056 screenA130300Rows04992_05056 :=
  screenA130300Block04992_05024.append screenA130300Block05024_05056

def screenA130300Rows05056_05120 : List CellEndpoint := screenA130300Rows05056_05088++screenA130300Rows05088_05120
theorem screenA130300Block05056_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05056 screenA130300Boundary05120 screenA130300Rows05056_05120 :=
  screenA130300Block05056_05088.append screenA130300Block05088_05120

def screenA130300Rows04992_05120 : List CellEndpoint := screenA130300Rows04992_05056++screenA130300Rows05056_05120
theorem screenA130300Block04992_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04992 screenA130300Boundary05120 screenA130300Rows04992_05120 :=
  screenA130300Block04992_05056.append screenA130300Block05056_05120

def screenA130300Rows04864_05120 : List CellEndpoint := screenA130300Rows04864_04992++screenA130300Rows04992_05120
theorem screenA130300Block04864_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04864 screenA130300Boundary05120 screenA130300Rows04864_05120 :=
  screenA130300Block04864_04992.append screenA130300Block04992_05120

def screenA130300Rows04608_05120 : List CellEndpoint := screenA130300Rows04608_04864++screenA130300Rows04864_05120
theorem screenA130300Block04608_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04608 screenA130300Boundary05120 screenA130300Rows04608_05120 :=
  screenA130300Block04608_04864.append screenA130300Block04864_05120

end V8.RealModel.ScreenGrid
