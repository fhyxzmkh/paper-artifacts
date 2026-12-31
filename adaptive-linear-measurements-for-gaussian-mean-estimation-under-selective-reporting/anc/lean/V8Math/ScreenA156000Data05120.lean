import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows05120_05152 : List CellEndpoint := [
  ⟨3747610,4014918⟩,
  ⟨3747512,4014826⟩,
  ⟨3747414,4014734⟩,
  ⟨3747316,4014642⟩,
  ⟨3747218,4014550⟩,
  ⟨3747120,4014458⟩,
  ⟨3747022,4014366⟩,
  ⟨3746924,4014274⟩,
  ⟨3746826,4014182⟩,
  ⟨3746728,4014090⟩,
  ⟨3746630,4013998⟩,
  ⟨3746532,4013906⟩,
  ⟨3746434,4013814⟩,
  ⟨3746336,4013722⟩,
  ⟨3746239,4013630⟩,
  ⟨3746141,4013538⟩,
  ⟨3746043,4013446⟩,
  ⟨3745945,4013355⟩,
  ⟨3745847,4013263⟩,
  ⟨3745750,4013171⟩,
  ⟨3745652,4013079⟩,
  ⟨3745554,4012987⟩,
  ⟨3745456,4012895⟩,
  ⟨3745359,4012804⟩,
  ⟨3745261,4012712⟩,
  ⟨3745163,4012620⟩,
  ⟨3745065,4012528⟩,
  ⟨3744968,4012437⟩,
  ⟨3744870,4012345⟩,
  ⟨3744773,4012253⟩,
  ⟨3744675,4012162⟩,
  ⟨3744577,4012070⟩
]

theorem screenA156000Block05120_05152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary05152 screenA156000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5120 screenA156000Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05152_05184 : List CellEndpoint := [
  ⟨3744480,4011978⟩,
  ⟨3744382,4011887⟩,
  ⟨3744285,4011795⟩,
  ⟨3744187,4011704⟩,
  ⟨3744090,4011612⟩,
  ⟨3743992,4011521⟩,
  ⟨3743895,4011429⟩,
  ⟨3743797,4011338⟩,
  ⟨3743700,4011246⟩,
  ⟨3743603,4011155⟩,
  ⟨3743505,4011063⟩,
  ⟨3743408,4010972⟩,
  ⟨3743310,4010880⟩,
  ⟨3743213,4010789⟩,
  ⟨3743116,4010697⟩,
  ⟨3743018,4010606⟩,
  ⟨3742921,4010515⟩,
  ⟨3742824,4010423⟩,
  ⟨3742727,4010332⟩,
  ⟨3742629,4010241⟩,
  ⟨3742532,4010149⟩,
  ⟨3742435,4010058⟩,
  ⟨3742338,4009967⟩,
  ⟨3742240,4009875⟩,
  ⟨3742143,4009784⟩,
  ⟨3742046,4009693⟩,
  ⟨3741949,4009602⟩,
  ⟨3741852,4009510⟩,
  ⟨3741755,4009419⟩,
  ⟨3741658,4009328⟩,
  ⟨3741561,4009237⟩,
  ⟨3741463,4009146⟩
]

theorem screenA156000Block05152_05184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05152 screenA156000Boundary05184 screenA156000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5152 screenA156000Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05184_05216 : List CellEndpoint := [
  ⟨3741366,4009055⟩,
  ⟨3741269,4008964⟩,
  ⟨3741172,4008873⟩,
  ⟨3741075,4008781⟩,
  ⟨3740978,4008690⟩,
  ⟨3740881,4008599⟩,
  ⟨3740784,4008508⟩,
  ⟨3740688,4008417⟩,
  ⟨3740591,4008326⟩,
  ⟨3740494,4008235⟩,
  ⟨3740397,4008144⟩,
  ⟨3740300,4008053⟩,
  ⟨3740203,4007962⟩,
  ⟨3740106,4007872⟩,
  ⟨3740010,4007781⟩,
  ⟨3739913,4007690⟩,
  ⟨3739816,4007599⟩,
  ⟨3739719,4007508⟩,
  ⟨3739622,4007417⟩,
  ⟨3739526,4007326⟩,
  ⟨3739429,4007236⟩,
  ⟨3739332,4007145⟩,
  ⟨3739236,4007054⟩,
  ⟨3739139,4006963⟩,
  ⟨3739042,4006872⟩,
  ⟨3738946,4006782⟩,
  ⟨3738849,4006691⟩,
  ⟨3738752,4006600⟩,
  ⟨3738656,4006510⟩,
  ⟨3738559,4006419⟩,
  ⟨3738463,4006328⟩,
  ⟨3738366,4006238⟩
]

theorem screenA156000Block05184_05216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05184 screenA156000Boundary05216 screenA156000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5184 screenA156000Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05216_05248 : List CellEndpoint := [
  ⟨3738270,4006147⟩,
  ⟨3738173,4006056⟩,
  ⟨3738077,4005966⟩,
  ⟨3737980,4005875⟩,
  ⟨3737884,4005785⟩,
  ⟨3737787,4005694⟩,
  ⟨3737691,4005604⟩,
  ⟨3737594,4005513⟩,
  ⟨3737498,4005423⟩,
  ⟨3737402,4005332⟩,
  ⟨3737305,4005242⟩,
  ⟨3737209,4005151⟩,
  ⟨3737113,4005061⟩,
  ⟨3737016,4004970⟩,
  ⟨3736920,4004880⟩,
  ⟨3736824,4004790⟩,
  ⟨3736727,4004699⟩,
  ⟨3736631,4004609⟩,
  ⟨3736535,4004518⟩,
  ⟨3736439,4004428⟩,
  ⟨3736343,4004338⟩,
  ⟨3736246,4004248⟩,
  ⟨3736150,4004157⟩,
  ⟨3736054,4004067⟩,
  ⟨3735958,4003977⟩,
  ⟨3735862,4003886⟩,
  ⟨3735766,4003796⟩,
  ⟨3735670,4003706⟩,
  ⟨3735573,4003616⟩,
  ⟨3735477,4003526⟩,
  ⟨3735381,4003436⟩,
  ⟨3735285,4003345⟩
]

theorem screenA156000Block05216_05248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05216 screenA156000Boundary05248 screenA156000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5216 screenA156000Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05248_05280 : List CellEndpoint := [
  ⟨3735189,4003255⟩,
  ⟨3735093,4003165⟩,
  ⟨3734997,4003075⟩,
  ⟨3734901,4002985⟩,
  ⟨3734806,4002895⟩,
  ⟨3734710,4002805⟩,
  ⟨3734614,4002715⟩,
  ⟨3734518,4002625⟩,
  ⟨3734422,4002535⟩,
  ⟨3734326,4002445⟩,
  ⟨3734230,4002355⟩,
  ⟨3734134,4002265⟩,
  ⟨3734039,4002175⟩,
  ⟨3733943,4002085⟩,
  ⟨3733847,4001995⟩,
  ⟨3733751,4001905⟩,
  ⟨3733655,4001815⟩,
  ⟨3733560,4001725⟩,
  ⟨3733464,4001636⟩,
  ⟨3733368,4001546⟩,
  ⟨3733273,4001456⟩,
  ⟨3733177,4001366⟩,
  ⟨3733081,4001276⟩,
  ⟨3732986,4001187⟩,
  ⟨3732890,4001097⟩,
  ⟨3732794,4001007⟩,
  ⟨3732699,4000917⟩,
  ⟨3732603,4000828⟩,
  ⟨3732508,4000738⟩,
  ⟨3732412,4000648⟩,
  ⟨3732317,4000558⟩,
  ⟨3732221,4000469⟩
]

theorem screenA156000Block05248_05280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05248 screenA156000Boundary05280 screenA156000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5248 screenA156000Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05280_05312 : List CellEndpoint := [
  ⟨3732126,4000379⟩,
  ⟨3732030,4000290⟩,
  ⟨3731935,4000200⟩,
  ⟨3731839,4000110⟩,
  ⟨3731744,4000021⟩,
  ⟨3731648,3999931⟩,
  ⟨3731553,3999842⟩,
  ⟨3731457,3999752⟩,
  ⟨3731362,3999663⟩,
  ⟨3731267,3999573⟩,
  ⟨3731171,3999484⟩,
  ⟨3731076,3999394⟩,
  ⟨3730981,3999305⟩,
  ⟨3730885,3999215⟩,
  ⟨3730790,3999126⟩,
  ⟨3730695,3999036⟩,
  ⟨3730600,3998947⟩,
  ⟨3730504,3998858⟩,
  ⟨3730409,3998768⟩,
  ⟨3730314,3998679⟩,
  ⟨3730219,3998590⟩,
  ⟨3730124,3998500⟩,
  ⟨3730028,3998411⟩,
  ⟨3729933,3998322⟩,
  ⟨3729838,3998232⟩,
  ⟨3729743,3998143⟩,
  ⟨3729648,3998054⟩,
  ⟨3729553,3997965⟩,
  ⟨3729458,3997875⟩,
  ⟨3729363,3997786⟩,
  ⟨3729268,3997697⟩,
  ⟨3729173,3997608⟩
]

theorem screenA156000Block05280_05312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05280 screenA156000Boundary05312 screenA156000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5280 screenA156000Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05312_05344 : List CellEndpoint := [
  ⟨3729078,3997519⟩,
  ⟨3728983,3997430⟩,
  ⟨3728888,3997340⟩,
  ⟨3728793,3997251⟩,
  ⟨3728698,3997162⟩,
  ⟨3728603,3997073⟩,
  ⟨3728508,3996984⟩,
  ⟨3728413,3996895⟩,
  ⟨3728318,3996806⟩,
  ⟨3728223,3996717⟩,
  ⟨3728129,3996628⟩,
  ⟨3728034,3996539⟩,
  ⟨3727939,3996450⟩,
  ⟨3727844,3996361⟩,
  ⟨3727749,3996272⟩,
  ⟨3727655,3996183⟩,
  ⟨3727560,3996094⟩,
  ⟨3727465,3996005⟩,
  ⟨3727370,3995916⟩,
  ⟨3727276,3995827⟩,
  ⟨3727181,3995739⟩,
  ⟨3727086,3995650⟩,
  ⟨3726992,3995561⟩,
  ⟨3726897,3995472⟩,
  ⟨3726802,3995383⟩,
  ⟨3726708,3995295⟩,
  ⟨3726613,3995206⟩,
  ⟨3726519,3995117⟩,
  ⟨3726424,3995028⟩,
  ⟨3726330,3994940⟩,
  ⟨3726235,3994851⟩,
  ⟨3726140,3994762⟩
]

theorem screenA156000Block05312_05344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05312 screenA156000Boundary05344 screenA156000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5312 screenA156000Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05344_05376 : List CellEndpoint := [
  ⟨3726046,3994673⟩,
  ⟨3725951,3994585⟩,
  ⟨3725857,3994496⟩,
  ⟨3725763,3994408⟩,
  ⟨3725668,3994319⟩,
  ⟨3725574,3994230⟩,
  ⟨3725479,3994142⟩,
  ⟨3725385,3994053⟩,
  ⟨3725291,3993965⟩,
  ⟨3725196,3993876⟩,
  ⟨3725102,3993787⟩,
  ⟨3725007,3993699⟩,
  ⟨3724913,3993610⟩,
  ⟨3724819,3993522⟩,
  ⟨3724725,3993433⟩,
  ⟨3724630,3993345⟩,
  ⟨3724536,3993257⟩,
  ⟨3724442,3993168⟩,
  ⟨3724348,3993080⟩,
  ⟨3724253,3992991⟩,
  ⟨3724159,3992903⟩,
  ⟨3724065,3992815⟩,
  ⟨3723971,3992726⟩,
  ⟨3723877,3992638⟩,
  ⟨3723783,3992550⟩,
  ⟨3723688,3992461⟩,
  ⟨3723594,3992373⟩,
  ⟨3723500,3992285⟩,
  ⟨3723406,3992196⟩,
  ⟨3723312,3992108⟩,
  ⟨3723218,3992020⟩,
  ⟨3723124,3991932⟩
]

theorem screenA156000Block05344_05376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05344 screenA156000Boundary05376 screenA156000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5344 screenA156000Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05376_05408 : List CellEndpoint := [
  ⟨3723030,3991843⟩,
  ⟨3722936,3991755⟩,
  ⟨3722842,3991667⟩,
  ⟨3722748,3991579⟩,
  ⟨3722654,3991491⟩,
  ⟨3722560,3991403⟩,
  ⟨3722466,3991315⟩,
  ⟨3722372,3991226⟩,
  ⟨3722278,3991138⟩,
  ⟨3722185,3991050⟩,
  ⟨3722091,3990962⟩,
  ⟨3721997,3990874⟩,
  ⟨3721903,3990786⟩,
  ⟨3721809,3990698⟩,
  ⟨3721715,3990610⟩,
  ⟨3721622,3990522⟩,
  ⟨3721528,3990434⟩,
  ⟨3721434,3990346⟩,
  ⟨3721340,3990258⟩,
  ⟨3721247,3990170⟩,
  ⟨3721153,3990082⟩,
  ⟨3721059,3989994⟩,
  ⟨3720966,3989907⟩,
  ⟨3720872,3989819⟩,
  ⟨3720778,3989731⟩,
  ⟨3720685,3989643⟩,
  ⟨3720591,3989555⟩,
  ⟨3720497,3989467⟩,
  ⟨3720404,3989380⟩,
  ⟨3720310,3989292⟩,
  ⟨3720217,3989204⟩,
  ⟨3720123,3989116⟩
]

theorem screenA156000Block05376_05408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05376 screenA156000Boundary05408 screenA156000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5376 screenA156000Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05408_05440 : List CellEndpoint := [
  ⟨3720030,3989028⟩,
  ⟨3719936,3988941⟩,
  ⟨3719843,3988853⟩,
  ⟨3719749,3988765⟩,
  ⟨3719656,3988678⟩,
  ⟨3719562,3988590⟩,
  ⟨3719469,3988502⟩,
  ⟨3719375,3988415⟩,
  ⟨3719282,3988327⟩,
  ⟨3719188,3988239⟩,
  ⟨3719095,3988152⟩,
  ⟨3719002,3988064⟩,
  ⟨3718908,3987977⟩,
  ⟨3718815,3987889⟩,
  ⟨3718722,3987802⟩,
  ⟨3718628,3987714⟩,
  ⟨3718535,3987627⟩,
  ⟨3718442,3987539⟩,
  ⟨3718349,3987452⟩,
  ⟨3718255,3987364⟩,
  ⟨3718162,3987277⟩,
  ⟨3718069,3987189⟩,
  ⟨3717976,3987102⟩,
  ⟨3717883,3987014⟩,
  ⟨3717789,3986927⟩,
  ⟨3717696,3986840⟩,
  ⟨3717603,3986752⟩,
  ⟨3717510,3986665⟩,
  ⟨3717417,3986577⟩,
  ⟨3717324,3986490⟩,
  ⟨3717231,3986403⟩,
  ⟨3717138,3986316⟩
]

theorem screenA156000Block05408_05440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05408 screenA156000Boundary05440 screenA156000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5408 screenA156000Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05440_05472 : List CellEndpoint := [
  ⟨3717045,3986228⟩,
  ⟨3716952,3986141⟩,
  ⟨3716858,3986054⟩,
  ⟨3716765,3985967⟩,
  ⟨3716672,3985879⟩,
  ⟨3716580,3985792⟩,
  ⟨3716487,3985705⟩,
  ⟨3716394,3985618⟩,
  ⟨3716301,3985531⟩,
  ⟨3716208,3985443⟩,
  ⟨3716115,3985356⟩,
  ⟨3716022,3985269⟩,
  ⟨3715929,3985182⟩,
  ⟨3715836,3985095⟩,
  ⟨3715743,3985008⟩,
  ⟨3715651,3984921⟩,
  ⟨3715558,3984834⟩,
  ⟨3715465,3984747⟩,
  ⟨3715372,3984660⟩,
  ⟨3715279,3984573⟩,
  ⟨3715187,3984486⟩,
  ⟨3715094,3984399⟩,
  ⟨3715001,3984312⟩,
  ⟨3714908,3984225⟩,
  ⟨3714816,3984138⟩,
  ⟨3714723,3984051⟩,
  ⟨3714630,3983964⟩,
  ⟨3714538,3983877⟩,
  ⟨3714445,3983790⟩,
  ⟨3714353,3983703⟩,
  ⟨3714260,3983616⟩,
  ⟨3714167,3983530⟩
]

theorem screenA156000Block05440_05472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05440 screenA156000Boundary05472 screenA156000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5440 screenA156000Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05472_05504 : List CellEndpoint := [
  ⟨3714075,3983443⟩,
  ⟨3713982,3983356⟩,
  ⟨3713890,3983269⟩,
  ⟨3713797,3983182⟩,
  ⟨3713705,3983096⟩,
  ⟨3713612,3983009⟩,
  ⟨3713520,3982922⟩,
  ⟨3713427,3982835⟩,
  ⟨3713335,3982749⟩,
  ⟨3713242,3982662⟩,
  ⟨3713150,3982575⟩,
  ⟨3713057,3982489⟩,
  ⟨3712965,3982402⟩,
  ⟨3712873,3982315⟩,
  ⟨3712780,3982229⟩,
  ⟨3712688,3982142⟩,
  ⟨3712596,3982055⟩,
  ⟨3712503,3981969⟩,
  ⟨3712411,3981882⟩,
  ⟨3712319,3981796⟩,
  ⟨3712226,3981709⟩,
  ⟨3712134,3981623⟩,
  ⟨3712042,3981536⟩,
  ⟨3711950,3981450⟩,
  ⟨3711857,3981363⟩,
  ⟨3711765,3981277⟩,
  ⟨3711673,3981190⟩,
  ⟨3711581,3981104⟩,
  ⟨3711489,3981017⟩,
  ⟨3711396,3980931⟩,
  ⟨3711304,3980844⟩,
  ⟨3711212,3980758⟩
]

theorem screenA156000Block05472_05504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05472 screenA156000Boundary05504 screenA156000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5472 screenA156000Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05504_05536 : List CellEndpoint := [
  ⟨3711120,3980672⟩,
  ⟨3711028,3980585⟩,
  ⟨3710936,3980499⟩,
  ⟨3710844,3980413⟩,
  ⟨3710752,3980326⟩,
  ⟨3710660,3980240⟩,
  ⟨3710568,3980154⟩,
  ⟨3710476,3980067⟩,
  ⟨3710384,3979981⟩,
  ⟨3710292,3979895⟩,
  ⟨3710200,3979809⟩,
  ⟨3710108,3979723⟩,
  ⟨3710016,3979636⟩,
  ⟨3709924,3979550⟩,
  ⟨3709832,3979464⟩,
  ⟨3709740,3979378⟩,
  ⟨3709648,3979292⟩,
  ⟨3709556,3979205⟩,
  ⟨3709465,3979119⟩,
  ⟨3709373,3979033⟩,
  ⟨3709281,3978947⟩,
  ⟨3709189,3978861⟩,
  ⟨3709097,3978775⟩,
  ⟨3709006,3978689⟩,
  ⟨3708914,3978603⟩,
  ⟨3708822,3978517⟩,
  ⟨3708730,3978431⟩,
  ⟨3708639,3978345⟩,
  ⟨3708547,3978259⟩,
  ⟨3708455,3978173⟩,
  ⟨3708364,3978087⟩,
  ⟨3708272,3978001⟩
]

theorem screenA156000Block05504_05536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05504 screenA156000Boundary05536 screenA156000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5504 screenA156000Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05536_05568 : List CellEndpoint := [
  ⟨3708180,3977915⟩,
  ⟨3708089,3977829⟩,
  ⟨3707997,3977743⟩,
  ⟨3707905,3977657⟩,
  ⟨3707814,3977571⟩,
  ⟨3707722,3977486⟩,
  ⟨3707631,3977400⟩,
  ⟨3707539,3977314⟩,
  ⟨3707448,3977228⟩,
  ⟨3707356,3977142⟩,
  ⟨3707265,3977057⟩,
  ⟨3707173,3976971⟩,
  ⟨3707082,3976885⟩,
  ⟨3706990,3976799⟩,
  ⟨3706899,3976713⟩,
  ⟨3706807,3976628⟩,
  ⟨3706716,3976542⟩,
  ⟨3706624,3976456⟩,
  ⟨3706533,3976371⟩,
  ⟨3706442,3976285⟩,
  ⟨3706350,3976199⟩,
  ⟨3706259,3976114⟩,
  ⟨3706168,3976028⟩,
  ⟨3706076,3975942⟩,
  ⟨3705985,3975857⟩,
  ⟨3705894,3975771⟩,
  ⟨3705802,3975686⟩,
  ⟨3705711,3975600⟩,
  ⟨3705620,3975515⟩,
  ⟨3705529,3975429⟩,
  ⟨3705437,3975344⟩,
  ⟨3705346,3975258⟩
]

theorem screenA156000Block05536_05568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05536 screenA156000Boundary05568 screenA156000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5536 screenA156000Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05568_05600 : List CellEndpoint := [
  ⟨3705255,3975173⟩,
  ⟨3705164,3975087⟩,
  ⟨3705073,3975002⟩,
  ⟨3704982,3974916⟩,
  ⟨3704890,3974831⟩,
  ⟨3704799,3974745⟩,
  ⟨3704708,3974660⟩,
  ⟨3704617,3974575⟩,
  ⟨3704526,3974489⟩,
  ⟨3704435,3974404⟩,
  ⟨3704344,3974318⟩,
  ⟨3704253,3974233⟩,
  ⟨3704162,3974148⟩,
  ⟨3704071,3974062⟩,
  ⟨3703980,3973977⟩,
  ⟨3703889,3973892⟩,
  ⟨3703798,3973807⟩,
  ⟨3703707,3973721⟩,
  ⟨3703616,3973636⟩,
  ⟨3703525,3973551⟩,
  ⟨3703434,3973466⟩,
  ⟨3703343,3973380⟩,
  ⟨3703253,3973295⟩,
  ⟨3703162,3973210⟩,
  ⟨3703071,3973125⟩,
  ⟨3702980,3973040⟩,
  ⟨3702889,3972955⟩,
  ⟨3702798,3972869⟩,
  ⟨3702708,3972784⟩,
  ⟨3702617,3972699⟩,
  ⟨3702526,3972614⟩,
  ⟨3702435,3972529⟩
]

theorem screenA156000Block05568_05600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05568 screenA156000Boundary05600 screenA156000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5568 screenA156000Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05600_05632 : List CellEndpoint := [
  ⟨3702345,3972444⟩,
  ⟨3702254,3972359⟩,
  ⟨3702163,3972274⟩,
  ⟨3702072,3972189⟩,
  ⟨3701982,3972104⟩,
  ⟨3701891,3972019⟩,
  ⟨3701800,3971934⟩,
  ⟨3701710,3971849⟩,
  ⟨3701619,3971764⟩,
  ⟨3701529,3971679⟩,
  ⟨3701438,3971594⟩,
  ⟨3701347,3971509⟩,
  ⟨3701257,3971424⟩,
  ⟨3701166,3971340⟩,
  ⟨3701076,3971255⟩,
  ⟨3700985,3971170⟩,
  ⟨3700895,3971085⟩,
  ⟨3700804,3971000⟩,
  ⟨3700714,3970915⟩,
  ⟨3700623,3970831⟩,
  ⟨3700533,3970746⟩,
  ⟨3700442,3970661⟩,
  ⟨3700352,3970576⟩,
  ⟨3700261,3970492⟩,
  ⟨3700171,3970407⟩,
  ⟨3700081,3970322⟩,
  ⟨3699990,3970237⟩,
  ⟨3699900,3970153⟩,
  ⟨3699810,3970068⟩,
  ⟨3699719,3969983⟩,
  ⟨3699629,3969899⟩,
  ⟨3699539,3969814⟩
]

theorem screenA156000Block05600_05632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05600 screenA156000Boundary05632 screenA156000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 5600 screenA156000Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows05120_05184 : List CellEndpoint := screenA156000Rows05120_05152++screenA156000Rows05152_05184
theorem screenA156000Block05120_05184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary05184 screenA156000Rows05120_05184 :=
  screenA156000Block05120_05152.append screenA156000Block05152_05184

def screenA156000Rows05184_05248 : List CellEndpoint := screenA156000Rows05184_05216++screenA156000Rows05216_05248
theorem screenA156000Block05184_05248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05184 screenA156000Boundary05248 screenA156000Rows05184_05248 :=
  screenA156000Block05184_05216.append screenA156000Block05216_05248

def screenA156000Rows05120_05248 : List CellEndpoint := screenA156000Rows05120_05184++screenA156000Rows05184_05248
theorem screenA156000Block05120_05248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary05248 screenA156000Rows05120_05248 :=
  screenA156000Block05120_05184.append screenA156000Block05184_05248

def screenA156000Rows05248_05312 : List CellEndpoint := screenA156000Rows05248_05280++screenA156000Rows05280_05312
theorem screenA156000Block05248_05312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05248 screenA156000Boundary05312 screenA156000Rows05248_05312 :=
  screenA156000Block05248_05280.append screenA156000Block05280_05312

def screenA156000Rows05312_05376 : List CellEndpoint := screenA156000Rows05312_05344++screenA156000Rows05344_05376
theorem screenA156000Block05312_05376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05312 screenA156000Boundary05376 screenA156000Rows05312_05376 :=
  screenA156000Block05312_05344.append screenA156000Block05344_05376

def screenA156000Rows05248_05376 : List CellEndpoint := screenA156000Rows05248_05312++screenA156000Rows05312_05376
theorem screenA156000Block05248_05376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05248 screenA156000Boundary05376 screenA156000Rows05248_05376 :=
  screenA156000Block05248_05312.append screenA156000Block05312_05376

def screenA156000Rows05120_05376 : List CellEndpoint := screenA156000Rows05120_05248++screenA156000Rows05248_05376
theorem screenA156000Block05120_05376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary05376 screenA156000Rows05120_05376 :=
  screenA156000Block05120_05248.append screenA156000Block05248_05376

def screenA156000Rows05376_05440 : List CellEndpoint := screenA156000Rows05376_05408++screenA156000Rows05408_05440
theorem screenA156000Block05376_05440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05376 screenA156000Boundary05440 screenA156000Rows05376_05440 :=
  screenA156000Block05376_05408.append screenA156000Block05408_05440

def screenA156000Rows05440_05504 : List CellEndpoint := screenA156000Rows05440_05472++screenA156000Rows05472_05504
theorem screenA156000Block05440_05504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05440 screenA156000Boundary05504 screenA156000Rows05440_05504 :=
  screenA156000Block05440_05472.append screenA156000Block05472_05504

def screenA156000Rows05376_05504 : List CellEndpoint := screenA156000Rows05376_05440++screenA156000Rows05440_05504
theorem screenA156000Block05376_05504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05376 screenA156000Boundary05504 screenA156000Rows05376_05504 :=
  screenA156000Block05376_05440.append screenA156000Block05440_05504

def screenA156000Rows05504_05568 : List CellEndpoint := screenA156000Rows05504_05536++screenA156000Rows05536_05568
theorem screenA156000Block05504_05568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05504 screenA156000Boundary05568 screenA156000Rows05504_05568 :=
  screenA156000Block05504_05536.append screenA156000Block05536_05568

def screenA156000Rows05568_05632 : List CellEndpoint := screenA156000Rows05568_05600++screenA156000Rows05600_05632
theorem screenA156000Block05568_05632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05568 screenA156000Boundary05632 screenA156000Rows05568_05632 :=
  screenA156000Block05568_05600.append screenA156000Block05600_05632

def screenA156000Rows05504_05632 : List CellEndpoint := screenA156000Rows05504_05568++screenA156000Rows05568_05632
theorem screenA156000Block05504_05632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05504 screenA156000Boundary05632 screenA156000Rows05504_05632 :=
  screenA156000Block05504_05568.append screenA156000Block05568_05632

def screenA156000Rows05376_05632 : List CellEndpoint := screenA156000Rows05376_05504++screenA156000Rows05504_05632
theorem screenA156000Block05376_05632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05376 screenA156000Boundary05632 screenA156000Rows05376_05632 :=
  screenA156000Block05376_05504.append screenA156000Block05504_05632

def screenA156000Rows05120_05632 : List CellEndpoint := screenA156000Rows05120_05376++screenA156000Rows05376_05632
theorem screenA156000Block05120_05632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary05632 screenA156000Rows05120_05632 :=
  screenA156000Block05120_05376.append screenA156000Block05376_05632

end V8.RealModel.ScreenGrid
