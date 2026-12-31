import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows10240_10272 : List CellEndpoint := [
  ⟨3723238,3993623⟩,
  ⟨3723188,3993577⟩,
  ⟨3723138,3993531⟩,
  ⟨3723088,3993484⟩,
  ⟨3723038,3993438⟩,
  ⟨3722988,3993392⟩,
  ⟨3722937,3993346⟩,
  ⟨3722887,3993299⟩,
  ⟨3722837,3993253⟩,
  ⟨3722787,3993207⟩,
  ⟨3722737,3993161⟩,
  ⟨3722687,3993114⟩,
  ⟨3722636,3993068⟩,
  ⟨3722586,3993022⟩,
  ⟨3722536,3992976⟩,
  ⟨3722486,3992929⟩,
  ⟨3722436,3992883⟩,
  ⟨3722386,3992837⟩,
  ⟨3722336,3992791⟩,
  ⟨3722286,3992745⟩,
  ⟨3722235,3992698⟩,
  ⟨3722185,3992652⟩,
  ⟨3722135,3992606⟩,
  ⟨3722085,3992560⟩,
  ⟨3722035,3992514⟩,
  ⟨3721985,3992467⟩,
  ⟨3721935,3992421⟩,
  ⟨3721885,3992375⟩,
  ⟨3721835,3992329⟩,
  ⟨3721785,3992283⟩,
  ⟨3721735,3992236⟩,
  ⟨3721684,3992190⟩
]

theorem screenB531900Block10240_10272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary10272 screenB531900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10240 screenB531900Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10272_10304 : List CellEndpoint := [
  ⟨3721634,3992144⟩,
  ⟨3721584,3992098⟩,
  ⟨3721534,3992052⟩,
  ⟨3721484,3992006⟩,
  ⟨3721434,3991960⟩,
  ⟨3721384,3991913⟩,
  ⟨3721334,3991867⟩,
  ⟨3721284,3991821⟩,
  ⟨3721234,3991775⟩,
  ⟨3721184,3991729⟩,
  ⟨3721134,3991683⟩,
  ⟨3721084,3991637⟩,
  ⟨3721034,3991591⟩,
  ⟨3720984,3991544⟩,
  ⟨3720934,3991498⟩,
  ⟨3720884,3991452⟩,
  ⟨3720834,3991406⟩,
  ⟨3720784,3991360⟩,
  ⟨3720734,3991314⟩,
  ⟨3720684,3991268⟩,
  ⟨3720634,3991222⟩,
  ⟨3720584,3991176⟩,
  ⟨3720534,3991130⟩,
  ⟨3720484,3991084⟩,
  ⟨3720434,3991037⟩,
  ⟨3720384,3990991⟩,
  ⟨3720334,3990945⟩,
  ⟨3720284,3990899⟩,
  ⟨3720234,3990853⟩,
  ⟨3720184,3990807⟩,
  ⟨3720134,3990761⟩,
  ⟨3720084,3990715⟩
]

theorem screenB531900Block10272_10304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10272 screenB531900Boundary10304 screenB531900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10272 screenB531900Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10304_10336 : List CellEndpoint := [
  ⟨3720034,3990669⟩,
  ⟨3719985,3990623⟩,
  ⟨3719935,3990577⟩,
  ⟨3719885,3990531⟩,
  ⟨3719835,3990485⟩,
  ⟨3719785,3990439⟩,
  ⟨3719735,3990393⟩,
  ⟨3719685,3990347⟩,
  ⟨3719635,3990301⟩,
  ⟨3719585,3990255⟩,
  ⟨3719535,3990209⟩,
  ⟨3719485,3990163⟩,
  ⟨3719436,3990117⟩,
  ⟨3719386,3990071⟩,
  ⟨3719336,3990025⟩,
  ⟨3719286,3989979⟩,
  ⟨3719236,3989933⟩,
  ⟨3719186,3989887⟩,
  ⟨3719136,3989841⟩,
  ⟨3719086,3989795⟩,
  ⟨3719037,3989749⟩,
  ⟨3718987,3989703⟩,
  ⟨3718937,3989657⟩,
  ⟨3718887,3989611⟩,
  ⟨3718837,3989566⟩,
  ⟨3718787,3989520⟩,
  ⟨3718738,3989474⟩,
  ⟨3718688,3989428⟩,
  ⟨3718638,3989382⟩,
  ⟨3718588,3989336⟩,
  ⟨3718538,3989290⟩,
  ⟨3718488,3989244⟩
]

theorem screenB531900Block10304_10336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10304 screenB531900Boundary10336 screenB531900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10304 screenB531900Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10336_10368 : List CellEndpoint := [
  ⟨3718439,3989198⟩,
  ⟨3718389,3989152⟩,
  ⟨3718339,3989106⟩,
  ⟨3718289,3989060⟩,
  ⟨3718239,3989015⟩,
  ⟨3718190,3988969⟩,
  ⟨3718140,3988923⟩,
  ⟨3718090,3988877⟩,
  ⟨3718040,3988831⟩,
  ⟨3717991,3988785⟩,
  ⟨3717941,3988739⟩,
  ⟨3717891,3988693⟩,
  ⟨3717841,3988648⟩,
  ⟨3717791,3988602⟩,
  ⟨3717742,3988556⟩,
  ⟨3717692,3988510⟩,
  ⟨3717642,3988464⟩,
  ⟨3717592,3988418⟩,
  ⟨3717543,3988373⟩,
  ⟨3717493,3988327⟩,
  ⟨3717443,3988281⟩,
  ⟨3717394,3988235⟩,
  ⟨3717344,3988189⟩,
  ⟨3717294,3988143⟩,
  ⟨3717244,3988098⟩,
  ⟨3717195,3988052⟩,
  ⟨3717145,3988006⟩,
  ⟨3717095,3987960⟩,
  ⟨3717046,3987914⟩,
  ⟨3716996,3987869⟩,
  ⟨3716946,3987823⟩,
  ⟨3716896,3987777⟩
]

theorem screenB531900Block10336_10368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10336 screenB531900Boundary10368 screenB531900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10336 screenB531900Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10368_10400 : List CellEndpoint := [
  ⟨3716847,3987731⟩,
  ⟨3716797,3987685⟩,
  ⟨3716747,3987640⟩,
  ⟨3716698,3987594⟩,
  ⟨3716648,3987548⟩,
  ⟨3716598,3987502⟩,
  ⟨3716549,3987457⟩,
  ⟨3716499,3987411⟩,
  ⟨3716449,3987365⟩,
  ⟨3716400,3987319⟩,
  ⟨3716350,3987274⟩,
  ⟨3716300,3987228⟩,
  ⟨3716251,3987182⟩,
  ⟨3716201,3987136⟩,
  ⟨3716152,3987091⟩,
  ⟨3716102,3987045⟩,
  ⟨3716052,3986999⟩,
  ⟨3716003,3986954⟩,
  ⟨3715953,3986908⟩,
  ⟨3715903,3986862⟩,
  ⟨3715854,3986816⟩,
  ⟨3715804,3986771⟩,
  ⟨3715755,3986725⟩,
  ⟨3715705,3986679⟩,
  ⟨3715655,3986634⟩,
  ⟨3715606,3986588⟩,
  ⟨3715556,3986542⟩,
  ⟨3715507,3986497⟩,
  ⟨3715457,3986451⟩,
  ⟨3715407,3986405⟩,
  ⟨3715358,3986360⟩,
  ⟨3715308,3986314⟩
]

theorem screenB531900Block10368_10400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10368 screenB531900Boundary10400 screenB531900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10368 screenB531900Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10400_10432 : List CellEndpoint := [
  ⟨3715259,3986268⟩,
  ⟨3715209,3986223⟩,
  ⟨3715160,3986177⟩,
  ⟨3715110,3986131⟩,
  ⟨3715061,3986086⟩,
  ⟨3715011,3986040⟩,
  ⟨3714961,3985995⟩,
  ⟨3714912,3985949⟩,
  ⟨3714862,3985903⟩,
  ⟨3714813,3985858⟩,
  ⟨3714763,3985812⟩,
  ⟨3714714,3985766⟩,
  ⟨3714664,3985721⟩,
  ⟨3714615,3985675⟩,
  ⟨3714565,3985630⟩,
  ⟨3714516,3985584⟩,
  ⟨3714466,3985538⟩,
  ⟨3714417,3985493⟩,
  ⟨3714367,3985447⟩,
  ⟨3714318,3985402⟩,
  ⟨3714268,3985356⟩,
  ⟨3714219,3985311⟩,
  ⟨3714169,3985265⟩,
  ⟨3714120,3985219⟩,
  ⟨3714070,3985174⟩,
  ⟨3714021,3985128⟩,
  ⟨3713971,3985083⟩,
  ⟨3713922,3985037⟩,
  ⟨3713873,3984992⟩,
  ⟨3713823,3984946⟩,
  ⟨3713774,3984901⟩,
  ⟨3713724,3984855⟩
]

theorem screenB531900Block10400_10432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10400 screenB531900Boundary10432 screenB531900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10400 screenB531900Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10432_10464 : List CellEndpoint := [
  ⟨3713675,3984810⟩,
  ⟨3713625,3984764⟩,
  ⟨3713576,3984719⟩,
  ⟨3713526,3984673⟩,
  ⟨3713477,3984627⟩,
  ⟨3713428,3984582⟩,
  ⟨3713378,3984536⟩,
  ⟨3713329,3984491⟩,
  ⟨3713279,3984445⟩,
  ⟨3713230,3984400⟩,
  ⟨3713181,3984354⟩,
  ⟨3713131,3984309⟩,
  ⟨3713082,3984264⟩,
  ⟨3713032,3984218⟩,
  ⟨3712983,3984173⟩,
  ⟨3712934,3984127⟩,
  ⟨3712884,3984082⟩,
  ⟨3712835,3984036⟩,
  ⟨3712785,3983991⟩,
  ⟨3712736,3983945⟩,
  ⟨3712687,3983900⟩,
  ⟨3712637,3983854⟩,
  ⟨3712588,3983809⟩,
  ⟨3712539,3983763⟩,
  ⟨3712489,3983718⟩,
  ⟨3712440,3983673⟩,
  ⟨3712391,3983627⟩,
  ⟨3712341,3983582⟩,
  ⟨3712292,3983536⟩,
  ⟨3712243,3983491⟩,
  ⟨3712193,3983446⟩,
  ⟨3712144,3983400⟩
]

theorem screenB531900Block10432_10464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10432 screenB531900Boundary10464 screenB531900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10432 screenB531900Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10464_10496 : List CellEndpoint := [
  ⟨3712095,3983355⟩,
  ⟨3712045,3983309⟩,
  ⟨3711996,3983264⟩,
  ⟨3711947,3983219⟩,
  ⟨3711898,3983173⟩,
  ⟨3711848,3983128⟩,
  ⟨3711799,3983082⟩,
  ⟨3711750,3983037⟩,
  ⟨3711700,3982992⟩,
  ⟨3711651,3982946⟩,
  ⟨3711602,3982901⟩,
  ⟨3711553,3982856⟩,
  ⟨3711503,3982810⟩,
  ⟨3711454,3982765⟩,
  ⟨3711405,3982719⟩,
  ⟨3711356,3982674⟩,
  ⟨3711306,3982629⟩,
  ⟨3711257,3982583⟩,
  ⟨3711208,3982538⟩,
  ⟨3711159,3982493⟩,
  ⟨3711109,3982447⟩,
  ⟨3711060,3982402⟩,
  ⟨3711011,3982357⟩,
  ⟨3710962,3982311⟩,
  ⟨3710912,3982266⟩,
  ⟨3710863,3982221⟩,
  ⟨3710814,3982176⟩,
  ⟨3710765,3982130⟩,
  ⟨3710715,3982085⟩,
  ⟨3710666,3982040⟩,
  ⟨3710617,3981994⟩,
  ⟨3710568,3981949⟩
]

theorem screenB531900Block10464_10496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10464 screenB531900Boundary10496 screenB531900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10464 screenB531900Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10496_10528 : List CellEndpoint := [
  ⟨3710519,3981904⟩,
  ⟨3710469,3981859⟩,
  ⟨3710420,3981813⟩,
  ⟨3710371,3981768⟩,
  ⟨3710322,3981723⟩,
  ⟨3710273,3981677⟩,
  ⟨3710223,3981632⟩,
  ⟨3710174,3981587⟩,
  ⟨3710125,3981542⟩,
  ⟨3710076,3981496⟩,
  ⟨3710027,3981451⟩,
  ⟨3709978,3981406⟩,
  ⟨3709928,3981361⟩,
  ⟨3709879,3981316⟩,
  ⟨3709830,3981270⟩,
  ⟨3709781,3981225⟩,
  ⟨3709732,3981180⟩,
  ⟨3709683,3981135⟩,
  ⟨3709634,3981089⟩,
  ⟨3709585,3981044⟩,
  ⟨3709535,3980999⟩,
  ⟨3709486,3980954⟩,
  ⟨3709437,3980909⟩,
  ⟨3709388,3980863⟩,
  ⟨3709339,3980818⟩,
  ⟨3709290,3980773⟩,
  ⟨3709241,3980728⟩,
  ⟨3709192,3980683⟩,
  ⟨3709143,3980638⟩,
  ⟨3709093,3980592⟩,
  ⟨3709044,3980547⟩,
  ⟨3708995,3980502⟩
]

theorem screenB531900Block10496_10528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10496 screenB531900Boundary10528 screenB531900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10496 screenB531900Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10528_10560 : List CellEndpoint := [
  ⟨3708946,3980457⟩,
  ⟨3708897,3980412⟩,
  ⟨3708848,3980367⟩,
  ⟨3708799,3980321⟩,
  ⟨3708750,3980276⟩,
  ⟨3708701,3980231⟩,
  ⟨3708652,3980186⟩,
  ⟨3708603,3980141⟩,
  ⟨3708554,3980096⟩,
  ⟨3708505,3980051⟩,
  ⟨3708456,3980005⟩,
  ⟨3708407,3979960⟩,
  ⟨3708358,3979915⟩,
  ⟨3708309,3979870⟩,
  ⟨3708260,3979825⟩,
  ⟨3708211,3979780⟩,
  ⟨3708161,3979735⟩,
  ⟨3708112,3979690⟩,
  ⟨3708063,3979645⟩,
  ⟨3708014,3979600⟩,
  ⟨3707965,3979555⟩,
  ⟨3707916,3979509⟩,
  ⟨3707867,3979464⟩,
  ⟨3707818,3979419⟩,
  ⟨3707770,3979374⟩,
  ⟨3707721,3979329⟩,
  ⟨3707672,3979284⟩,
  ⟨3707623,3979239⟩,
  ⟨3707574,3979194⟩,
  ⟨3707525,3979149⟩,
  ⟨3707476,3979104⟩,
  ⟨3707427,3979059⟩
]

theorem screenB531900Block10528_10560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10528 screenB531900Boundary10560 screenB531900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10528 screenB531900Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10560_10592 : List CellEndpoint := [
  ⟨3707378,3979014⟩,
  ⟨3707329,3978969⟩,
  ⟨3707280,3978924⟩,
  ⟨3707231,3978879⟩,
  ⟨3707182,3978834⟩,
  ⟨3707133,3978789⟩,
  ⟨3707084,3978744⟩,
  ⟨3707035,3978699⟩,
  ⟨3706986,3978654⟩,
  ⟨3706937,3978609⟩,
  ⟨3706888,3978564⟩,
  ⟨3706840,3978519⟩,
  ⟨3706791,3978474⟩,
  ⟨3706742,3978429⟩,
  ⟨3706693,3978384⟩,
  ⟨3706644,3978339⟩,
  ⟨3706595,3978294⟩,
  ⟨3706546,3978249⟩,
  ⟨3706497,3978204⟩,
  ⟨3706448,3978159⟩,
  ⟨3706400,3978114⟩,
  ⟨3706351,3978069⟩,
  ⟨3706302,3978024⟩,
  ⟨3706253,3977979⟩,
  ⟨3706204,3977934⟩,
  ⟨3706155,3977889⟩,
  ⟨3706106,3977844⟩,
  ⟨3706058,3977799⟩,
  ⟨3706009,3977754⟩,
  ⟨3705960,3977709⟩,
  ⟨3705911,3977665⟩,
  ⟨3705862,3977620⟩
]

theorem screenB531900Block10560_10592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10560 screenB531900Boundary10592 screenB531900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10560 screenB531900Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10592_10624 : List CellEndpoint := [
  ⟨3705813,3977575⟩,
  ⟨3705764,3977530⟩,
  ⟨3705716,3977485⟩,
  ⟨3705667,3977440⟩,
  ⟨3705618,3977395⟩,
  ⟨3705569,3977350⟩,
  ⟨3705520,3977305⟩,
  ⟨3705472,3977260⟩,
  ⟨3705423,3977216⟩,
  ⟨3705374,3977171⟩,
  ⟨3705325,3977126⟩,
  ⟨3705276,3977081⟩,
  ⟨3705228,3977036⟩,
  ⟨3705179,3976991⟩,
  ⟨3705130,3976946⟩,
  ⟨3705081,3976901⟩,
  ⟨3705032,3976857⟩,
  ⟨3704984,3976812⟩,
  ⟨3704935,3976767⟩,
  ⟨3704886,3976722⟩,
  ⟨3704837,3976677⟩,
  ⟨3704789,3976632⟩,
  ⟨3704740,3976588⟩,
  ⟨3704691,3976543⟩,
  ⟨3704642,3976498⟩,
  ⟨3704594,3976453⟩,
  ⟨3704545,3976408⟩,
  ⟨3704496,3976363⟩,
  ⟨3704447,3976319⟩,
  ⟨3704399,3976274⟩,
  ⟨3704350,3976229⟩,
  ⟨3704301,3976184⟩
]

theorem screenB531900Block10592_10624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10592 screenB531900Boundary10624 screenB531900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10592 screenB531900Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10624_10656 : List CellEndpoint := [
  ⟨3704253,3976139⟩,
  ⟨3704204,3976095⟩,
  ⟨3704155,3976050⟩,
  ⟨3704106,3976005⟩,
  ⟨3704058,3975960⟩,
  ⟨3704009,3975916⟩,
  ⟨3703960,3975871⟩,
  ⟨3703912,3975826⟩,
  ⟨3703863,3975781⟩,
  ⟨3703814,3975736⟩,
  ⟨3703766,3975692⟩,
  ⟨3703717,3975647⟩,
  ⟨3703668,3975602⟩,
  ⟨3703619,3975557⟩,
  ⟨3703571,3975513⟩,
  ⟨3703522,3975468⟩,
  ⟨3703473,3975423⟩,
  ⟨3703425,3975379⟩,
  ⟨3703376,3975334⟩,
  ⟨3703327,3975289⟩,
  ⟨3703279,3975244⟩,
  ⟨3703230,3975200⟩,
  ⟨3703182,3975155⟩,
  ⟨3703133,3975110⟩,
  ⟨3703084,3975066⟩,
  ⟨3703036,3975021⟩,
  ⟨3702987,3974976⟩,
  ⟨3702938,3974931⟩,
  ⟨3702890,3974887⟩,
  ⟨3702841,3974842⟩,
  ⟨3702793,3974797⟩,
  ⟨3702744,3974753⟩
]

theorem screenB531900Block10624_10656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10624 screenB531900Boundary10656 screenB531900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10624 screenB531900Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10656_10688 : List CellEndpoint := [
  ⟨3702695,3974708⟩,
  ⟨3702647,3974663⟩,
  ⟨3702598,3974619⟩,
  ⟨3702550,3974574⟩,
  ⟨3702501,3974529⟩,
  ⟨3702452,3974485⟩,
  ⟨3702404,3974440⟩,
  ⟨3702355,3974395⟩,
  ⟨3702307,3974351⟩,
  ⟨3702258,3974306⟩,
  ⟨3702210,3974261⟩,
  ⟨3702161,3974217⟩,
  ⟨3702112,3974172⟩,
  ⟨3702064,3974128⟩,
  ⟨3702015,3974083⟩,
  ⟨3701967,3974038⟩,
  ⟨3701918,3973994⟩,
  ⟨3701870,3973949⟩,
  ⟨3701821,3973905⟩,
  ⟨3701773,3973860⟩,
  ⟨3701724,3973815⟩,
  ⟨3701676,3973771⟩,
  ⟨3701627,3973726⟩,
  ⟨3701579,3973682⟩,
  ⟨3701530,3973637⟩,
  ⟨3701482,3973592⟩,
  ⟨3701433,3973548⟩,
  ⟨3701385,3973503⟩,
  ⟨3701336,3973459⟩,
  ⟨3701288,3973414⟩,
  ⟨3701239,3973370⟩,
  ⟨3701191,3973325⟩
]

theorem screenB531900Block10656_10688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10656 screenB531900Boundary10688 screenB531900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10656 screenB531900Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10688_10720 : List CellEndpoint := [
  ⟨3701142,3973280⟩,
  ⟨3701094,3973236⟩,
  ⟨3701045,3973191⟩,
  ⟨3700997,3973147⟩,
  ⟨3700948,3973102⟩,
  ⟨3700900,3973058⟩,
  ⟨3700851,3973013⟩,
  ⟨3700803,3972969⟩,
  ⟨3700754,3972924⟩,
  ⟨3700706,3972880⟩,
  ⟨3700657,3972835⟩,
  ⟨3700609,3972791⟩,
  ⟨3700561,3972746⟩,
  ⟨3700512,3972702⟩,
  ⟨3700464,3972657⟩,
  ⟨3700415,3972613⟩,
  ⟨3700367,3972568⟩,
  ⟨3700318,3972524⟩,
  ⟨3700270,3972479⟩,
  ⟨3700222,3972435⟩,
  ⟨3700173,3972390⟩,
  ⟨3700125,3972346⟩,
  ⟨3700076,3972301⟩,
  ⟨3700028,3972257⟩,
  ⟨3699980,3972212⟩,
  ⟨3699931,3972168⟩,
  ⟨3699883,3972123⟩,
  ⟨3699835,3972079⟩,
  ⟨3699786,3972034⟩,
  ⟨3699738,3971990⟩,
  ⟨3699689,3971946⟩,
  ⟨3699641,3971901⟩
]

theorem screenB531900Block10688_10720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10688 screenB531900Boundary10720 screenB531900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10688 screenB531900Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10720_10752 : List CellEndpoint := [
  ⟨3699593,3971857⟩,
  ⟨3699544,3971812⟩,
  ⟨3699496,3971768⟩,
  ⟨3699448,3971723⟩,
  ⟨3699399,3971679⟩,
  ⟨3699351,3971635⟩,
  ⟨3699303,3971590⟩,
  ⟨3699254,3971546⟩,
  ⟨3699206,3971501⟩,
  ⟨3699158,3971457⟩,
  ⟨3699109,3971413⟩,
  ⟨3699061,3971368⟩,
  ⟨3699013,3971324⟩,
  ⟨3698964,3971279⟩,
  ⟨3698916,3971235⟩,
  ⟨3698868,3971191⟩,
  ⟨3698819,3971146⟩,
  ⟨3698771,3971102⟩,
  ⟨3698723,3971057⟩,
  ⟨3698675,3971013⟩,
  ⟨3698626,3970969⟩,
  ⟨3698578,3970924⟩,
  ⟨3698530,3970880⟩,
  ⟨3698481,3970836⟩,
  ⟨3698433,3970791⟩,
  ⟨3698385,3970747⟩,
  ⟨3698337,3970703⟩,
  ⟨3698288,3970658⟩,
  ⟨3698240,3970614⟩,
  ⟨3698192,3970570⟩,
  ⟨3698144,3970525⟩,
  ⟨3698095,3970481⟩
]

theorem screenB531900Block10720_10752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10720 screenB531900Boundary10752 screenB531900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10720 screenB531900Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10752_10784 : List CellEndpoint := [
  ⟨3698047,3970437⟩,
  ⟨3697999,3970392⟩,
  ⟨3697951,3970348⟩,
  ⟨3697902,3970304⟩,
  ⟨3697854,3970259⟩,
  ⟨3697806,3970215⟩,
  ⟨3697758,3970171⟩,
  ⟨3697709,3970127⟩,
  ⟨3697661,3970082⟩,
  ⟨3697613,3970038⟩,
  ⟨3697565,3969994⟩,
  ⟨3697516,3969949⟩,
  ⟨3697468,3969905⟩,
  ⟨3697420,3969861⟩,
  ⟨3697372,3969817⟩,
  ⟨3697324,3969772⟩,
  ⟨3697275,3969728⟩,
  ⟨3697227,3969684⟩,
  ⟨3697179,3969640⟩,
  ⟨3697131,3969595⟩,
  ⟨3697083,3969551⟩,
  ⟨3697034,3969507⟩,
  ⟨3696986,3969463⟩,
  ⟨3696938,3969418⟩,
  ⟨3696890,3969374⟩,
  ⟨3696842,3969330⟩,
  ⟨3696794,3969286⟩,
  ⟨3696745,3969241⟩,
  ⟨3696697,3969197⟩,
  ⟨3696649,3969153⟩,
  ⟨3696601,3969109⟩,
  ⟨3696553,3969065⟩
]

theorem screenB531900Block10752_10784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10752 screenB531900Boundary10784 screenB531900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10752 screenB531900Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10784_10816 : List CellEndpoint := [
  ⟨3696505,3969020⟩,
  ⟨3696457,3968976⟩,
  ⟨3696408,3968932⟩,
  ⟨3696360,3968888⟩,
  ⟨3696312,3968844⟩,
  ⟨3696264,3968800⟩,
  ⟨3696216,3968755⟩,
  ⟨3696168,3968711⟩,
  ⟨3696120,3968667⟩,
  ⟨3696072,3968623⟩,
  ⟨3696024,3968579⟩,
  ⟨3695975,3968534⟩,
  ⟨3695927,3968490⟩,
  ⟨3695879,3968446⟩,
  ⟨3695831,3968402⟩,
  ⟨3695783,3968358⟩,
  ⟨3695735,3968314⟩,
  ⟨3695687,3968270⟩,
  ⟨3695639,3968225⟩,
  ⟨3695591,3968181⟩,
  ⟨3695543,3968137⟩,
  ⟨3695495,3968093⟩,
  ⟨3695447,3968049⟩,
  ⟨3695399,3968005⟩,
  ⟨3695350,3967961⟩,
  ⟨3695302,3967917⟩,
  ⟨3695254,3967873⟩,
  ⟨3695206,3967828⟩,
  ⟨3695158,3967784⟩,
  ⟨3695110,3967740⟩,
  ⟨3695062,3967696⟩,
  ⟨3695014,3967652⟩
]

theorem screenB531900Block10784_10816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10784 screenB531900Boundary10816 screenB531900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10784 screenB531900Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10816_10848 : List CellEndpoint := [
  ⟨3694966,3967608⟩,
  ⟨3694918,3967564⟩,
  ⟨3694870,3967520⟩,
  ⟨3694822,3967476⟩,
  ⟨3694774,3967432⟩,
  ⟨3694726,3967388⟩,
  ⟨3694678,3967344⟩,
  ⟨3694630,3967299⟩,
  ⟨3694582,3967255⟩,
  ⟨3694534,3967211⟩,
  ⟨3694486,3967167⟩,
  ⟨3694438,3967123⟩,
  ⟨3694390,3967079⟩,
  ⟨3694342,3967035⟩,
  ⟨3694294,3966991⟩,
  ⟨3694246,3966947⟩,
  ⟨3694198,3966903⟩,
  ⟨3694150,3966859⟩,
  ⟨3694103,3966815⟩,
  ⟨3694055,3966771⟩,
  ⟨3694007,3966727⟩,
  ⟨3693959,3966683⟩,
  ⟨3693911,3966639⟩,
  ⟨3693863,3966595⟩,
  ⟨3693815,3966551⟩,
  ⟨3693767,3966507⟩,
  ⟨3693719,3966463⟩,
  ⟨3693671,3966419⟩,
  ⟨3693623,3966375⟩,
  ⟨3693575,3966331⟩,
  ⟨3693527,3966287⟩,
  ⟨3693479,3966243⟩
]

theorem screenB531900Block10816_10848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10816 screenB531900Boundary10848 screenB531900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10816 screenB531900Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10848_10880 : List CellEndpoint := [
  ⟨3693432,3966199⟩,
  ⟨3693384,3966155⟩,
  ⟨3693336,3966111⟩,
  ⟨3693288,3966067⟩,
  ⟨3693240,3966023⟩,
  ⟨3693192,3965979⟩,
  ⟨3693144,3965935⟩,
  ⟨3693096,3965892⟩,
  ⟨3693048,3965848⟩,
  ⟨3693001,3965804⟩,
  ⟨3692953,3965760⟩,
  ⟨3692905,3965716⟩,
  ⟨3692857,3965672⟩,
  ⟨3692809,3965628⟩,
  ⟨3692761,3965584⟩,
  ⟨3692713,3965540⟩,
  ⟨3692666,3965496⟩,
  ⟨3692618,3965452⟩,
  ⟨3692570,3965408⟩,
  ⟨3692522,3965365⟩,
  ⟨3692474,3965321⟩,
  ⟨3692426,3965277⟩,
  ⟨3692379,3965233⟩,
  ⟨3692331,3965189⟩,
  ⟨3692283,3965145⟩,
  ⟨3692235,3965101⟩,
  ⟨3692187,3965057⟩,
  ⟨3692139,3965013⟩,
  ⟨3692092,3964970⟩,
  ⟨3692044,3964926⟩,
  ⟨3691996,3964882⟩,
  ⟨3691948,3964838⟩
]

theorem screenB531900Block10848_10880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10848 screenB531900Boundary10880 screenB531900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10848 screenB531900Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10880_10912 : List CellEndpoint := [
  ⟨3691900,3964794⟩,
  ⟨3691853,3964750⟩,
  ⟨3691805,3964706⟩,
  ⟨3691757,3964663⟩,
  ⟨3691709,3964619⟩,
  ⟨3691662,3964575⟩,
  ⟨3691614,3964531⟩,
  ⟨3691566,3964487⟩,
  ⟨3691518,3964443⟩,
  ⟨3691471,3964400⟩,
  ⟨3691423,3964356⟩,
  ⟨3691375,3964312⟩,
  ⟨3691327,3964268⟩,
  ⟨3691280,3964224⟩,
  ⟨3691232,3964181⟩,
  ⟨3691184,3964137⟩,
  ⟨3691136,3964093⟩,
  ⟨3691089,3964049⟩,
  ⟨3691041,3964005⟩,
  ⟨3690993,3963962⟩,
  ⟨3690945,3963918⟩,
  ⟨3690898,3963874⟩,
  ⟨3690850,3963830⟩,
  ⟨3690802,3963787⟩,
  ⟨3690755,3963743⟩,
  ⟨3690707,3963699⟩,
  ⟨3690659,3963655⟩,
  ⟨3690611,3963612⟩,
  ⟨3690564,3963568⟩,
  ⟨3690516,3963524⟩,
  ⟨3690468,3963480⟩,
  ⟨3690421,3963437⟩
]

theorem screenB531900Block10880_10912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10880 screenB531900Boundary10912 screenB531900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10880 screenB531900Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10912_10944 : List CellEndpoint := [
  ⟨3690373,3963393⟩,
  ⟨3690325,3963349⟩,
  ⟨3690278,3963305⟩,
  ⟨3690230,3963262⟩,
  ⟨3690182,3963218⟩,
  ⟨3690135,3963174⟩,
  ⟨3690087,3963130⟩,
  ⟨3690039,3963087⟩,
  ⟨3689992,3963043⟩,
  ⟨3689944,3962999⟩,
  ⟨3689896,3962956⟩,
  ⟨3689849,3962912⟩,
  ⟨3689801,3962868⟩,
  ⟨3689753,3962825⟩,
  ⟨3689706,3962781⟩,
  ⟨3689658,3962737⟩,
  ⟨3689610,3962693⟩,
  ⟨3689563,3962650⟩,
  ⟨3689515,3962606⟩,
  ⟨3689468,3962562⟩,
  ⟨3689420,3962519⟩,
  ⟨3689372,3962475⟩,
  ⟨3689325,3962431⟩,
  ⟨3689277,3962388⟩,
  ⟨3689230,3962344⟩,
  ⟨3689182,3962301⟩,
  ⟨3689134,3962257⟩,
  ⟨3689087,3962213⟩,
  ⟨3689039,3962170⟩,
  ⟨3688992,3962126⟩,
  ⟨3688944,3962082⟩,
  ⟨3688896,3962039⟩
]

theorem screenB531900Block10912_10944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10912 screenB531900Boundary10944 screenB531900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10912 screenB531900Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10944_10976 : List CellEndpoint := [
  ⟨3688849,3961995⟩,
  ⟨3688801,3961951⟩,
  ⟨3688754,3961908⟩,
  ⟨3688706,3961864⟩,
  ⟨3688659,3961821⟩,
  ⟨3688611,3961777⟩,
  ⟨3688564,3961733⟩,
  ⟨3688516,3961690⟩,
  ⟨3688468,3961646⟩,
  ⟨3688421,3961603⟩,
  ⟨3688373,3961559⟩,
  ⟨3688326,3961515⟩,
  ⟨3688278,3961472⟩,
  ⟨3688231,3961428⟩,
  ⟨3688183,3961385⟩,
  ⟨3688136,3961341⟩,
  ⟨3688088,3961298⟩,
  ⟨3688041,3961254⟩,
  ⟨3687993,3961210⟩,
  ⟨3687946,3961167⟩,
  ⟨3687898,3961123⟩,
  ⟨3687851,3961080⟩,
  ⟨3687803,3961036⟩,
  ⟨3687756,3960993⟩,
  ⟨3687708,3960949⟩,
  ⟨3687661,3960906⟩,
  ⟨3687613,3960862⟩,
  ⟨3687566,3960819⟩,
  ⟨3687518,3960775⟩,
  ⟨3687471,3960732⟩,
  ⟨3687424,3960688⟩,
  ⟨3687376,3960644⟩
]

theorem screenB531900Block10944_10976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10944 screenB531900Boundary10976 screenB531900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10944 screenB531900Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10976_11008 : List CellEndpoint := [
  ⟨3687329,3960601⟩,
  ⟨3687281,3960557⟩,
  ⟨3687234,3960514⟩,
  ⟨3687186,3960470⟩,
  ⟨3687139,3960427⟩,
  ⟨3687091,3960383⟩,
  ⟨3687044,3960340⟩,
  ⟨3686996,3960297⟩,
  ⟨3686949,3960253⟩,
  ⟨3686902,3960210⟩,
  ⟨3686854,3960166⟩,
  ⟨3686807,3960123⟩,
  ⟨3686759,3960079⟩,
  ⟨3686712,3960036⟩,
  ⟨3686664,3959992⟩,
  ⟨3686617,3959949⟩,
  ⟨3686570,3959905⟩,
  ⟨3686522,3959862⟩,
  ⟨3686475,3959818⟩,
  ⟨3686427,3959775⟩,
  ⟨3686380,3959732⟩,
  ⟨3686333,3959688⟩,
  ⟨3686285,3959645⟩,
  ⟨3686238,3959601⟩,
  ⟨3686191,3959558⟩,
  ⟨3686143,3959514⟩,
  ⟨3686096,3959471⟩,
  ⟨3686048,3959428⟩,
  ⟨3686001,3959384⟩,
  ⟨3685954,3959341⟩,
  ⟨3685906,3959297⟩,
  ⟨3685859,3959254⟩
]

theorem screenB531900Block10976_11008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10976 screenB531900Boundary11008 screenB531900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10976 screenB531900Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11008_11040 : List CellEndpoint := [
  ⟨3685812,3959211⟩,
  ⟨3685764,3959167⟩,
  ⟨3685717,3959124⟩,
  ⟨3685670,3959080⟩,
  ⟨3685622,3959037⟩,
  ⟨3685575,3958994⟩,
  ⟨3685528,3958950⟩,
  ⟨3685480,3958907⟩,
  ⟨3685433,3958863⟩,
  ⟨3685386,3958820⟩,
  ⟨3685338,3958777⟩,
  ⟨3685291,3958733⟩,
  ⟨3685244,3958690⟩,
  ⟨3685197,3958647⟩,
  ⟨3685149,3958603⟩,
  ⟨3685102,3958560⟩,
  ⟨3685055,3958517⟩,
  ⟨3685007,3958473⟩,
  ⟨3684960,3958430⟩,
  ⟨3684913,3958387⟩,
  ⟨3684866,3958343⟩,
  ⟨3684818,3958300⟩,
  ⟨3684771,3958257⟩,
  ⟨3684724,3958213⟩,
  ⟨3684676,3958170⟩,
  ⟨3684629,3958127⟩,
  ⟨3684582,3958083⟩,
  ⟨3684535,3958040⟩,
  ⟨3684487,3957997⟩,
  ⟨3684440,3957954⟩,
  ⟨3684393,3957910⟩,
  ⟨3684346,3957867⟩
]

theorem screenB531900Block11008_11040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11008 screenB531900Boundary11040 screenB531900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11008 screenB531900Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11040_11072 : List CellEndpoint := [
  ⟨3684298,3957824⟩,
  ⟨3684251,3957780⟩,
  ⟨3684204,3957737⟩,
  ⟨3684157,3957694⟩,
  ⟨3684110,3957651⟩,
  ⟨3684062,3957607⟩,
  ⟨3684015,3957564⟩,
  ⟨3683968,3957521⟩,
  ⟨3683921,3957477⟩,
  ⟨3683873,3957434⟩,
  ⟨3683826,3957391⟩,
  ⟨3683779,3957348⟩,
  ⟨3683732,3957305⟩,
  ⟨3683685,3957261⟩,
  ⟨3683637,3957218⟩,
  ⟨3683590,3957175⟩,
  ⟨3683543,3957132⟩,
  ⟨3683496,3957088⟩,
  ⟨3683449,3957045⟩,
  ⟨3683402,3957002⟩,
  ⟨3683354,3956959⟩,
  ⟨3683307,3956915⟩,
  ⟨3683260,3956872⟩,
  ⟨3683213,3956829⟩,
  ⟨3683166,3956786⟩,
  ⟨3683119,3956743⟩,
  ⟨3683072,3956699⟩,
  ⟨3683024,3956656⟩,
  ⟨3682977,3956613⟩,
  ⟨3682930,3956570⟩,
  ⟨3682883,3956527⟩,
  ⟨3682836,3956484⟩
]

theorem screenB531900Block11040_11072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11040 screenB531900Boundary11072 screenB531900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11040 screenB531900Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11072_11104 : List CellEndpoint := [
  ⟨3682789,3956440⟩,
  ⟨3682742,3956397⟩,
  ⟨3682694,3956354⟩,
  ⟨3682647,3956311⟩,
  ⟨3682600,3956268⟩,
  ⟨3682553,3956225⟩,
  ⟨3682506,3956181⟩,
  ⟨3682459,3956138⟩,
  ⟨3682412,3956095⟩,
  ⟨3682365,3956052⟩,
  ⟨3682318,3956009⟩,
  ⟨3682271,3955966⟩,
  ⟨3682223,3955923⟩,
  ⟨3682176,3955879⟩,
  ⟨3682129,3955836⟩,
  ⟨3682082,3955793⟩,
  ⟨3682035,3955750⟩,
  ⟨3681988,3955707⟩,
  ⟨3681941,3955664⟩,
  ⟨3681894,3955621⟩,
  ⟨3681847,3955578⟩,
  ⟨3681800,3955535⟩,
  ⟨3681753,3955491⟩,
  ⟨3681706,3955448⟩,
  ⟨3681659,3955405⟩,
  ⟨3681612,3955362⟩,
  ⟨3681565,3955319⟩,
  ⟨3681518,3955276⟩,
  ⟨3681471,3955233⟩,
  ⟨3681423,3955190⟩,
  ⟨3681376,3955147⟩,
  ⟨3681329,3955104⟩
]

theorem screenB531900Block11072_11104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11072 screenB531900Boundary11104 screenB531900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11072 screenB531900Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11104_11136 : List CellEndpoint := [
  ⟨3681282,3955061⟩,
  ⟨3681235,3955018⟩,
  ⟨3681188,3954975⟩,
  ⟨3681141,3954931⟩,
  ⟨3681094,3954888⟩,
  ⟨3681047,3954845⟩,
  ⟨3681000,3954802⟩,
  ⟨3680953,3954759⟩,
  ⟨3680906,3954716⟩,
  ⟨3680859,3954673⟩,
  ⟨3680812,3954630⟩,
  ⟨3680765,3954587⟩,
  ⟨3680718,3954544⟩,
  ⟨3680671,3954501⟩,
  ⟨3680624,3954458⟩,
  ⟨3680577,3954415⟩,
  ⟨3680530,3954372⟩,
  ⟨3680484,3954329⟩,
  ⟨3680437,3954286⟩,
  ⟨3680390,3954243⟩,
  ⟨3680343,3954200⟩,
  ⟨3680296,3954157⟩,
  ⟨3680249,3954114⟩,
  ⟨3680202,3954071⟩,
  ⟨3680155,3954028⟩,
  ⟨3680108,3953985⟩,
  ⟨3680061,3953942⟩,
  ⟨3680014,3953899⟩,
  ⟨3679967,3953856⟩,
  ⟨3679920,3953813⟩,
  ⟨3679873,3953770⟩,
  ⟨3679826,3953727⟩
]

theorem screenB531900Block11104_11136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11104 screenB531900Boundary11136 screenB531900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11104 screenB531900Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11136_11168 : List CellEndpoint := [
  ⟨3679779,3953684⟩,
  ⟨3679733,3953641⟩,
  ⟨3679686,3953599⟩,
  ⟨3679639,3953556⟩,
  ⟨3679592,3953513⟩,
  ⟨3679545,3953470⟩,
  ⟨3679498,3953427⟩,
  ⟨3679451,3953384⟩,
  ⟨3679404,3953341⟩,
  ⟨3679357,3953298⟩,
  ⟨3679311,3953255⟩,
  ⟨3679264,3953212⟩,
  ⟨3679217,3953169⟩,
  ⟨3679170,3953126⟩,
  ⟨3679123,3953083⟩,
  ⟨3679076,3953041⟩,
  ⟨3679029,3952998⟩,
  ⟨3678983,3952955⟩,
  ⟨3678936,3952912⟩,
  ⟨3678889,3952869⟩,
  ⟨3678842,3952826⟩,
  ⟨3678795,3952783⟩,
  ⟨3678748,3952740⟩,
  ⟨3678701,3952697⟩,
  ⟨3678655,3952655⟩,
  ⟨3678608,3952612⟩,
  ⟨3678561,3952569⟩,
  ⟨3678514,3952526⟩,
  ⟨3678467,3952483⟩,
  ⟨3678421,3952440⟩,
  ⟨3678374,3952397⟩,
  ⟨3678327,3952355⟩
]

theorem screenB531900Block11136_11168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11136 screenB531900Boundary11168 screenB531900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11136 screenB531900Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11168_11200 : List CellEndpoint := [
  ⟨3678280,3952312⟩,
  ⟨3678233,3952269⟩,
  ⟨3678187,3952226⟩,
  ⟨3678140,3952183⟩,
  ⟨3678093,3952140⟩,
  ⟨3678046,3952098⟩,
  ⟨3677999,3952055⟩,
  ⟨3677953,3952012⟩,
  ⟨3677906,3951969⟩,
  ⟨3677859,3951926⟩,
  ⟨3677812,3951884⟩,
  ⟨3677766,3951841⟩,
  ⟨3677719,3951798⟩,
  ⟨3677672,3951755⟩,
  ⟨3677625,3951712⟩,
  ⟨3677579,3951670⟩,
  ⟨3677532,3951627⟩,
  ⟨3677485,3951584⟩,
  ⟨3677438,3951541⟩,
  ⟨3677392,3951498⟩,
  ⟨3677345,3951456⟩,
  ⟨3677298,3951413⟩,
  ⟨3677251,3951370⟩,
  ⟨3677205,3951327⟩,
  ⟨3677158,3951285⟩,
  ⟨3677111,3951242⟩,
  ⟨3677064,3951199⟩,
  ⟨3677018,3951156⟩,
  ⟨3676971,3951114⟩,
  ⟨3676924,3951071⟩,
  ⟨3676878,3951028⟩,
  ⟨3676831,3950985⟩
]

theorem screenB531900Block11168_11200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11168 screenB531900Boundary11200 screenB531900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11168 screenB531900Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11200_11232 : List CellEndpoint := [
  ⟨3676784,3950943⟩,
  ⟨3676738,3950900⟩,
  ⟨3676691,3950857⟩,
  ⟨3676644,3950814⟩,
  ⟨3676598,3950772⟩,
  ⟨3676551,3950729⟩,
  ⟨3676504,3950686⟩,
  ⟨3676458,3950644⟩,
  ⟨3676411,3950601⟩,
  ⟨3676364,3950558⟩,
  ⟨3676318,3950515⟩,
  ⟨3676271,3950473⟩,
  ⟨3676224,3950430⟩,
  ⟨3676178,3950387⟩,
  ⟨3676131,3950345⟩,
  ⟨3676084,3950302⟩,
  ⟨3676038,3950259⟩,
  ⟨3675991,3950217⟩,
  ⟨3675944,3950174⟩,
  ⟨3675898,3950131⟩,
  ⟨3675851,3950089⟩,
  ⟨3675804,3950046⟩,
  ⟨3675758,3950003⟩,
  ⟨3675711,3949961⟩,
  ⟨3675665,3949918⟩,
  ⟨3675618,3949875⟩,
  ⟨3675571,3949833⟩,
  ⟨3675525,3949790⟩,
  ⟨3675478,3949747⟩,
  ⟨3675432,3949705⟩,
  ⟨3675385,3949662⟩,
  ⟨3675338,3949620⟩
]

theorem screenB531900Block11200_11232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11200 screenB531900Boundary11232 screenB531900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11200 screenB531900Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows11232_11264 : List CellEndpoint := [
  ⟨3675292,3949577⟩,
  ⟨3675245,3949534⟩,
  ⟨3675199,3949492⟩,
  ⟨3675152,3949449⟩,
  ⟨3675105,3949406⟩,
  ⟨3675059,3949364⟩,
  ⟨3675012,3949321⟩,
  ⟨3674966,3949279⟩,
  ⟨3674919,3949236⟩,
  ⟨3674873,3949193⟩,
  ⟨3674826,3949151⟩,
  ⟨3674779,3949108⟩,
  ⟨3674733,3949066⟩,
  ⟨3674686,3949023⟩,
  ⟨3674640,3948981⟩,
  ⟨3674593,3948938⟩,
  ⟨3674547,3948895⟩,
  ⟨3674500,3948853⟩,
  ⟨3674454,3948810⟩,
  ⟨3674407,3948768⟩,
  ⟨3674361,3948725⟩,
  ⟨3674314,3948683⟩,
  ⟨3674267,3948640⟩,
  ⟨3674221,3948597⟩,
  ⟨3674174,3948555⟩,
  ⟨3674128,3948512⟩,
  ⟨3674081,3948470⟩,
  ⟨3674035,3948427⟩,
  ⟨3673988,3948385⟩,
  ⟨3673942,3948342⟩,
  ⟨3673895,3948300⟩,
  ⟨3673849,3948257⟩
]

theorem screenB531900Block11232_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11232 screenB531900Boundary11264 screenB531900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 11232 screenB531900Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10240_10304 : List CellEndpoint := screenB531900Rows10240_10272++screenB531900Rows10272_10304
theorem screenB531900Block10240_10304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary10304 screenB531900Rows10240_10304 :=
  screenB531900Block10240_10272.append screenB531900Block10272_10304

def screenB531900Rows10304_10368 : List CellEndpoint := screenB531900Rows10304_10336++screenB531900Rows10336_10368
theorem screenB531900Block10304_10368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10304 screenB531900Boundary10368 screenB531900Rows10304_10368 :=
  screenB531900Block10304_10336.append screenB531900Block10336_10368

def screenB531900Rows10240_10368 : List CellEndpoint := screenB531900Rows10240_10304++screenB531900Rows10304_10368
theorem screenB531900Block10240_10368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary10368 screenB531900Rows10240_10368 :=
  screenB531900Block10240_10304.append screenB531900Block10304_10368

def screenB531900Rows10368_10432 : List CellEndpoint := screenB531900Rows10368_10400++screenB531900Rows10400_10432
theorem screenB531900Block10368_10432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10368 screenB531900Boundary10432 screenB531900Rows10368_10432 :=
  screenB531900Block10368_10400.append screenB531900Block10400_10432

def screenB531900Rows10432_10496 : List CellEndpoint := screenB531900Rows10432_10464++screenB531900Rows10464_10496
theorem screenB531900Block10432_10496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10432 screenB531900Boundary10496 screenB531900Rows10432_10496 :=
  screenB531900Block10432_10464.append screenB531900Block10464_10496

def screenB531900Rows10368_10496 : List CellEndpoint := screenB531900Rows10368_10432++screenB531900Rows10432_10496
theorem screenB531900Block10368_10496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10368 screenB531900Boundary10496 screenB531900Rows10368_10496 :=
  screenB531900Block10368_10432.append screenB531900Block10432_10496

def screenB531900Rows10240_10496 : List CellEndpoint := screenB531900Rows10240_10368++screenB531900Rows10368_10496
theorem screenB531900Block10240_10496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary10496 screenB531900Rows10240_10496 :=
  screenB531900Block10240_10368.append screenB531900Block10368_10496

def screenB531900Rows10496_10560 : List CellEndpoint := screenB531900Rows10496_10528++screenB531900Rows10528_10560
theorem screenB531900Block10496_10560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10496 screenB531900Boundary10560 screenB531900Rows10496_10560 :=
  screenB531900Block10496_10528.append screenB531900Block10528_10560

def screenB531900Rows10560_10624 : List CellEndpoint := screenB531900Rows10560_10592++screenB531900Rows10592_10624
theorem screenB531900Block10560_10624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10560 screenB531900Boundary10624 screenB531900Rows10560_10624 :=
  screenB531900Block10560_10592.append screenB531900Block10592_10624

def screenB531900Rows10496_10624 : List CellEndpoint := screenB531900Rows10496_10560++screenB531900Rows10560_10624
theorem screenB531900Block10496_10624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10496 screenB531900Boundary10624 screenB531900Rows10496_10624 :=
  screenB531900Block10496_10560.append screenB531900Block10560_10624

def screenB531900Rows10624_10688 : List CellEndpoint := screenB531900Rows10624_10656++screenB531900Rows10656_10688
theorem screenB531900Block10624_10688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10624 screenB531900Boundary10688 screenB531900Rows10624_10688 :=
  screenB531900Block10624_10656.append screenB531900Block10656_10688

def screenB531900Rows10688_10752 : List CellEndpoint := screenB531900Rows10688_10720++screenB531900Rows10720_10752
theorem screenB531900Block10688_10752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10688 screenB531900Boundary10752 screenB531900Rows10688_10752 :=
  screenB531900Block10688_10720.append screenB531900Block10720_10752

def screenB531900Rows10624_10752 : List CellEndpoint := screenB531900Rows10624_10688++screenB531900Rows10688_10752
theorem screenB531900Block10624_10752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10624 screenB531900Boundary10752 screenB531900Rows10624_10752 :=
  screenB531900Block10624_10688.append screenB531900Block10688_10752

def screenB531900Rows10496_10752 : List CellEndpoint := screenB531900Rows10496_10624++screenB531900Rows10624_10752
theorem screenB531900Block10496_10752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10496 screenB531900Boundary10752 screenB531900Rows10496_10752 :=
  screenB531900Block10496_10624.append screenB531900Block10624_10752

def screenB531900Rows10240_10752 : List CellEndpoint := screenB531900Rows10240_10496++screenB531900Rows10496_10752
theorem screenB531900Block10240_10752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary10752 screenB531900Rows10240_10752 :=
  screenB531900Block10240_10496.append screenB531900Block10496_10752

def screenB531900Rows10752_10816 : List CellEndpoint := screenB531900Rows10752_10784++screenB531900Rows10784_10816
theorem screenB531900Block10752_10816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10752 screenB531900Boundary10816 screenB531900Rows10752_10816 :=
  screenB531900Block10752_10784.append screenB531900Block10784_10816

def screenB531900Rows10816_10880 : List CellEndpoint := screenB531900Rows10816_10848++screenB531900Rows10848_10880
theorem screenB531900Block10816_10880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10816 screenB531900Boundary10880 screenB531900Rows10816_10880 :=
  screenB531900Block10816_10848.append screenB531900Block10848_10880

def screenB531900Rows10752_10880 : List CellEndpoint := screenB531900Rows10752_10816++screenB531900Rows10816_10880
theorem screenB531900Block10752_10880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10752 screenB531900Boundary10880 screenB531900Rows10752_10880 :=
  screenB531900Block10752_10816.append screenB531900Block10816_10880

def screenB531900Rows10880_10944 : List CellEndpoint := screenB531900Rows10880_10912++screenB531900Rows10912_10944
theorem screenB531900Block10880_10944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10880 screenB531900Boundary10944 screenB531900Rows10880_10944 :=
  screenB531900Block10880_10912.append screenB531900Block10912_10944

def screenB531900Rows10944_11008 : List CellEndpoint := screenB531900Rows10944_10976++screenB531900Rows10976_11008
theorem screenB531900Block10944_11008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10944 screenB531900Boundary11008 screenB531900Rows10944_11008 :=
  screenB531900Block10944_10976.append screenB531900Block10976_11008

def screenB531900Rows10880_11008 : List CellEndpoint := screenB531900Rows10880_10944++screenB531900Rows10944_11008
theorem screenB531900Block10880_11008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10880 screenB531900Boundary11008 screenB531900Rows10880_11008 :=
  screenB531900Block10880_10944.append screenB531900Block10944_11008

def screenB531900Rows10752_11008 : List CellEndpoint := screenB531900Rows10752_10880++screenB531900Rows10880_11008
theorem screenB531900Block10752_11008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10752 screenB531900Boundary11008 screenB531900Rows10752_11008 :=
  screenB531900Block10752_10880.append screenB531900Block10880_11008

def screenB531900Rows11008_11072 : List CellEndpoint := screenB531900Rows11008_11040++screenB531900Rows11040_11072
theorem screenB531900Block11008_11072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11008 screenB531900Boundary11072 screenB531900Rows11008_11072 :=
  screenB531900Block11008_11040.append screenB531900Block11040_11072

def screenB531900Rows11072_11136 : List CellEndpoint := screenB531900Rows11072_11104++screenB531900Rows11104_11136
theorem screenB531900Block11072_11136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11072 screenB531900Boundary11136 screenB531900Rows11072_11136 :=
  screenB531900Block11072_11104.append screenB531900Block11104_11136

def screenB531900Rows11008_11136 : List CellEndpoint := screenB531900Rows11008_11072++screenB531900Rows11072_11136
theorem screenB531900Block11008_11136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11008 screenB531900Boundary11136 screenB531900Rows11008_11136 :=
  screenB531900Block11008_11072.append screenB531900Block11072_11136

def screenB531900Rows11136_11200 : List CellEndpoint := screenB531900Rows11136_11168++screenB531900Rows11168_11200
theorem screenB531900Block11136_11200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11136 screenB531900Boundary11200 screenB531900Rows11136_11200 :=
  screenB531900Block11136_11168.append screenB531900Block11168_11200

def screenB531900Rows11200_11264 : List CellEndpoint := screenB531900Rows11200_11232++screenB531900Rows11232_11264
theorem screenB531900Block11200_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11200 screenB531900Boundary11264 screenB531900Rows11200_11264 :=
  screenB531900Block11200_11232.append screenB531900Block11232_11264

def screenB531900Rows11136_11264 : List CellEndpoint := screenB531900Rows11136_11200++screenB531900Rows11200_11264
theorem screenB531900Block11136_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11136 screenB531900Boundary11264 screenB531900Rows11136_11264 :=
  screenB531900Block11136_11200.append screenB531900Block11200_11264

def screenB531900Rows11008_11264 : List CellEndpoint := screenB531900Rows11008_11136++screenB531900Rows11136_11264
theorem screenB531900Block11008_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary11008 screenB531900Boundary11264 screenB531900Rows11008_11264 :=
  screenB531900Block11008_11136.append screenB531900Block11136_11264

def screenB531900Rows10752_11264 : List CellEndpoint := screenB531900Rows10752_11008++screenB531900Rows11008_11264
theorem screenB531900Block10752_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10752 screenB531900Boundary11264 screenB531900Rows10752_11264 :=
  screenB531900Block10752_11008.append screenB531900Block11008_11264

def screenB531900Rows10240_11264 : List CellEndpoint := screenB531900Rows10240_10752++screenB531900Rows10752_11264
theorem screenB531900Block10240_11264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary11264 screenB531900Rows10240_11264 :=
  screenB531900Block10240_10752.append screenB531900Block10752_11264

end V8.RealModel.ScreenGrid
