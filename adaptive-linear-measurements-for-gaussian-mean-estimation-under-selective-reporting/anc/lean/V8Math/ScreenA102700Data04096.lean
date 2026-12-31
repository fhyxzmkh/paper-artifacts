import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows04096_04128 : List CellEndpoint := [
  ⟨3747118,4014422⟩,
  ⟨3746995,4014307⟩,
  ⟨3746873,4014192⟩,
  ⟨3746750,4014077⟩,
  ⟨3746628,4013962⟩,
  ⟨3746505,4013847⟩,
  ⟨3746383,4013732⟩,
  ⟨3746261,4013617⟩,
  ⟨3746138,4013502⟩,
  ⟨3746016,4013387⟩,
  ⟨3745894,4013272⟩,
  ⟨3745772,4013157⟩,
  ⟨3745649,4013042⟩,
  ⟨3745527,4012927⟩,
  ⟨3745405,4012812⟩,
  ⟨3745283,4012698⟩,
  ⟨3745161,4012583⟩,
  ⟨3745039,4012468⟩,
  ⟨3744916,4012353⟩,
  ⟨3744794,4012239⟩,
  ⟨3744672,4012124⟩,
  ⟨3744550,4012009⟩,
  ⟨3744428,4011895⟩,
  ⟨3744307,4011780⟩,
  ⟨3744185,4011665⟩,
  ⟨3744063,4011551⟩,
  ⟨3743941,4011436⟩,
  ⟨3743819,4011322⟩,
  ⟨3743697,4011207⟩,
  ⟨3743575,4011093⟩,
  ⟨3743454,4010978⟩,
  ⟨3743332,4010864⟩
]

theorem screenA102700Block04096_04128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04096 screenA102700Boundary04128 screenA102700Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4096 screenA102700Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04128_04160 : List CellEndpoint := [
  ⟨3743210,4010750⟩,
  ⟨3743089,4010635⟩,
  ⟨3742967,4010521⟩,
  ⟨3742845,4010407⟩,
  ⟨3742724,4010292⟩,
  ⟨3742602,4010178⟩,
  ⟨3742481,4010064⟩,
  ⟨3742359,4009949⟩,
  ⟨3742237,4009835⟩,
  ⟨3742116,4009721⟩,
  ⟨3741995,4009607⟩,
  ⟨3741873,4009493⟩,
  ⟨3741752,4009379⟩,
  ⟨3741630,4009265⟩,
  ⟨3741509,4009151⟩,
  ⟨3741388,4009037⟩,
  ⟨3741266,4008923⟩,
  ⟨3741145,4008809⟩,
  ⟨3741024,4008695⟩,
  ⟨3740903,4008581⟩,
  ⟨3740781,4008467⟩,
  ⟨3740660,4008353⟩,
  ⟨3740539,4008239⟩,
  ⟨3740418,4008125⟩,
  ⟨3740297,4008012⟩,
  ⟨3740176,4007898⟩,
  ⟨3740055,4007784⟩,
  ⟨3739934,4007670⟩,
  ⟨3739813,4007557⟩,
  ⟨3739692,4007443⟩,
  ⟨3739571,4007329⟩,
  ⟨3739450,4007216⟩
]

theorem screenA102700Block04128_04160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04128 screenA102700Boundary04160 screenA102700Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4128 screenA102700Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04160_04192 : List CellEndpoint := [
  ⟨3739329,4007102⟩,
  ⟨3739208,4006988⟩,
  ⟨3739087,4006875⟩,
  ⟨3738967,4006761⟩,
  ⟨3738846,4006648⟩,
  ⟨3738725,4006534⟩,
  ⟨3738604,4006421⟩,
  ⟨3738484,4006307⟩,
  ⟨3738363,4006194⟩,
  ⟨3738242,4006081⟩,
  ⟨3738122,4005967⟩,
  ⟨3738001,4005854⟩,
  ⟨3737880,4005741⟩,
  ⟨3737760,4005627⟩,
  ⟨3737639,4005514⟩,
  ⟨3737519,4005401⟩,
  ⟨3737398,4005288⟩,
  ⟨3737278,4005174⟩,
  ⟨3737158,4005061⟩,
  ⟨3737037,4004948⟩,
  ⟨3736917,4004835⟩,
  ⟨3736796,4004722⟩,
  ⟨3736676,4004609⟩,
  ⟨3736556,4004496⟩,
  ⟨3736435,4004383⟩,
  ⟨3736315,4004270⟩,
  ⟨3736195,4004157⟩,
  ⟨3736075,4004044⟩,
  ⟨3735955,4003931⟩,
  ⟨3735834,4003818⟩,
  ⟨3735714,4003705⟩,
  ⟨3735594,4003592⟩
]

theorem screenA102700Block04160_04192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04160 screenA102700Boundary04192 screenA102700Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4160 screenA102700Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04192_04224 : List CellEndpoint := [
  ⟨3735474,4003479⟩,
  ⟨3735354,4003367⟩,
  ⟨3735234,4003254⟩,
  ⟨3735114,4003141⟩,
  ⟨3734994,4003028⟩,
  ⟨3734874,4002916⟩,
  ⟨3734754,4002803⟩,
  ⟨3734634,4002690⟩,
  ⟨3734514,4002578⟩,
  ⟨3734395,4002465⟩,
  ⟨3734275,4002352⟩,
  ⟨3734155,4002240⟩,
  ⟨3734035,4002127⟩,
  ⟨3733915,4002015⟩,
  ⟨3733796,4001902⟩,
  ⟨3733676,4001790⟩,
  ⟨3733556,4001677⟩,
  ⟨3733437,4001565⟩,
  ⟨3733317,4001453⟩,
  ⟨3733197,4001340⟩,
  ⟨3733078,4001228⟩,
  ⟨3732958,4001116⟩,
  ⟨3732839,4001003⟩,
  ⟨3732719,4000891⟩,
  ⟨3732600,4000779⟩,
  ⟨3732480,4000666⟩,
  ⟨3732361,4000554⟩,
  ⟨3732242,4000442⟩,
  ⟨3732122,4000330⟩,
  ⟨3732003,4000218⟩,
  ⟨3731883,4000106⟩,
  ⟨3731764,3999994⟩
]

theorem screenA102700Block04192_04224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04192 screenA102700Boundary04224 screenA102700Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4192 screenA102700Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04224_04256 : List CellEndpoint := [
  ⟨3731645,3999882⟩,
  ⟨3731526,3999769⟩,
  ⟨3731406,3999657⟩,
  ⟨3731287,3999545⟩,
  ⟨3731168,3999433⟩,
  ⟨3731049,3999322⟩,
  ⟨3730930,3999210⟩,
  ⟨3730811,3999098⟩,
  ⟨3730692,3998986⟩,
  ⟨3730573,3998874⟩,
  ⟨3730453,3998762⟩,
  ⟨3730334,3998650⟩,
  ⟨3730215,3998539⟩,
  ⟨3730097,3998427⟩,
  ⟨3729978,3998315⟩,
  ⟨3729859,3998203⟩,
  ⟨3729740,3998092⟩,
  ⟨3729621,3997980⟩,
  ⟨3729502,3997868⟩,
  ⟨3729383,3997757⟩,
  ⟨3729265,3997645⟩,
  ⟨3729146,3997534⟩,
  ⟨3729027,3997422⟩,
  ⟨3728908,3997311⟩,
  ⟨3728790,3997199⟩,
  ⟨3728671,3997088⟩,
  ⟨3728552,3996976⟩,
  ⟨3728434,3996865⟩,
  ⟨3728315,3996753⟩,
  ⟨3728197,3996642⟩,
  ⟨3728078,3996531⟩,
  ⟨3727960,3996419⟩
]

theorem screenA102700Block04224_04256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04224 screenA102700Boundary04256 screenA102700Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4224 screenA102700Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04256_04288 : List CellEndpoint := [
  ⟨3727841,3996308⟩,
  ⟨3727723,3996197⟩,
  ⟨3727604,3996085⟩,
  ⟨3727486,3995974⟩,
  ⟨3727367,3995863⟩,
  ⟨3727249,3995752⟩,
  ⟨3727131,3995640⟩,
  ⟨3727012,3995529⟩,
  ⟨3726894,3995418⟩,
  ⟨3726776,3995307⟩,
  ⟨3726657,3995196⟩,
  ⟨3726539,3995085⟩,
  ⟨3726421,3994974⟩,
  ⟨3726303,3994863⟩,
  ⟨3726185,3994752⟩,
  ⟨3726067,3994641⟩,
  ⟨3725948,3994530⟩,
  ⟨3725830,3994419⟩,
  ⟨3725712,3994308⟩,
  ⟨3725594,3994197⟩,
  ⟨3725476,3994086⟩,
  ⟨3725358,3993976⟩,
  ⟨3725240,3993865⟩,
  ⟨3725122,3993754⟩,
  ⟨3725005,3993643⟩,
  ⟨3724887,3993533⟩,
  ⟨3724769,3993422⟩,
  ⟨3724651,3993311⟩,
  ⟨3724533,3993201⟩,
  ⟨3724415,3993090⟩,
  ⟨3724298,3992979⟩,
  ⟨3724180,3992869⟩
]

theorem screenA102700Block04256_04288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04256 screenA102700Boundary04288 screenA102700Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4256 screenA102700Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04288_04320 : List CellEndpoint := [
  ⟨3724062,3992758⟩,
  ⟨3723944,3992648⟩,
  ⟨3723827,3992537⟩,
  ⟨3723709,3992427⟩,
  ⟨3723592,3992316⟩,
  ⟨3723474,3992206⟩,
  ⟨3723356,3992095⟩,
  ⟨3723239,3991985⟩,
  ⟨3723121,3991874⟩,
  ⟨3723004,3991764⟩,
  ⟨3722886,3991654⟩,
  ⟨3722769,3991543⟩,
  ⟨3722651,3991433⟩,
  ⟨3722534,3991323⟩,
  ⟨3722417,3991213⟩,
  ⟨3722299,3991102⟩,
  ⟨3722182,3990992⟩,
  ⟨3722065,3990882⟩,
  ⟨3721947,3990772⟩,
  ⟨3721830,3990662⟩,
  ⟨3721713,3990552⟩,
  ⟨3721596,3990441⟩,
  ⟨3721478,3990331⟩,
  ⟨3721361,3990221⟩,
  ⟨3721244,3990111⟩,
  ⟨3721127,3990001⟩,
  ⟨3721010,3989891⟩,
  ⟨3720893,3989781⟩,
  ⟨3720776,3989671⟩,
  ⟨3720659,3989562⟩,
  ⟨3720542,3989452⟩,
  ⟨3720425,3989342⟩
]

theorem screenA102700Block04288_04320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04288 screenA102700Boundary04320 screenA102700Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4288 screenA102700Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04320_04352 : List CellEndpoint := [
  ⟨3720308,3989232⟩,
  ⟨3720191,3989122⟩,
  ⟨3720074,3989012⟩,
  ⟨3719957,3988903⟩,
  ⟨3719840,3988793⟩,
  ⟨3719723,3988683⟩,
  ⟨3719607,3988573⟩,
  ⟨3719490,3988464⟩,
  ⟨3719373,3988354⟩,
  ⟨3719256,3988244⟩,
  ⟨3719140,3988135⟩,
  ⟨3719023,3988025⟩,
  ⟨3718906,3987916⟩,
  ⟨3718790,3987806⟩,
  ⟨3718673,3987697⟩,
  ⟨3718556,3987587⟩,
  ⟨3718440,3987478⟩,
  ⟨3718323,3987368⟩,
  ⟨3718207,3987259⟩,
  ⟨3718090,3987149⟩,
  ⟨3717974,3987040⟩,
  ⟨3717857,3986931⟩,
  ⟨3717741,3986821⟩,
  ⟨3717625,3986712⟩,
  ⟨3717508,3986603⟩,
  ⟨3717392,3986493⟩,
  ⟨3717275,3986384⟩,
  ⟨3717159,3986275⟩,
  ⟨3717043,3986166⟩,
  ⟨3716927,3986056⟩,
  ⟨3716810,3985947⟩,
  ⟨3716694,3985838⟩
]

theorem screenA102700Block04320_04352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04320 screenA102700Boundary04352 screenA102700Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4320 screenA102700Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04352_04384 : List CellEndpoint := [
  ⟨3716578,3985729⟩,
  ⟨3716462,3985620⟩,
  ⟨3716346,3985511⟩,
  ⟨3716229,3985402⟩,
  ⟨3716113,3985293⟩,
  ⟨3715997,3985184⟩,
  ⟨3715881,3985075⟩,
  ⟨3715765,3984966⟩,
  ⟨3715649,3984857⟩,
  ⟨3715533,3984748⟩,
  ⟨3715417,3984639⟩,
  ⟨3715301,3984530⟩,
  ⟨3715185,3984421⟩,
  ⟨3715069,3984312⟩,
  ⟨3714954,3984204⟩,
  ⟨3714838,3984095⟩,
  ⟨3714722,3983986⟩,
  ⟨3714606,3983877⟩,
  ⟨3714490,3983769⟩,
  ⟨3714375,3983660⟩,
  ⟨3714259,3983551⟩,
  ⟨3714143,3983443⟩,
  ⟨3714027,3983334⟩,
  ⟨3713912,3983225⟩,
  ⟨3713796,3983117⟩,
  ⟨3713681,3983008⟩,
  ⟨3713565,3982900⟩,
  ⟨3713449,3982791⟩,
  ⟨3713334,3982683⟩,
  ⟨3713218,3982574⟩,
  ⟨3713103,3982466⟩,
  ⟨3712987,3982357⟩
]

theorem screenA102700Block04352_04384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04352 screenA102700Boundary04384 screenA102700Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4352 screenA102700Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04384_04416 : List CellEndpoint := [
  ⟨3712872,3982249⟩,
  ⟨3712756,3982141⟩,
  ⟨3712641,3982032⟩,
  ⟨3712526,3981924⟩,
  ⟨3712410,3981816⟩,
  ⟨3712295,3981707⟩,
  ⟨3712180,3981599⟩,
  ⟨3712064,3981491⟩,
  ⟨3711949,3981383⟩,
  ⟨3711834,3981274⟩,
  ⟨3711719,3981166⟩,
  ⟨3711603,3981058⟩,
  ⟨3711488,3980950⟩,
  ⟨3711373,3980842⟩,
  ⟨3711258,3980734⟩,
  ⟨3711143,3980626⟩,
  ⟨3711028,3980517⟩,
  ⟨3710913,3980409⟩,
  ⟨3710798,3980301⟩,
  ⟨3710683,3980193⟩,
  ⟨3710568,3980085⟩,
  ⟨3710453,3979978⟩,
  ⟨3710338,3979870⟩,
  ⟨3710223,3979762⟩,
  ⟨3710108,3979654⟩,
  ⟨3709993,3979546⟩,
  ⟨3709878,3979438⟩,
  ⟨3709763,3979330⟩,
  ⟨3709648,3979223⟩,
  ⟨3709534,3979115⟩,
  ⟨3709419,3979007⟩,
  ⟨3709304,3978899⟩
]

theorem screenA102700Block04384_04416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04384 screenA102700Boundary04416 screenA102700Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4384 screenA102700Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04416_04448 : List CellEndpoint := [
  ⟨3709189,3978792⟩,
  ⟨3709075,3978684⟩,
  ⟨3708960,3978576⟩,
  ⟨3708845,3978469⟩,
  ⟨3708731,3978361⟩,
  ⟨3708616,3978253⟩,
  ⟨3708502,3978146⟩,
  ⟨3708387,3978038⟩,
  ⟨3708272,3977931⟩,
  ⟨3708158,3977823⟩,
  ⟨3708043,3977716⟩,
  ⟨3707929,3977608⟩,
  ⟨3707815,3977501⟩,
  ⟨3707700,3977393⟩,
  ⟨3707586,3977286⟩,
  ⟨3707471,3977179⟩,
  ⟨3707357,3977071⟩,
  ⟨3707243,3976964⟩,
  ⟨3707128,3976857⟩,
  ⟨3707014,3976749⟩,
  ⟨3706900,3976642⟩,
  ⟨3706785,3976535⟩,
  ⟨3706671,3976428⟩,
  ⟨3706557,3976320⟩,
  ⟨3706443,3976213⟩,
  ⟨3706329,3976106⟩,
  ⟨3706215,3975999⟩,
  ⟨3706100,3975892⟩,
  ⟨3705986,3975785⟩,
  ⟨3705872,3975678⟩,
  ⟨3705758,3975570⟩,
  ⟨3705644,3975463⟩
]

theorem screenA102700Block04416_04448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04416 screenA102700Boundary04448 screenA102700Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4416 screenA102700Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04448_04480 : List CellEndpoint := [
  ⟨3705530,3975356⟩,
  ⟨3705416,3975249⟩,
  ⟨3705302,3975142⟩,
  ⟨3705188,3975035⟩,
  ⟨3705074,3974929⟩,
  ⟨3704961,3974822⟩,
  ⟨3704847,3974715⟩,
  ⟨3704733,3974608⟩,
  ⟨3704619,3974501⟩,
  ⟨3704505,3974394⟩,
  ⟨3704391,3974287⟩,
  ⟨3704278,3974181⟩,
  ⟨3704164,3974074⟩,
  ⟨3704050,3973967⟩,
  ⟨3703937,3973860⟩,
  ⟨3703823,3973754⟩,
  ⟨3703709,3973647⟩,
  ⟨3703596,3973540⟩,
  ⟨3703482,3973434⟩,
  ⟨3703369,3973327⟩,
  ⟨3703255,3973221⟩,
  ⟨3703141,3973114⟩,
  ⟨3703028,3973008⟩,
  ⟨3702914,3972901⟩,
  ⟨3702801,3972794⟩,
  ⟨3702688,3972688⟩,
  ⟨3702574,3972582⟩,
  ⟨3702461,3972475⟩,
  ⟨3702347,3972369⟩,
  ⟨3702234,3972262⟩,
  ⟨3702121,3972156⟩,
  ⟨3702007,3972050⟩
]

theorem screenA102700Block04448_04480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04448 screenA102700Boundary04480 screenA102700Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4448 screenA102700Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04480_04512 : List CellEndpoint := [
  ⟨3701894,3971943⟩,
  ⟨3701781,3971837⟩,
  ⟨3701668,3971731⟩,
  ⟨3701554,3971624⟩,
  ⟨3701441,3971518⟩,
  ⟨3701328,3971412⟩,
  ⟨3701215,3971306⟩,
  ⟨3701102,3971200⟩,
  ⟨3700989,3971093⟩,
  ⟨3700875,3970987⟩,
  ⟨3700762,3970881⟩,
  ⟨3700649,3970775⟩,
  ⟨3700536,3970669⟩,
  ⟨3700423,3970563⟩,
  ⟨3700310,3970457⟩,
  ⟨3700197,3970351⟩,
  ⟨3700084,3970245⟩,
  ⟨3699972,3970139⟩,
  ⟨3699859,3970033⟩,
  ⟨3699746,3969927⟩,
  ⟨3699633,3969821⟩,
  ⟨3699520,3969715⟩,
  ⟨3699407,3969609⟩,
  ⟨3699295,3969503⟩,
  ⟨3699182,3969398⟩,
  ⟨3699069,3969292⟩,
  ⟨3698956,3969186⟩,
  ⟨3698844,3969080⟩,
  ⟨3698731,3968975⟩,
  ⟨3698618,3968869⟩,
  ⟨3698506,3968763⟩,
  ⟨3698393,3968657⟩
]

theorem screenA102700Block04480_04512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04480 screenA102700Boundary04512 screenA102700Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4480 screenA102700Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04512_04544 : List CellEndpoint := [
  ⟨3698280,3968552⟩,
  ⟨3698168,3968446⟩,
  ⟨3698055,3968340⟩,
  ⟨3697943,3968235⟩,
  ⟨3697830,3968129⟩,
  ⟨3697718,3968024⟩,
  ⟨3697605,3967918⟩,
  ⟨3697493,3967813⟩,
  ⟨3697381,3967707⟩,
  ⟨3697268,3967602⟩,
  ⟨3697156,3967496⟩,
  ⟨3697043,3967391⟩,
  ⟨3696931,3967285⟩,
  ⟨3696819,3967180⟩,
  ⟨3696707,3967075⟩,
  ⟨3696594,3966969⟩,
  ⟨3696482,3966864⟩,
  ⟨3696370,3966759⟩,
  ⟨3696258,3966653⟩,
  ⟨3696145,3966548⟩,
  ⟨3696033,3966443⟩,
  ⟨3695921,3966338⟩,
  ⟨3695809,3966233⟩,
  ⟨3695697,3966127⟩,
  ⟨3695585,3966022⟩,
  ⟨3695473,3965917⟩,
  ⟨3695361,3965812⟩,
  ⟨3695249,3965707⟩,
  ⟨3695137,3965602⟩,
  ⟨3695025,3965497⟩,
  ⟨3694913,3965392⟩,
  ⟨3694801,3965287⟩
]

theorem screenA102700Block04512_04544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04512 screenA102700Boundary04544 screenA102700Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4512 screenA102700Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04544_04576 : List CellEndpoint := [
  ⟨3694689,3965182⟩,
  ⟨3694577,3965077⟩,
  ⟨3694465,3964972⟩,
  ⟨3694354,3964867⟩,
  ⟨3694242,3964762⟩,
  ⟨3694130,3964657⟩,
  ⟨3694018,3964552⟩,
  ⟨3693907,3964447⟩,
  ⟨3693795,3964342⟩,
  ⟨3693683,3964238⟩,
  ⟨3693571,3964133⟩,
  ⟨3693460,3964028⟩,
  ⟨3693348,3963923⟩,
  ⟨3693237,3963819⟩,
  ⟨3693125,3963714⟩,
  ⟨3693013,3963609⟩,
  ⟨3692902,3963505⟩,
  ⟨3692790,3963400⟩,
  ⟨3692679,3963295⟩,
  ⟨3692567,3963191⟩,
  ⟨3692456,3963086⟩,
  ⟨3692344,3962981⟩,
  ⟨3692233,3962877⟩,
  ⟨3692122,3962772⟩,
  ⟨3692010,3962668⟩,
  ⟨3691899,3962563⟩,
  ⟨3691788,3962459⟩,
  ⟨3691676,3962355⟩,
  ⟨3691565,3962250⟩,
  ⟨3691454,3962146⟩,
  ⟨3691342,3962041⟩,
  ⟨3691231,3961937⟩
]

theorem screenA102700Block04544_04576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04544 screenA102700Boundary04576 screenA102700Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4544 screenA102700Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04576_04608 : List CellEndpoint := [
  ⟨3691120,3961833⟩,
  ⟨3691009,3961728⟩,
  ⟨3690898,3961624⟩,
  ⟨3690787,3961520⟩,
  ⟨3690675,3961415⟩,
  ⟨3690564,3961311⟩,
  ⟨3690453,3961207⟩,
  ⟨3690342,3961103⟩,
  ⟨3690231,3960999⟩,
  ⟨3690120,3960894⟩,
  ⟨3690009,3960790⟩,
  ⟨3689898,3960686⟩,
  ⟨3689787,3960582⟩,
  ⟨3689676,3960478⟩,
  ⟨3689565,3960374⟩,
  ⟨3689454,3960270⟩,
  ⟨3689344,3960166⟩,
  ⟨3689233,3960062⟩,
  ⟨3689122,3959958⟩,
  ⟨3689011,3959854⟩,
  ⟨3688900,3959750⟩,
  ⟨3688790,3959646⟩,
  ⟨3688679,3959542⟩,
  ⟨3688568,3959438⟩,
  ⟨3688457,3959335⟩,
  ⟨3688347,3959231⟩,
  ⟨3688236,3959127⟩,
  ⟨3688125,3959023⟩,
  ⟨3688015,3958919⟩,
  ⟨3687904,3958816⟩,
  ⟨3687794,3958712⟩,
  ⟨3687683,3958608⟩
]

theorem screenA102700Block04576_04608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04576 screenA102700Boundary04608 screenA102700Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 4576 screenA102700Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows04096_04160 : List CellEndpoint := screenA102700Rows04096_04128++screenA102700Rows04128_04160
theorem screenA102700Block04096_04160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04096 screenA102700Boundary04160 screenA102700Rows04096_04160 :=
  screenA102700Block04096_04128.append screenA102700Block04128_04160

def screenA102700Rows04160_04224 : List CellEndpoint := screenA102700Rows04160_04192++screenA102700Rows04192_04224
theorem screenA102700Block04160_04224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04160 screenA102700Boundary04224 screenA102700Rows04160_04224 :=
  screenA102700Block04160_04192.append screenA102700Block04192_04224

def screenA102700Rows04096_04224 : List CellEndpoint := screenA102700Rows04096_04160++screenA102700Rows04160_04224
theorem screenA102700Block04096_04224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04096 screenA102700Boundary04224 screenA102700Rows04096_04224 :=
  screenA102700Block04096_04160.append screenA102700Block04160_04224

def screenA102700Rows04224_04288 : List CellEndpoint := screenA102700Rows04224_04256++screenA102700Rows04256_04288
theorem screenA102700Block04224_04288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04224 screenA102700Boundary04288 screenA102700Rows04224_04288 :=
  screenA102700Block04224_04256.append screenA102700Block04256_04288

def screenA102700Rows04288_04352 : List CellEndpoint := screenA102700Rows04288_04320++screenA102700Rows04320_04352
theorem screenA102700Block04288_04352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04288 screenA102700Boundary04352 screenA102700Rows04288_04352 :=
  screenA102700Block04288_04320.append screenA102700Block04320_04352

def screenA102700Rows04224_04352 : List CellEndpoint := screenA102700Rows04224_04288++screenA102700Rows04288_04352
theorem screenA102700Block04224_04352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04224 screenA102700Boundary04352 screenA102700Rows04224_04352 :=
  screenA102700Block04224_04288.append screenA102700Block04288_04352

def screenA102700Rows04096_04352 : List CellEndpoint := screenA102700Rows04096_04224++screenA102700Rows04224_04352
theorem screenA102700Block04096_04352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04096 screenA102700Boundary04352 screenA102700Rows04096_04352 :=
  screenA102700Block04096_04224.append screenA102700Block04224_04352

def screenA102700Rows04352_04416 : List CellEndpoint := screenA102700Rows04352_04384++screenA102700Rows04384_04416
theorem screenA102700Block04352_04416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04352 screenA102700Boundary04416 screenA102700Rows04352_04416 :=
  screenA102700Block04352_04384.append screenA102700Block04384_04416

def screenA102700Rows04416_04480 : List CellEndpoint := screenA102700Rows04416_04448++screenA102700Rows04448_04480
theorem screenA102700Block04416_04480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04416 screenA102700Boundary04480 screenA102700Rows04416_04480 :=
  screenA102700Block04416_04448.append screenA102700Block04448_04480

def screenA102700Rows04352_04480 : List CellEndpoint := screenA102700Rows04352_04416++screenA102700Rows04416_04480
theorem screenA102700Block04352_04480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04352 screenA102700Boundary04480 screenA102700Rows04352_04480 :=
  screenA102700Block04352_04416.append screenA102700Block04416_04480

def screenA102700Rows04480_04544 : List CellEndpoint := screenA102700Rows04480_04512++screenA102700Rows04512_04544
theorem screenA102700Block04480_04544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04480 screenA102700Boundary04544 screenA102700Rows04480_04544 :=
  screenA102700Block04480_04512.append screenA102700Block04512_04544

def screenA102700Rows04544_04608 : List CellEndpoint := screenA102700Rows04544_04576++screenA102700Rows04576_04608
theorem screenA102700Block04544_04608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04544 screenA102700Boundary04608 screenA102700Rows04544_04608 :=
  screenA102700Block04544_04576.append screenA102700Block04576_04608

def screenA102700Rows04480_04608 : List CellEndpoint := screenA102700Rows04480_04544++screenA102700Rows04544_04608
theorem screenA102700Block04480_04608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04480 screenA102700Boundary04608 screenA102700Rows04480_04608 :=
  screenA102700Block04480_04544.append screenA102700Block04544_04608

def screenA102700Rows04352_04608 : List CellEndpoint := screenA102700Rows04352_04480++screenA102700Rows04480_04608
theorem screenA102700Block04352_04608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04352 screenA102700Boundary04608 screenA102700Rows04352_04608 :=
  screenA102700Block04352_04480.append screenA102700Block04480_04608

def screenA102700Rows04096_04608 : List CellEndpoint := screenA102700Rows04096_04352++screenA102700Rows04352_04608
theorem screenA102700Block04096_04608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary04096 screenA102700Boundary04608 screenA102700Rows04096_04608 :=
  screenA102700Block04096_04352.append screenA102700Block04352_04608

end V8.RealModel.ScreenGrid
